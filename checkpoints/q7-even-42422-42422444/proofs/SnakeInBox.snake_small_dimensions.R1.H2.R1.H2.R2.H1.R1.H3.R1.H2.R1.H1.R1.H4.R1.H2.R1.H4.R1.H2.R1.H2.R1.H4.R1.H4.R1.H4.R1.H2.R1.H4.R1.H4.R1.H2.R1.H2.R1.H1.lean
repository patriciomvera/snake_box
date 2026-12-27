import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s43904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105593) (lf 9076707909254282559538) (lf 57349)) (node (lf 3557072901) (lf 1080953531370700830) (lf 3557072901) (lf 3557072901)) (node (lf 16980091067) (lf 9298059825442386935848) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 1157562559563251828) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261177481) (lf 3326251) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068316686594672459788) (lf 1144013272338382900) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8486430125394151096454) (lf 9150512902146787754038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958501) (lf 8781289767206029213708) (lf 958501) (lf 958501))) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 11879653521) (lf 1144046257687216240) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297862) (lf 10805673996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 9002776797980024717326) (lf 16846332147) (lf 16846332147))) (node (node (lf 1777817) (lf 963859940119330832) (lf 1777817) (lf 1777817)) (node (lf 16577454263) (lf 9372026936926361485336) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068499) (lf 1157555957258895398) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712114393) (lf 8781596025174830497828) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 134153975529546) (lf 2483134469)) (node (lf 1324087980348203014) (lf 981891932425502760) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 4228243487) (lf 9372080988917983051816) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 6125057697579801018376) (lf 6376087583) (lf 6376087583))) (node (node (lf 42332338626565) (lf 3350935) (lf 42332338626565) (lf 42332338626565)) (node (lf 6936768500368374268044) (lf 954865386523361338) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486230763086635018) (lf 8043744288718243676218) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 136355549855944) (lf 7453250294686092181516) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 114910844559503) (lf 3457393) (lf 114910844559503) (lf 114910844559503)) (node (lf 837769598330101922) (lf 6198817656675055681552) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 14027448525) (lf 765700456868823054) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9002902898769591320590) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279055281669775372) (lf 900809545872900120) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 12416639129) (lf 7379517370382741323804) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 1071950180607967274) (lf 8120901717) (lf 8120901717)) (node (lf 139105067229403) (lf 9076599816266155704358) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 1122439) (lf 3522833) (lf 9224281872839343685702) (lf 1122439)) (node (lf 101716168335525) (lf 1116987276527599660) (lf 101716168335525) (lf 101716168335525)) (node (lf 516145) (lf 7896134300734210031662) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 7305676339897124077576) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3457353) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971431) (lf 963883580894396494) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 9298239993616737894484) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 9224281840953506480140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441541) (lf 3219847) (lf 14295441541) (lf 14295441541)) (node (lf 12685058227) (lf 7379481334988652527632) (lf 12685058227) (lf 12685058227)) (node (lf 1522266157712302098) (lf 1071934785297694734) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 69827109511255) (lf 9076545771971115532324) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960982613844549646) (lf 878300893853155356) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 11585104751533025091626) (lf 6420223629252828135454) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 51133398278219) (lf 17248632906) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 9076897053841562697766) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 40134926082057) (lf 3522847) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 819754099167117364) (lf 1400875) (lf 1400875)) (node (lf 2105529) (lf 9298239972726016966702) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 9224263824355973709832) (lf 1810641) (lf 1810641))) (node (node (lf 81605370651179753903570950) (lf 3227987) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719401) (lf 1080981569252753494) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 1157516372826439688) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712428351662) (lf 9076536752677232869390) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282224775) (lf 3506559) (lf 12282224775) (lf 12282224775)) (node (lf 11437260579666835947558) (lf 9150512881256066826256) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16443449557) (lf 1157555957124677668) (lf 16443449557) (lf 16443449557)) (node (lf 140204310192311) (lf 108862657576996) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319069) (lf 1116982328255512604) (lf 1319069) (lf 1319069)) (node (lf 16845856939) (lf 9372080983420424912926) (lf 16845856939) (lf 16845856939)) (node (lf 138003676356811) (lf 1157559257941311558) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824415) (lf 7453376411968333201450) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 9224317890641246437426) (lf 155655)) (node (lf 810742502202319010) (lf 774711505823563816) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12684992669) (lf 9298086847040151207976) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 6567671468958578475016) (lf 16980353243) (lf 16980353243))) (node (node (lf 7379454313395251101828) (lf 3227955) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460059301) (lf 954863187500105782) (lf 103915460059301) (lf 103915460059301)) (node (lf 1477229061658452038) (lf 9371900852629469298742) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1892519) (lf 6567779557548658819084) (lf 1892519) (lf 1892519))) (node (node (lf 26939175854089) (lf 3490145) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 1144050655733727352) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 945844441829752844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 7453286324582622838798) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393353) (lf 1116982327450206224) (lf 12416393353) (lf 12416393353)) (node (lf 3825655861) (lf 7600770212876601507868) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 801734202965245994) (lf 16577650899) (lf 16577650899)) (node (lf 2056315) (lf 9076897052742051069988) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1155205) (lf 3211529) (lf 134154512400466) (lf 1155205)) (node (lf 127005875314855) (lf 1144006675268616232) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819325103) (lf 7822230230848925761582) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 7453223270889304653832) (lf 8523604047) (lf 8523604047))) (node (node (lf 42334217674757) (lf 3473729) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026049810471) (lf 1116994973108994106) (lf 61026049810471) (lf 61026049810471)) (node (lf 981897982156300482) (lf 9298086864632337252424) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136355549610152) (lf 9224173754562449391628) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 114910844559497) (lf 3211639) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 7526983229984559317008) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1157522970298957838) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 9076707889463073259534) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286285) (lf 963859940656201752) (lf 1286285) (lf 1286285)) (node (lf 16711622837) (lf 9371765730346996776988) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 1157562554597195818) (lf 14564384981) (lf 14564384981)) (node (lf 138005018534075) (lf 130853024677926) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 9224471024023693590598) (lf 11208351879)) (node (lf 11879653543) (lf 837765199141748782) (lf 11879653543) (lf 11879653543)) (node (lf 96718788214909369626001440) (lf 9371873826633658515502) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 8781451894593591590920) (lf 778321) (lf 778321))) (node (node (lf 918828891648401540) (lf 3195211) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 1117005968225271886) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769868) (lf 9371927891819419615318) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740367253550) (lf 9076870017950147264524) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14295670941) (lf 3342715) (lf 14295670941) (lf 14295670941)) (node (lf 16443154611) (lf 9297942718657935556624) (lf 16443154611) (lf 16443154611)) (node (lf 981902380739748034) (lf 1157559254183215118) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1684415537923154006) (lf 7453250307880231714852) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1826975) (lf 900809546141335580) (lf 1826975) (lf 1826975)) (node (lf 12685107371) (lf 7895963155152276619294) (lf 12685107371) (lf 12685107371)) (node (lf 67626072694859) (lf 17248698450) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549853) (lf 7748434245155675324458) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1342097980676988938) (lf 927840490224205876) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 9445588753034933305504) (lf 8855337974269622157364) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 9224281838754483224584) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431687) (lf 3391829) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 1144031964036055126) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 1157533965012746248) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323012656) (lf 91268994875406) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 100066162573446) (lf 734173610343907344) (lf 100066162573446) (lf 100066162573446)) (node (lf 135802102669491) (lf 9298239956233342550032) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 1157518573862993958) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 134151425392676) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368227) (lf 774708756708950046) (lf 1368227) (lf 1368227)) (node (lf 4094124077) (lf 7822203205952626606120) (lf 4094124077) (lf 4094124077)) (node (lf 14698569931) (lf 1071967772794011722) (lf 14698569931) (lf 14698569931)) (node (lf 140204310388927) (lf 9076870034442821681194) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 111063962566726) (lf 1335429)) (node (lf 1368103) (lf 819747502097350696) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 6051171642093026263048) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3375413) (lf 1006739467) (lf 1006739467)) (node (lf 12684992683) (lf 1116992774085738550) (lf 12684992683) (lf 12684992683)) (node (lf 14564270279) (lf 9298239977124063477814) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 8781388846397831544844) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072140) (lf 3244399) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439284424723) (lf 7895891089861657165840) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465225) (lf 1157559254048997388) (lf 5436465225) (lf 5436465225)) (node (lf 16309182643) (lf 111060204470286) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373277) (lf 734172511369134104) (lf 14698373277) (lf 14698373277)) (node (lf 3825639465) (lf 7600815248872875294748) (lf 3825639465) (lf 3825639465)) (node (lf 16577650887) (lf 11409563690) (lf 16577650887) (lf 16577650887)) (node (lf 69827243499579) (lf 7305676356389798494246) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 135255903092846) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 819749701120606252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 7822239238048180518958) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 6567788562548890320904) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 963880282359513160) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 8855401038958056620110) (lf 1679437) (lf 1679437)) (node (lf 16980222125) (lf 130851279847436) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674638256168252850312) (lf 3342711) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64325524299827) (lf 7600815242275805528080) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027399313) (lf 891801246435426318) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 9224443971639603740686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14832345229) (lf 1116982327987077144) (lf 14832345229) (lf 14832345229)) (node (lf 9150418326558640242840) (lf 7896134290838605381660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 1157533967831318578) (lf 14564368585) (lf 14564368585)) (node (lf 1135045111048782010) (lf 7453376409769309945894) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 13356032135) (lf 3440925) (lf 9003083075740035301450) (lf 13356032135)) (node (lf 97318121808009) (lf 927848737299611694) (lf 97318121808009) (lf 97318121808009)) (node (lf 1564833) (lf 8855401021365870575662) (lf 1564833) (lf 1564833)) (node (lf 663585) (lf 115457848393736) (lf 663585) (lf 663585))) (node (node (lf 25839664226315) (lf 3342667) (lf 25839664226315) (lf 25839664226315)) (node (lf 7010555477762724118670) (lf 1144027568137027662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 9372081016405773746266) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203907735727) (lf 6272631653468280750094) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116560313385092) (lf 3441021) (lf 116560313385092) (lf 116560313385092)) (node (lf 134702859460773) (lf 9371765723749927010320) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 1157562552718147598) (lf 1744981) (lf 1744981)) (node (lf 140204444672243) (lf 9224137738959569895460) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12819095695) (lf 927848736091652124) (lf 12819095695) (lf 12819095695)) (node (lf 12819325107) (lf 7379481342685233922078) (lf 12819325107) (lf 12819325107)) (node (lf 138003542139091) (lf 17248993398) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 9224173771055123808298) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 84122371432581) (lf 3326247) (lf 84122371432581) (lf 84122371432581)) (node (lf 95669055742114) (lf 963869287243235380) (lf 95669055742114) (lf 95669055742114)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 9224443968341068857352) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955783) (lf 3408215) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583703057) (lf 1117012567442522202) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 1157555955245629448) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194289) (lf 9002758783581515202574) (lf 16175194289) (lf 16175194289))) (node (node (lf 117659959279750) (lf 810737552788455440) (lf 117659959279750) (lf 117659959279750)) (node (lf 105015642841255) (lf 9371648634557661675544) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104422856315822162) (lf 11141128230) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13872528070710259515480) (lf 7748524313849688014884) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 29140078370853) (lf 837759151492251678) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 7379517376979811090472) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1157555960211685458) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 130853829984306) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 106663500628100) (lf 3350935) (lf 135253218738246) (lf 106663500628100)) (node (lf 10846928735012546469894) (lf 927833893154439208) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8523341883) (lf 9371909852132142661672) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 7453124191697502322696) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 5033287691) (lf 3359035) (lf 5033287691) (lf 5033287691)) (node (lf 103915460010125) (lf 1144021519950659638) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819656) (lf 9372080996614564446262) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16711999657) (lf 7305658327697637818380) (lf 16711999657) (lf 16711999657))) (node (node (lf 97316511015053) (lf 3342703) (lf 97316511015053) (lf 97316511015053)) (node (lf 1378133375436873746) (lf 7600761199080276983824) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 7583965261) (lf 738668412871671822) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 135249460641806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250970780) (lf 810737553325326360) (lf 119859250970780) (lf 119859250970780)) (node (lf 8120639529) (lf 7600842270470639566876) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 1157533967294447658) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936633724986) (lf 97867675353126) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 137455463252086) (lf 4764852231)) (node (lf 1384489) (lf 927848737165393964) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 7600896323561772761134) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 8781397851398063046664) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293082253) (lf 3293511) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221927) (lf 1080976071694614604) (lf 131403519221927) (lf 131403519221927)) (node (lf 1495245659191222284) (lf 9371927887421373104206) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16913105068) (lf 9076689873965052117004) (lf 16913105068) (lf 16913105068))) (node (node (lf 10537345157) (lf 3473785) (lf 10537345157) (lf 10537345157)) (node (lf 101716973740197) (lf 7600833256674315042832) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618214931) (lf 945844441963970574) (lf 50033618214931) (lf 50033618214931)) (node (lf 1117027414004367540) (lf 91270471270436) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14832607389) (lf 756694358065217564) (lf 14832607389) (lf 14832607389)) (node (lf 34638576115755) (lf 8855401011470265925660) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 1157562555134066738) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 8781596026274342125606) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134925950981) (lf 3408159) (lf 40134925950981) (lf 40134925950981)) (node (lf 11342749833) (lf 1080959579020197934) (lf 11342749833) (lf 11342749833)) (node (lf 1548449) (lf 8855419035764380090414) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 137448081276936) (lf 1827025) (lf 1827025))) (node (node (lf 25840603750411) (lf 3457357) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715618958) (lf 1117009266760155220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556239) (lf 725156514947497992) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788341966) (lf 7453223274187839537166) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14429708441) (lf 3383707) (lf 14429708441) (lf 14429708441)) (node (lf 1499191) (lf 9298059812248247402512) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 11006148641) (lf 14564368595) (lf 14564368595)) (node (lf 136905775308983) (lf 7748434241857140441124) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270365) (lf 981874339434151964) (lf 270365) (lf 270365)) (node (lf 16845889723) (lf 9150512888952648220702) (lf 16845889723) (lf 16845889723)) (node (lf 16846135515) (lf 945864784204152902) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711701987074490430) (lf 130853293113386) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110511187370117) (lf 3195179) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 1080971125033140276) (lf 26941055131661) (lf 26941055131661)) (node (lf 1468220762355195910) (lf 7822347328837284118582) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1990851) (lf 6272532573176966791180) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764486) (lf 3391835) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16174686383) (lf 1144034165206794330) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491847) (lf 747686058225090572) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974449) (lf 93468018163726) (lf 1974449) (lf 1974449))) (node (node (lf 10330573028833030774792) (lf 918823943845543952) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 135801968418983) (lf 7895981166252251250712) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384979) (lf 909818394999078950) (lf 14564384979) (lf 14564384979)) (node (lf 16712130805) (lf 7748542328248197529636) (lf 16712130805) (lf 16712130805))) (node (node (lf 3557105701) (lf 927831144039825438) (lf 3557105701) (lf 3557105701)) (node (lf 8389107741) (lf 9371765736944066543656) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 1157560360137310318) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 7453376416366379712562) (lf 1056889) (lf 1056889)))))) (node (node (node (node (node (lf 90117) (lf 2105585) (lf 9224281861844227407922) (lf 90117)) (node (lf 10773132750418941878276) (lf 1116982328389730334) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12685058221) (lf 7822347321140702724136) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1157562559697469558) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261243017) (lf 3391789) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 900819991971561526) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 9298086854736732602422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958119) (lf 9076437672385918910476) (lf 1958119) (lf 1958119))) (node (node (lf 9346855575561) (lf 3408225) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 1144046259834699888) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 891801246301208588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 9076563774274997141518) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393353) (lf 981874338628845584) (lf 12416393353) (lf 12416393353)) (node (lf 16577388711) (lf 9372062965723380514840) (lf 16577388711) (lf 16577388711)) (node (lf 14967038163) (lf 1157559255793827878) (lf 14967038163) (lf 14967038163)) (node (lf 16712114361) (lf 9076743930354720194596) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 135253487173706) (lf 9463472261)) (node (lf 100617059377319) (lf 1080956280485314600) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341871) (lf 7895990184446622285868) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 6272631650169745866760) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957921293) (lf 3375425) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 963872585778118714) (lf 1433647) (lf 1433647)) (node (lf 1486237360156401674) (lf 9298122885732774887482) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 136355549855912) (lf 9076563773175485513740) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 97316510998665) (lf 3482023) (lf 97316510998665) (lf 97316510998665)) (node (lf 1089971177462849698) (lf 6346391609265000529936) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 14027448521) (lf 1157518572252381198) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 9076689875064563744782) (lf 8389566549) (lf 8389566549))) (node (node (lf 1279072875734892573) (lf 918823944382414872) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 16711622839) (lf 7600878299267658596380) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1157555957527330858) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 108862791794726) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 11208302727) (lf 3391763) (lf 9003083073541012045894) (lf 11208302727)) (node (lf 92919941079177) (lf 1144008874291871788) (lf 92919941079177) (lf 92919941079177)) (node (lf 516129) (lf 8043708253324154880046) (lf 516129) (lf 516129)) (node (lf 9371950412022486253726) (lf 8781415865796572561416) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 112711552966797) (lf 3490121) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105904783) (lf 981897979403911246) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980237) (lf 9372026969911710318676) (lf 13758980237) (lf 13758980237)) (node (lf 62129856700463) (lf 8781596011980690964492) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670937) (lf 3244411) (lf 14295670937) (lf 14295670937)) (node (lf 134702859460787) (lf 7527055287578597376016) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846519826) (lf 1157555955648282638) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 69827109511223) (lf 9224119724561060380708) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551960982613844549646) (lf 878301993364799516) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 103916399648939) (lf 7379454321087469649950) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626206978123) (lf 14093533217) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245757) (lf 97867943788586) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 837768497676632116) (lf 32438747504683) (lf 32438747504683)) (node (lf 1450145) (lf 9372062977818008420398) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 7748542312855034740744) (lf 2105565) (lf 2105565))) (node (node (lf 81605370723237347941498886) (lf 3277139) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719377) (lf 1117010366271782998) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 765700456466169864) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 9224110705267177717774) (lf 1974385) (lf 1974385))) (node (node (lf 14429708423) (lf 3539327) (lf 14429708423) (lf 14429708423)) (node (lf 11437512784544570728486) (lf 9298086833846011674640) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16443482325) (lf 1107975676205760545) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957968363734) (lf 111061680865316) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1319065) (lf 1134996726765027356) (lf 1319065) (lf 1319065)) (node (lf 9224227824150620029098) (lf 7600833269868454576168) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070923) (lf 1157560357452955718) (lf 14967070923) (lf 14967070923)) (node (lf 140204578824383) (lf 9002902914162754109482) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 9003083062545895768114) (lf 155659)) (node (lf 774711505958748292) (lf 783718705078321192) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16980091053) (lf 9371873823335123632168) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 76974940848136) (lf 14832853149) (lf 14832853149))) (node (node (lf 7379454317793297612932) (lf 3277107) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 963870386754863158) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101460473106039095304) (lf 9298122883533751631926) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577847527) (lf 90169349013516) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 3514795) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284441139) (lf 1144052854756982908) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1157540562351046668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 8781451897892126474254) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563877001) (lf 1134996725959720976) (lf 14563877001) (lf 14563877001)) (node (lf 3825655849) (lf 7895918118056491204636) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 1157522972178006058) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 9224480012531250675748) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 135254024044626) (lf 11074117765)) (node (lf 100617059360903) (lf 783720904101576748) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819325087) (lf 9150395804158429397038) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 8781388844198808289288) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217805837) (lf 3506497) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049810447) (lf 1135014320964337722) (lf 61026049810447) (lf 61026049810447)) (node (lf 113263389532354) (lf 9298239987019668127816) (lf 113263389532354) (lf 113263389532354)) (node (lf 16980517069) (lf 108861046964236) (lf 16980517069) (lf 16980517069))) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339638579237) (lf 7600770206279531741200) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 9529729038) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028083) (lf 9002956941965119864846) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1548445) (lf 981874339165716504) (lf 1548445) (lf 1548445)) (node (lf 12416524441) (lf 7896044218846057807900) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 11946696754) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513306) (lf 134151559610406) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 13355835527) (lf 3490073) (lf 8781596046065551425610) (lf 13355835527)) (node (lf 101716168335497) (lf 900815593925050414) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564861) (lf 9150539919346505515054) (lf 1564861) (lf 1564861)) (node (lf 778273) (lf 9224173752363426136072) (lf 778273) (lf 778273))) (node (node (lf 918828892453732493) (lf 3244363) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 131404458746023) (lf 1135020366734786638) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 9298239994716249522262) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 9076897039547911536652) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 98966516727940) (lf 3375485) (lf 98966516727940) (lf 98966516727940)) (node (lf 12416622757) (lf 9371729694952907980816) (lf 12416622757) (lf 12416622757)) (node (lf 1089988771796639938) (lf 1107974028549603342) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1684415537923153974) (lf 7748398213060121411620) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12819095695) (lf 900827138327379996) (lf 12819095695) (lf 12819095695)) (node (lf 138001394393259) (lf 8855193846986918133790) (lf 138001394393259) (lf 138001394393259)) (node (lf 12765696389844770185298) (lf 17248927854) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 16980549821) (lf 8781451913285289263146) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 84122371432583) (lf 3227943) (lf 84122371432583) (lf 84122371432583)) (node (lf 1342104577746755594) (lf 927848737702264884) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1630403) (lf 9371846808334429126708) (lf 1630403) (lf 1630403)) (node (lf 1777825) (lf 9002956938666584981512) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 3424597) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703085) (lf 1080983768276009050) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 909801896485855240) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657395039200477232) (lf 7305658328797149446158) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 117658348617862) (lf 756694357259911184) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416639143) (lf 9372026932528314974224) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470535) (lf 1157522971909570598) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372063017957162926262) (lf 135250937036836) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400995) (lf 783715955963707422) (lf 1400995) (lf 1400995)) (node (lf 4094124061) (lf 9297942731852075089960) (lf 4094124061) (lf 4094124061)) (node (lf 16846119123) (lf 1157555959674814538) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099734106334) (lf 108863597101106) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 115462009143366) (lf 1597573)) (node (lf 30239724216359) (lf 837761900606865448) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228341815) (lf 9371900844932887904296) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 6124958618387998687240) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885787659) (lf 3391797) (lf 2885787659) (lf 2885787659)) (node (lf 11611234445) (lf 1135007172595253302) (lf 11611234445) (lf 11611234445)) (node (lf 13490512009) (lf 9372026953419035902006) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 9224110704167666089996) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072136) (lf 3260783) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1378133375436881971) (lf 9371630615761105649680) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 1107974028415385612) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 115458251046926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698373279) (lf 734173610880778264) (lf 14698373279) (lf 14698373279)) (node (lf 3825639449) (lf 7822176177757792567324) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 17248370730) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936701104218) (lf 7453250308979743342630) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 137454926381166) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 837764099630121004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 91268592222216) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000834017453136196747268) (lf 3211591) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524510351) (lf 1135017068199903304) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388921869) (lf 9150548944137946316878) (lf 44535388921869) (lf 44535388921869)) (node (lf 16913400012) (lf 134149814779916) (lf 16913400012) (lf 16913400012))) (node (node (lf 7674638256168252833928) (lf 3408249) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987412517) (lf 8855193839290336739344) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 1157533965415399438) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 9076897040647423164430) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832607389) (lf 1134996726496591896) (lf 14832607389) (lf 14832607389)) (node (lf 1531963) (lf 8855364982673246896156) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1157555958064201778) (lf 16711885013) (lf 16711885013)) (node (lf 1144052310303523002) (lf 8781541983078813581350) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 1122313) (lf 3473693) (lf 9076870052035007725642) (lf 1122313)) (node (lf 11879653541) (lf 954858789453594670) (lf 11879653541) (lf 11879653541)) (node (lf 2105535) (lf 9150548926545760272430) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 130851011411976) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25840603766799) (lf 3375437) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 963886879429279828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556295) (lf 9372063014101892137072) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191861423) (lf 6567779558648170446862) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 116560313417860) (lf 3473789) (lf 116560313417860) (lf 116560313417860)) (node (lf 16443220149) (lf 7896044212248988041232) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230546) (lf 1157516374705487908) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905775538391) (lf 97867541135396) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14966579343) (lf 954852741669879836) (lf 14966579343) (lf 14966579343)) (node (lf 138001528610995) (lf 7895990176750040891422) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853203) (lf 17249026170) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634747966) (lf 108863060230186) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92918464454789) (lf 3424553) (lf 92918464454789) (lf 92918464454789)) (node (lf 102266125508770) (lf 981883685752750132) (lf 102266125508770) (lf 102266125508770)) (node (lf 47834058006599) (lf 8043618185729653817398) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 9076897037348888281096) (lf 1990887) (lf 1990887))) (node (node (lf 113811198697607) (lf 3424599) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702701) (lf 1135026963804553306) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 1157559253780561928) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175194321) (lf 9076545759876487626766) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 819744752043212816) (lf 1253401) (lf 1253401)) (node (lf 12819292339) (lf 7895918115857467949080) (lf 12819292339) (lf 12819292339)) (node (lf 12618104422856315822150) (lf 17248337958) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445950812216) (lf 8781541981979301953572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 24741763391493) (lf 878304192522305566) (lf 24741763391493) (lf 24741763391493)) (node (lf 8389107765) (lf 7822239234749645635624) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 1157560358258262098) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 134152364916786) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 137452242026566) (lf 1089541)) (node (lf 1324087980348211239) (lf 954855490918711336) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 4228309039) (lf 9298239969427482083368) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 8781289765007005958152) (lf 1826911) (lf 1826911))) (node (node (lf 5033517067) (lf 3391803) (lf 5033517067) (lf 5033517067)) (node (lf 12684992677) (lf 900822190994817082) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 7453232280287582666764) (lf 16712081609) (lf 16712081609))) (node (node (lf 114908697059469) (lf 3375473) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619602099) (lf 7895909104260166680592) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965257) (lf 1157515273717448718) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 137448483930126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14631256220) (lf 819744752580083736) (lf 14631256220) (lf 14631256220)) (node (lf 8120639513) (lf 7822203199355556839452) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 909820594022334506) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140467) (lf 7305712385186817523750) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 7748542346939895201862) (lf 4765048839)) (node (lf 26940786663461) (lf 963864889196724268) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371806279240076607646) (lf 7600959373956556062766) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038111) (lf 9002758780282980319240) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3342663) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221903) (lf 1117004868713644108) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432139) (lf 9298239990318203011150) (lf 14027432139) (lf 14027432139)) (node (lf 138554572898476) (lf 9224263826554996965388) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 12147990681) (lf 3506553) (lf 12147990681) (lf 12147990681)) (node (lf 12416622771) (lf 7895981161854204739600) (lf 12416622771) (lf 12416622771)) (node (lf 1522266157846528083) (lf 1157540562485264398) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135041812513849524) (lf 7305658340891777351716) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1302559) (lf 774708756574732316) (lf 1302559) (lf 1302559)) (node (lf 67624193450027) (lf 9372026939125384740892) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711884953) (lf 13288874054) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227422780) (lf 9003083055948826001446) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 22541666230281) (lf 3440927) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653513) (lf 1116988376039227438) (lf 11879653513) (lf 11879653513)) (node (lf 2105533) (lf 9150566940944269787182) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 7453376393276635529224) (lf 2105567) (lf 2105567))) (node (node (lf 43433863536651) (lf 3359055) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959233624260750) (lf 1135023665269669972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 1157502079175065608) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788341934) (lf 7748371179367729233934) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12282175623) (lf 3408255) (lf 12282175623) (lf 12282175623)) (node (lf 31339772796967) (lf 7600977371862391160848) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206611) (lf 11006910500) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310421719) (lf 8781451909986754379812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270361) (lf 981891931620196380) (lf 270361) (lf 270361)) (node (lf 12550824107) (lf 9371873817837565493278) (lf 12550824107) (lf 12550824107)) (node (lf 122610245066955) (lf 1157540566243360838) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889967) (lf 134151828045866) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 110512261111941) (lf 3244331) (lf 110512261111941) (lf 110512261111941)) (node (lf 33538124898341) (lf 1116991674574110772) (lf 33538124898341) (lf 33538124898341)) (node (lf 1468220762757849094) (lf 7896134305132256542774) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1990819) (lf 6567680478356856487948) (lf 1990819) (lf 1990819))) (node (node (lf 927837190414786694) (lf 3440987) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686313) (lf 1117024659922944112) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 1157516373094875148) (lf 122609439662223) (lf 122609439662223)) (node (lf 16174948529) (lf 7305676343195658960910) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330573028833030774792) (lf 927831143100301328) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16577388723) (lf 7600842268271616311320) (lf 16577388723) (lf 16577388723)) (node (lf 14564384967) (lf 1157540564095877158) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554745) (lf 8781559996377811468324) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 2751766533) (lf 954852741804097566) (lf 2751766533) (lf 2751766533)) (node (lf 12685107381) (lf 7600959370658021179432) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 1157562559160598638) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 8781541989675883348018) (lf 1056881) (lf 1056881)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 8781596032871411892274) (lf 155653)) (node (lf 99517413531813) (lf 1134996726899245086) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 7896134297435675148328) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 5239505895649074839560) (lf 14832853205) (lf 14832853205))) (node (node (lf 6198790635083801870468) (lf 3457327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292621) (lf 918834390481076278) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466157489704943750) (lf 9371873831031705026614) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023655) (lf 9224011624975863758860) (lf 2023655) (lf 2023655))) (node (node (lf 26939175854093) (lf 3440993) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686353) (lf 1135043456478969976) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 1157533965281181708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443662515) (lf 97866064740366) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877001) (lf 981891930814890000) (lf 14563877001) (lf 14563877001)) (node (lf 9076653869361651925158) (lf 9372080980121890029592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1157560355305472038) (lf 135804116164807) (lf 135804116164807)) (node (lf 16711884985) (lf 9076870031144286797860) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1122437) (lf 3424519) (lf 137452510462026) (lf 1122437)) (node (lf 96218610196615) (lf 1116985077504344104) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523341855) (lf 9371783753541599313964) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 6567779555349635563528) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143965709) (lf 3408193) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349415) (lf 981886984287633466) (lf 26941189349415) (lf 26941189349415)) (node (lf 1486237360290619402) (lf 9371909862027747311674) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 131956832010408) (lf 97865930522636) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 114908697043081) (lf 3506545) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089973376486105250) (lf 6420178585559972954128) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 16174948559) (lf 801729253887852558) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 9224263827654508593166) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020239958028) (lf 927831143637172248) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12416622761) (lf 7822239228152575868956) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 1157559256062263338) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 111061815083046) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 13355786375) (lf 3375385) (lf 9076870049835984470086) (lf 13355786375)) (node (lf 11342766245) (lf 810743601377476654) (lf 11342766245) (lf 11342766245)) (node (lf 466993) (lf 9150512897748741242926) (lf 466993) (lf 466993)) (node (lf 778333) (lf 97865662087176) (lf 778333) (lf 778333))) (node (node (lf 774704907479523460) (lf 3539273) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131404458746027) (lf 981897981551394894) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432077) (lf 9372081013107238862932) (lf 14027432077) (lf 14027432077)) (node (lf 69826438094895) (lf 9002956940865608237068) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990661) (lf 3277179) (lf 12147990661) (lf 12147990661)) (node (lf 12148170917) (lf 7600842263873569800208) (lf 12148170917) (lf 12148170917)) (node (lf 120410953392339) (lf 1098966829294845966) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 6567806592340562624548) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302671) (lf 837759151358033948) (lf 1302671) (lf 1302671)) (node (lf 12685107379) (lf 7600815249972386922526) (lf 12685107379) (lf 12685107379)) (node (lf 52232909905995) (lf 14094180434) (lf 52232909905995) (lf 52232909905995)) (node (lf 16980599005) (lf 7305712387385840779306) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438747488267) (lf 900818892459933748) (lf 32438747488267) (lf 32438747488267)) (node (lf 2105521) (lf 9372080992216517935150) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 8781559980984648679432) (lf 1810593) (lf 1810593))) (node (node (lf 81605370723245044522893318) (lf 3293523) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703087) (lf 1135024764781297750) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 10805641224) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200723024) (lf 6272640660667535507470) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14429905055) (lf 734170311808974864) (lf 14429905055) (lf 14429905055)) (node (lf 101717107957927) (lf 9371873810140984098832) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854716114) (lf 1107975676944629796) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968363702) (lf 115459727441956) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1319057) (lf 1144003926019784732) (lf 1319057) (lf 1319057)) (node (lf 1548349) (lf 6715398561528040243240) (lf 1548349) (lf 1548349)) (node (lf 16846151899) (lf 1157562556476244038) (lf 16846151899) (lf 16846151899)) (node (lf 140204578693311) (lf 8781559999676346351658) (lf 140204578693311) (lf 140204578693311))))) (node (node (node (node (lf 1161938600137375748) (lf 3252619) (lf 9076870038840868192306) (lf 1161938600137375748)) (node (lf 810740302977712260) (lf 878297596123529256) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 16980091037) (lf 7896161319033439420456) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 7305541231908302716936) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454317793767399558) (lf 3309875) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234469) (lf 981884785264377910) (lf 11611234469) (lf 11611234469)) (node (lf 1477229061658451976) (lf 9298140897932261146678) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16040911047) (lf 7305649320498383061004) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175837705) (lf 3539297) (lf 26939175837705) (lf 26939175837705)) (node (lf 30240126951443) (lf 1144052856904466556) (lf 30240126951443) (lf 30240126951443)) (node (lf 1712209) (lf 1071945231396356108) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 9002812826777043746830) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550660253) (lf 1135014318145765392) (lf 12550660253) (lf 12550660253)) (node (lf 3825655833) (lf 9371657643955939688476) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 11408850977) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979451) (lf 6567806593440074252326) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1351813) (lf 3178765) (lf 137453047332946) (lf 1351813)) (node (lf 127005875364007) (lf 810742501865848876) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325179) (lf 9371756733043346669614) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 9076536749378697986056) (lf 8523603999) (lf 8523603999))) (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 1144016570873266234) (lf 61026049777679) (lf 61026049777679)) (node (lf 119860459299010) (lf 9372026963314640552008) (lf 119860459299010) (lf 119860459299010)) (node (lf 16980517037) (lf 111060070252556) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674566190327676371080) (lf 3277175) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 7895918111459421437968) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432081) (lf 10805690382) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 9003083042754686468110) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1810589) (lf 981891931351760920) (lf 1810589) (lf 1810589)) (node (lf 16711622825) (lf 7896107269240841109532) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 17248436274) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513274) (lf 135251071254566) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1368199) (lf 3375389) (lf 9076743951245441122378) (lf 1368199)) (node (lf 12416524455) (lf 918829992434565166) (lf 12416524455) (lf 12416524455)) (node (lf 1564857) (lf 9298113871936450363438) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 108860778528776) (lf 761945) (lf 761945))) (node (node (lf 918828892453707908) (lf 3260747) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403384938639) (lf 1135020368882270286) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 9372026971011221946454) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740299874350) (lf 9224479999337111142412) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558702772356) (lf 3391869) (lf 116558702772356) (lf 116558702772356)) (node (lf 16443187381) (lf 8855247882485865283600) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970819895490) (lf 1157560353694859278) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1684412239320891446) (lf 8781415881189735350308) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14966579343) (lf 918823944650850332) (lf 14966579343) (lf 14966579343)) (node (lf 16845873339) (lf 9297915704756752678942) (lf 16845873339) (lf 16845873339)) (node (lf 12765696389844770185290) (lf 17248977012) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445872513900345000124) (lf 9002812842170206535722) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 92918464454791) (lf 3260711) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342104577880973322) (lf 954862087988478004) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1663171) (lf 9372026952319524274228) (lf 1663171) (lf 1663171)) (node (lf 2105553) (lf 9003083039456151584776) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 3473749) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288670225) (lf 1080983770423492698) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 909815644542287880) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974511) (lf 7453232281387094294542) (lf 1974511) (lf 1974511))) (node (node (lf 117659959279768) (lf 774708755769425936) (lf 117659959279768) (lf 117659959279768)) (node (lf 135802102669479) (lf 9372062961325334003728) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 11140382753) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372058511608756486326) (lf 137449960325156) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 810737553727979550) (lf 1466531) (lf 1466531)) (node (lf 8389107771) (lf 9371729708147047514152) (lf 8389107771) (lf 8389107771)) (node (lf 16846119115) (lf 1157560357721391178) (lf 16846119115) (lf 16846119115)) (node (lf 9445881521099733975230) (lf 111062620389426) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 130855172161606) (lf 1335431)) (node (lf 25841275035655) (lf 900812295390167080) (lf 25841275035655) (lf 25841275035655)) (node (lf 4228341807) (lf 8855401018067335692328) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 78074452492296) (lf 14832738461) (lf 14832738461))) (node (node (lf 5033271307) (lf 3359031) (lf 5033271307) (lf 5033271307)) (node (lf 11879686309) (lf 1135014320695902262) (lf 11879686309) (lf 11879686309)) (node (lf 14027399305) (lf 9298276005921082507318) (lf 14027399305) (lf 14027399305)) (node (lf 15503777959) (lf 6272640659568023879692) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849055752) (lf 3285391) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1378131176279400466) (lf 5829873768000938803216) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436465169) (lf 1157560353560641548) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 12483543196) (lf 756694357796782104) (lf 12483543196) (lf 12483543196)) (node (lf 8120639541) (lf 9297915703657241051164) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 891806195512819754) (lf 1777753) (lf 1777753)) (node (lf 1702429936701104186) (lf 7748398214159633039398) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 135256305746036) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 918828892922937388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819226783) (lf 9150404811357684154414) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879))) (node (node (lf 86321394720901) (lf 3227975) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221931) (lf 1135017070347386952) (lf 131403519221931) (lf 131403519221931)) (node (lf 51132458688525) (lf 9371909873022863589454) (lf 51132458688525) (lf 51132458688525)) (node (lf 16913399980) (lf 135249326424076) (lf 16913399980) (lf 16913399980))) (node (node (lf 5570453523) (lf 3424633) (lf 5570453523) (lf 5570453523)) (node (lf 11363464596172608782372) (lf 6420241635954756255760) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1728595) (lf 909815644944941070) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 6272640672762163413028) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12684861581) (lf 1144003925751349272) (lf 12684861581) (lf 12684861581)) (node (lf 67624059232307) (lf 7896161312436369653788) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368537) (lf 1107983372787269665) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 8781559997477323096102) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666164743) (lf 3490077) (lf 9076897073632771997770) (lf 22541666164743)) (node (lf 101716168319113) (lf 963865988708352046) (lf 101716168319113) (lf 101716168319113)) (node (lf 1548473) (lf 9298122879135705120814) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 134149546344456) (lf 1827037) (lf 1827037))) (node (node (lf 43432789811215) (lf 3391821) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 981901277938794580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 43435743043599) (lf 9372081028500401651824) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407143362735) (lf 90169483231246) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671562887) (lf 3506557) (lf 10671562887) (lf 10671562887)) (node (lf 16443154597) (lf 9371783738148436525072) (lf 16443154597) (lf 16443154597)) (node (lf 1531287651155116117) (lf 801730896981164065) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204444672215) (lf 7305712384087305895972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122608365592719) (lf 963859940924637212) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325099) (lf 7822239229252087496734) (lf 12819325099) (lf 12819325099)) (node (lf 138003542139083) (lf 909835987185123398) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 111062083518506) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110510650499205) (lf 3522857) (lf 110510650499205) (lf 110510650499205)) (node (lf 102266259726498) (lf 981891933230809140) (lf 102266259726498) (lf 102266259726498)) (node (lf 47834057990151) (lf 9297996782744185028662) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547))) (node (node (lf 113811198828687) (lf 3473751) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702697) (lf 1135026965952036954) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 1157560353292206088) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194289) (lf 9224119712466432475150) (lf 16175194289) (lf 16175194289))) (node (node (lf 1261056276323049480) (lf 837759150552727568) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 135802505322675) (lf 8855193843688383250456) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311441748167) (lf 891803996489564198) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259286072) (lf 9076689887159191650340) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3020234789) (lf 900809546275553310) (lf 3020234789) (lf 3020234789)) (node (lf 4094009373) (lf 8855256902879259574312) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 1157562557281550418) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 135251876560946) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 115462277578826) (lf 872488965)) (node (lf 1324083581899038726) (lf 963862690173468712) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 4228309023) (lf 9372026945722454507560) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 9002650693891923230728) (lf 6376087639) (lf 6376087639))) (node (node (lf 1155085) (lf 3473723) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 918836589504331834) (lf 11611185293) (lf 11611185293)) (node (lf 50033081294923) (lf 9298086856935755857978) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081577) (lf 9076545758776975998988) (lf 16712081577) (lf 16712081577))) (node (node (lf 97316511015049) (lf 3408241) (lf 97316511015049) (lf 97316511015049)) (node (lf 133602945179827) (lf 8855139796094808195088) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436416017) (lf 747686058359308302) (lf 5436416017) (lf 5436416017)) (node (lf 8121131093) (lf 7748524301755060109326) (lf 8121131093) (lf 8121131093))) (node (node (lf 14631256222) (lf 837759151089598488) (lf 14631256222) (lf 14631256222)) (node (lf 12416639157) (lf 7895990175650529263644) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 945849391041364010) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140443) (lf 7748434242956652068902) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 9666409167489381498887) (lf 3457297) (lf 9002920943954426413126) (lf 9666409167489381498887)) (node (lf 22542605918217) (lf 981891932693938220) (lf 22542605918217) (lf 22542605918217)) (node (lf 516157) (lf 9298059828740921819182) (lf 516157) (lf 516157)) (node (lf 17114587343) (lf 6567806576947399835656) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 3408201) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904807) (lf 1135019267223158860) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082829) (lf 9372062995410194464846) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7748542315054057996300) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 3187075) (lf 14295474329) (lf 14295474329)) (node (lf 134702591025331) (lf 9371720687753653223440) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470404365078758055954) (lf 1071934784021995534) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1135043461982617780) (lf 7748380198661611896868) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1288081172622204942) (lf 783715955829489692) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 67623924949035) (lf 9372062967922403770396) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150562459341049888920) (lf 17248600134) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14020102025498824769596) (lf 9076870032243798425638) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 40133852274697) (lf 3473695) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524425) (lf 1135002774548742190) (lf 12416524425) (lf 12416524425)) (node (lf 1515697) (lf 9298140893534214635566) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 7748524298456525225992) (lf 1826977) (lf 1826977))) (node (node (lf 43433863667727) (lf 3457359) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1144030864524427348) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 725157614459142152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317645164718) (lf 8781388847497343172622) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14429659271) (lf 3441023) (lf 14429659271) (lf 14429659271)) (node (lf 34638307680295) (lf 7896125277042280857616) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804051) (lf 17248321572) (lf 14832804051) (lf 14832804051)) (node (lf 140204310421687) (lf 9076599815166644076580) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 270353) (lf 1080953531236483100) (lf 270353) (lf 270353)) (node (lf 138001260109995) (lf 9298239963929923944478) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356819) (lf 1071965573770756166) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889951) (lf 135251339690026) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 92919001391241) (lf 3260715) (lf 92919001391241) (lf 92919001391241)) (node (lf 24741897609229) (lf 1135006073083625524) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211393167559) (lf 8043708257722201391158) (lf 118211393167559) (lf 118211393167559)) (node (lf 1597603) (lf 78074720927756) (lf 1597603) (lf 1597603))) (node (node (lf 927837191354318991) (lf 3539291) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686289) (lf 1135039058432458864) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 765700456734605324) (lf 131405532684431) (lf 131405532684431)) (node (lf 16174948529) (lf 7453250295785603809294) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253513) (lf 927848735286345744) (lf 1253513) (lf 1253513)) (node (lf 12819292327) (lf 9371765728147973521432) (lf 12819292327) (lf 12819292327)) (node (lf 16577667287) (lf 1071947978161569825) (lf 16577667287) (lf 16577667287)) (node (lf 16712130777) (lf 9076707901557701165092) (lf 16712130777) (lf 16712130777))) (node (node (lf 3557138469) (lf 963859941058854942) (lf 3557138469) (lf 3557138469)) (node (lf 12685107373) (lf 7896107275837910876200) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 1108019657409740916) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 7748542335944778924082) (lf 2105599) (lf 2105599)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 9076743938051301589042) (lf 90119)) (node (lf 95119098552453) (lf 1144003926154002462) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091061) (lf 8855364989270316662824) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197))) (node (node (lf 7379382255801213173892) (lf 3195187) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686315) (lf 927841589735833654) (lf 11879686315) (lf 11879686315)) (node (lf 1646665) (lf 8855392018564662329398) (lf 1646665) (lf 1646665)) (node (lf 1892551) (lf 6272631652368769122316) (lf 1892551) (lf 1892551))) (node (node (lf 44531361898509) (lf 3473761) (lf 44531361898509) (lf 44531361898509)) (node (lf 8855234388183685070992) (lf 1135043458626453624) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092566125297806) (lf 909815644810723340) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846348531) (lf 7305712371992677990414) (lf 16846348531) (lf 16846348531))) (node (node (lf 14564139161) (lf 1080953530431176720) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 6346391615862070296604) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 1157562554328760358) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812229816) (lf 9224443983734231646244) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 130855977467986) (lf 11074084997)) (node (lf 127005338443943) (lf 1134999476013858856) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819325111) (lf 7600869301964008489006) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 90169080578056) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3440961) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 1080966176089964602) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410416455883) (lf 9372080998813587701818) (lf 120410416455883) (lf 120410416455883)) (node (lf 136354878521512) (lf 9076599801972504543244) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 114910844559501) (lf 3539313) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089973376620322978) (lf 7379409277394614468624) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027448465) (lf 801718807654973454) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 8781559984283183562766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958028) (lf 954852741401444376) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12416622745) (lf 8855256896282189807644) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 1157560355573907498) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 115459861659686) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1171591) (lf 3408153) (lf 9076897071433748742214) (lf 1171591)) (node (lf 97318121824393) (lf 819750800632234030) (lf 97318121824393) (lf 97318121824393)) (node (lf 401441) (lf 9298086850338686091310) (lf 401441) (lf 401441)) (node (lf 778329) (lf 7748434226463977652232) (lf 778329) (lf 778329))) (node (node (lf 918820095555379332) (lf 3162443) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 131403384971407) (lf 1080977171206242382) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738445) (lf 9298140915524447191126) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740367253582) (lf 9076743917160580661260) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 14295474309) (lf 3309947) (lf 14295474309) (lf 14295474309)) (node (lf 134702322573477) (lf 7895990169053459496976) (lf 134702322573477) (lf 134702322573477)) (node (lf 133605361377491) (lf 1098956383061966862) (lf 133605361377491) (lf 133605361377491)) (node (lf 69826975031351) (lf 93469494558756) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1564831) (lf 878304192388087836) (lf 1564831) (lf 1564831)) (node (lf 138001394393267) (lf 7822176178857304195102) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195851) (lf 14093918290) (lf 67626341195851) (lf 67626341195851)) (node (lf 16980598973) (lf 7453286339975785627690) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342104577880981547) (lf 918833290969448500) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 2105505) (lf 9371765743541136310324) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 9002920909869565952008) (lf 1777873) (lf 1777873))) (node (node (lf 87420906365063) (lf 3342675) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288703017) (lf 1135024766928781398) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 17248092168) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657395039200722992) (lf 6567788565847425204238) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 14429905031) (lf 734172510832263184) (lf 14429905031) (lf 14429905031)) (node (lf 12416639155) (lf 9298122862643030704144) (lf 12416639155) (lf 12416639155)) (node (lf 1761367) (lf 765703206922960934) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 130852890460196) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1351843) (lf 756694358199435294) (lf 1351843) (lf 1351843)) (node (lf 4094124085) (lf 7379481348182792060968) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 945866983227408458) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204310388959) (lf 9076707904856236048426) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 9224443991430813040690) (lf 1106053)) (node (lf 810742502000967812) (lf 810740302842593320) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9298010295745849426076) (lf 8855392010868080934952) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353237) (lf 9002641686692668473352) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454317793767399556) (lf 3326259) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915460059277) (lf 1080963977066709046) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 9150666024534118629430) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 7453223273088327909388) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 3211631) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439150206995) (lf 7600743184681767469072) (lf 32439150206995) (lf 32439150206995)) (node (lf 5436465229) (lf 1157555955514064908) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 108861181181966) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698143901) (lf 1144003925214478352) (lf 14698143901) (lf 14698143901)) (node (lf 8120639543) (lf 6715371533333206204444) (lf 8120639543) (lf 8120639543)) (node (lf 16577716439) (lf 11409825834) (lf 16577716439) (lf 16577716439)) (node (lf 68727731871803) (lf 93469628776486) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1105927) (lf 3244301) (lf 134156391448686) (lf 1105927)) (node (lf 6715398561535624495238) (lf 878300894926897196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 7600878309163263246382) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 9224110701968642834440) (lf 14967070935) (lf 14967070935))) (node (node (lf 81000833945388945089052676) (lf 3547567) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 927851485340483656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119860593516738) (lf 9372062992111659581512) (lf 119860593516738) (lf 119860593516738)) (node (lf 16174915757) (lf 115458116829196) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252850316) (lf 3309943) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 7379454313390888255504) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 17248141326) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 9076870019049658892302) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861581) (lf 1080953530968047640) (lf 12684861581) (lf 12684861581)) (node (lf 16711622809) (lf 9371846795140289593372) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 891810593559330866) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 137450094542886) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1630343) (lf 3391773) (lf 9224317903835385970762) (lf 1630343)) (node (lf 11342766217) (lf 927837191689322542) (lf 11342766217) (lf 11342766217)) (node (lf 1564849) (lf 9371900848231422787630) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 111059801817096) (lf 729169) (lf 729169))) (node (node (lf 1171471) (lf 3293515) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1144027565989544014) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523139599) (lf 9372081014206750490710) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203907735759) (lf 6125057700878335901710) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116560313417880) (lf 3416479) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058213) (lf 9297978747454954586128) (lf 12685058213) (lf 12685058213)) (node (lf 1089990970954113218) (lf 1125988427059118094) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1684415537855774774) (lf 9076563786369625047076) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14966841503) (lf 927831143905607708) (lf 14966841503) (lf 14966841503)) (node (lf 105015911276715) (lf 6862963501421172195358) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 16509747233) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 9076599818465178959914) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110510650499207) (lf 3309863) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816082665643) (lf 954870335466537012) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728707) (lf 9372062981116543303732) (lf 1728707) (lf 1728707)) (node (lf 1712289) (lf 9076870015751124008968) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 3359063) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 1117012565295038554) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 945844441561317384) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194321) (lf 8781397854696597929998) (lf 16175194321) (lf 16175194321))) (node (node (lf 117659959230598) (lf 783715955024183312) (lf 117659959230598) (lf 117659959230598)) (node (lf 16577405111) (lf 9372080975723843518480) (lf 16577405111) (lf 16577405111)) (node (lf 12617996333166656897094) (lf 11141390374) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2039929) (lf 7453376408669798318116) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 819744752982736926) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 7600869298665473605672) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 1157562556744679498) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099197104318) (lf 115460666966066) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 134153707094086) (lf 1597575)) (node (lf 30239321546759) (lf 918826693899681832) (lf 30239321546759) (lf 30239321546759)) (node (lf 4228341791) (lf 9298122875837170237480) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 7305550239107557474312) (lf 16980353181) (lf 16980353181))) (node (node (lf 2885804043) (lf 3424567) (lf 2885804043) (lf 2885804043)) (node (lf 11879686285) (lf 1144014371850010678) (lf 11879686285) (lf 11879686285)) (node (lf 14564270217) (lf 9372062982216054931510) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 91268860657676) (lf 16711999689) (lf 16711999689))) (node (node (lf 79724190736521) (lf 3309935) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378133375302656018) (lf 6420169578360718196752) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5436448841) (lf 738678859104550926) (lf 5436448841) (lf 5436448841)) (node (lf 8389599349) (lf 134149948997646) (lf 8389599349) (lf 8389599349))) (node (node (lf 14631026844) (lf 783715955561054232) (lf 14631026844) (lf 14631026844)) (node (lf 3825541145) (lf 9371702679952213475356) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 891806193365336106) (lf 5973401685) (lf 5973401685)) (node (lf 1702428837122097210) (lf 9076563787469136674854) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 137455329034356) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 927836092177694764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 9297978763947629002798) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 7748380183268449107976) (lf 14967038159) (lf 14967038159))) (node (node (lf 112709673787525) (lf 3260743) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524477583) (lf 1144024267454660680) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249052440094493458444) (lf 9298140911126400680014) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16107798700) (lf 137448349712396) (lf 16107798700) (lf 16107798700))) (node (node (lf 150638596341779) (lf 3449251) (lf 150638596341779) (lf 150638596341779)) (node (lf 11363716799950966136882) (lf 6862963493724590800912) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 1157536164438687758) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863540) (lf 6567788577942053109796) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14832345229) (lf 734173611149213724) (lf 14832345229) (lf 14832345229)) (node (lf 67624059232299) (lf 9371900838335818137628) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885001) (lf 1157560356110778418) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619420) (lf 9076707902657212792870) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 40133315338245) (lf 3359007) (lf 9224480056511715786868) (lf 40133315338245)) (node (lf 12416524453) (lf 981880387217866798) (lf 12416524453) (lf 12416524453)) (node (lf 1548465) (lf 9371909855430677545006) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 135249057988616) (lf 1827033) (lf 1827033))) (node (node (lf 43433863553039) (lf 3440973) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 1080980469741125716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534031) (lf 9372081032898448162936) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773255855) (lf 7305649321597894688782) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282224793) (lf 3359103) (lf 12282224793) (lf 12282224793)) (node (lf 9002857885867424759972) (lf 7600959357463881646096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771155) (lf 801730902282879012) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672183) (lf 7453286336677250744356) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270367) (lf 963877533110681628) (lf 270367) (lf 270367)) (node (lf 138001528610987) (lf 7600959365160463040542) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853195) (lf 1157536168196784198) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711704186097745982) (lf 115460130095146) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92919001325701) (lf 3162411) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 1080962877555081268) (lf 1417261) (lf 1417261)) (node (lf 1468216364308684806) (lf 9371846809433940754486) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1892515) (lf 6124958620587021942796) (lf 1892515) (lf 1892515))) (node (node (lf 783713206245908614) (lf 3359067) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702673) (lf 1144034163059310682) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 725157614727577612) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974481) (lf 6567806580245934718990) (lf 1974481) (lf 1974481))) (node (node (lf 1261056277933719577) (lf 900809545336029200) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12282388647) (lf 9297915701458217795608) (lf 12282388647) (lf 12282388647)) (node (lf 135804250415315) (lf 1157533967026012198) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710125068344) (lf 9224263839749136498724) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 29139809902597) (lf 918823944785068062) (lf 29139809902597) (lf 29139809902597)) (node (lf 8389107757) (lf 9297978760649094119464) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1157559260625666158) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 137450899849266) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 130855440597066) (lf 2483101701)) (node (lf 1324087979945549830) (lf 981877088682983464) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8523341879) (lf 9372062974519473537064) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 9224011622776840503304) (lf 6376087631) (lf 6376087631))) (node (node (lf 15944059559947) (lf 3506491) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992653) (lf 927843788759089210) (lf 12684992653) (lf 12684992653)) (node (lf 12175256455500821782538) (lf 9371873833230728282170) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16711753897) (lf 93467883945996) (lf 16711753897) (lf 16711753897))) (node (node (lf 114908697059465) (lf 3441009) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213615283) (lf 9371648630159615164432) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965201) (lf 1157516373229092878) (lf 7583965201) (lf 7583965201)) (node (lf 8121131061) (lf 8781541969884674048014) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 878304192119652376) (lf 1286173) (lf 1286173)) (node (lf 12416639145) (lf 9371729701549977747484) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1157540564364312618) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140411) (lf 8781451911086266007590) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 9076707920249398837318) (lf 9597689991)) (node (lf 10920724719606218145800) (lf 1080958479508570156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 516153) (lf 9371846805035894243374) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 93467615510536) (lf 14966972575) (lf 14966972575))) (node (node (lf 112710479093893) (lf 3424585) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218744414351) (lf 1144026466477916236) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738507) (lf 9372081009808703979598) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574799) (lf 9002920912068589207564) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957893) (lf 3195259) (lf 12147957893) (lf 12147957893)) (node (lf 103915996995749) (lf 6862972500923845558288) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522263958689046546) (lf 1071945231530573838) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 2023543) (lf 8781397866791225835556) (lf 2023543) (lf 2023543))) (node (node (lf 1288081174635479071) (lf 810737553593761820) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 11585104751533025091634) (lf 9372080982320913285148) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1794139) (lf 13557309514) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 9224443984833743274022) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40134926016521) (lf 3490079) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 1144009973803499566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1515681) (lf 9371927869829187059758) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 8781541966586139164680) (lf 1810649) (lf 1810649))) (node (node (lf 81604190059559036492267526) (lf 3195219) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719405) (lf 981902379597906006) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 747686057956655112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788145326) (lf 9002749776382260445198) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14429905049) (lf 3473791) (lf 14429905049) (lf 14429905049)) (node (lf 65424633258023) (lf 7896134284241535614992) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416787) (lf 1157533966891794468) (lf 16443416787) (lf 16443416787)) (node (lf 135805995245751) (lf 9224173767756588924964) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319071) (lf 1080971123422527516) (lf 1319071) (lf 1319071)) (node (lf 16845856947) (lf 9372026940224896368670) (lf 16845856947) (lf 16845856947)) (node (lf 14967070931) (lf 1157555959406379078) (lf 14967070931) (lf 14967070931)) (node (lf 140204578889919) (lf 137450362978346) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 110511187435657) (lf 3309867) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124898317) (lf 1135014320561684532) (lf 33538124898317) (lf 33538124898317)) (node (lf 113812943986823) (lf 8855364996966898057270) (lf 113812943986823) (lf 113812943986823)) (node (lf 133056343589026) (lf 7453124193896525578252) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 927837191354310790) (lf 3318163) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16174686381) (lf 1135039060579942512) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491791) (lf 801729253753634828) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577896691) (lf 8781415869095107444750) (lf 16577896691) (lf 16577896691))) (node (node (lf 1515673) (lf 954852740864573456) (lf 1515673) (lf 1515673)) (node (lf 135802505322663) (lf 7896134288639582126104) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 1071947981584711718) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 9224281854147646013476) (lf 16712130745) (lf 16712130745))) (node (node (lf 3020201989) (lf 981874339568369694) (lf 3020201989) (lf 3020201989)) (node (lf 12685107357) (lf 8855337967672552390696) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 1157560360539963508) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 8781560004074392862770) (lf 2105597) (lf 2105597)))))))
set_option maxRecDepth 524288 in
private def p43904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111640487ff0ffa200464b8c990cd2198c22287150e32159464444458ffa200464b880319261ffc64c87f30cda119c2328c671752076430183f91c021ef42228399073625344aa8bf916fa206c410891d10aa1bac0d3851b0a3e027463b8b51010604ca633c8030ffe1acc35a87fd1002325c64987f3214e1ddc49989351276206c40e8821129a247c4258c6716fa076c0bd8053127e2d448e1c2f10a3e1baa633c7ff0ffa32643f9813d0276322463385fb07e61ef2853c39b072a2df409d8c669c030fe430187770f7a24cc54cc94f129924fe336846708ca02f409948099012200440186a30ce61ff44008c970ffe326485387171b99202640488118e06429a404c7fd1002325c40182390ffe1ad464c8a97153211848e18c6722b21c4433f832707661c5c34486850d0e360c6ff8de1237600ec700821f10d221b44048811127e24b43cc874f0b7e159c2a751c38ffa200464b87ff19321c6c6e6407b80f600628e0c2ef0dd546fe40187ff0cda198c232845b0542132435d51bd8c060fe40d18855104225543de51bb8e1a469a8dcc1ed0e1e0f7c19351b7813212828dacde509a637ea8d9c3bd218304d486051b18a86238e00688e3122a203a8d7c68b0db146b63469192a35707140cb493d80ce219c413c93d104d46a6237854d028e065a8d3c7ff0ffa46962f587aaa1ef21c487b8478a347161c8c951a1809e464a8cfc5c90a8146761aa8736a337200c3ff86b2a3331ff431e8670a32f106c1c48448a30345f48c0519585f6081412f519388d612128c8c529093145ae8b581a6a2d3194c8b48554a31b194c8c687d4a31f194c3ec918da2c224024abc95712b2252a8c5c5b102a146260f083ff084e11a282dc45d089a416a8c3c7010cfd1dae291876aa30b22cc23c510d854e44328c1c60d09911dae3b584989877129c2814bd7914a11225e8cbd701ae03545e84bd797ae034c61d518184be1a2411b5163a2c611228bfc6590cae11ac24c517d83ce07a412f517b83523ad23b5c46b08fe00623b3c7670ce61daa8bcc70b064945de33c8018a2eb1c1c3b151738fea1fe45c15171877a0c628b7c8231219307e3fa87f9183d45b640e8934a2d7194c427894f12052f965fc842317c9220e4a78882a2d3240c474c94f11d1242641089090ca5459e32b8502a2cb11243ec9163914645864ac8956a2bf0f4c1b8870f064d457617d8403040a0a828adc7070cfd4566102915788060d5a8aac3a50295454e34a867e9b17100c17d84689b13362c6c48468a2a31f8c36d4d679ace35a4234514f8d1219fa8a6c1e706960904106514b922a21f28a4c34502954236250908d04d5451e26a9012a28b20d44a088c8a287232c470514191fe251a89fc0e5227b44c445a513b803a3a7a89cd067119144de346867ea26b11b4756512387f2448a899c0e510d644c64958836a25f11b4257512d8d1619fa895c8b310122324250512983da44a244cc959113144a61ee8274a24f1de43b451258d061f6c3b6480d906e2034435821c8fb31fd43ec51238fee180c22481a7114a44864a7884ea23f1fec374911d8892248449188a8a237253c48e511991c2250e4958942a22f0a2c062511592b223ba889c91b11b7256446d5111a11a424a887d10b04d14436880910ba13621e2884c2a9055a348a85dc7092175441e47f88b8a20b1294881d08d04d9440604b82a704d9206640c8880a1ff21fc40ac00d1027205440950fda10211da87dc81910e143e6438847b21ef206445d50f5928220d285bd0b7044143ce2c3804f02e143c601d880310021a843518487047211dc10e88b911fe21ba877c6830d4143b611c821ea1d700b400c50e988ee22cc40488c90949439e2a190e5a1ba11ea871c6830cfd438640187fd21bf1a0c36c50dd9166250446f48cb9256232a6aec6811ab9436e1af8318a193200c3ff90c898ff1b143608c7ea1b319cc40087ff21b2150c2a085510e6a1a146ff856d0d0e378286cc67310021ffc4728815111a0c6418b835f06521cdc3428dfea1af0d7c2b690c0a1ab010400c50d38e361c64868c317217e1502867c8ff11c9433613786b4a197245447150c9851a1ad2647c80310021ff464b8c8f0d7e3202863c03b043d43161548268a18707ac33f50c18a860c6485fc8e511fe223285ec037055a088285dc8010ffa16243b150b9843e42de4348809110e0c6285ac803100219b433486872167126435450b1a0ce221a857c037007634ca431c93d10c542b625886b2a153200c3ff86b310061ffc3368663215142ae1998316905b24f441650a98d6a0a4c26450a790021ffc2af8734a14b245444550a3801a232c850c92b1015427e0378130a13b045c01f80faa137419c10e509984ee1ad284bc6851bf142563a38c62a127026c25150918e8a32f2830c09b20c1423e84584a4a11b21fc845c8ff119d42260258018a10f134c842c4a5210711ec840d075119141fe40087fd0b0a1d8a62cc8030ffa316462f86bf094941f60238018a0f700fc00c5079a0d209b283bc87f04d941d64a088b290f724ac43d5073807641aa613c8010ffe309c622871b188d41c62c3854ea0df11e4836c4870d4141ae110906990f2419e4a08868a0cb134c23d506390061ff416086daa0c3134c252505f8076088282ec46508a6416e0f481eb05a1416628d82ef0dd1) (q (ReplayFast.packedGroup 6 0x20ec41e8cbf03822f840aa894d170920f640188010cda196c28385030d0611fc350483b807e012c8ce41c183ba03543158111107620f44ac892310ae214c0e0843d03412c4e326871508d61ffc3fe87f30352477458589e5160707648de464d8c9a47da42ac58702d51936235846508b61934150884f83ce43aa326c71508d619b4233846503d60064427802502662154326494d83b60e6c2d38177127e1dda326c64d1299215640087ff028204fc39e464d820a20043ff87fd0fe6076c42a91bd19ae19345b74855820a20043fe87f3177a2c7c326c39b0c9a470a40ec9551037242c42a464d83b620043ff87fd123a247c40d881d109205dc32685a719ae475c5de494d820a1ffc3fe87f316262dc45c2851f05e2180c1fc86eb22362532499c6ff0cfd121623586870909208e4018801232d193e23586870cfd191e235870320e10cd64118860821f44743754105820a01043fe8803020a009463741058c8e043c082864f1a2104163fe8803020a2eec58087ff19aa2c0c4278335114b013c00c484f90021ffc0a281470e79193e8cd87fd100619b42328467021e04cc5b586470cc604145dd8b030cd233cc0818d490c9e2e0402e8cad109e003c264849909e212bc0c780f8909f1ff44018b01160641f2327c7fd100604145dd8b01160604e45b680188c8f1ff4401810517761ffc66a880119a61c6438d8dfe887f207421f444185421ad221fc8eb0aa5041640187fd0ffe33541fc81051036180c42781a383b2068a085c3f90c0604260ec81a6820b1ff440181d91002334c42381051702169c1cd8176820b043c3fe8801100619b42338465020a2dac099807d00fe1aa2082c7fd1002200c6698105199a166c48188590ffe335430181d9021e1fcc084843f071e11140ab817d17be189c32981c30216041c66d410992661ff4401880119a60414666859b120621643ff8cd50c06076408787f318d605f43b98745088a055c5ef86270ca647f40de810b19b504163fe8803020a31b4499880119a61fcc0af8445071e31ac0a1864f198504164528859108e1ffc3fe880319aa0fe40ec810f1002334c3f9866d08ce11941ca91f91702471c323859b199a05640af8bdf088a107422481c3019e04bc5b5810910061ff42208105038605645ef41098ffa200c4008cd3238e168c656859b199a191c42391f917020e5445288590ffe33541fc81d9021e1fcc0ac815f17be111420e844903860bb40848c1d0106336a8e3c7fd1006200466983950ffe335438d91c6a3fb240c42c87ff0ffa200c66a860303b2043c4008cd30fe619b423384650e8a11140ab8bdf0c4e194c0de80cf020e04bc5b551f9872a07642d3817682f7076c0bd51d787f225328e7c937109147364538448a32f1a1c351516b89261a82037c801100619b42338465026201bc03686a8a247200c40090ee9b4b1a0c351410f8ffa200c3ff8cd5021e180c6d24dff99860524636410f8ffa20044018cd3021e2e041cd85a703b602743ff8cd502ee211c40d884f23f236960d48bba821f02743ff87fd100633544008cd30fe619b423384651b4a0554020815b02ba011c5b68bdf088a1d9c66681311776075c1c7841d0b36189c3a28b6b0c060fe4891916b021e33d26d2c02910061ff4637cb0116060062635c7ff0ffa200c66a880119a61c6438d8cc3028631b261fc2ab1b012e0e4ac889496db1ffc3fe880319aa2004669813d23ae330c38c87fd1002200c669815b02ba11143b38ccd0e8a37fa4a6c7f3129a1ef249fc93b1127242c425481f85ca1baa19ac80310021ffc3fe87f30cda19a4232846108a6467424c86a10d5247dc33a86770d061a2434291cf051a1acc8ca81ef005a0b4c49f8c3f18d6334c5b68c6f18c6146c0ee82f107e61bac48e89211036207c44988a9232e11141c28309066a0e4c5c18caf82b60062635c6690cda12643418689187e114c23282d30ffa168c6358c2d18ef364c6e582a91ae531ae3f9871b072a31dc8e64c3f88a6119416988010ffa32bc6358c3f0e3636946c182a91bed47ee0248018a3f30fe40d351f790061ffc35a51f5822e140a8f9c849126e24128f8c81f107923f641188fca3df246c8f6c95910ad208634186da82f705ec41081a69253250449451eb8a7e42fc18a51e790021ff48f351e990021ff42308453070a1bfc34891e78b221d8a8f2c03b043e04d48f1c86d214a0c528f0c17d02dd477e33b86a0a33b19a43368499100620043ff86a90d42473c339919ca3bb00a400c51db8b9246ca8ecc1e70419475e40087ff027a04ec39e51d590021ffc3fe8cd70e8a333a8e9c73723a3052439a50b3a39e200c40086690cda42ca8e7c803100219b4334846508c2097c24c86890d41473638d83f3066e1ddc449894f1265472e40188010d12093c35151c9831a03da8e3c7f312661dda8e2c355005a083a853c66d08ce11940408132992f200c4008689048a1a8a63bc30908c2114c34486851b0637fc633c38517f30d7c2224821909e253c42341a583b2180c1fc87bd12aa208442a81a496fb207c49048c1924623025a8c02b003121d603680189013208c43a464f8b421dda222c7fd1002325c4018c930ffe32643f986690cc61ad43598809088a193432785a10b4e32245be85650e2a04f45d483f90f7a25340be881b127e24745a882f10dd5) (ReplayFast.packedGroup 6 0x23e082808f16871a1c3fe86730ffe1eac341846508a60b4c336865b0bda31ba047c7fd0ce61ffc08287ab0b7e1eb41d9846508c2114c1688d1f1a9a46ec2f683df1a7634dc66b808f070a34a46a1835f21820aa45ad8741191d0416232845316861a0c8468d231b52368c08286950d220b4c6d38cc70fa2319a082c6850d12368c6d48da70fa236643fe846508c2116c22982d31ace319c01d911b19e60d648758d9f0ada041288dc567008e33cc1ac81650e9e03fc49784cb22214236344908c820b041462b874f0d8624bc888d10708f543be3cc91190a854236343908c998f19d4278804b198e12ba846c68508ca114c34182d3168619dc33a867308ce19b4334865b21de07140238895003244442c9908d02d544462f491a8a1df19d43fe866d0cd2196c6a88d431a3e35342848d3305521f4425785e91a76164c2b68c56a1d719d433985e90a9d33ce0e2804719e5437e2298461070a350c68f8d4d1a5243663e88bf8a16707140b850a1a1a64362440c8810f3222844a4509f88f6425600688b31282201a846c02920ff01c40995071928246126ffc86f10d223fc4a088e510f2150c005826c9b130d7c85b4c679b4e1194229846108b6359c6338d8899e719d433b80190ce60c8c09f816896872d0c69b86890d0633ca5a1c6851685352604d87ff0ffa31246238d1b8f1a1e2c8824b438d122d0a688c7d10d99341609c8168986720043fe8c32996332d43608cb096871a0c5a18cf38cda196c232845305a61a1c637c50119d130ce6378cf30e861d046194cf38ffa200463784450e8a315a674c047038a03fa487c941121d339e26584a4999343e41104cc781fe064c64f4b4388ca114c6a88cd71a86353416b87d116862d6e3fe8b5b189132e60e2819c996f331c3c68cc8993f19dc33a8673064a011c0e28019028a065263ac56708f531ce3ff844518e61e2c63a47918f221e3c0d04c9d993632e43c68cb699371ffc3fe8c9b193e1e2c64e4cdb8136423266bc66d0cb6023c2834cd386b20882668d11104d5333e36286c302092d6e26986871a652d0e88486891a3d2ca65a18b5b01ba2ca265ec8010ffa068438b8cbc811f19b432d808f0d1a140a5abcbd116ad1b7e072800d214220da047c8030ffa119422986df0db21a3c168408d811e003c0464cbf8ff64702656c2fd025d329e36584a12116245a64cc6330fe131c631c859298df30d484a8c5298db0d7c1de822118cb41a41334c3b83da0dcc193842b02d12f86299830502612efe2908c3a970b14a430386708dd31fec3744b6f8a6204ba5b6c7330c1e1f32586c3f90f75247e32084390fe21fbc47ec707107523be2d586370a4619c2462c5170971225602380f690c306fc2e588fd10c121462ce8176841b00b410641a783ba029430081a690971c0c237855f0a99212632991f302ed06860d08849007e1ffc3fe8c6c90931ffc3fe880119ae119c3368465109604cc5b781dd10a22e141cd85a7112a24dc424817690a319b40d080470ffa1ffc2328467109604cc5b7880119ae2c2c58681050fe62c7c6388019072a050466285a10e421ddc49a893710a122563fe87ff0cda1194233884b02662dbc08287f310a3247c8e1484b8ffe1ff45858b0d23ba011c0d0456f8e0e1eb223fc80110061a8a21ed0f7043d0d8615f827483831a445b641a1995a068468d81c10d0235220d0c8c508fe1ffc3fe8b0b161a2004233866d08ca31bc249813116de06841b0815902ae32643b391d519ea040c8ee8d1486c332b44628c6f0926118423288570ffe1ff45f08c6f118a19b42328467092604c45b780d5197e11f423f817101a631941118822834332b42308465118a31bc24987fd0ffe2e14336846702622dbc2b78ce700b6308412f82110382116c33186690aca334c1ab83090206200466b85a70736077423f837702ee32640b488451092256449b889510a20d8421e84130342329c0c68bbe8adf1ffc3fe880119ae2e142d3839b118a31bc24981050cda1194233813116de147c17881dd0d0e11c423f87f30cb614d42c391a302ee333c422884b12b2242c47789250ade1ba430e86bd19a217a42834cd38ffa1ffc63888c518de124c336846508ce04c45b781c11002335c662872119e6040c6888ccd80520542656c47f0ffe1ff45868b0b21d531be462880310021a1c3504b6d8e1241fa462c7fd0ffe19b4232846718de04c45b78803100219a424c90b3192e2db2420c841115e23125b6d0ef0cda196c232845316d931be3ff87fd08fe31b65858b0d177b009400c447f808211fa5b6c50905b22db223fc04f0ffa1ffc336846508ce04c45b7847f1006200432d84530d52448c2848b6d044a0b625b6c7ff0ffa32fc0828c650d862ef223fcb6d08fe0104635c66d0cd212625b8cce9020634125b6c7fd0ffe2dc45b7880308ca114c65f8b6d009a2ef486f82d8977b1ffc3fe8cbf1006319436f80d71a852e06492883f921620fa5b8c4670cda119484f4b6d8ffe1ff4082846508a61af43618c65009a0b625b5c2f10a3e04420e0c1c123ed215e12f88228383070402781c1008246720e0c1c10c9a215a58fc13f0031215e3ff87fd16162c3400c8025233907068cd84c3038120f637f883b8d0a19fa0e0c1050ffa1ffc8cd80bd16de147c17880c3177e027438a880119ae2c2c58687f323ba))) (q (ReplayFast.packedGroup 6 0x200c36d82c70cda1b6432d850308da0a8c26581eb0cfe43c43828c399bc243243408d5e984f01bc8784b6586b2159c6644b6180de19fa45cc7110cfd21c689982208fe723fc41c4717804a435223fc70b06f61d921c7c06f08fd01de3ff87fd0e1e4362037c6870d121c5c0378c43187101be1c78077019e19d4336865b0d0614246b0867700ee033c22984650d060b6413a82710cb619b42848717184e0e3c33a867308c21a1469d83e119ae00e43f9806f0326153c0b18c528fe71a1403b80cf08a6119416c8c2704721ffc3fe8bd91b0a37b47018c49188e087404c878b08cf21c425288a111a101be03b803908a61c5c2308685070a033c23282d9184e08e440188010ffa119c3368c2f188a11ec45c88ff10de01bc12c81310fe501be229871708c21a141c28077019e119416c8c2f184e08e440188010ffa097c03787f396ca2d843a18c7f043e3602037cc2700ee033c33b867500de01cc00c47178d121a1c03b8683216a196c33680cf0a120e3c33a8d3b0fe619cc3ff87fd0e2d2f666c282ad1bf12d965ed80d316c92d865ec80d316c1314e00c8207004a097a622c8010ffa31148488444988b1d043a38c80984f1a246298c2718861a1c61c4c43871e19cc8d34c3980ee1a0c61f865b0cda033c284846508a60b441c786750ffe1ff4230845b07c634ec6288c49188e30e43c686851c060e146174c278d0e314c1c78077019e19d433987ff0ffa19b432d86830a1234ec8d287f38cb619b403b80cf0a12119422982d1187e314434287f31bda380c6a48da68fe7196c3368077019e14244008c450fe630bc63d8c431ad2310418d815f184e25345bd4d698ffe1ff46248c471872310c3c68d8719923792629c68918a5202e405800c98a701dc067846508a642cc6294c9f993e332247ac8dd124623d2629c68718a636646b48c53071e01dc0678675100620043ff87fd0cda196c01b91bb0d06142469d8c511892311c34286a91bc6380c6f684870f1602648744d6998a635a46ccc6851b0935a66298077055a1a0c84b4c538d0e314c39f838f00ee033c33a866d0cb61184229907f070a1a0c2848c2f1ac3314469dc5e9095d30be63d8c2e996b1c646274c7b90021ff462487431889314e33b8275071e01dc067866d0cb61a0c343850920fe31ec6c08c5307c2361c3e88cbd1022360a63dc73f08a611841c2880110061aa424386870d060ecc1c780770cee19cc3ff803723760ab466b8db306be31ec2b3847911662504443831306521cdc1068df70666358263dc445071e196c3368077019e142440090eb18a231ec64fc741190124b623d874d116e245648a892c928b24544a24c67803205040b5438f8d0e0e3a621c8010ffa31243a08c44871f1a241c74b2d98ce32d249ac0d701ba2cb21c7c685188601dc06788010ffa1fcc33686690cb6119423084530b260e14341850905b2327c61f8c331bc636146db8df31bf2136c6208c2f189231142b4856b06b60d741c787750f1224d43ea893712b9327e03b80cf08a6119434182d90cb619b42848c4308c20e1433485930cee20043ff87fd04ea0ecc69d8cd7191e01e462b8c9f09b60ab46198c49188a311c6db8df30f1604d48504d3b80ee033c22984650d060b6433b83e104e9323e067845308ca0b6432d866d0a1219a42c98cd700f2136c6474c9f9bca42347014c579b3e3612621c6851885314e6bb84db1b01314686f8c9f1bbd310e03b80cf0ce61ffc3fe866d0cd2196c23284530b2631446f18d851be642d416886830a1237e426d8c8f0ad20e3c38bc3df0f590e3e3ff80771b4e0a9c6238801188a1ff462487f31c061e343c58c392202310c0c888791732250443490bd0e2e0e3c7004c518cd2196c2c98077019e200c3ff846508a642d41688683187e30cc1ac8c511a7636646cf8097217a21a44a08879213209a2628cc3306b2196c3368077019e142433a8673100620043ff87fd1882314462b8c5518a61afc6c08ddf1be200dc11084d510de37ac47f84af11ca16fc29d85510e321cd46fb4c3f987e0a9c1568da2987f30fc6b44d9f9aee15b46bd4d999b3e15b46cc511d88f6446e83a8878a1bf136426d8dd6a1b30f743d650b580ee033c232845320fe42ce34182d8a11b15b46fa507f8cee36a61ed82749a77377c2b68df0993f13546f540778d1201da5a1c16b168603da646c1c501f22d0c0b44c73a1be3542047cc730f221ffc2228c730f1a323203bc08f0ce61ffc3fe807707c21eb203bc08f00ee327c6974ca58b7e150a651c47b0d96244445a4ca18ffe1ff46508791194a1e2c6514cc7998e11ea694ccb1116924464958910993f0f6c64f4d23a146129265bc7d10f3132863ff87fd196e328203bc68500ed2d0e01484670cda119483f4813801a204c437407780ee2d0a679c5931915332601d8cc89917011c859407988a611841c287ff1bf636046fc8db31be20d7c2b6844519161e343c590c080ef114c23083850cee19d42328461008e071400c816900f201dc427825e80f3200c40086a900f242d266bc45308c20e146ef8de51bc635dc86c8db0998f22d4659c7d1196324ac48886cc96871a145a14c8f90061ff46588c409687354434190de820b0a8c85b408f820a023c69186891685023e342808e98df09f4135408f8d12023a633cc7b0e8632ca5adc37702e1) (q (ReplayFast.packedGroup 6 0x794098412f83ca04ba255c46d0955152e237854a8a9311bc2a44ac58ff64162241c46b0905120623584808a9b11bc2a6454f88de153a117c1e9045d08ce0f48232895311b425444ad88da12b2193c1ed064d08d60f48234846f07a411b423183d208c23f8c7fd0fe11e1e40087868417079c105420983ce0822107c1e7041d0c8e0f68322864307b4190432583da0c92139c1eb04e509d60f5827484e307ac13847ef8ffa1fba3f6c7fd0fd91fae3fe87ea8f9b1ffc3e648e583ca2f82453c04123c121ce11f8449114e24dc43948b98632222c13548ad8892194c8b788ac9147228c22448af889222bc45648b3863209b4445d14b111520d60e280f88f171a3427e856f8096464a285c117019114162a885bf0a8110f62b685c9087a001c004847f894a11168a18542887b15b42e4843d0016439a21ec56d0b92421216dc13521ad0b5615682ab1f21023e28586590a0901e616a844f05b501de03b807900de01ee384846f218501e603b846f03d601bc622828b00ee11bc04781eb00de01e445c8cd680f301dc237808f0cda196c03c807b0a1234ea03dc07900ee17a403c807708de12b40f5806f1006200433486a10d4601ec8c840798cda023c32d850100ee11bc0f5806f08ca114c21e82d900f231cc628847f088a326c047866d0cb614042298461087a01e41c28c7318a220d2222c03908a611841c287ff0ffa11142b788350ace11ec4598941119223946f68bd90132312462c878b188d2396237806f185e1f441568cbd1b0621a6381867e906b01bc5968d8517b243c22b7c8351b0111163ff844519061e2c63e447f88a611841c28c42887b19b4047865b0a0201dc23781eb08c2114c03c8385008e323400c407999f601de03c807707c215ba03bc28b00f201dc2298461070a19a432d8593011e07ac23283e104ea322c16c407980f210f40f5847f08da30e223fc43d00f237946ed808f0cda198c32d85011bae17bc2e4808f1bbe379463d88030ffa2b1457c86bf15d910f621e846d03d601bc40188011aa510f603c808f1bca377c6f187d10cb6376c0f5806f100620043fe86631bae17bc2e48af91aa50e3e01d843c80f30a2c03c81eb08da0e3c0378803100211942308c570d4101e604788e500f237ec6c38d51193a352203cc08f08ca2394331865b0bde19b4280807908fe07ac0378803100211844348c9d158a1a843518c579942432412f48e5808e19b4047865b0a0201bc40188010cd2071407c86a10d46020424c486980de200c4008d811b6637c46f5803b026a172443485670a86237c4a088b320dd21a609a806f100620043fe87630ece1bfc1ac86a31bee08e410f886f10d223fc4a088e5110e150439483149243147c3298907124624848e1407980f20a2e0378803100219b433486a12396126203cc65b011e0a2c334859319e601e46398c8f09b6315c6a4c2ad184d33ce145808f08a6119416c8b4383d636a2145c6690cb6164c6a4846d1686114c2308cf31a9211b4334865b0b2607ac1ed828a80f700fc03d4d53871e1a843368669194212626a4c08f0cda196c2808c7f1a92354a621cd871b72380c1af8c429aa7114c2308cf3870a19a432d8cf29a93198c32d85ef07b632e269bc2bf009203fa1b0c1eb06c112be23684af032603fa23fc06f10021ff423f4c458e1a19fa596cc4510021ff45964cfb88de07ac03788b896b701345ad4ce180724212467c7992282233a64fc1eb052609ca64ecc5109a634da64dc5470cfd32560f58b60990300e426d90e6968707ac15f8049038a2d0c00c4c7f857e33a2407c80f0019314e0268170988711146fd8803100219b432d85011bde31fc8da8c9e95a305a43af816a8adf1ffc3fe856e9073326c3c88838958b1ffc3fe8ac5159a1e2c56848398ffe1ff464e48359b660d7c6fc428b838a011c0ca816b02720062047c1eb00de200c40087fd0cda196c232846120c61b6436d84cb05460b1c281846d011e310c41c883d1902347c6bb8d7b1ad6360c01c81350d421a8c64a827318a6250441a8ca104be33841458cfb012234ce08180e29943010403d4c53900e1a046a98259051633846298cfa992b01bc3fe88030db61ffc8664c818ffa01bc40186d909961b6c15182c70cda196c281808f184e11b463dc1eb187320f461c4c53812200740064c4380de42ea5b8d075110d20e6047883783d60f6c385837b064d023e33687fd00de200c36c865b0db60b1c281846d0996418c400808f1a3e35dc01c88390bd212b4350848708ee22d4495883723ee0a8c137819d033606ec0618cfb0122039241cc06f20c6023c6bb87fd10061b6c1638d1f007219b436c865b0a0611b426581eb0ffe35ec62b847b1166250444388df107235ac09a85430a7e16fc2a88b7107c21eba5b8cd7b1ad604d403788010ffe361c3c8831706521cf4389867e90731ff403788030db21b6c1639063011e315c334865b0b2601dc1ed8d8719422efc8cd408f8cda1ff403788030db2196c36d82c70a060a8c265906308c2114c8578c43070a314c6138d331bc637946d8835f044221bc43488ff128220e4472888718f617a404783b3216e0c4c00580e501c606ec425838f032e37840d4833316e209646af4c7b86be111440087ff1bb604d486d87910f1a150c3a08c9498a71ffc3fe83e10bda1eba621c06f0ffa) (ReplayFast.packedGroup 6 0x42da6e0cdc90cc6196c6e085ef0b923142619c907186616446fa8dd2986720043fe8c330ece37426facc3f1bbf1f446e84d81894e17ba643cc870d8230c26b0c0911ac11d7e3af85870e25347e03784f101f6429c2404c6b812220ba411c82300de200c400846508c245ac8c04c298e3630a262fcdf30fa237d262ec46508c2116c22991091a3e359a103c2071045316e04988b898a304d440087ff0ffa317c62d8c5d0f1a434a61fd2131b95241e90b9225120e484c90b8ddf0516360461f8d431002200c03786a10cda196c280909d18d530fe03b8c51187d241e90b8907244930fe61f8c269a3f0aac1548d1ea44b2004401806f0d461a8403b866d0cd2126412c91be920f2004401806f0d461a8490b866d2426196c280807718d6096484e92252212241c6de5225851635ca483c801100601bc351846508c20844613825f213a241a911c31b041d48865be895e8883200c3ff846508b6079c220521f8486486a90ec4c30955486e0218232a433024c134521780ee01bc40188010ffe19b4334846508b61a8435a86b30d46126426182590541485604983bd1171484e03788030ffa1b6a908c6d70fe1475e38791d6a41f014411b520d80f20b5c02882f5046934be6968d2f0ce1482e38685eb0a99482684a8476a40f121c3525205885e480e1d08384a40303fc07c91ff85ee04ca8fec76f0e9933ee1518cfaa3f3134c250506b801241aa5b8cb71062947ce10591d904ee0ca48994833906623428ddc1352375479e87f826aa3c317ac42551d7868a0c928eac5eb21d5472e0f3867e9b4709dc6d151c788de00628e2c35523b1470e20182f308d1342e34684809a13342c6848468a2a30b2c8a851c183ce47128dec35f043546ee1af8314a36b164c0b551a986b24764105832904ee222e18a888b04d1469e19491d8a34b245443651858d1246128d1c169233b16bc2c9519b84720d6410f51978ada37ba8cac525090146161228232a2c7458c3eb5183868e0c8a059c19f016545e615482ab1e72012476a507fa0fe23428b7c8191231457e34384808ba3161c62c84830a46120c87584910ba14566852880ea29b1ec43d684331919452e011808aa2830e8c3c3513789ce123c240513384d6222c18b512b8b7e12c484948618c422182891c5bf0ace43aa88bc6a50d420eb43c345dd891a230445545d18ba2177433850f19f4e0a9c78950eb8e1a153a874c1190189437e1268232993b06a40148937032e05340a983cd07b2077c64e50d98d1209341b58234a1af06bc0ca50cd80a211ac85dc1e923b942d6269912b20c942ce25290afa2861502850c7cf0e9d426634482b9212f09241195091832e07840d88670a11b1fcc43f508391c614fa83fc81904d141c61558268a0df0714831c1a90329416642f84489c07132c6744e018b7e12926fdc5bf1971227e42f889e9bf30a9c01b82209bef41ac1344def807611e246ec8dd115537b62d687869bd70ecc65c4de5876606526f1c17d004a022a6f0c01f1c65376e1c283a102d5375e43d82689b730ecc1ac83269b631c3c0f6846b226d36a615382689b4f05f40454da38472082a6c2cd7b1b09367e01c84d5210612826ccc0311029362e40a888d0629361e0e288949af70f346bd4d858e021ecc3d887e30f8611a26c1c52d026135ee1ec84689aef16ec0a84d6b869e083a6b4c7e10db1358608180b09abf16fc49b4d538692253a6a8c1351ea535263e786e099f70d6411b4cf3894a339e2b384cb2325335e17291cc997f0b341194cbd89961202656c7010f821ec2650c2cd19d120be0188103003a202c41780b0993b0e9c2344c9b8e1e0ddc1934c9986ee46e25a8c32904ee083a586c17d029925660f38b50929f1c3c1ef8324929b41c4403491f8072247a4a0c1e7230d24de0d4819a914b11ac45247498f9e1d22495c70f064d248e37085bf19cd247e26a847a921b01fc098490b8e9e150c3e785bf0f6521860eb8860920f1af464e49058ffa247a481c7f9129924060f690d490a3076c42848c58bf2231247fc7f71619207e3fd881e91870e946c547778ff21dda3bac7f90ee91dc63fc87708fab1fd43ea47d78fea1f5a3e9c7f50fa51dce3fc8772822b077408a411183ba0442373c7fb0dcd1b963fd86e48dd71fec375417583b605d20bbc1db02ed05e60ed81788f731fdc3dc47bd8fee1ef23dbc7f70f6d1eee3fb87ba9143242c461485f9216217a40bc8a1102d223e450888e90672284419483191fe20c2415c8ff1055237649188dc91b3248c46c48859246221201ec937007923ce49b88f291d724dc47548bf926e22fa44bc937112d04de4a7813691f3253c47c48d5929e235244dc94f113523de4ac88f6905f24ac4174829928220a2329c90d0ca522ae48386529153241432948439206194a412c9010ca511264558448900b22a42244137908604da01ec82500790036402800c902f205c0064807900e00320dec1d7037906fe0eb81be8227077408941c383ae070a647c51b197d2efe3188bbe991b1ff464c4b6d8ffe2db263ec1e519592dbe0f28b6e841b079c1064c7b83da45e25b5c1dd16d531ce3fd91c298b3013c8d14c5780de479a621c5b1232130e61d29194985f14a48c14be183d2457a5ecc02b222d2cb61d2915895f300b48a6413383ca04ca096c1e5025904ae0f2812a8263)))) (q (q (ReplayFast.packedGroup 6 0x52a868c04f0b22464a864c6750d4542ee33b86a2a1531c1c89650a785821182848c271085209ca83fc6ed0d06417421b86d8a0bb1a0c6fac6ed0db937ce303860d0a9937c606680c705fa04c26efc6ed0d6d374e1268dd186da08d2037c06f2385174603785d0993b01bc64e4d8580de36126e6c06f212135ee0378d7a970b01bc5c248ef80de23ba461c06f1185372e03791888ce301bc338446980de11a26e4c28704e1370637186b49b7b01bc1388233046e0a1c1cf84689b6f1d1c3664db3807211da6d6c5bf099644ba6c9d0cf0a8135ce2df912e84cf368c1334d5da4421ba26a6c4cb08ed350e278912e9a3f18b4212918c9a3710943eb4d158e1a430a687c707218533d68b087d699e317ac0cb4ccf8cf632d63d581930f59325e08b8086992b0f841394c8792aa206c0d14c77854622ca631c9430f2d317e01191c698bb1ba45c0811298af16441c24c51877a22ca625c5870a9d30fe0a0816e986f0ddc0b4450b8046142a61ac051046930ce0d480cc985b025c0714c2b805206a40a94c29809a08ca613c7d121dd2fe601f91c6977b010c00c465b8bd212b2329d08d01c9119626a803921fa46da22dc0510905030601380c088a706fc19a865288830d7c664407780ee1ad2145c09b22060702060c243041501de13b84b10cc501be03b80c105461194229806f05160b4c87084cb051636f46138d7280df01dc060806f08d6196c22d8c971aba373433f91870e0a110203bc0772151250604d9104920f132c6644881826a4342331c09b0cc520461ac83290645200e1f08c9e8ffb08e48d34663a0fe128222dc0c100de200c3fe846508a60b4c22d82d08cb701bc40187fd08ca114c0f4905d05a6116e27e86d88883116c22983e300ee198c32d91bf102217bc49b4077a42e03042328453088201dc864894080ef357403b482f89e24872220c06f10061ff427786d880ef110403b8dcc8fff2204136464d928a21f203bc46d0182200c3ff846508b6114c8fb86b309862ef4870864d00ee0a8416b82d30cdb0124427464d977a43843ff88030d66130c48386ff0cf603040378bf90c9a12043368c29105e1f44615466d88da19b4232907d038a01d407c4c2ba1c2241c3828db30e0637c409a87ff10061acc258867b23ee09dc2368c2b1a852fe623284530096014416c482f920e1bfc3828db70e0637cc09a87ff10061acc258867b23ee09dc236882f1a992ef63ff88030d66130c25889070dfe1c0c382867b23ee09dc3c4846d018211942298bf900ee13bc27882d900a219346148c2d0fa2317c6db8d4d026a20be048882f177a33d2616cdf11b66350c09a8c2b812220bc5de8cf09853343c3e88d1497f303042328453242e13bc27882d6888311b440187ff1b9a47dc35984c30882374a4a0cc9705a5241e3ff88030d66130c8fb846d00de119422d91cb0cfe07ac150444180de119422d87011282325415041a18bda44ba060cbf903420304483846b00de200c3ff867f0d66130c2204bf98182241c2358c94962725143cc4857855a00dc10e4839808a2ef20d0c0c1120e11ac03790c30341118614982708343241c232846110722c4c42b87fd0ffe03040d087ad0f56196c0c98839237e2c4c61f890708d6484c401866d008a008c00c86b30d6a02f407b850718ba293c5b0ca5f0d7e2962589c0c1120e11ac03781e90cfd06860d08dd29073241c23580c103ce2d820d0d2130342372a411c1c501ed081e04d8d1a83430684483804f03da241c235801923ba200c3ff866d0cc613248df82070d7501d603a813290032a64421475f98e62e045b544af832a02d407b41a1834212ba334d08f10fd12be2578dd08343116c483921300de19b432d84610e7e1f444118dcd162646fc1ab8669034231642c38c8b0a0d19a6235846108a60e1402890ba834306843c4845b08a60f8c400866d0cd2198c32d85650bde1d7c66788391972141a589c73f08c2114c5898c9707092c4e483806f0e7e1f449078bf890470304483846b00de2c4c8e5890723d2013c4114b13920e014458944af8182315c48341c181361282060c0c110061ffc35a86b30cda198c0e084c9053a35720e0c06f120e12bc02882330182070461f88030ffe1ad4359866d0cd2198c32d84c31a3e34bc1558d93051a3572257c1c1187e200c3ff86b50d66241c909866d0cd2198c32d8c771ae60a4c15684c91a5e13c402584af04e9030661f8dcd01821bfc3828c2d17f23742060cc3f120e014440187ff0d6a1acc33d8c2d01811d7e3af8c2918951d7e38c8c2a8383070461f8c330ebd30ae3938c2a986730b46e68c971ab930b638086ff1bbe374a3afc06f120e07040288233241e200c3ff86b50d6619ec40087fd0342318c3af8dcd0183193406088a48ebf1c5438d8c2d063a2cb20e0c90710021ff433486630ebe06846318c3503821bfc6194c359ba21d7c40087fd18c60684334866317f21c143888c339b9a159465a4bf99ae61184229838517f236b23afcc3f100620043ff86690cc61184229875f0e021c34383870f070a35cc6d68dd10aca37341af8c87186a1c6461b479187c209d23afcdd3187e1d7c3858dde8ebf1ffc40186b3120e01bc33686690cc6196c230845318660d648f4875f070a070402791931ba635cc6d68dc91b9a04d46e084a709e231446978791006e) (q (ReplayFast.packedGroup 6 0x78c0ca83b316fe33e4026816902d60d642b390c096ff002c0038d88813f0344680865d03be078422885bf19ee352c0498d210bda49243f68d4f1a4a06541d98d2f013e002c0038b7f0582362468e4b7f88c6114416c8d3f0fa243bc2b3856d250234c204fc1e503c21b8469f87d1173e027c5a540d19a021974228800b0b7e0a8c0688cf71a96024c69085ed04ea09c492487ed1a9e0ecc5bf8d2f0dc234fc3e890ef0ace15b48d08d309a5f1a243438d1d05b6036a06cc46d107a1a1406c867e97b319ac32e866f0cca34bc04b8d8e81b316fc680870b0e0e036429a866b0cca07940f0856508b2117c0f1931317b24c561ab814ea62707840ef845908a248f206cd0d101b1351604980911a412cae6f290c081b303643adc1df03c601341c181688ea7379418c40db9a06024469840d983ca077c06c8d0301224c2469840d983ca077c06c8cf901224c2468e40d983be07846ce8de50e164c14383868500161d4c0688d451a9e1d6c1ac8319111a222486789430a821c8c3cb40d183ca077c06c80db01a22caa3adc2a30e0e077c0f1800b000e353c0b685670eb6439c3708d3f0d8a43ba3a9c70b260a077c0f1800b000e1d4c85b930f86b205b2982ccff012234923a9c6850016001c2b387530a86237c83a906708f208746f3c4871bb308e43534d9d83ca077c9844d019b3a1a146f38d0103d611b49828dc49b3b36746808de703ca077c987809126264c5c92185e91bb2492422f8451070a4c5298bc1e503be012c27880f8a62b19ac32e81df03c611c42c9816ca62717a469c5311890e021a6cecde725fa34066f38d9d01263404987c45f08b2118c22885e91a1134060f281e1098634040634d9d9bce17a46ce530da61a026c04c8d20a61b366c04b8d349bcf36fc6f380990cd6197433786651a5d4c2e01480c6a613011c07c53039b1e026c6df4de783be078422c8451008e4c24980809d1bce026c9818d9c9bcf02740ef81e108b211446f3930399e206541f181ed1a02471a980d30326014c260f281df008e03e407b865d0cde0b1c28093092616215432e8665100617ba985c09508be1164231845110aa3422984cde710ab077c0f18854a60f1de439b53058e1219fa981c09b0126341a980ccfd012a366a426c1a3037e47b44264d018052340297fc62d084a070a97ec1e525f7130c92f52f987f21ee297bc7790d4d4bd63828322a5e7456418c4cd983ca078c11c805b011a3362950c52725414bc61d2839d04694bbe20184070d714bb6015829d041d4bae1a2820ca5d3124c0228480a5cf0214045853118f94b9601c84d5213d4b8e1ce91d8a5c3022c04285ab0a6219c296fc2f505f2432296ec2f10a3e1ba296dc6790e6a1ce420383a508d14b66237846b0b56164a96bc0d325ab10840e152d388d611b42918502a5a30e6c3b952cf808205c2966c037006238d2965c237046a0c8c193842905ea0e941a18468a59316c42d48482a58f19543308506a58b0a6c14a84688ec310cc31c87610fe12db62038b6ca58713c42554cbf80921a3c65f52c18f7e1eb295fc6890d494af6349915aa57713dc2554067904e019a95cc04d06fa08da95bc8e5025a4ad629886a4a567149c958c6310a114abe01584c3053a0322956c243004e010c344918523b20304955c235085e0e7403752a7a54e4aac26c84db1ff14aae7ff84d51ff54aa62938132a54f3c2c78384d31e114a0e344824507520e8c94191d8a54b0a3410552a38d0a343a950c2f701de04ba94fc6330f4e1fb294ec437085a09d294dc42f084e09d294cc43724214a5e31e929588661fb2949c63d085a1fb2948c4ab225e12048c9926f8c5e49ba859c5c921654a36007827304e2082c107928b07f64a32947c68d0db94a3621482f508d14a2e10783a504150956013825523b148d60289234a50f009c1219286a513012434782cd046d4a1e105840323b14a16122868904164a0e0078234a50301448c9527f8b92150a93ec63d0fdd484631e9210a4f71f3c3d95279875605a2907c695241d49de2e4847ea4b70afc024868f24b60d8293ac5e721d549ce13a83fd04e149c6127921aa4df16ac5c2526d89b21292935c915122549a61f0819ca4cf0b043c8526589921ada931c29124c30f2c139525f852600a4064525d8d2a014413a925b846609c42139259873e494292bc27524a209c292ac4d9228b12948a280e4a4a718fc32086e0a4a30bec1fe8468a49f0e7c234524d848a1a2435352438092490a925c47d0a05491e0f281e30086009c9234c3783be078c61b524983be07841ed8194a48f090c042524583ca077c9215149805a07840f19148a4870afc07b50d18d224342920c097102d2dfe9208d2501222dfa920c1e503be2254137923f83be07840ca523d87c606525bfc29319fd2dce0f081e302992c460f281df03c62dfc58880d516e548ee388854aa4731ad435b8407246f184c3e652358d2a1202919c2c104e948c62d4922f8c6e19c2916c68b0fb61d8a915c5e7095948a63878324a44f1c3c19152259026087a90bc13305ee09c2909c6d901de1b6a8fbc759228147a63419186a3871624384854aa37f104c1c48bd6a34f180c055918d821220743dd5189872a1c6c3b9518185d61ba28b5c63908661d843f6510983d64772882c3050265440e2d585b902dd43860da90d38052) (ReplayFast.packedGroup 6 0x12f625e84c0a79f109c214920ea79b1e9420087cca45f44bc877922ea79701341b5927904694f262148236a78f11a41b693c0a78b1f6c3d553c3808608d29e0c24b0469317e0218c5ea77f078c0f0814aa77b0bdc09853bb8aea124422d53b9886e1fba9dbc2c124e54ed628186310c6e4e1a9d9c29f052e11a29d8c631214e497c2938508a75f06dc2b251ad86f20c8a277c4ef225e46b425553ad87ba327a9d5c04f092215ec24153a985e60b629d3c5650b6a052a9d2c6050c1a12b29d1c18901154e8619991baa73f138c25e84aaa45715e42a54dad88f636b42a145e78bce48ac5ec912ea73b16fc9c3539b808a124c241539987b60c929cbc04f09054e5611c9382a7270ecc1518274a4c30a3c93044c1898219c29c8d26f225d4e3e2f3933ca71b0be4168538b850a0ad413848e391c61502991c1db264534ee09a8d3a92431fec490410f83ba043a972c09925c9194e04b86529a3f075c68f44af801e12ba2e8c6870ba120162098804a37f0f9c8df4d9f8132367a9bbc68326ed4d161789344a6bf0b949af52e3873e4b8a668c09b19a1358600e8d60a1ab008c86a5217a616485a8d3c3f7234d497692e920e992f008c64b4b038fee2c0a9c4c1eb26f91dd62d38774a66f1a1499b53358d0a4cd297cc60325f14c4e0249312a70f1c442a752cd80724b32946c28d25194b462d392d0a70b00a4619525ba4b64a226e9c6851ba544963839124a45b1c1c9165383807608728a8c68f22a144de346913691ff180c47f536b809a4daa9adc42d26b521560278854a5031a5494052e98d0e4ba2692c4391a49116e34a845aa55b491c95651f78b5a47da882c53322094a7e216929ea7031c4419350d9809a43629bfc71106494df6236867ea6f716fc2b3854ea6f3149c097515388d607a48a953778dda1a8a9bac4db055a33229b9c5f9096d4d1628f811117024d129b8c3fd089e0f3c150536f8d1e013415c8236a6db2444435536b8d260e0c11b53698e160dec19153678c121f329b2c2f305a11e8e20087a30f994d8e015829d04154d8617286e8900b0f9c1c48804a6bf1b0c374535d85ea10bc11182d0a6b71e9c9acc6330fdd1dd61cd8774a6af15544748846a6ab180c3de410f85e2147c08753538bee1eda908c6930cfd1ebe3d887af0e0e48429a8c6ed21c620843cd86b2a69f077c0f08198a69b1fb4410c6ed10414d2e3458932a69313dc89753478e1607b4871534585e21ba29a1cb7d0dd54d0640e8108a67f1f443a7533d898612b299dc70506920c9299cc25904154cde3bc86a0a66b1de43514445888a128a999c56d08814cc61538662a65f13641558662a65b2a643dd4d5d9aba1f5a68dc62d1a354cae454932991e615c2993d1f110094c964518b8306c54c8e1c6905903854c863858326a63f4b243384cad8c0e32b298ec3c5064936a604b8da8a63719dc33a907aa63307640ee809301594c4e15f82329b6b0aac3654d639b6a0ccc6b1514b825e452c098530b85fa04ca984c5b50ac94c161638274a60704d48d851ada35a49bc68553018076205a97ec3832511496626c82ad2289493e2418523232548c620591af85e60a8288cc7070f65194e329826ca1df12b4290912ea16f12ec32d4df38e021efc3d84daf806213646914d4b87b600b41a28321168609cc8ec82f3085e0a249274d3b9112238418b8541065215440a94d2f87b609ca692c6410fd9344e2368d3a9a030b0c159846899ff0c941ce832698af109c107925923b12f66290870d1be61c3487592310a9914f62ac85790a910996011907a81b7150488c879681b318c4256409f8cca07840ef865d1a0214d404f85ef01b24c041f0819481b3200c981409f9a0207940ef81e103c616fc04f84a701b62f642a8930b04ca024462b853d01b24924692814b065206541d988808a7b315c04f81e503be118c22884f71a5d09962a884cb0016001c29e81df03c6002c00385670ada05b4689835907060dec67c8cff0a82237c4739067111e088418c82a304ca0ecc13a8cfc97b3027c0f281df08c611445ec84f718ae34be6a581eb03d20b4c44a4c578b7e340404f80db099634ba5eccc5725fa2f626c4c1df03c6003c0b5453d88f6437429e4d4b88da41f2697c1df03c6002c003800f1b12439a62bc09f01b6132c68085bf03be078c005800718ae0d640b6856721cd315e0f081df032a0ecc06c9249260a078c860856702d6003c0a640f38546344206dcd0101e6315c69780d924924c1406d805103be07840f1800b0b7e06541d98daf029e15442a088e7111e352c18c4daf83c2077c0ca83b301b2492498281e300160ca418b888d219e150c6c4c56702d534be0f281df262e490c6974c57813e129c6a740f381e6027c25392c31a9e03649248c5681e7027c25380f31a9f07940f0930a81e735d404f81e503be078406d8d2f249236bc0ca83b3112a077c0f1800b000e0a8c07990b71a970d640b44c5788be077c22881e3009e05a462b816a9a8b1f6c8d74d2f9b2a024c6814b9f8d1e0b0436e4b2b83ca077c231845101fa03e402482d281b3351467e809719ed027e0f281df013e07b400a80f9243a4c1468081df03c2078c2df816902d60d642b38b2a813f036490e809e81a305a40b6804f0b25027e0f281df261234042df80d1013e024404b8d1319fa492467f81df03c2))) (q (ReplayFast.packedGroup 6 0x445e33b9116a32b123c8ca86a0aa27065431a819aaa233f641568f8e977b07a45de550f8ace1db2a86c2a31685542e0489480a9f70bcca7d5509854e0ab47e54d33a26234ca975c25925d5541e0d48d82aa0b1a1ca17550381223a1aa80c8bb11ce36b29e3c693278d4c8e20e932299c302646704ca38072328a490c1dd1241043e3fd810ea4b3026492c4d1f8fea347a2e8c04f0ba14af60f492bca42307a490840c180860302a2dc68728b54f7601193dc834b1fdc0d253c180824f02a5bc693296d34562378d14a7ff1a3c9ff53d580864f5262fc1e918bd4eae38491aca6bf144c9af4c97807e325a9cdc6872755496e343939aa48b496c0249244986f013461b54ff8046045c01f8088a9fb0c0c1d2825ea9f7067421a82d8a9f313dca7bc2c720b903c6078819ca9eb0e9c1ab54f381ca16fca78c3b329df06ec0ce54ed8b7e0672a75c5ed126d53a62f1912ea9cf11b40f58018a11311ac844515b88da456aa72c2a71165538e15a8468a9c31c048a954df83d624caa6ec7bf0f55536e24986a6a9b311aca6554d780a20afc922925ca9ab11b434481e9230d4f0e344824f2785530634494c0a9a70a8c265905c907311ac41c54d18026005c95554cf86aa533612c820ca99707ac41e51fb83d211b48fd456f89e215baa17c04b285d5216a429206a9931efc35c54c786be37e2a62c6ed0d413f363408fcca9871efc35a417382e605b286ec03b0a7e11e686e8478a40f00ec83a906708ee481c9c154c1a48a0afc1b0931304e20f5c1269250a97f0d64117547d8e0251f2a5dc28d19290ec612e83b09d4f400490e8ea69a1f1a4c6874c658ada319429f88df11ce419c44794bb23751cae39586b4a97b00ec1548266a9770ca418591d9217f08e48634c658ada42fc86d426798ca0ca418b88871112419c43d8267043931968ec820f047209dc632821ca97316a43b454b786fe0b2411b54b58fea1fdc3ca54b385462082a58c4f720b952be2df933ca60f1bfc9835491a922327c99e86090f4552b60e980f8a9230a4ca4852ab8d124aaaa55c6ff0ef21cd2908c6ff24214ec69d8933ca9531c2ca53c6852711529612c9362a94721bc42b54a18f7e1acaa4fc7d10f25527614883c904e546968d2933ea9370c0409854998c721faaa4bc7050cfd52563e887fea92709dc8f35433a86609ca903c239240d524626186b8a91f0e7c1c2548d88721fc2a45c7012185522614984c30d6d521e35b94858dc61b2aa20c6ed2881520e13b86b6a903204c85e54458f7e51146f9547f81263142a3ec7bf0e750a261448af908d151ee1af90bca8f30a8c82e54318b924cfca1885429cff024c73f54778262094c9b154758c121acaa39c2ab04d951c627084ed28ca19c2979c09b077a4bcaa37c6c50f3151b62e483bd128151ae88a8572a8d3026c252543d806e0ef404b943ca8cf182414886b8a8cb12fc2eb84aca8c717246d7c0991b5d51863da86b49baf0aa46eb545f90de087aa2ec6390fdd516e24887810d41504e04b9412a8b31ed43cb542da85a1d8aa2bc7fd2375491e48a933e9ad71de43b24289851235aa060d24701813b9604d80991dc95156160925ca8a31bfca2847d98fb2514e0e18335866a258aa28c7790e71443e1aa910f2381513e26590d0a21f476413b8239221d513615482691b460872943c7790ec5487e387867e8487159c3c540c1a50e487c12180c1046a4764179842f25e211a2a25c567267d512627892e8a557461412291d92556082aa23d2f100dd51163d59443885a1fc2a20c4fd059a4a3aa1fc76f0e6d504e01b94128daf10dc36b927ca62b078c332845903c2117c335856526294f061b593c0a87b43fc880410588c2041464f543b86b2483a263c4c5098d142e13b850aa87313ec2748670a86f17b499e481d903a23faa1ac5ed09594f1e15882bd278d504e40a9412a7e7045c06344bda7e617842ea84bca86709c4082c3b3020950c6867892ea7e744bc9f984aca62f10bc16852c3a62e4b0aa17c4f1262e4a429c8d12f272212aaa0ac86f111a50541105393a7260882a16c769086649f29c8c4a7246a49bc94052c3a58613c491a93912501338626a8ce0a85724c43a6450b8962142aa14c2c7205d509e1de826ca1fb43f4250542587664c1263ac4cb18e9508e3ed87b2a81f503c3b65421a8421eea9bcc40904e5249e1809378901302145b7808a847f08fc4048926a843252c47b85cca83f024440a541d85824daaa0dd1e3043d506687a80e0a27f00e489f8476a82f0a8c10e5415a7260c62a09c87f1b51328e15584db1945504689880e4a81f1f3c366540d822e0312872d0e50a7d31de1ac8c76a81716fc86054098afa48b2a03c56d08f1501615f936a87bb0f7413954038caa1984280540185ee11a29ffc2c1046d4ff62b6847aa7f70a1413944c7898e19c29fcc567250142be8579092a7ef06a40a644bd897a19c427084aaa7eb19843068df0a7e713b425e4d83818a360c06653f186ae10140a653b189864ec490e53ef83c2079406253ed849a08c29f5c3fb06ad4fa69788356a7cf0e9c0a653e5836e05329f1c5670ed14f861bd91b8a17f42fc29f53df885e01ba9eec4c5024a03229edc029098e06dc06653d9991a1eb29ebc37f059608da9eac023049e049424a8088a7a710dc3b253d1857a08da260c42708d1) (q (ReplayFast.packedGroup 6 0x1d4e3a98471061219ac32e81df03c62ce45c38b3499b308f410e4b87802e005441e4b359b8a077c0f1816902d6159c1ac8b3496730344335865d08be077c22881e30b260e14026816a966b077c0f08195032e0ecca0547539b8a04d40ef81e103c636ec027816902d60d642b38b350aa214fc473888f0ea52cd609a81df03c2078c0a78329062a223486785430b7e065a594c30916512cae8ac8316965319ac332856503c2078c0a6802d26292c8e0ef81e31afd2c5e0f281df162a040c5944b1583ca077c5958b39162a02ac59180dd16692c560f281df03c22c5c06e8b149673077c0f080a701aa02945c34b2b967202945954b3983ca078459c80ab1631198e6a791490cc51d6e26c82ab1a21198e3318cd903be07840ca875b032d08c6122868904613686384912c9aff0dec0b44d3f89623342686c4d509b637a25bdcda90f5341a46fc466383ca077c33188951b3a132c151804716f61ea422f81e108b2118c22881e302d205ac0ca819706b2159c1d985bf1282359c6648d9499b348f49a749078546241a5bdc6630f5237546bc8d9b04ee07940ef81e1112a367415184cb16f621e4134809f032d2dee01d81df03c641d4833847b20be159c9874b2b83be07845cc80d31711198e3d4865d0cde140c228936520ba1ea46a7865d08be07940f084590cde118c22881e30a020b4c595829d0cc6366c6d08d671b2a348467e95ad055a2e645a28103014a338cada8465004e4c42331cd4f053a197433787a90a022cac986846308a20b4c13b81e503c256e43318b7b1bba35fc69f8d0d09aa0a9c66c4b7b8cc6118c22882d303ca0784ad68b7b1a3a33dc1548cd9973202945a24b7b88c6114416981e503c2078cad7826917322dec5a28879014a41d48338cf91a064e0c66c84871b6556e632e866f0a0207946838dd51af237a469a84db055a29445a2810319da56de020884e8cc7198c698932f1bb956d6231845105a61974337850108be079422c81e31b3636846b38d951a4256b4156846500822dec5a2805d19c556ce1d98cd0a69f197422c866508a20f8c2f7934e8f531a1cad9923d08d6353c0ef81e1032e1ea48e5523d83be078422c845119e248f2ad9d1491a9d56c632e866507be17baad7c45f08b2118c22882ab055a359aad6c4d309b234c2334c66904d136fe12f86a49a9f36fc23184591a9e0a82ad5c16b2b5315140a64dbf84ee12c40ef81e1032e06542df83b31b7d553634490c2a78b11b44cf51b58e0e4f1283dc1df03c2065a593c1e503be2c9a5e8c46d20f52d5e27b82d296830a9c9c14b2797a22d5c5a080dd164d2d5e0f281df16ad1ea632e81df03c219942f787a90329198e8da8d3f1a3a0aa42698662a36b13549978663054e35fa3adc7a90cd619740ef81e103c601348a98cf10eb646d26dfcd8f19a236fa8c1c1810ac20532679ccf30a850ce638291828483090419c954d23b135de2d98d76ab4700b4ad142298ce608a419155a7ab3a08dc21a8468ab4b16d40b655a3841a494410752a18b661e1a046d2a1011956862db9140ab3f18cc9c3559d846a0bd411b554d801e553411a559b88524ae28d6c70b235956661808132ab2f1a2411b55959dda3bbc2698eeaab2716a43078670a2cb18a43fa82f10d7e4592ac8c79f1a490cde1c4830b066d255e312878d0faa255c3dc5229808205a2309c4c90c261ad21e3c3c72451563e2368018ab1b12742fa884311f21732245c4730915357623984de8ca30bdc16b44438ca2111c221864b0d7e3572ac5c6ed0d061a925dec2f50109267e0128bbc933b26744cf8018ab13009c105558788120a82a00c42f2801561629684c8ab070bf415055818a6e172a4f9c9f113e60062abfc52d0d6d55f63f78762aa9314ccaa4545f806e507ca2f55458e0a0d1caa2557b8862523aa0fc037283d55e6204846905f60bf404255778b124752aa1c31b2ac205240cd455b8ab6550a260c39d09814b2e3828675002e4b2a9efc2a9043944a6378923887bb0e741ee93df225155d60fe8316922734443e88912aae70da419d8322aae30b2c95c556f8cf20c8c192839f1b954b9e020802502fa4b9aab6c135003a504aab5c62b0892217c0df55698706013411a541b841e082c19482392835559e3828324aacb18143198670825304a412d84950119538e16294e2a63f4c7c28443cf879e0af413a5563809a05a2ab0c7110a9954de9d29536aabf0d1c104555da38616241bd93692ab7050c0b649138f322514489555586ca01349e595552a9913be02784eeaab32324aabc90f1a2122765be889ca6f34de40ca555586ce554e1d38168aaa306542188326aa970f9caa5554f8e220c8aaa6c6730645552e1c888a2aa930c14097428385060ac41385547801e1c141a383232a8b315c19255438e061532aa0c42f05f211a26b4c68d09f235a2a9fc0c70a4e03a46f84da7809e00b424982591b4d54f6376953b8d6e1acc205860f0f9954e633984ad0a9a153c30695378b5248baa9ac6050b5218bc3385533a2ba1a92a98c5250d4154be0088150aa5b35dc39c4619836e1862a95c52b0a52477aa94c185030f061ca93c6a72a4b1a84181917caa4710c41c247938b921e4aa90c39d07461cdaa8fc3e30856065aa8ec1e91f1d546e0d48196aa3318e43d955178cee0e941d486a6aa2b2994534847314e1) (ReplayFast.packedGroup 6 0x13c62c8c4b0b0e4e6c318924f0ba619c26f4c09b01263a6a6f2c6350c764e1a22fc3830b22117a6eed4c525a641723b3c3db064d1b5e1e4937888bf1a44940845b00a208dc61a869f08be1b5c3b34dd589b255642524dc582fa05aa6dec35f044242c4189424b848e092c2344dbb8e0e508a6d5c35922e131162378c449b3b124c02280889b3707b48bb83269b2b16a42c94d8f806e0a9c3294d89826a052c0a683290aa247aa6c2c1350132135493b4d7fa1f24e0a6bdc5230a5e35126bcc011002619fa6bac3fb08d1027e04f95449adf027caa34d67813e4b2a6a7c09f288d352e04f94009a73027ca714d35813e564a699c09f2a8134c604f95369a5b027c9174d21813e54e21eec09f07b9347604f95649a2f027ca9a44c1813e1302277c09f09dd343604f95a29a13027c98f4d07813e569a681c09f2af1340604f94d08513027c14444c7813e131a67ec09f255533e604f945499ef027ca384cef813e4e42676c09f278d339604f9438897b027c25e45e7813e179a671c09f2765337e04f8d4a99bb027c96d4cd3813e4b1262bc09f251930de04f92e09847027c6804bd9813e49ba5e9c09f18ad2eae04f8bd8970f027c92b4b85813e49425bcc09f25212dce04f925c96bf027c6de406f813e01ba2e8c09f0ba12d7604f8d8496af027c6bd4b53813e2e12477c09f11dd2d1e04f91989187027c4614671813e19c2234c09f08d12d168dc870f07be0d6485087b2967f0dec9904b3b817a4c2a593c1cd24012c9604c84d5164700e484a8db2962b15b46cf4b118bbe153a587c4d5236d24f62e484a2926b07b4a4b49078ace2532480c27d18d5215666983268ea7009c99c46d58d1a430a337c6850ed919ae40a90768ccb00940a646639a66202a32ec27d04d1151e01c8814894f11ac343948a88c707b400c445f8e0e1da222cc46b254511460f590e283cb08f449e821e813f1d4c924809e83c7417c01d90f683c300ec409938283bf09f466d41378d06487a055cbeb181203745e6409fa0f607940ef846308a21d4c61b809f0156011c44a8b5701f102ae04f85e90ea602ac0f181df0ace05b46c481e1032a0c6c9df40ab8156009405580290ea630dc6b78137006e00cc66e41378ea630dc055800f1ade077c0f1816906b216fc0f08d8f026e337467782a71bf206541d98dfe826f077c3a980ab08c6114461b82d103c237940ef81e3001e05a41ac8b230036151c22f81e508b2118c22884a71a723424153810304422c9459f886f253e507c5a581370c5a109442c81be894f0d640ef81e1094e0c6c0ca44a78b7e07840f19149029e154429d88df20ce129c6fc8d16894f237c833838f847a087a055c753013e078c335865d03be02ac1ac80cb01a102ae3a9809f019602aa0b3c46d268d032e38581ed0d0a4df2055c46308a21d4c61b82d1013e11b40f6866b0cba07940ef81e10cde078c06880ab018e006448084a7009e059c6c78d6f1a5a339424c8b11054e2c9c02e8b468157118c3a984590156452415040ab83c619ac32e81df0ea603442318451186e0b4404f846d03da07940f080cb1a3a33e41c784a7003224040b38cdf02062c6c59d80ab16b90e3e2368c3703da07940ef80191202059c66f8663020624d45af40cb83c619ac32e81df0ea6034404f81ed2b1e118c2288753186e0b4404f81e503be0784027804102ce032c6908cfd19c6198c081893516362cec5af80ab094e2d72065c1e5019634c467b8cdd0cc60e3c59d826304fa2d4c9118d16871f078c3328b7900ba016c1c7466583c2098c13e80a31a2e488c5d5466383ca07845ce8b470146308a065c1e503be07841538b9d17a62d1c61180d501463324681409f8ea6027cad8923e813f1d4c61b81df03c6215404f8dd51af21b540ef8753186e215404f8dd51af2366c388846f0cc607b4337846308a2078c9da82d11a6a0a9c3328567120e05a41ac80cb1991241e3a981ed0cc611bc3888855013e19bc9da846308a230dc1688d791b3634d415386650a8a003c5b946659a6a37540f281df03c636240b5804127de33b46838103168a032e8718d0c813f21543318753186e027c2df845f03ca077c22c866f08c611440f186651b2a359c48393b505a2348426a80cb093e353c464856720ea419c0b6816b1b660d6402090c719c6017c0308b0e819707940f084b1162a032c67e490788a2117c22c8753186e118c6b388551b2a077c0f186d5808e05ac0b4856706b2011c0f281df112a241c07c46658ea630dc332871108de118c2288b8705a636740f686d50cfd2e1e0ef804703ca03da58bc35907664e02332c7530cc6118c2288c3705a234b40ef866f10aa4ed42378c370b7e07940f0866503c606541d98b871b1205b4062890106b235d426a8941054e337c67c84c9162d35d66ba87a98f5244025c3c85503be078433781e30ace33846ba803722020a9c43c887f20ce08848458359212605a491484b1162a003c6f88d028ea736ac2a3c75320f635fc5c38d890a8e1a240088dba9aff41ec3a981df03c2078cad5907b0ea6077c0f081e31afe013400a87530612117c22883850d0a1c246ddc46f0cfd35fead4816c9a9f135448f9081093d2e1e3a9830908be077c22881e3001e36240b485890709203640680e296731abc3524b29a156007c8ac47538ea62ca259ac4d321f9))))) (q (q (q (ReplayFast.packedGroup 6 0x196400a83a3089a1d5498a87f09c77079c0f681e90f061afc32c92ab089a0a8c1098e310eaa21cc3f84e3187460cc454b48738cee1bcc36e46bf9c6238ec1998e2086631fd43c181e703da4aac0f481eb07460ebc1c3845d089a4b6c1698e6d0d7e293c54389a508360b8410981db1c6238ec19888728d7f1b1435f86f714b14b6e33b86f30db14aae3c18109002a00440f481ed03ce07ac1d683a907460ebc22e844d141e4aac3bf92db14324c3432c930f263e30dc16987f1141628a43628e6d9c5639b472452e1a5c24c3a985d30b261d4b6e9a783ad0cee0e8c1d7933925b54d3e1d183af0b5a4c3a99cc523264314943524e6d866639b2965c01502d14aae3bf83ad075e265498692cb143219641d18a1103d207ac33b845d089a4c7c16987f1141628a436293210d4a285429992aaa643282c50c801503d207b42988529091e25ac07d84ab01ae4a9c777835f1e5d4c7e00a93158cee1bcc36e905b262307140b4530f802a05ba986c3af074600540b78785075e0e8c084867126170054970c63b02d14b6e08480150ce218fc0b452cb8a4e148c4b592c580ba2852552caaf0a6225ea546c05f134129ce5468a7306162a92955c05d12d54a8e50c8a1508e62872948c05b00c225da946c6390f5549f650581f114552a0e5088061150549be31d8592a4bb27244ea8473139d21361f5884ca4af26541098996a4930ee43169248a4a307a40f6948ea4930ef419ac1bf066a1f5291fc7fb05de228a91ec6270c5a2ba2917c721072a1dca911c427240548160ce91eb83da07ac214907aa31b10a48314af3a71a1b6256dc6811e652af60f58fdc93c70bd416849d98b5a53124e6c79d0d65271608480150cee120c685863712ab139c3384853802a07a40f6816b240a05c240dc23d003e07823e0c27d004243fc90c461780ba016c532869f141d184629080c887e72c1456d872114f90fc6008818b029906e617d917c821710041f141098216183430786170d72042c9d286110c1e183430281b90cc219542f8867b00220ff44e286b30f1e1e243d5809d018e065c3e092230212273c4f189cd093a187c1f9942082131f04085860f0c1a06e42f883f10212214c40d88d912aa23fc55e8acb093a143c25b47c1821618443078605037217c457989d907e6463230bc10b0c2218140cd41b78d9e49f2085c10b002206da0dcc10b00221f040dbc153036e06e430a8617137f1e3c35c47c18216183430786110c0a26fc0cd86b907fa1f028ccc1e703d60bec8cc51a783ce07ac8ccc3fd054145de17d86b4995b0ff435c47c18f8227160f681eb2a3d235e287849d09b922a637686b28f83042c5338a7d07f217c43c483cd234e23fc51689550f1e206c04e81088c330a9c11e8a0a887f04d418b410b821619ec30c88a90e6a0ea43e088d7195a0fec30387ab085a11a421f86f90d69235e3e0860711ae066c475c1ed03d60feca8f48d78c3210fc46b48a98c3210fc45488d78c2a1ae2454c1ed03ce042c008814d074e0d5c1fd87c10c0e066a3e0c43f0d721866085801103da079c20386170c324f9c1ab46198c12185c30c81970856066a30cc6090f82101c30b91ea887f18643e4843e8c33100c085801103da079c0f5915708ba0e9c9f282a0887f100c08588d70b7e10fc30c878e887f100c32f865503ce07ac21f84c7054110fe08588a911ae1abc21f88ea88fb19dc352443f85f60bcc17e81d90cf616fc2a687150be219dc0d28adb15fa262c52e87fb0a3e10fc57286a515fa197c32a93350ebe164c06b847d159523ae357861511ae16fc38a84030cbe19540f381eb098e560c150844f05e6271246bc8eb11ae185430389d891af100c33d810b0e6a1c5445485f10f1e06dc4e989cd0d661a6c46b89c891d719ec08587350e2a22a42f8917715e62b6c3038abd0d661a6c55988d78b3e23142aa88eb11ad1e3e0f381eb0f1d45de0d288a9880607b40f381eb013a560c150844f08ba0bcc17f83570e2a1f2435986150c0e27144548b0315e522a620181eb013a079cac182a1089e0bcc17f81ed08ba0d5c38a87c90d66185430389c503b2042c008814d0be22c0c56d898b15fa147c3fd8197087e0564572443f8c3a14dc2cb843f115127164ec89e312ce26f44ee91990a3e4d4c4a98b7d103d042e0f381eb0c1a183c085809d22ee100c3c7c6b305fe0a82085c56303ce07b40a186050c22183c30693a5002a00440f586b90d66100c8ab82ff089a0e1c1d482a1018e271491e922f135626cc085881b12aa23fc3c4878f07c6267291ec1ed03d62bbc582810b1036255447f87890f1e0f8c554522f83b2198432a867b0ff2169c9178abd15e647ac3c487ab032e487c9118acaa3d707b40f591eaa45f07b40f5810b1036255447f878923d70f8c0cd49c58cc219542f8867b03da07ac4ec89e3139a26444f087f703b6169c8cc91eb12a21eec1f689c507c6065c3d5921f139e488e07686cf0a0d487e30f850f2b1947ae2d391cf02ed46660f681eb0f121e3c1f189c4a2ef183430786b8903b20740d1459d8b3a210a8acc2f1022545262f591b92a86253a896c42f00dd050602681e908de0e0c2c491c302de050400c50fd8d2a4a0492790f78c6219c2850c047038a05aa84ad55d0b122cfc0c99386a1030f6c13a806f1a5d41ee0cb907787fe0f8a74dc6871bff) (q (ReplayFast.packedGroup 6 0xd24ab383232bcf0ecc1ac87a8abcb0d149b455e38b7e3382a5bc693009252dcace8468abc307a402691c6abbf0124a5b55dd85924ae2aedc42708620652aeccfbb086a0652aebc34f08d157561de9132aba711ac028884eaba32394abf8130ab9f4874261829d255e13dc47286b6ab9b33a463a8c8aab97094c10555c98e1a11bc871424186ca09028b3c66722cd49b604c926ca833024401881032832201aae3c36706760c82ae2c1bb0ace05c286bc1c52b8a11a45ab90d6ab8b0aec08c8894a1030cec84045858d2216142a795c38a9657068c9924f0c6218149648670a37f0f9c18591bf2b7f226c1df444985ce0fbc22455bd8cce197c264459d83b61672260c3fb098156ee31885210ce1453e2db87869a03079c680914e82f7180c0bd54b98b6652e2943c685250d08be15b822eab732d4421f4cbd91c2239c4658817094a00bc65e55b58896115c16855b18d165152a39c09728e536ce26a8db2ab5f11b438b431d864a0c7419355ad8c7e344aad5d07109b6446c6d940ef81de4ef2ad4c5270ce1569e17a825f089a0b4271dc2a924310c761ce827504e64a6c037431b873a0e142258356845b0c6c18e914c845708ac1168e3a986b1a5461a51c5805a4712ad1c30102554a9614692a504e609c4107928b05ea3eeaaccc05506de1da2ac9c7f3185942fe1ac90beab1b225468480feaaf34ae41be84352ac5378e0208de2aacb125404353f1a7e20542aaec1630339556690585eb07c2051c0cd553984e609c41ea83c92a71551e22b845d06ad55160278480aa870f84982554186d611a2a71c00f29c554fe08d80c6aa730ac42345537905a3582a9ac6310bae139433854e3835254fa8a3d1471e2553460d480c49a634e1c6989560a92f0c844618272a7330ddc9074cff864a33fc03743dd8e1e46e41ee9398a6571894995548fa3da06fa181c30328e30e7c234546fa3960a82a2ac7db0db50d8e1c5821306c535762888d5c9093076c2fe884899db010c676423f991e017c11f47d98c5a037436287d8a2270eac12f4061a6be0374210806089bf144c361935f2226137aa23c3d30f6610cc1935439883a508e31581c28b4b01741c685a502f1508633385ad08b61422a05c44b08ae0b5aa00c6310a0d4ffe21b87eca4631acc91886b691530d7c6c547c98f9222a29f7c5ab0ce12e162138b84a7cf100423453a788de004c9d38152a7cb11bc23691598c6617ba5c0d2dd170245629e3c0170c7e18dc0b5409f813e0ce29dfc6750d4a1a8417a93b5875a11a2851c1c10136428a9aac7030abe152a8c7c3f926a914663fa86c10a32463a400c1d90c06200447f53b38b3e45a29d2c2230d494e463be8670a6fb406c1de8fd2a6f3112c3e387eea69f1e043384485890a126299cc4170385121627d8484a6571d043ea53218e5a1e1a92bc45524ad0b8e06982e3022548be2d0922ea63f14dc98ac61d26554c3e3388ce50b1a1212986c60d25c314a433852db8a5a2cea1d7c5bb075e1e1a6aec6231ab94aae0ed85a71211335e3fd8cd6a5231d546f651598a3e45622c0c7090b02153a92bc457080e102c12f802d041d3eee1fd842908d1359e344837703da1c146b3867e8453083c8ec832104524f245c24f37826a42948658945062e150439387969cdb0b0413a868f27fe109c5af4e3b885e353a718c6ed0db115fe0289137277619c42bf84f909091ebe0d087910bda0f843d74e1389a60aa44a04df7813637da684c5272b3132062b68c8098bb34848778587009e13bc27884ed0a924e946844b2989b60ab44064ac38f3209b43e782a30dc12a362e48135077a42cc2a088e110f6250ca37826c8b171d1c52a40558b160152539c5b70a4619c23c2d3210ce1015602a81090cee0eb43c293390ce129969488a8d12c926767dd83331f3d266e5278ac70d822b3a4ccd12f03da2b0c53992a68c2f2a1c1098a4e80ab0154986458b802a0e8c1d792e08663162c8c94061a3de070a02ad2ab07520ebc19880551332185c03089710a622992198c3ad0cee266c19885330d490cc61d783a9075a1afc198899b0746298495581e903d61174226899d15060b4a4cdc3af07520eb435f83310746298428692ab0a6214bc4b88a7705da266c4cec97114d200540f48a4501f6084c06b8e12933707a40f5845d089a416c16980cf0d7a317235fc01500220214298808a80ab4aac00a8677075a0e8c1d7899b00aa1afc82d8b290a6214a429780f90db21dfc4ce823d03da079c7a9835f1ed526760f481ed03ce267418581f91e6d26764ce805b1c75267600a80111c62267271dc9751c6356443594b2980aa0eb4541c6770de61a9235fc87300a90c364cb805b12dd01560f583af075a4aac22e844d03d20b4c1d1899b0d7e547432c8783002a07b40f3877f0fe238c424385310a52123c07d84ab15062594552898f12de015495395950d8a0c2c18680971f762ca479f4a8383d2016c4d28a83132d38c600a81e90cee1a9424085330a564a4407d84ab134a265c4b28a8381ae56524cdc99b1506016c29889728d7f495c109806100b6292c298896e86631964955878303d207b40f3844d0d7e38ec3bf87f11c62084c1984e3b875e38ec1d4801102a2199c32c8783021211343bf92db0fda47542b24e3b9c7639b4198c1e903d61174226833114be4b6c1694e6d875e) (ReplayFast.packedGroup 6 0xe34604862910911edeb2d918f172516964a88953239e2df43758bff16ea2ccc2d28bf4888f482c638406180c21914223891d15321edc604862b1799111e223862b166231cc60344479796207c5e0406180c22e445fd8b31180e300c60486030b3e2482030c94b088e306c5f580611799252e5e38b8f17d1111e590965b2a66252c2cf91ed17862f9c96b8b2e883f1efc359867702121a942948bd92c2219c2055c98d0e021efc39a87150f1202ac34b867f143228745138a1b1446144c31196612cb6111c9a189528157068438087bf28fa1cd41d4958b0d4a19dc35996490e2a1e245ce8baf0a1a14b420f9659164202ac6028bc917fa303460b862b176102ae05586230c4e2f12055cb972cc2302460d8c0117d602ac26fc47309bd2e5e5e38be918062e3e0308c0e9643075c0ee8b20883f2ebc2868ba92b161a9433b8b9d0e021efca3e8735075252ac95f8b9b2c921c543c487ad1716064420f8bb717ca302c5d687f7172e1d1c5c78bf12cbe2fca5cbcb9718252ede6028c1917fa303460b8c15088618a45d8c59f2a652ebeac58ba90f7e1acca558ba10e021cd43c0935a975b30843a38bf69753562c3df86b329562e84380947d0e6a0ea4b2494dd1be6511421686592ca52e863809190973b2634482964e973708b48a68b8d884e0e125c5c42900dd2e0e04e84c89003188cb2344d197421d1c5d743638b2e596c4a5916123da2e0c88a87d5171620040eb81c32a6615cc1b184d1189120063fb8b8d17be20045ed4b8b8fee32145d48801192508fe178823e9637596c0d2895317622e7458d8b8b175a47c406e82e10a3a044244bc403075211a42088bd507162e6c3ea8bb7189e331466183f906c6225c0ec8cd69737256c4ae8a99112e0d8c5cd88ff18992f566448bd518621f6463c4c0bacc62e5c3ea895b12c22a6442f965b17ee2f34055943918112e5e60c8c21181630745cb85970fee20062898800acc7304c5e38be90fb2300a5c4cb891632034c5cc56618b2e54cab2fc59f100159764f289bd0fb2273ab2dc5fb0f6d54ce3fb85fb2a65595e31694530fa5458e3169162acab1fdc28b85ff2a67210c54c87b6976b07742cc8bb4a3231954303944493bf11ac8c8498d88d611b433a947d2c92100c38087bf0e6a0ea438a87892ca21acca9996552cb21e44b2d91c52cae52ac3c086a519c611a424c84c92b060b7402985f10caa18543f886bd20ba4b4c067898d0f6e2c0c4a989df15ff2df4373498d95fe2e044c6565b8806230c1029656acb310dc0375657889e10b421c82a101860652b2ac46d0f7e1c043d694dd07b2181cb29cce3099154ce3df87010e6a51f41d49649080659443598675098a14a4b2987ad07c254cab29c6b30a52131433a965311861a9211fc38b042608fab29c4370f2254cab28c7bf0e020bfc5ab84690f621eb43f285d90dee4d3ab27c7bf0e021eb40c994dcac9b181c3178670ac97005c07f80f905ee3eeab24d4c90f7e1ad429587010e6a5924a5586ed0f0251143038670ac931efc35a87010e6a51f41d486f90bca35d6a6e8df30fca35d2b23c51110014d6e2f286708bab18c42ea84e10ce11dd63ba85a7127f24fc0bb466f86f62cfc2c4935b0e2219ba67fc3db168633fc139564588d607b438586910cfd5556027924e9b37174c2ae8548845f0ddc02681c52aaa558c1bf813f07a211a411782b7060203da09fc321027e366a1bfc1ab078a06521b6c37f06da11a25fcc02517f1590e19e834308d115161a4956726aa151442556418eae4a52b1fd4730556555eaab8878ac7b1c242a748758056079c9b18875255d58ee1f08dba87af0f5c2344d0b8096342a83cc00b00120aa483c93deac730f6c1905637807658aa885c2a71b5200dc885563585ea10bc11182d2aa7311541479538ac67014434a8232ac630bfc99a4229805a08a2b17c035003a2052b16c09710ae41a4838562ba7be41a471d562986be087ab13c4db10ae0ab443589110d9536862378da0ac4b15b48734d99803e3662b11c95d11e615ca3dec5fb0f79360632b865f1b012ed628e8842974b2e945da8747176d58861e687acac3f11ac23680ed0a054f5e00b867527ad4f2600b8675084e4f22b0ec1dd1211183e396860f0ac91cbe203872eac372a0453489ed0fb229129d9d27d03e227a45218a370fb310843ec51638a2e17e49d94bed8fea458a5f2c6230c4a302a20fcbe5083e106c5f648c58bf2167c45588d91189586676a823d1c2933d63fa841919ea552a397c3a90e5e0d5ab0bc4250fa9585680c803b1f59584e25585e114e55836026871106ee583419149d98b562762b08c63929b9583e2958670987f475c1a28bd3244d003e0078383187d4bbe3e592ef0e79537638094dcac1b581c9c0560b8d0638c2b04c7690eca10b4a2e5607ab3a08dc9788fbaac0b0d041e350d38352434a2a2c5450322053a198c6910661580e291853101f158062be95ff8b1e19c2afec4931c7d57ee9cd8670abf30714afbc17d245116062ef8580abeb538c255422995f201341bb8345045125560268cfc83cb007c0f244f989f22552af9c60d0ce157c630a8670a24f1bfc89355ef88d6013c42740ef8a4e03baaf6c34926d12dc62b6853e925b0d2497a4721826a15b4496847b21ca1c845b855eb9a8a1b8417c9316abcf0c8caf38324abd3))) (q (ReplayFast.packedGroup 6 0x585c4af896116fa217c0e180cf26ba5974206846906060b7418085a50dce261c06a8ac6852f07b40f3867722ea076439780550cf61db439f8015002207ac3c489f313fa281c4db89f913da1064312840d0faa11a48b0829713ce0c0c17d82f5060235144f480ff0b4a27ac4b480d707d7098c77f429785ba1fd420c954b03ba110c4b483051401068e0ec87a50c921e2439f86450c4a0a5c00a86772326004419a89f307d610643ea895b224237140d186010bfa27dc62189fa8c931cfc0ec87a50f120a5c5038acf0f4a2ab420b8ae90c4e06fc42e8b7d0cee45d402a87c708d20b7434d875f16010a5e14b8ae9140e2ab45678ab70c4e105c2398599037e13462b988f310b50a5e2688645052e0cd44fa4645866a27f214bc0150022166419a89f313f2106423996230fa9076633b91750cf61cfc08480150f121eb43d5816b0b760a5cadd87e503222094268864503b22acc5728a051596166423996232c2d19164db89d509a249744e496170b32588a268c64509a107663f28677002a042433d87ab22ea05ac2dd82972b761cfc3c48603104a0764268c6490c4a18a42688ab083b319dc8ba867b0f5600540b585bb052e0424add88250c060fe40ec87e50fea1cfc3c4878f2c2e4cb44ad478f93fa27e43c789f4904b17945a947e58cee005433d87ab22ea1eb40b585bb052e1cfc5748a071616189c0eb87e48f1f166423985110f1d1f963fb81092b762b3c2f2819116a619c44f28ab70a1a180c2cc84730f1f51ac412469793ee2afc19ad23d084a0cd22d2c99b09bb2d8436286c31601134656089f9159e166468f42978cee45d402a867b0f5a1db421382970d71131608085270a622a944fa8ab70fb2292a223c1ed03ce4faa20fc681205d0d8e2cf859915a50bb62758670852f0ff4671878e847f1fec3fc8afa81b3142406c808e83ab10dc21487ac80c31c043df873528fa0ea4b2484032ca21c043df947d0e6a0ea4a55898d083e438c359878100c21edc3d887ad191a113cb2484032cb2131c1aa87910541030e31c944280c32634380841f21c61efca5580610186537431c94448187018438087bf0e6a1e04a55841f0c9e18bc905859280c31c043df873528fa0ea4b2484030d661e044c694ab088e02ac5c581d5083e19fc34490e317361c543c482ed052e143432c84bb098a51143d3819100c2030c5d2965b12a62df45ab82dd0dd62eec5d387471771030e3df86b30e021cd43c0898d2956111c055947d075259242018b8b03aa0bb438a8b0280c31efc35987010e6a1e044c694ab088e02aca3e83a92c92100c0ea841f21c62e7407e867f0d122e6c32780c300c212c413b871509a20d8c581823e86c73ef47db8ef3265e1e447cb423f81fa08fc791903f208a0ab426c8b98847f03f411f90531e5e13545c4423f80760d8c79484d3012a2cd458c8bb3174608fc5cc44d1834a3b2474e8eb91d060d8e15684db17310a5e38087bf0e6a51f41d4964908061acc3c0898d2956111c0558b8b03aa0bb420f867f0d12438c5cd86970186018438a87890ce2186c26e85a50c6617840c884c9013a338c14b841109a2225c1b18b1a89a306943fb8ba52cb617ec58d8953153213445be8c8f176a2c722d2c7bf0d661c0439a8781131a52ac223947d075259243388d75052e13243df86b30e021cd43c0898d2956111c05581a089bb1c0487189050c6a53720eac52d05fa2cec05e812f0ce211a40ea803f01fd0bb6a3e87010f7e1cd41d49649171652ac4c6841f0cfe1a248718b9b0d2e1acc3c084470156030c03084dd0b4a19c430d82ec8b4b1efc35987010e6a1e044c694ab088e02aca3e96490186018420f867f0d2e0ea434490e317362e2c26e864f0a1a1964a228b9d0f4e03f42d28ccb18c232445ee8cd50e8e1f622d2c2ef0fca1bac49288a10b4a1b0c06b8b811dde0d5411e8edc89bb32a46418c4716c608fc65d42ed8e021efc39a898d083e19fc34b86b30f0252ac22380ab28fa5924061806109ba32ac5b48ccb198231842cf851100be0bb406b848b1082044a26ec7010f7e51f439a83a92956263420f867f0d12438c5cd86970c9e1acc3c0844701565924061806109ba1f965ac8b67169e2d2423982130d863eca26ec2ef0ebe2494450891b11b6144c26e85a5989a315461e859700be122a26ec5130d86035c26e934509362e0a20fc7bf0d661c0439a8781131a52ac22380ab28fa5924061806108060ea438a867703d2005420f86a50a5219c430d87b7171641743f280fb173616945658afd13162a4c52e80d71093084c3618eee8fcb079c0f580bd2b051ede3d886330f5916963c485a512a62df43db897b18e62b1a3dbc7890b4a254c5be8951239e1edc3f282ef0ebd1f964ee8ae1130e2b5c0ec85152cc11ede09d8b5705ba1d7c4d78ae1072e21423afc5130dd516969a9965b231e2b540c889d281871e043df86b307521c0438a86991186522c33f915d013a02f426380c30fca1eb45c5875f034a26f44b389cf0b4a27723afcacb15fa262c52e85a581ae1d7a223c7010212438c5d040ab8a4256ec5a394dc80c31c043df87350f0252ac359898d28fa592420183a90e2a1e24055841f0cfe193c87186890d2e2e6c22387ad29ba2e2c0c8964d0a1a14b40308159085611a416e85a50f6e30446108c0117ee2e545bb87f50b3e) (q (ReplayFast.packedGroup 6 0x43dc8c941a3834627ec50387f513fa189406c867b002a00440f481ed03d619dc3c4885302e205ac4f58359074216d421182e30f5a1ecc4f993210b7e280c3a0859b265625744b1916d11e615c41778fa11f9e0aa4131900d13d20fae35686da85df07a40f681e703d604d42a088e7111e0c541ca83e70ee6358c19988af1e820a947a741a381b219ec00a82ef03460e4e0ec87b285df036433d823b0f590b8e0f481ed171908ee00a81d983d207b40d3922302e1069e00a816a834727f4503801500221e243d289f30832068c5018741265625748b6922f13da05ac20381ed03ce0e9c3df83568347005406c816b02271efc1d740d9802a004433b87890e7e45d40ec811301b227f450386250fea068c4fd8597034e1e944f984190faa25843be8631021256ec33889f70a1a149c2fc961d12d1069e2cb8a070c4a1e244ff85f30a6e172c99488fa8347036450389fd0c4a044c0ec867722ea1cfc00a81a3032e04f40b541a38b661fd40f681e70e5e27b4084801500221e243d286312b7627cc33889f708320f9c29285270faa28044b4895b12c60bc40ee9121115e069c1c989b7027a264a06cc1130cee45d4084801501b205ac2dd81a30c6229cc3388525002a015433b86a51b8a0bd48be41a38e7e19dc33d876d22ea01540ec811301b200540b585bb05c608ec3c48197066a068a171c1090cf61e2428686710c621ecc2008d4b1a660cd4580851f131d08ee33b867b0eda45d402a80d903ae076439f878904761ecc2008d33066a2ba457b8b010b2e17cc3fd931e847719dc8ba801502d616ec91e81d70226076439f81090f121e9431895bb0ce2149419a869715d22ab458085f90b2e105c3fd845281b3044c33b917503b219ec084801503d2036420087b302d618c42dd8a730ce21494352817d24ad036691e811303b219dc8ba80550cf61db439f80150f120bbc06c82e30f4a109c234819702d608ec19a8af714be28a42108301037e03dc42c808f11f2126c2e685f303450b8e06c867722ea076408982ef247a075c02a873f021219ec00a81e703d61e243d9863114e6120c3be86712b761434292852701ee023c24d92750c1e0fac35b82fb054206e404e80530886585c4ad895f11aa47c45be844926e6294c171897e88932ae440f8a4c88872c0455b8abf15ba1fec46243638b2e0d8c55843eba47a075c5098a29143a282c50a8a1b1446285c20b85990bf2146206cc113002a08ec33b917503b20bbc06c80f7019e08e40f681e70e5e015433d876d0e7e04243c483eb088644643188a730d49110e91e81d7084e11a417e8335037a2a0452f8b011486217c1c884210ff611221f5c527060a1df42348671084e18c488c42ef8cee1bb4a2a423ba47a044c33b91750e7e042400a878908e2120c5398631032e05ac19a8ae914be10840df885b11e615cc2cb81a3827a2b7206cc67722ea076408980d90472042404781a3095a584c35241a3a47a075c0f681e70cee45d40ec872f0e7e1e2419a8a8114be2c041c884210ff606fc42f84490d62290a06cc0150cee149434d84830d560362089c1ed03ce19dc8ba81d90e5e015433d876d0e7e042400a87892326068c3d98643225e10040b585bb0ce208ec37080ff0226586c0eb923d066a2b3c52f92a7084203740df91ed10be0bbc514839107d61ab452193b31a3211221f5c391159e297c06e84210cee1b840f385a508860cbc76e42ef8cee1b84213846905ba079c5c28303148616941f78d410c023b72089c01501fe19dc370842708d244bc8c981ed03ce27fc4fe8a0713f227b430e89eb02264a9c21186c513ce2e14181830113d228044b483ef03ba035c8b2832b1db908ee00a81e903d6352c69980f91a8a01e2089c9f9140e143416e801503d2079c33b86e101fe27ac21186c50faa257c8f88b7d047625a406b81131dba0a5e11e8eee84770c142628ac51401068e33b801503da079c8ba81d90e5e19ec3b6873f002207a40f587890f4a068c208844f085e1b8407f823b13e627f450389f913da27ac31287d50d8a257c5be829713ce0b8467a8d8d1a7a0a9c6be42978d3a4d7c500423b80aa48f411d917d00a61a7c34e85a5052e585c4ae895f12c222fc5be885f05de293c5578ac70a364d82177c2ef14aa292c2cc851109150bbe1f5935f154d0a5e91e8ae9159e297c55b8b0101ba137a11dd23d03ae19dc37081ed03ce1cbc11d8aad159e2a045148a5f05c2037414b954b23da4ce214bc1e703f2346211dc1d703d207b40f387f52c2e25848b0885f052e0bbc06e86c507d63b747778f0b14c6284c197823b0c030cac45142ef948a282c32282ef05ce29643568a2a87d7037499c4297953e29a450c8a4f05c2552a0d1c1d90f4a07b40f3867722ea1cbc02a867b0eda1cfc0f481eb0f12068c14b81d7247a0fac30087f5084a585c4b0916110be070c06795eb00f25974b0d840d08d20b7432287d9153e552c50c46459492552c50546018e7e00540f381eb155a2b3c54089e51452105c1f3840d0722110c3568d331486297c07f93b301ba098c7684443959e075c0f481eb1a8a2c0491f91ed0386033c06e807914bd0fae14b81d90cee45d402a867b0eda00540f5878908862ab456789e5081a11a418182fb05ea35142d28a4314be03fc06e83ea888748f433b867b0eda015439f81eb084a) (ReplayFast.packedGroup 6 0x19f433d81eb0cee1eac3fa8a3528de1accac8879d126d1fd602a952a8f570f9c02a952b29051ba60c687b08d83104c06c8659291a1af436092dd15c11b0620980d90cb252341f3859b0d821af496e80552a562ae2360c41307ce015411f80d90cb2523422a845d0d7a1b0425892dd0dcb273457546c189620774286861d0bea22ac46c94830bea143433e867b03d619dc96e8a3f28de027425c441387ce036421c8659291a104c22a845d0d7a199c286867d0cf607ac33b8981130e1b044b6946f098e1acc4bc879d130618742fa86e9124a1b92374c055131208fc28692ab12ca0eac28c46c1930e1af4286867704ee0bac35b86e90a4214a448d86dd12f625dc46d905b019e3572209c53308250f9e32c80d9291a10e437981e90cee07ac1f385210a521b7435282f5038a0b421f3c65901b252343ee84390de61eac1f386c108d10f9e17982fb10e6148c541433787ce0cda3eaca8515722a743ea8a668f57196406c87ab29191f9637986771b4a1a8417a852310e51f7637986670cee1e1c88b8da50e66148c17a86dc8f571bcc35b44138cee149c3d580eb0db90cde20983370616224444c83be8fb32a1c5638a9f14d21f563fd8413237d1eae0f481eb0cee149c2fe86dc8f1f2df496e475f86ba4c9a3a2c8d70bea23723a0c4eb002a19dc07d85330db91cce37981e903ce19dc6d286a1092a097a373d2f90c06321a360c7c30d651a5e17a82d281ab03544f580d712d1035606e80d512dd192600a80f70a4e03fa322c6c301ae3c9a321c5230d41189629085250d65180608d92308bfb0bdc16845cb8b7654a228dc01503d207ac169807905ee03e226fc055002207b40f383938b661e049f842a58b7254a206cc0d9021200540f481ed02e205ac21983a1070a1f7415283930ce10a9606c801502e207a40f6843302d60e841c28757054a146426f917c8a3319dc353852f2175137e22b830305f61316a9586b6878313140f481ed07823b9a262c1e903da0a9c1558f9e891707b40f5951d2a123bda1e0c2a91e150bbe3ce819c847719ec0f681e7080a47441ab41a3827604f439d41138aa2018206cc11303460bbc5748425247a036433d80150f12214c0b8816b14aa0e8417187ad1546098c0df8a3b10be1ab44b08ae10d821f5a089c1a305de2ba4212823b022648f406c867b002a07ac3c4951d06be2a2c0b583a105c61eb4551848b078229c2245c1e903da0e841718aa303ce0c6c09d873313aa2b4c2fe884c87830f9c0df889f07810bbe06c867b002a05c40b583a105c61eb43df82ee866b2ab452f826314850bbe0f480d903da00540b8816b07420e14227841105c6214c11d81a3247a075c0f383af06361344152825f066a1fd43a08aa914b60bbc512433583ae2ab452f8b0914521fe4177c2e1291e552a152c0151b89044e11d81a3247a075c06c801503d207b40f38789066a0bbc2b6885302e205ac1d082e3070a113c089848b063613148ea8dc505491346540874114f50a960f681e91f3a079c7ac825f1c8e0a9411e8a28854b1d045548a5b144a29ec15482a519e913160f480d903da005411d833502e205ac1d0838505c6113c08981e703d654747a28dc504be38f411e8a290e822892245c0d9002a05ac0b883a105c619ec96041138cf6044c3d644538e821d1454b442196121d1c54842ef866a08ec06c867b002a214c0b8816b07420b8c3d687b305de108452f87410226296a210c1e903da3e6c0f58fc5021219dc15482a71ff63c1c37084ff09d60fae0c08670866b036433d801503d207b40f58677066a214c0b8816b14aa0e8417187ad0f662a8c1778fc51f36098c1548a3b07d63fea19ac0d90cf6005419a817102d60e841718452872700541c94335802a0cd41c9c18102d50cd619a839315d2068c91e878914aa108421281e903da07ac77b8ee70552514c68d442183460e4c52a847101ba2b04410808e872b16fc843439381b2042433d8015066a03fc07b85270ce218c41c9433581b2214a196c3a5088d0c3e29986d8847700540b880d90476068c3c481e903da00540b583a1070a1044171923d066a06fc0ca8aad10b204ec44d8a8107ce0efa11dc0d9002a076411d42ef802a19dc177423b8f12068c187842104750c3e00a8335032a2ab40b5830f02762a0211dc67b0f5a03640f3848b04763df43df868120a908ee06c823b0cf61ecc1ca84c50b7e068c91e809b09be14640ca84d110de21fc44683150632172c0f38d65082e0f9c194867b0f5a1ecc91e8015002219dc0a887bf1f120cb428d826320be3dd4177c4830b720bba28dc09b03ae504c28d82688b9748f433d87b30b7e026c268888d0632105c18a83e710fe0cac19981a900c2075c6fe8ecb04fa4864a09851b854a416496a44d1a19e20542a18541006e00ec2cb84d10379146606c823b03d2079c7a0868100c23f0226fc1e7032a3dac010917a898b19ec2a5902a891719ec229c5ed0f650e5606c8abc847700540b8867b04761ecc2df87ad084215440d180d9002a07a40f6878910a605ac1d085b5070a4c84208923d03ae07a40f38335037e2ba452f8aad1612216442d91ed0ff2166c44d916d11e615c409a854111ce223c18a83e7072a228c1e08773054a0ccc7a0423b81b208ea224c13d032d110e04b94e4884300541ac817085df042400a8677249e)))) (q (q (ReplayFast.packedGroup 6 0x4242d586710a52032429786b3013a22ac28688ef0aa61e243cf879d087205640ee84ab0c7607a40f58677038a4d9436e87f10b22266432582e50faa1bac24e84b685cb0b94178896e896f1f5437585f50c3e12dc2e688f711a5114e02a88ab01b20564084863b0b5619c4294852f0022528494884529157036431d81090b5619c429488ab0a5e07b40f3872f0d6522860f681e70e5e015406c8ccf11424a42455c0d90c7604242d586710a5214bc0f694a10d6e2cb428c48a1802207b40f387310e5e1ba40a648978eaa1fc241fc1e903d610d4169455382ca03621f3ca19183e0f9a29bcaef15b217cc571861d0a6e154a2b8c39b127e4b422a9c5710aa623a447847fb8cee54923ddc5b3029916f65438a470d8a2a5a1b1c6770f761b6a152c6772a5103661b18109107e19c433b80d90b760a9206cc83f01b207141b185bd112e14240e381090ce21fec00a81e903da05bc1c2877d2459225e1b18109107e57ea0eec1dd112d2266397952e912f076c4b24847912205ba2dec0d9038a16f2400c40d0dd11f0e3e196208f7719ec35682ff16ae1eb22dec363021220fc33880d90b7a055c2e546458ac201822dec78906c61fec41f81a1112e03640f481ed087200540b783850e7e1f6c3ab88990c8a042433887bb0ac216f23ddc01501b2225c0b781e90ff607b421c83850eae1e241b1883f03421cfc3ed88990c8a042433885b100c1191608486710b2a00440f681e72a8e0d5c8ab83e526f210149f886b90b6256f46c180530c8a26a44d889a51322268440089b28c8b05d43228847160a278454c86030f75227e0f582ad0556547244cc363021220fc33880112316226244dc5f3263d226600a80d9112e05bc0f487fb03da10e41c287570022052c0d584690df2477a44bc67706c6042441f8671112e1df48ba489781b20d8c084883f0ce21fec44885cb8cee00540b791030b9522460f481ed2a4520fe0e480d88ff70d8c06c8109107e1fec2dc885f839219c23fdc83f07561fea426ca6512d64b144ca483f86c60364084884d107e1efc0308ccf0b621904338483f909a4754084883f0b62159241fc85f073a19dc33d80550ed220fc22680d90022053434b864126ee1fc242fc84d06c6036408480110392462c33848518d5642ea426c055107e2092400c7f9100120fe06c8011074a114c1d2836301b2042400886410ce2462c41f484189ee068241fc0d90c82113433b867b00aa0e7c3b494c50fe1209633b86a6903f00440a647fb8cee015435343638dee0d8a3bac1ed03ce53d2229c69702950d8e06c836308a6015433b86670cf600440f681e70eea1fec40f86b50e5e1efc3c3876d02ae052a40fc67b0d6232d2402c40b08d11fee1b1869701b11dd61b1845300aa199c33d86770eea1db4a5087868fb306e4352477581b20d8c229815703da00440f386970d661d16397814a8d2f19ec0c7818d0f65190e33b81e903d61b6c36c84eb086a148c16882f50d49114e1b1867708a6190c36c445386c6036433b867b0ec61d14229842120621dd434b85a48f5709f4b1b47758a46477a34bc6972175114e0f481ed0862480a210c45308422b8a3a2c6770cf60d8c3b180d9002a42ec3a0816e88a7114c574874315151d0621892508d2f07a40f584350d2d19161cd877487cf28944b58995142e287c2d3874486c70f9c1b187570dee19dca9585190d4212541cf860f83721ada2d0c5310d410d8e2d0879d06c619ec2a781ed03ce19dc1f387690e5e0044307815286c716843ce90ef0cf6153c0f681e70cee0f9c3b4872f0f3e015437b87db01b210e400a924f03d207ac3c4840d08d20b743a08079011e266432587fb06c60bf430786eb254e1ac43d587d903ba1f5490f849d0c8a29542cb8a528fb325cc18589748f5729c44b88a6714da165c3a2c1dd243d0d8e3c486f70b421e7c0f681e70cee19ec1f387690e5e015406c8439081a11a416e879d21de005492787db0e82023c2a781e903d601e44cc87450602183c34f864b0a1a0d8a375c97b03ba1f62325c08f03da2b1c5478aa714ee0c2c95343638ff61bac48d8b7d11ee0d8c3d58a6c86c717cc1b1880503ba192cac08980900b1f6430f88aa8f5725fc5508a8903ba20123a2c055087210342348677256a0c1a307c6670c1d1d060e280d88dd319ec0c786e88de714a435246e585f611f22d0c6f70b4214a435946c183d2079c180807d04bd168600a816f02fa19dc33d83e70ed2015437b80d908721684234917708f9168602a867708ae45f4352459b8cf619dcacc441383d207ac17c82d287cf036432c948d0de6036421c8659291a0f9c02a845d0cee07a40f58413019e207a209c3e700aa166c57d841308aa117432c80d9291a1af433e867b03d619dc2d08a4128de02749a245a187ce01542cd8afb0826036432c948d0d7a1684a958aba8b43029c9a2459b87ce104c3608925107e1eac41280cf0b42196406c948d0e8213ac25881dd00aa08fc22a845d0d7a14342cd8841013a2dac56386e50c461d12420c4b103ce07ac91845a188aa11740f381eb15c22dac04e80a7054228ea2cdc1e703d6166c2d385a115c226a45698b6b013a0294053813d054226ea412c0d908721964a4683e700aa117433b81e903d6207e16886430db91fd600a801102fe05bc1ce81508f570f9c06c845508ba) (q (ReplayFast.packedGroup 6 0x297c31c80c30f3e1e9c3aa869714ba295c52d8a4b0fee17dc28885a31159037602e83f101a6068403e80d9021200540f481e703d619dc3c4889f08361d7c06e89f913d20b7c17889e704260e2ca8e8d7d1f6a3cfc26a84d704f63ecc5f68481140e18e434b42f180fa01744f480d301b21e241808b57070e01541d583a51406264c17787f903b6169c1f788a3239a45848b682f1140e030c3cf873f2312281206ec05d07e2034c00a80ff00fa19dc06e8a37100222845ab8055217609742d081309143227c06981e903da079c180954714320bbc10981f11e7d200602e80150cee23941828b5700aa0974353807f02d11d7e3af89f08fa709749f8475f81ba2a7a34bc5ab0a6219c2324c0d90cf618bca8c44138b5e05a2177ca4514d203744f642e58d023cb203ec05d01b2042417282ef017201f42d585310ce218bc0cb43f193de2a1c06e8a4686c707b4209407d85ca0bbc1b18125002202e406c810903da079c33b83f10d4a1a8403e85ad0ce21d142bd43f185ca0bbc1b181250172036408486ad0af619c42d483f088274a9c1e08a4e86c719dc1b1864903721d7c2268055298a104a324c2e505de0d8c07786490236036408486770d4a1a9c35685ad0af619c2324c1e903d61a5c03c436385de0d8c17282ef00ba036408480150c9203fc31b86710b5216bc3e947d58b5e20023e9c0b9103d0d8e33b88e506c51d7e33b88af03711ba61548ef885df036400a801105de16a42d685af0b56021c3ea46978cf607a40f5867726ca07543f186ad0db119f63408fe28cd31a0481e46179da20aa4767448b9e020aa477843c18782122a2ffc09b0cd1173601d8d7e85df0bbc17280110d62154e0d480c685db03e427f82ec85e3346c3e98a030e8627ba177c1090af619c437b857b05ca131c35942e580ba042433d801503d207ac33b82e50d5e1ac42bd82f10aa60bbc338862501f21b740ea93648aa70bbc2a9457b81b219ec317928c85e30bbc17286b105e215ec33b8b388af707ac0f382e50d621abc06c867b0cee466417d87b70f5a0a8422586e88aa70b9435881090cf60bf429691a70f6e19c21b1c5cd23bd0bc606c81090cf614a45ec928d0ce10bbe17286af05de0362172c1eb03ce0b9417f91a72b0e01740ca42e583d6079c02e80d9002a19dc35992310ebe03dc17286370c721b742d280d59e2a034e06a89f912f6034c52742e581b20424172867105df16b42d591de85cb079c0f681eb294219ec33e86770d66102ca37954705f6117402e92310ebe0364084878905ca0d8c23e88ef0b4a0bbc24a810911de005407b81e903da079c28c8f6723ee0a5c06a8a690c2e267214bc2971c350bbe2d289e712d628a45118d1b0f1e257a172c05d0f3e0bba093c75f0d65017602e8011002a042406c863b05e2049c34b86770a62552417285eb0bfe017417880d905ca15ec0938011002a042431d86970cce19dc29884810bd6164c0ac818f0aa619ec0f681e7199e1d143b2412785ca017406c863b0212004445086710a5a049c0c780cc824f01742bd8677002a036431d8109114219c42988481024e0b942a9867b0bd6164c0e388ab0f3a102c3b2805508d122ae06c88a10c7619dc02e81090ce214c417285eb0a66333c2ffc5ff0d41228617280d9002216a42d7818f0299225e35586a08af7042406c863b00ba0bc4293867105ca17b42bd916685cb0bc402e80d90c76042433b82e50a4e23bc33885ad112e239435048978022005408480d90c76017417882e50a4e1a5c0918011002a042406c863b00ba0bc417285270d2e19c42d48c9c8d2f19c42d788a085cb0bc434b805d087203640ac863b02120054008889711ca0c1461b825d05c9225e34b82f100ba10e42fe80d90c76042433b86dd291a225c2be85a10ce11a5e06c863b021219ec3d986970ce2017429985310cee22ac5ab88af80aa1a82455c5330a6219dc18086a4914304bc0968301186d17f60f481eb0bf91a5e34b801101b20564400c5a902991f5637281508ebf079c0f5840b2b051bae2d4815085e31bac00a801101b218ec17885af021230dc2d481ed03ce097403093f08dd7017406c82f10b5616bc2d685a923be44143728ccc85e3017406c863b021219c429885330242047c17846e9912e1a82172c46916ae20040cd405d81b2056402e88a105ca0054008808700ba1b9633b95172a4d192e0f481ed1cee39ec1af8e8280bb0174a9745ff887218ec2d688970eaa2714937405d80ba1a5c2ff82e501b218ec69a864b0dca015494846e58cee1bdc350464b8f7e17fa25bc995096e28922ffc6e900bb0b94008805d018e031435784538dca114a2e6c0550fb1147617d86a4896f169c2b84453802a004404382f183d2079c33b91df00aa36fa08ac0870cee549a052c0d902121efc03094c90d6a16a4b07405d80220174450814a80bb00541728011010e154c3c482f108a601748aa87fa80bb0054008808703ba28945088a15132a25ac4dc87f90736017428e8115014a282208ac1e903da0fd417480a3022a381c3af8e08814b1ab43578a27142e17fc1fc88ff014a4d02229c2e50cee3762178d1df05cb004445580d902b2052c06c82e50c7604242d586710a5e114c29488010cfa19ec0f586770d6e51bc17d851885cb0364084863b0b5619c42948011018e1a5c00880d90c76) (ReplayFast.packedGroup 6 0x192637f92868c57025c838461798ae539a304c0411b8917de04d82688b471a0ca6245a180925302060c027018115ee27e8d0a89bb181cadd44c58b624c32245c6092799111e3449270883b1a3cab843f7826a31921fac70128890a26141828887e31de437f8735080e51421f3c7690c721d921a8c3510f964c1a1d5c09b1a450e6e1588dc8871b1a2412687830d450206298808129350c3e2d6867085e301e417b909105b10bbe21a842f02d1028e05189931342269c8b989b522c6268a174c38d07362a420edc0870dc903660f481eb08524e32052c6370c721b8203ec89f03d2079c0f583f080bb017406c807d0c5e584203ec07d014904463df81d4814b029402e40a383ae076c4c9405d82220ba4051805d01b219dc18782ef05e21bb4196430f81b2028c33b89d882230ba4051805d01b2042400886390fc61f6c08883ab074a0c3a088c0d901461f6c31c801103da079c1f385a902210f061e083f30e3229ea1f3c1090fba19c2187c3e70dd619c2178c109002a19dc338830f05e207a40f583f4861f13ac18782ec87eb10a44f142ef8c920424177867087cf494400a92790fb90ba605180d9021219dc17488ef07ce18e471843e78212036417485ab0ce223bc29780150cee028c6bd805d2c061b7482d87dc87831c9c1f9432d8c6e18e436c42f18db6149437042ef814601f433b86ef0db2148435b42e9ab16028a05dc52523bd028e06c81090cee028c8fb82e9073e0cb405d857b0ce216ac35340bb865a0ba422e81eb03d2113416980a307420e7c06c91f700fa01740848015002219dc17880bb0d4e23bc07f8c33025d02ee0f581e905a6017406c801505de03fc097914b01762f640cb42ef82120bba178c2e901460e7c06c91f710a2017400a82e908ba07ac0f4844d05a603dc051839f07420044042832d01b21d848fb81090cee1e2435388ef0b56034c338862f07ce0f04178830c8783079c70886811c390cb617480a3073e03648fb851885d30364051876123ee01f408481e903da0ba422783850b1e15f433886fb09890ba6051807d01b2042433d8015002207b40f3867705d211a421386490f5a1ecc19685eb07820fdc240852107e90fde5ec852f0d6d0f0633383810b250cb63388d3502210ba602e82e9080210340ca42e98cf65882051c07d01b2042400a801103da079c05188ef0c6e0ba419680c90a4e19c42d485af078233349f89547074a452a1e0c32d0212036405188ef0c6e004403e82e90192149c33885af192e16b437280a3002201f4174832d0192036431b81090a4e19c42d785a919990cb6174810901b2028c477807d00ba005419683c11a120fdc07b841d0ff61a7435b441d81b218dc08488ef0cee015435094350a4a141a1fbc1e903ce07ac17a825f089a0b4a1e0c32d05d2028c03e80d9021200440f681e707820fd629286b687e33d341538f3e87df28ac4b780a714990f0631b86710b5216bc3e9432d81b2028c31b810911de19dc19685ad0f090cb608480d901460bbe477882485d303640518637021223bc00881ed03ce148433885a90b5e0abe9f881c3aa2e0542051c07d00ba0364084867b002a00440f481ed03ce07ac05180790a3603e42268429086e19243d980dd0ce2345c088c5af27e10376299957e814701f402e801503da079c07f80dd055e0cb451589eb149e291c4b781d7083a18ac28a82e9038621748f691f10222028c4de92cb05de29141f783891146351c69383331a310cb606e805d002a03fc17842ef880a1dd2157c0dd0342017400a80ff01b2042433b82af032a192434b848106c60bbc178c2f106610bbe084869703da079c5238a4906162914202951706ad0bae3748f14855f017400a80dd079a0bbc1c3805505d60abc3ba816885e31a0419642eb85de015402e801501fe03740f382eb1dbe0cc438f8a5a85d70bbc02a80dd00ba005407f807d05be28ac4f58a4f148e0bac52d927d07de18ac3fc83ab2646265a16fc3c106660cb2157c05d002a03fc03e8a4514d227b45308a2d14f60cc40eb841d0c560b7c3fc92d510ba47b444288a307ee09ec53e82af0f3e1b1454042ef81ba017400a80ff00fa07a42238b5706020c1417782f1065a0cc41998a7714d229844248a0e866307a40f381eb0c2e3b72196c1e903d6122c79642f1945627ac5278a47148a282c52c81d7083a18ac1c483ef247e47b40e142ef83da079c76983c124fa291206ec1a100ba005407f807d01b2042433b80d307e203741e0836313d6293c240841d0d2e18e42bd864906621004175832d07ea111c5ab82ef060a0e2426e82f087eb017400a80ff0782036408480d30d2e18e452f864913d6107452781ed08ba0e1c02a8b6f05e2296c04e84d90e863a9a06ec05d07e2034c00a80ff002207b40f380dd07660c2c0ca82ef2a8e10143ba835703520e94404812a81bb01741f880d3002a03fc03e80dd13d6293c524841d079a1684175832d05e20e1c1c4844705dd0cb651583ef07ea0cb417742eb80fa28ac16e82e705d62d5c5058a5904ba23922d0c05d149e292406981a101b2042400a81e70cee136c26c85a10af61a5c24086691edd168602e80d3002a03fc3d2879f0b4a546caa443f59456034c00a80ff002207b40f383f507de26f417795470eea57440d4880885e301744f5862b03ae0364084878917da))) (q (q (ReplayFast.packedGroup 6 0x16e42d89103214205ac0e382dd073e4944040873f0ec606dc11fc23f03ba00440f681e7029a4fc40c78715096e15c44d489af1356269c1cc8964896f08fc5718ad915f62bbc4c483998a3e226a16ec10911de00542dc816b038e440c2d8859500ba19ec00881e903da079c33b84d1073a0e1439f8763285a06dc35e881f08d20d5c16e814d0e2a063c25b853707321dcc2b8893915fe26ba38dc05d03da07ac2fdc3fb07c513462d885b92a5d0fce1e083f30e362b6220aca7114c629b452284d1150229f41e084150bf6228254bc5bb10492a56ac386b695270e4c3384a918c6218fc0ce460f8a4a1484307847c951f09f490a4a8d93ee3e92545c05d03da07ac226845507c523d6a988670866f09f419b481f880a207a423c741104915ce3be884688e7188c2398d5d11ea15ca544c63d0fd52a1e00a81e903da376a542c5b90b761a9a541c01501fe10bc28d4a7f807643e48634a6b94d61b145334a7b83d207ac51a8f2694f300540f481eb0cee01e41778af294ef45ac0b44a6f8b4a034c70d4a6b95d211cc55b48978cee225a533ca4f14aa11cc5254a658cee1b841b1475d8c7a1d72530c68f03d221a2392c2ab0cd50fd6a6e863d07e9036e09a87250e52036a52ec03927f9296613e910a94af026c1364a53847a3db2526c2f7148710a41694a41899634424b8c4e512e128fe35b86b308164d9a51aca35055a0aac7c94a359dda0aa477e4a2fa1b642c4b14493f8b6216ac91d44e3895612b4271893e945b0d7c90a4a2b80ba572241ac047106928a6303860d0a9102de180852d016e01cc0994a278a5a4ef2512c1bb0ca5287e020808a805700acac74a1b80ba1a1c8c345d5895617542564a17897e33dc25544bf897e12ecb268d2c942b3fdc3e88ff080eb41f467480f905ee01d242cc17d0a89188662585870ce6468220bc047038a04fc0b443e9806e02641538df71bf21ea443883e910de105c845881528d2070431085f5037e218442c81352b7d11fe09a847e8eeb1a542a587750a9d22b6343924f115a120a509d0fb10322752507c5e91a411d763ae9294941b18ccb054a09864e0fec1914a078fda0b44370493f8bb624fa502c4bf097619c24e3c9c70042007471349c79d16007c70549c39f863c141538f9892a712fc4a949c1ab9611a24a9d5452342163497048ad892219c23f2c4b11ac1145628a8d390f731dfc3d3c25d26ed145641087e70fd24b4c4568469075a562a19bc2a920e638ea113c1ed23b9089604881030fc9088e31982250446089c0f4867f22a611bc3dc818f0bb20cdc38a93a68a271e1c1d785ad02dd0cde11182250c66454c0f482270cfe11bc3dc818f0f4e1e743c48337138e1b9c555433785ea10dc234879d04460894319915303d2089c33f8c8d059a1b446bc86bd0f124a6428983370a291ee6ab1919d02e114560d58152866f11bc6ca8171031e0cdc54a86e71385144e2378a6b0a2629e453f85151b2a05c40c786e71381145653f83e514de17ec3dc895316fa4604517840902a5144e28985110a2a31a40408b4c940316a4ad2481d85f64ed2301c603103927fe1af941493f715b448f49f79f5e17247d342b385660b0c0378fbb04e527ce2d9923a93e318dc07c477580a21dd24f7c3fd08d119960be866493db163431891a093d7372423449e9899627824f2c301010d278e04c881493c30a8c67449dd87be253c2f68145033527662b38c8a93ab44046dc8df893a70d0498e49cf8072136c88e9472939b135421e49c986be0ef43d449c5826a26ea4dec5f510c126ee2b695009373159caf149b780ba42a24dac5ed033926ce011958e936300a4a8348fb91f60c8a4d1c42927cd2686296964c933b011c07f499b941a282c00c4999874a3eea4cbc28f04e52656296812c9327130c95d49918496486a4c6d4e323b9262e04b82a72136201a4c1c0c5018e260613b8d3e92ff13641558940878f0f1c913836508d10c9638783270f620c94203839d08d125e6b02846906760d9c91349779a4a06540ce860b22b125a68778969095925ce01a803b1c4125c627a867092db121c6a640ad820202b24b4c4bf0ce1259e8468c2c92c70a8c1558b731fad2586a1d917092bf42f41568359281d25761d985bf1b75256e17e80f692af10ac07b4951876649ea4a5c09b284d0bae4a582eb1dd1252ea8882a705563ea249fc5cf0ce124963bc86490ed210cc9ac491d80ba1a342359186920b1a4402888ffa35a0de447dd607064d23e637a8da486a30d4412b825308d123de2d88d1c91e718dc92548f1856e0db4a5b4485898a310c025848491bb0e0c62947758c0a4b243ba48db8ef21a1499a86a711af14bc24c48d3808e5632462c44f2bb1121632c8484915f012c98748ad8cea3772455c09b15191f0604987c09137165c44d480d806e2032450c3ed12ad22162b0952c90eb00dca8542df85be0cc21b1c08f06c52146212965683cb00cc0f248498b6e5082400c01d28311fe604c92548fcb00ec59447dd813237523e9c659164d0f062a883c08e671f9439946e787f21b9a3d2c70f288d1e7e04b95aa8cbb025432e4785a76e39b23bac05121f91d7e236934a8e4f0f44aa8471f8852334a144c02d05111c6601b9258862b04d418a46fb8d062762377c46d10e91bae6c084dc8dd318fcb0f46e58c5a585a34bc02929a1) (ReplayFast.packedGroup 6 0x23e43f741158216067408a8109039219c40a684130a3e059425b87f4829b042433880a30cf6005400881ed03ce05bc88185a90e6a0aba08ac0bb0352028c08480150022113422781cf039608ec338812f02a216c408a410b817606ac02e801503da07ac0c683e3084e05a205dc05d021200440a580bb0ce2544c38d88eb039e18bc0d340bb802205340a581e903da079c3ea856101760c6c2e540bb8b6219dc32b805d0cf61d8ca5c84330b461fba051c05d0212004405d80a3021605e40ed86710fda08fc0ca82a502962db40a642a58cf619dc2d781570ed108fe08480a302f2076c33880bb00ba19ec20687cd047e16d409d8738847f02ec08480a302f2076c338805d0fde0a9405d8109014605e40ed867100ba1fb420687cd0b2a1fbc33d87390df61cfc040867b002a19dc3b4839d08d242840b586f10dba17f411f42a58b62168a0edc6410c66076a0bcc0bb01020174084867b002a07b40f58677054a0cd43b285250ace18ec33885ab0b5e12040e28a790dc205e47fa8f191fba406481c9031077a273a0bcc0810cee1b840f481eb05d605e2292c335054a04240e485cb0ce10cd615280a301760424209839f066a072433884b78b622092209c67b03d207b433b838502ca1d8a19ac05d021219ec22a839d0e721f32152c0a3021602ec02e81090cf607a40f68195081a1f341528671066a34d439c8413073a15f41c24413866a005420943358cf6005433b8763150e05c2152c10900ba028c0858195081a1f340ed80bb0cf618bc0d3813b027a1ce2085c05d03da07ac08541db80ba07b40f58197033a10341f140a382120a940e380a303b619c2174c42726150b7604081eb0b7a28c4740827d1dfd076e00a930b084e0674317816a82f3297c52d8743148d028e084805d08961f342b08595038e0a94084805d08961f3422780bb0cf60054008873927ee0b74051812f03b5028e1528011089602ec084805d0f9a4fdc0e38715089e10440408015019e03e407f8133085e10dc029889701460ba40bc8845112647b449d87771592508c50142dd802a16ac0b542a58212113405d82a5039e19c42dc818b0ff62a5a152c10900ba112c3e680bb02fa113c226810903d2079c12f82a50ce216e454b42a5889e19ec00a80ed0e7204f40ca81970c5e109c0b840ed802a04ec0ca819709820cd205dc10903da079c02a872f01761cb407682dd0b6e1a6c33883ef054a30ac28e844f096d14760e4805d002a07a40f681eb07c60e140ce83358c5e05c216ec0bb0ef20b740be8334896f04240f381eb054249921f7c08129d10cd605d872d02120b742dd867103da017407681e70e5e0154040801503d207ac0e48c2b0fa604b419a91130d3a06e422786b707c613242f1819c866b020400a87d3039219dc0f481eb0d4a562c37c86ad0d5601e423484ab01a60cd431c815f010200543e98f15010207ac0f480790b7a192c1f783f383d607a4175433583d607a403c8677002a0204240817108660b8c19a95152546299c1988a7b052e07c42698a36866b07ac0f4807900ba3c8c77d8f1f1e4a1f4419a42dd81761cb40f681e711310a963bc80ba82eb020400a94ac81db02ec084840d080206540cd8635269d02ee0f681e70e5e017408480110f9a10342008195033618d46bb8670810305d405d801101da02040f681e70e8a189407682a502ea02ec0408055021206de00a86710b5a15cc0b540ed82ea02ec0408055021200540088677036e18dc2d686710a4a1484293808701d9070e2af93070b2506de0ba80bb01020154084801502d605bc0e4818f112206dc8779390836f020402a8175017600540b5816f11221d5c0e490a10cee120c281808f0a4a190a0bac081021223bc0ba8a72817702042dd805d021200440f681eb017618dc0ac86710a4a148429381b7018e065431286b708020b720dbc1ab010204242dd80bb0c6e19c4290852503ce07ac33b86b7035214741504175952206dc1ff82a4817705f404085bb021207b40f381c302ea1cbc09d82a50175070e04085bb021204f40e18671054b0724318819683871484292808100ba1894396953a82eb02042dd81090022054c0d581b702ea19c20dbc05d002a07b40f581c9152205c421383e282eb020402a860e81db1f6435b40bb8c4a19c2040c2a5010200440768a1f04ba02ec07680110102287c25b81c3060a017400a8175038e07140db8469124e06bc28f87d502dd0f061e083f314d9147e33d867702ca1d8c3a04175802202040768a1f0176014c2ca805d002a05ac0b485a90afa15e48b5925105c610440ce86eb02a207a40f681e706361c540518175120621145848a0323da18b40df40ed838612dc040801511ca03b40b4882509a30e7c3fd41c38176020400a801109a216bc2d480870a3e070c3fd451f81022092268c4b70176195c33380810cf6005433b8483054a42840b5816f0a121b3c3b18846854b02ec04082a4896f02048ef41d9a0f6067205dc6770102042405d81c911e902ee040810903b22a2c54880bb0ce1076604081090cee076454888f483b30204084867703b218dc47a4399889e115c1f142dda34e113c1f141d980ba042433d80150cee05c41718763285a1ccc5a34081821219ec00a867711de148c0408b470ce21d8c0e481d91521020608488ef00ba19ec00a86770b2a)) (q (ReplayFast.packedGroup 6 0x12ac24381e903d63ef47978fe9208a414c153809709aa44fa076c07f0cb2020402e867b03d2079c0f586770eda1fbc36e95a726ca11f405dc5290d6d02e626a89408147020433b8159038e055c0e2807f0cb2017433d81e903d60b44051876d10e61fba051c1eb038e07140f482d102fa079c8898081002a19dc0ac919302ae01fc02e8d25031a01f40518ef31dde3bd477587d10b4a2b3c2978a6a814707ac0e2815702b205f40f481e72226071c168805d1a4a063403e951d0102005433b9193002207b496680b9012e3ef47cf8e391f663cfc210801f02fe0ebc234935506a606ac7dc8153026a15b42a8908280fb07b40f580a3017202ec06c9509054e01f41af8e43047a284206cca5f0b16291a05dc1e703d639bc7f486191f0902e604080150cee464c03f85a50b7a227c297852b14be293c52a8a67095613643a3903e8147020400a8677232601fc0f580a30b4a16f4297852b095629941af8f231e060aa453340a383da079c70d8f2f1dba3c2c11e835f142101fe05d817d021201fc051867107de07240d39512814719dc05d85bb0b72061a03fc677017604240f481e70216444c03f8a850ce101fe085807f017203642cd80bb002a00440e4817101da372c0a9407f8172036404080150cee464c03f80bb01460174084867b03d207b40f585510b6a050c338813d07de07242c09513032e05c41d9810b0b7e18cc213931702621b84532876307c6034c1fe814d022a310c35c411583d202ec0f3911301b201fc08a927d0ef20b7a08ac081002a19dc05c919300fe54544408f1c81b302e405d8109002a03642da8671039205c41d082e3027a544a06cc0b90cf6152c03f80bb0146020402e8109002a07a40f381eb0cee063c2dc867107de0724429817107420b8c54390632a2625dc225844f022a0a8406c813b0dc2444c06987350782105476f82df24f9063e33b80bb0212063c227845708ba147433885bb030d063e05d80a3021219ec0f481e7222620942dd83af0ce21cec0e480ec831b020402e81e903d619dc0e481c7140d05d6040805d0cee1b7436c8d2510a5036605d80a30cf60ebc09d873a817302ec05181090cf600540f481e70cee16bc338863b0c5e06740cb8a8b0216372c09d80b902ea1cec06c91130b1e144c3534175821202ec2d786710c5e18ec22440d9821202ec2d786710c5e18ec0ce810b1516065c6e595f68173042405d85af0ce218bc31d805d033a47ac085807f010202e448680d28173042405d85af0ce20fbc03f862f0c7601740ce91eb010219dc31c86e10b1a0d8c05c8a8b032e04ec0858dcb014619ec0f4814d2a3604f48d382dd0e760ebc1e08ef106be3cca05cc109017616bcaff407f8176020402e8109002a01fc2d786710c7618bc90280fe80ff02ec0408109002a004433b9193017216e433881cd02ea03fc03f82f70fa6322c429859b1a9603b483181a902a60ff462180cc817302ec05181090cf603640d780550b7619c430d9513039a05d40ce86c10c6602e40d183ae8173005404080ff0172033c33d86770e7e1db45418d4b0d7a0f94202818d0fee06dc0c7812f13ea2adc54d878d10a106be06c80bb0102042433d8677037a1da43b183a11972071467488350c6606546a58671035e061408a41bd810200540de81d7039603fa0ebc1bd085e322a0dec0bb19160e844488a8681b3075c06c81bc83af2a2c05d80810212005407f80fb039a1b0454b8670837b042c0408429107e146a06cc0d91516020433b80bb0cf607146748853106a1d8c36086d10d49036605d8081021200542dd867103b6073407f84290a361b4406c418f81022b3c4fc8a691432063c51b41b793fa2ba45388a3b143a063e0eb81bd084a0e441739058831b02045658ab315ca04be2cc847281b30204b0540bb821200440f681e7017601540c780d90d3a04bc0ed8a92825f00540f381e90176015406c818f0216097c008869f010e04240db85ad031a04bc338863b2a3506de06c80bb0d3e06dc00a818f085605aa0dbc18f0216005400881e703d202ec02a80d904be021c097805d03da07ac1f1871b21c1042e02e81ed03d60e6206cc0bb02120364338877d002a02ec08480d90ce216b40c7805505c605ba06cc18f0176015406c82e3261503660c780bb0102017408480150392036407f91eb031a05aa06cc0bb0392004400a81b70116063c085808104760364472884d01a61de470e423b836e11f20edc08100ba005433b81cd01f203fc21491eb0a3618cc90941b781761a6c08485b70ce2063c02e81ed03d606dc17483e2836f028c1fe86b4831f063c0ce810910be137c05d418f836e063c00880bb021218d43dd8670836f042405d8055036e0fbc0ca81a78146042483181ab099226fa0c6c62f061d053604081e71dba0cc476c8ed709a6293a085c0bb00aa042438a810b0b6619c43c385810ac9042e38a80bb00aa00440f681e727e102e60f381eb081202e4ac140bb814619ec00a801103da079c05d810b031e053439a815127e20e740b441798c5e4fba0a6c0bb0216063c68b81a6822b020400a812d23fe03fa085c10b017606ac051805d021219ec00a801103da079c0ce81151a4a190421c86710afa474c0b7859b08d24fc42d8814d13ca13420a6c10b033a017408a8d250872190408486710afa02ec2cd81ab08d2) (ReplayFast.packedGroup 6 0x435228ac011238d144e008907c8a1b004463344df80222292268c011107912fe0088b1e896f00448ee448180221daa00cc011003111f6008867e88e7004493187070c9e1f6c376960b10420b1c16282b522ce4efc28a876a88a7097404244498552134c2044423ac02229a210c7cf01a510562df94688827026c3ed86ed2c16208426582a3240e21e44648a5712ba1292192c09b0552134c20488791192295c86281c1094a0ecc13b84b10b7e1adc3d286f90649103626982a9218a21e4204c90f2909101613e962a87e7026c1d591b10996159c8d043ef89a610f21f2c23d09a60aa42b685cc8783204cb1443af8ace1732157c929055d08ee11d9628872f0044622439183f2362a1b1d25b0926159c65e927e868f582c82e91a1065a4ffa19ad05d252e2082198c70521850c6e27e94f68627349407f430f8e06430a186c03b0552134c16e822085d309dc1d9923906410b8e82f90c7054608e441093770f9e1dbc3a542e18b0e03b216fc4d305bb32cc43542498b7e0922157d1fd02150a960be8c96852f018419e96430e621be4a6190c919c6457212ac48729fd06e625881b88493159c9c3423fa0ce58a211dc2392b1508c601b89e283db46ec0f891bc83d720843ae905c83d31a4cab4936b26d22cfc124899883cf00448c341dda48e22da0edc69306da11a49e9920e83af1c2c47f41bd849e124cac541b984ee377a0dbc4cb27f106beac595a126ed069eb2195668347007440b418f8aa243720c6c4db055a17320c3c12304b602120bac03b0ada2dc486e88df090e419c6f182392c510566008864e829b004441d412b805a2552093c24504820d1c6b7955f26fe1c7c8c240d7805a0d1406b411584622e2c942410b807641d48338def1bce087a084c037290103b6381804f2b86191a06cc7111bfd035eaa78bd326fd03561a5825481a741942698d2881770044236883c81470e0c9e140818b46582c3b7874880ff00444d9407dac0e0c8a02fcce72361017629095f280b7048c0218247010901562c38548802b0ef485c401180fe1bdc008807f0cee14c40f481e70d4a1a84180805504be049406e807f0a5a049a008c0a300fa017c03f850d010201740f481ed03d6077441a80790b4a00442298529091e12542558363002a3c54069805b038e25ec4b5896f131e25944c3935f05c218a421183971236447c8b083e50fae0f8c1da897480b7020402d8a4f14160c3472f84d51cc9016e04081e903d6035c4d28a1900b638e41538e42802b01fc02f81eb0022114c24a81e7037203b446182fb08aa434c15040118102028c0f581e9106a01e403e85a500be035406c81eb03d201e402e8015002207b40f386770176021c3508e1b1c7239247218e7100aa0a9c1de825f0216292205dc0bb00fd03b603f801500221134227956522f901f603f865900ba1fbc21c807c81b307a40f380d500a6017c03f86b72a56015412f845700ba042400881ed03ce1ad439787cd0e5a054206ac05f00fe035405d884c81ab017c03f86bf014607ac0f48081106a01e406a81c700fa29ba06ac1eb03d201e403f8659010201740f681e70fde169470d8e391c5639247218e71077a0a9c524927d0e362912051c05f00fe1964040805d002a07a40f586770db21b749ff843700fa071416882f5014605bc3aa8518814701fc32c805d2c82146203ec05f00ba005453b816a80bf05f403f86f700fa01fc06a86670a52017c06c819d097e028a06cc1e903ce19dc08591130d4903560f5807d0102079c25580a3033a065c08581a91529028e05181eb03d203b403c807f00be01f432c808100ba04242f785892932169406a807f0cee14c48ef805501b103b603f808103ce07ac67488350a5a1802051c05f00fa01fc32c808100ba042433b86d90dba10dc3f68589014620d429684ab0bde4812051c0810cee1b6402e86dd086e01fc32c87ed0eaa416c399405f80fa01fc32c808100ba005433b81710742017c297811500fe14bc2948531002a580c1d0865900ba19ec0f481ed03ce19dc05191130d3e113cabe83848147020400a8677232612ac0f581e900f2034c0a6807f0cb201740518297217659042d240a38102034c00a8011133625ac5118a1913ce287436186230f1e217496a405f80fa00540b883a1010219dc8c9807f0cb201740f481e700be028c39f8a8710a605d494a844f01fe169488980ed1dba3c7c14b92a280bf020400a8677232601fc0f481e703d61bf4299911301f24c5c069812b07e6282c4b78a671496017c70b412b83d207ac98b807f010221ca051c07d002a05c41d0807f010219dc32c805d0146045636c96410e65028e03e801502e20e841ac807f010219dc8c9865900ba07a40f681e703d62a0c03c80a307021fbc2d280ed1dde386c76e8f311e3e3bfc7858035052e0ef410f92a310da444c0dc90a502160c4c0fe8a3281db020433b80d301b31b0435240a383d607a40408a8300f201fc32c805d05c62a1c94a9063089e169409580d31e5d01f603f808100ba00540f481eb0cee06ec0e28157038e05648c9817d01461bf40768d2502ea01e42d2807d01b23ef47978fe9208a0a9c53340d983d607a403c82eb01b101f60f581e900f2020400a8677232601fc02e85290956045421083af0d3e4d5403e8eef1f663efc7da89cd1f710456040807f0a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1822483c487120d27563bc864916ca1d920f9c4d5054e07ca4dfc1ff03f6442a4d9c70f07e907ce2ff946903e623248338b408e831d0445249af8ae239120fbc8e7111e237c83380012c5207dc8dd49ab90724042239c6850e0e14946bc8472934f135483a89a71353121c6d949a78d0611c4ac585a30dda0eb43c3920722ce51e23f0c4691a721f8c410471b8e1e1494410905d0fc2459c969871b0b45269615684d520ea419c487891f1b6e42f24d1c68525ed266e2438b23129a132c2b38d450d3648b24c7c68120a1263626d82ad0811262601192e924b6367431b81250a0d061e387802302fa010461d818712f1261e2358023008b011400c497b86be4e4c86d4975847a517a4b7c6811e4123d62358a1a919f3c3c45fc46b12f522c63409020903b562c40e85a2907311ac46740b38bce02ca1fac037107102ce1fa80b31ec90fd605985ed034250d45d583f5112102cea1b80b2817f144c05f91aa871f00cc1c747af8ada4372231c567214103c60df848d117e216a059c0b31d1602cc078846d012625944ae80b31aa2118c01d81a10996427c2b680b311e9118e23180b3034213c47b0446381663a2c23180b3034217b44ae88b1026a024c265896f0f5e3b524b7c01b003a15e47b080451c4d22c64ba8f548f5f0a9c01b866b29e21b7a231c0b301e31ac47a340b38f5e11b40d09435108217b435884b108c600ec078878d138e22c44b780b3026a39143988ff092df1a041fa8eb2816700ec13e8093001a46ac41680b2916311b43c684cb1c7e08f40e281970c2a25c444bc047030242840b4856711270d6453f44638f5e06842788eab0f5e068427886b1108211b43c680f11fd63f4c80a8e4d026a0aa401987c081e317b40d0846d13ba0f7c078846287eb11b41fa81e69073136c88888a48f5f1ac441c81350f5e225c4ae8f05112625740d084cb054e11b428f8ff51c8a15b411e85cc912f20e409a895d1f85019e03388b09073068426586b110721ebc2368e9f12ca225c04b8e7c92cb147c4e34897807611b484f856d112d20e60d086b10f5e20e4049886981223be241cc4cb004200ec84f856d107200843fa846d0a963c6241cc021099600ec84f856d08da21a23ddc571138d1ebe3d781350d62259441c8e7d1d5600dc027857900361eea41cd43512ca11b413e896f107225ee3408a1b1e2d25d69cd8cf692df12c47878c6b12d7147c726496588da3be474f8fd3012213bc28f883a8dbf025c01b82a70dbd1ebe2ca87af12ba3c147f58ea51c8a13bc13e823d2c5a3fc23d7c95d1f861ac62f6943507c232540ce86b1038e1eba4aec5ed08da27748dc83df003205840ce4725812e1c9249cd26308d2308c6e4493388da144a493c691285d246e26d89cf2b8a363a486c3b31b75240e23689b691ff1c1c23e48fd91d627fa47ac46d0a963daa477ce8d09de3a42475d0cf220e15b46d645bb855216ec335418f890e063a467c70f0d0e11f2452c86f10fe2752450ce510317125c0c58c96913f1bdc28443af89960a8c1d7489b89960a8c2e64899899616fcb1248978a963ad2449c46d0a952246340902891031a0481a48739fba4e847ed48698a963f7242eca2b1e29215611e8a5890a700ec26d911d1c7521460f081f5282521363408fda8c4b1a2c31242e386be0b8a423c2f104e11e3e01980371c2917563c78a050ba921163408e54907f1a04759483d8d023c5a41dce3f1fb21d5c77c483980421fd2412c0331c2d207e01485788ff7008475547f78d0a1a0c82247f584fa504a3f7c0331c991f6643f93df03ea43123ebc0370f77504c0fa898a8f4b00dc4c5478f89da1784897478d807e009400c4777902a27fa1fad12f0d0a1a0c1fa47738d02410a3b5c681202d1d8e1af88748ebf011403f475d8d023caa3abc23d1b32528a3aac0211d5d1d2e0108e9e8e930b1c1384745812a00846914743855a1f723a0d08b28d11cee8348a568e6b00a42894733855a34421cac84b072a4d522e5c09b0b92134c154803b094a17fc2e588c88e5f0aa4269809b00761cba398c23d08091cbe83285cd116a07d46eb472da4760e54ab0472385824174410929324651c7e15187dc8e371e1c8a083a9064519de1de8676872b159c1ca471793461bf637686b48da31c1c8a946cf8b92348a23ac47524fd1b0e02482b7212d1b0669181b7236119de018801f0ced1afe0db927e8d5b0d0419046ab9bbe14bc13b82a30bed19fe383847d002e498c1cd8dd308d20db49e8467b877a19de04d92f319f619aa327d3c318ee111a325d09f2246348a323c4d320ca448ca34407d8e1e01341bb807d1935190e02682bf257249cc5af40818996121c0404641849e536a31dc8cf28d118a696f8dc88c4b419c83a87db0076431c9c183590546449463a86e08c37092448f4619862e2204444872318c5183e2698449119251a2300c70b2c120c9a2fec56724fd172e83381f527bd16f637f81588b770ecc42a402b805215ca008c011005501d600880748b67004443445ad802226322d2c0111b41166e0088bf88b2b0044ad7458d80221d7a2c5c011195d04de00881368b0300445e845798022563a2b9c011211115c600888388a97004447e45378022456a297c01126a114ae008934a84cb004413245258022438a28fc0110e2d147600889328a3700448f445198022) (q (ReplayFast.packedGroup 6 0x1354587905f28d2039425a835d10c109ee13d91d50ba21f962c4901884f740ac80981878e0e1a14235847c826f01dc09a827d016640748ea8a2b0ba2159c80f88532021041e41887e481e301dc05980f11d3e1e441818037192a3ab47578135046221bc0c386271c1503c603b80b301e204d4083813704f50c0e1f0846f0bd60c0c8ea4137992a1e441518091042204dc3138e51047a040c3f8914710191fc62358a1b1121189e012817d00824b9c177825d1a0601bc0a5427b9fae478442641079faa04d41088137203903c601b80770166507c437827b0fe21e4464a818705e600dc04886810546507c437888d12f6201c87a82111076207426a92e5164a417c07180e50b320d74083862701e120ee23585711436395240ed019202e11cc08882d88fe302cc03b827b283e223443780370122201c3b98fd325ca2c942b3848723aa3f5c2b687a19fba1e8471f883b047a18923d0cde3217e229a3b9c68708d60e5c0f3854b10e63f5a13dd41f10de024401b8fd50f2232540c382a31c9e15c480881e104724b9a0c3c23d282e1e4209bc5eb14561eda03bc0b300ee04dc0c341f383520a9c00084d503e616fc13d8936830f007c0108003000208447828fed1c8a3a940d489871fd613540c38fc3138607cc2df819b04f7065c1d98a24830f0f843c8893720c60a8c2df81bb228904de03b8137003e008473e81871c2904de059807704f604dc8dc8359054e00040ff8df684f70f7400f874b030e38fa09bc01f004200041ee8fd5054e46e41ac87891356417c437886b0fe621ec488827b203e04dc89a81871c9d14e634587db124636ea24fcc2b2612434a210d4c9298612c43718ca6864b37cc89594c8860755644ea42e584fa17fa14bc69108f9070602784b680ef0a5c18180b305ca070403b41b989aa02643768683054e481c43c88c90371070637681c10fb61c6c33e41c188e21bb40e083e10f223254401949d05460b1440e84870dca14e4b0584210dda026426a913f134e06ec464819d0b7e1e74856849e83833c14376809909aa0c944d3887911923f0c15381b984d206e40e0432589aa1efca6186b304ee12c49988fc280ef02cc181829705ca01dc783891d084101de14b832500ed1c6e3df864929ba4cdc5ec86b280ef02cc181829705ca1bb403b83e10f223254a4e82c5103a3fac6b4848f092219c42ec81ad03351b9603087bf185e1aca29cc5230a06179431f926880ef02cc181829705ca1bb41088feb08d6056429c82a700ee4a3c83f86e480ef132c03b86e507b210d438d827729da17fa38dc6ed0d6a1e840ce40778dda2084297879b00ed14e648e8fcc85cb0b9478244218d023c32172c2e508e2023c21085390d0a0e5c7f745398a7240142f591d501861c6a29cc03704220ab43b987b70a721fc4803870d23aa159c4e7895101a51fc64d28879119218ac4ff827709621adc0fa86e32c4d1ede1f0879129f632523b9c5bf0bd649b44f290068a733f242f591d501863f32210c7731fe2152c34284d5013200dc10882ad08122944464880700f249b41f085bf0a72108488c4773813213543b982a70f6e40344fd856d116a173443d81f504d11ede397856d1fe91dce3b98fcb0eba1c6a3b9c211055a19f426a875d00f23f3c2b68ce1188216fc061475d8f7e1c041f087910f6e1eb408887f0818737cc06194dc8e371a0480542e585ca19f63408ff2877f1b8c6da42e58e020b92192c70705cb05647f541118e02044214bc0b307be46e44a783dd0e1e084414b8303077e46e48a483df129e0f7438d867d0eba0f744a791b907be1c6c1df877312de1a1419282e492df2b6c1ee87730ada1a043978f2c8ee71a04780467d87ba253c8dc83df0e360c0c1df883912dd0efe05983df2372253c1ee870f04220efc14bc5250dda0a5c33e83751b7656c46a285e52b6a4b4c9df43bf877e13548dc83590f120fa41ee894f23720f7c426871b8e1e1efc14b84d122990efe05983dd129e46e41ef821110720efc09b86ed052e19f41ba8dbb1a8a56c49b28bbf1bbd19f641c889d0e350a5e38782970f7e10cc3d643bf9072084403c808f0ee60dd42a582970cfa0a9c1df8a508ee70d643c4822d0f7e19f41f483bf89b21dca181c0b3060611bc2f591d50ace45241df8fc72ab20f844ead55d00310efe78480370e1a11bc3c482a70ba23fe478485251ffe4a9c1df847a860702cc78880b306063fb24c7c68513a922769ae81ae8edf562c11c85cc8dcb1bb49b282d129860bd422e88f9229e562a334c5210a050efe45a913110f6244413d43038cd202cc181901c84f7136ca39862b1b6a30b4366841904f631cc44e83be860702cc8dc835907ba0f7c3728683026e3f546fc886f10da441c48a876f06061f6c6dd88212c161794376935d25a61a923b7c42f08662082181d0230d060d64108856d14ba465c3a7874d0996121c3e7876f0db21b8435395b506051b963c483590dca4cec4c746e58076136c15690bd26ea21bc435856d0fe6244450180971b6a30b443886cd18e648843724a03967e3f9a334c0b31fda02cc1ef933b107219a24ffc4d9236d27f628d88b08c97134c32549f986a611a24fac0b31e2126e642589b926a9063642b818d10de159c845854f0b7e49b24f3d0fb111e25ea1c8c80720ce0d7c1c8962893cb269446449dd8ace) (ReplayFast.packedGroup 6 0x2cc03b81f305c6104c313877300364c6c1848021000607fc206896f1d611dce010818b1d59189e03b81f30ae200844ea441383161d2a171c1f3003e25440f9802100ee062c752894f069220fa0f9c077016607cc3138413006608f4171901d1fae1fc48098047038a1cec75787ab204e1a0481480610f7e1bb42b08563112d0b8e11e8033026a1dcc3fb82e3013620544f242e38d020b8c75681a900520734501902085c708f43d5901f0d060b8a3fbc135047a00cc4fa809b102a21bcb1493df10a61a043fb846b00563acc28d8eb08fef405480c87f71d56405c38387db035200a44d348538066026c40a887f10de08f413e8853119e09aa4fac23d00664044235802b1d5a10144fe901e8ee704d40198fd50ee63f4c4fa8e9f035200a40e686811fb6280e03085610ac6131ca9f867093eb08f401980952c5e279640b881b10de22ec4d5c2a3218e0d64ae6477380563a7c04a8815111a1dca4d3c7790c921d942b3835902be3622209ce511c7e393c09a809b134e393401d88070722395c34284130892394a4d3c46b0d0e1a040f38e5490cf0604850462783e601dc0598951006608f44d3862710ce3f0c33e87bf00c215842b18047038a1cec75287ab1fe21bb444bc2ed2b0a1aca39dc1c520c6225c1d982a30e760872433c23d129e46e41ef832906920d6434090c71fb6219c431820304fa07148318eb28c4f08f401989ab1f863fac235802b1d4a10143138ff09357253c1a486811072405a4d3cfed129e0d2445849519c8a253c1a48844912f06a40e681c519d222540cb84cb0236176444b867080eb071403a49238e4e23fe67190e908d1098e1018263087d22860f38fda8ec31644645452f896214ba0f9c07700a61d840f98eaf035222844a841f380ee15c43b0901303e623fc4d3809d038a57dc1ac833712de409a3b0c9ab11fe01dc0f989a7013604d449180770ae21d844eac18b1d551d864d588ff00ee07cc4d3827d013a04d43c686790ae207144b786092bee1d841ac868118b6405c1d992c0935701dc0f989ab03163a924d5c1f300ee15c47f588ff134e02740e295f706b20cdc4b78ff0934f3f5c7e189a7012a3a7c0c5c1a9031625464a8899a934f15c47e98135124526962b38359131525be012931b0ae207140be860912de57da4cdc02503524fca4c5c4d305523322491c03b102a21bc0e28923233657da4c3c17d214125be37d86ed065a164cad887db1a8a0dbc918871b00ba4fc247fc077004a4c6c3c681f3016623fc80e8fd51fda04d417191350352062c08b80c712a3131c0e6c5e5039a065a171c03b012609f49808815100e24c4437887f1c76407c17186ed20463514ad884cb0546481a491c1c51bc6241c30448ff8ae202cc80848cf8616087a439c5bf29b9217680a88f5205d214e13e8851902a362c43287c10426080a0f9c077007e07ca41dc0b311611fd68dc894f073a0dcc86b45bb902616ea12ac23904a91e8600d85731c991cbe2a88d928c4f146c33e4297857611a20f9c0250e1e05f461d897904b60474042417584b658c2078c09901223ab203bc0b300ee03c40f98297003e38544c38f110036001410888031df2146433a8627130e3c3c2828f1303522c342a8817508263c62313cf0f1e223c54175808f00f20c4214bc1f301e207de0108e7c83e703c40f989bf004207dc40185051fad07de74f83031d5d07ce14b80f1003e02cc0fb89c71c9e07cc4018e3e83ef03c44df80f10042189c40180b301e20a5c03b81f70042189c7ea8fdd09aa06a400d800500060004108817d161a434c2a8832921ca159c453860906b206ec18a8871110e07ec31282ea8c4f3a7c3c88627192907de010801b000a02cc0fb8b710aa21cbc0d48b0c8e5f3a7c756879109aa0a8c999429781e226fc078802104323f4c4018eaa8433006c26f41ed8e0e0a5a078c077016603c40f68f1104321e8478991d50ace1e84789872f10b91e8601d809b026a4c04403868111ce3c5c03087bf0aa22dc42a08f190b7e1a148da84491e290fa6154831189a6294210cc0f1119d07b60f680f11df2200c0788077192a0c0c7898135117e3c3c3c882a31cfa02540f086272c3107b64fa80f180ee02cc3c480f10f4220ec0f682a709aa1fd41f4835d04320c441458941137a363a10cc03707561b7c4de90a283db03c43d080b300ee20ec0f680290a0a137c80941ed854e025c01b81350462504c335886f111a09dc0f683b30432362c1ac885110a63934011817d27ba229c49b8d1727ed214e2358687130e23fc72b4851806e08f44c5483b907604d4282901c90770a9c04b8261006e084440a886f298e408c383868502b211f4808881d03c2407c11c899b2b15207623886bd09b601e40478a508a0b06a401485048f4303c440180b300ee03c440e802903521e842828fd68f4300a404c8037026a08c440b880710de22ec26f8fd325ca2c944fd8567090e1e8240ec8031fa914168ea851502c633c213dcdf30a0a018209bc1bb29d903c6078807701661e2409b8ead04f613541f4835f1d6a1fd4abb8eae8feb0a9c04b813510a109ee059807701e204dc756827b1d5e1744755427b854e04d4118941310de22340f68eab030e3ad210cc1f10616086209bc0f1054e025c01b80770f121fd413e8135026e17dc43c887f21ea419c84594c704f6))) (q (ReplayFast.packedGroup 6 0x3b1c2958ec2958f01547d341c188d60702562c0551fad2b0e5608ac301360144184805508d61a0481494e1205a0ef422f902b096e3abc13e826b10f221fc43e890f106225144028f132882409c3e887990b7e32e48d593cf20ed201686c875b1ac2409c25890990dda10746ef88050d6525be04d896e9587084455d4137812a00c440081371a452b062b88abf80aa394255ec1c511a52aee02a8fa71fae2ae6a4e839b16e60af486c8468956f40ac688902c902700dc40994c6956704d44ff4a8b8ace2ab2542c0371515282e1af91da86c71724343836293ff00dca638a8510252626adc826a92c311ac0f388ce8c4321fc446862112951ff67c7831b1f51161e01b945f0ffa362a2c2c3592bed13ee2df8d9289d311a415e92b8895f27fc01b908b14c1124e303860b27e506f644790fb28ae58a2046d25b09264ba40de93c3049e111c0af89890119116e0be802527e1016eabc805b08d1015650589610b0e015485084af0d2a4a0422d955509f616e46cd8670895f015402585850b0e11ac0e285132142322c1d08385089e10bc21380ff112a12bc274813295630aa44ea4aaf838a1432556d0a119160e8494d83849557026c04a8ea29553026c04a8e94954f37a47c94aa58136025474f437188ba0b4a19fc24106e20cfa19ec33d06452a8e7ea84ef1fb12a86235804b109d2a7e00d8018953b3a2c04a8f62951341749ff960a93ab026c1de894b20d622ca4b0c59b00a921967d487d11f5d1faea4c8a892325094612895888aeb48dc35a405d8d66102c150405580aa17a432d85751a261524276855900b915d62ba805481b3024404b8e94818747542f580c280ab219434380d900aa574c4ea4621854625822bac575142d123e270848f24690b86a4c959f0fd5051e2f48d3080ab051c277805505c23d8a0a3c4df0c42051a170c2e10c4317a43104a9ba87a3d3a54bc04f0af12a562f4884a8d47453c35142e180aa1a1c17088b095270ef43924a919d5a00847b14a8b854e099a542c35f15092a1e79c80211d2d2a1600d800500022dec13b941a950744ec71f4a819c66007474b4a7d9c7e007c7a34a7b9ea6007c7224a799bc23ce253bce7d003a38520fbc1f71da929c670a801f1da929be537801f00423812537ce11003a39d2536ce59003a3ada535ce57003a3ad2534c29d14cf4e1434b852d28ed2996002800106be07ec10091e32c51298e0108eb494c321bc43f944c94bf368c3d24a5b903236a252ac34b04191b5623586d4949f025473a4a4b8abe30aa524c4d9055a0b74a3d4a478cfa3d4a1e3c83d1da908b61b28371078e11a4203822c87870bec119433f850611a419f83c326fd291604a8099013639e24c8c4690572264251dc09901363be251bd5d7041d28ce2bf8f6c940f281c1558567273a1f724f2c3bd12fd015602a95d313c928c63768ddf0d660a6c3e649e580aa035c4f24a25805a33f22e8c02d254901562e8805490e300dc43849258d0a2492511c7052bd1141e3ed8506918b1134462462198ba18823a5c74b1e8d19fe344867e8c070fe430143c797c20f1a242c5b10909212632b88488b0b1c242c2407b8d0a01ea0ebc69303ad016e011805a943f11bc53045b388de16ca479c52311e51bbe37795ce93330bd44cc46e98a4e1ba250ec6932ad1286e385957280ef07bc03b4775805a443a283c68b2bd503b64678f3880ab1dd45058507093627542c3939b0d0e468427c8a2901da174ca9e80548c831a1c320457f8d0240da283c49b0afe0144237801919f2051e34385872342555428394010392065c0a380548f471a1c8ca457f8f4615fc2ad8a19909a3d1a3d1c0510d0e126c23785871bfe46849cb955501da1e8a508c76719fe10bc5a14a0789b2281c58b963e8eeb1dd4505c7111d35281e99f926b0eb5280e7b38f6b13fb0aac3ee47758eea27924fac2a3214a258244bcf672c7e3daa3bac5870eea1a54076928108b655540278261093611bc44b87a3a58e50042838055039243cc0b584b706fa04f461781990f4632b41f149e5893621944eace9b0e12161c343955518b2013ca00850700aa0724879816b074204f41c28427033121962c3868718b24e6c43249a789b258fa4b7d26d28e6136415594f292a353bc072494f8f0e45041268c349273212c467c6811f55156e2e9855a912f161c9dd88659b3613e241dc4cb15851fde3ad916f0c551f668b7865c8a730a8c1d985388f77159c9aa47a1854619aa39dcea504ca3912224c4b12b6501d6b018074858716fc1ef8cb88317201c40a90670fb103ae342844880ef1e840c5830311221eec16187a100ee062c07587f70f220a8c09a873a8f771e840c5830311220b0c3d08077031603ac3fb81350d02405c72a846b00561eec019854b1d6640d404a839085871e8441d40eb8f220b0c1f080eb12711fde0c587a107ba19f2075c025007e09740c487f1010a125c24a80eb032a06740d6935a8fe3009412e93a28f43062c03b879105860f8498287bf12721d741a693068ee7134c999473b8d02395440d8803012a3aca313c6850811062e03b818b082711bc206c5eb24160b8e28981472355098e11e82a909a617320f9c01f047a04d440d881510ca21bc43f888d218e098c0fe830b04d5062e03b80b303e6000400f818b138e1e8471f8e4f03f61cea0c5c0770316) (q (ReplayFast.packedGroup 6 0x3d9479c8e8b1c4e024c2f888170e162bbca80413982d604e2284c8d3185105ae6a88f6482732bac09c850902d611b426185ac8a1348740b5c16b01663ce20b5c9c715a62bea09cc04d0af2006c569847115f60684a1a85ed0a4214240e48637032e04e40b54afb9ea63db45498ed495ef0d644ec4aeb88da144c575809300523a2a579caef198e3daa575c46d0a2600a45754aef9eca15b47b54aeb95d600d47134aeb95d211b4289801b0996427c2b390a102720604a9a91aa95d3011c0e280ff0fa620d48ff86610cce120a572c52d09ba20d2571c0490a292b862df8add8b1258f2457c4d328d223248338e13162e22ba103d5e7040e2db46234adb8d12583248dc37b167e4f841d98adb1c26246c2e48ee287eb0fd47714adb9d9e3d0c56cc5c912fd039e34b80e720c5015e26d82a9006a284c45288bb0fe611dc02b8c2c95af136c1558cc695ab00e401d8ece95a700e401a8e10958b0ef43e8863a95733dfc4e48f7c94f336ac11b4663803a198a4fbc2a32b2d27ae0498e8e930325c4897496190fe0ef4136880f054642946d59596929f15b499f49478f9e32c2457c2a920bd22ae3bc960890cb00ec26d82ad198d21763888a1312321cce26d87329057136c52e47ff89b636d23fec3db193d122e2458c9e8f4734e44f544e3940a138a245c4c3267a0a4c24586b886d3132cb12433d86d20cf2360d10120d22d0234dc359125917c600e85f08cdf47fc41a45f1812616ea241c971140a12aa121c7110b1219bc2a7417784fa44ca034c04f07e601dc55d81350ae211ac34d80691cae40e401985c90d0e017c04a8abe80d315c455d813507e61a6c03b846b0d0e090c360823d00661a04b14886f10da20ac8678231102a429404a91bb06561cf43a3919f24fe165c2b384832326121c2488ce500d217c49ab81768e8f12dc75b473d896e39f2360c3f306be01dc1088abb026a0c242b88e590d820c6c7298a8b28611b0609a878f1c2a026411f424380ee2aec09a846b048600cc11f84b71549090e1af81350ae2396471f85c90136204c55891b31c2a090c729469b8002000c00f823f1cad0fce02781b71f5a0c242b88e3307e6098453c8687157604d402a869b1f5e27dc35d8ee906361ff436088650d023eac39e90cf0e8d1cf6a4e8917128e1e64a4f83b30f6a09d41518c230d9a1b241a6878309961b8c39e86a10fa613143594747951649fa360cabb026a1a1c2b88a791c66015434d89f70d7600ac77446bb813200c402fc05f1a450fce0db8f8f013615c47198a790d0e2aec09a805508d61aec7d789f7077a0fcc0188ee90e6a3a5c13e921504d60d6443f8c8b219e17f235dc1b70d371a1c4b0467791ce49fa297ccb9038a27b456241b7957226040db805108d61a0429784b7157604d400f869b00a244dc84c849b0612015423586770a4a1bb4a2087131e3639f430983bd0b9209f41508cd10f9642b233bc0510d0e11ac33b80311d6e14943e082a303d6483a34dcfdf2882172451d8ef900621b02297c0510d0e2aec09a846b0a362284a208f170a5e12dc759452f806209f43e08c6b054614ba0dbc98100a21a1c55d813508d611c434081b71fb240c442e90330cee3c540e284b70b920ef404d81350ae23ac4561827d0546485413587ff10fe1d1c867927e836f260455d868700a21a0409a846b036e3f7481a94e1207219dc4558f190aa2071425b90d929c240e42e483bd026a15c475a8ac304fa0a8c15b82c9242a3344a36846906b212c426592ef186a1a7c91a41b793022aec00f86810f4622bc0db9037157606dc0288687026a126c2b8805508d612dc75b827d15923c6c86c81c515860a8c15b82c908d21f2c0d591ab032a16fc4f685ef0c0e18141fe85ff25de1aec265869b22bd06de09a83bd036d22be09a85711fb63f7c2e48daf1df20144343849b00aa11ac25b90d9038a2b0c15b82c908d21f2c0d591ab032a27b42f7860719591e8e55d86870d0204d42b8846b1142014423584b729c23acc564883d273643640e2894f15861e8c15b88af16ae176465c4acf96ae11a4565c1ab03292b2615580310f812afe25b8eb4930315c472b8981157e2b0667c8e52957f1a1c55d857108d61a0472a948b1cb21724a6b8e15156f2adc3ee49818ae2395c0288abb026a38fc3408e5529c239641de85c9036e394c84c86ed083a436423487cb0d6a260435941b78b921f4461381b70c752aee02a81e51ec92ade1518b72872300c44f1423f94ca0e420f2c23f00aa2adc18d8f131576126c2b8823f0d0e2adc55f86d500aa11ac027913722123abc0818acb00ee0844184902b0e260d7c0f284870c26168cac582870f06097a55bcabb0d0e08fc2b88ab715822afc11e8acb00aa409c004807704220c2402a902d20563c4c1af962910da2ab448a944a958308fc55d8ac1159e01543438ac8959f0154019801f20560d7c1c88095020a3aba55bc68700aa15c455b8acb80aa2b26235868129be40a255bce51047a409c03b84d9055a215c4358911156d2b1e688902a8c271bb43098dde958b17bc3058194957708fc1308aba847f015411f8f649587234cb19423f958a026c5618055158207045648009158e01dc11e8681205a3abc81483bd04fa16f4135902b047e21e2564c01f01362b1c11e80330d02201c833962927be214c02a846b1d8a) (ReplayFast.packedGroup 6 0x1c1c76a80390d0a198c3db82d90b7e10dc1c0950f21cd198e15180a321b20af471384690cc654e47454059813200e4269830902d63d942e48d8524da348c2b388c920ea419c23b87f91e721c6485e885703760d6402c92cf1c4d1fe601c936b12ba0a8c0dd87f8903b3d8c2698057280a3ce401d881d07c21e440e28cb90dae16fc61190e706de276240ecf6309a6207402b94051e7200ec7b18f6d0b92439c2b38986903b3d8c2698057280a3ce401d8f6d0b92439c2b38e270e5a3a2c02b94051e7200ec645835902091cb604a801d1a45139632f86570bdd12ee7b2805708da0d8425d851f1daa136c01c813508da389c3968f39055a1a1426890c329221392396ced509b600e409a847126d60a8c9d884e58c363a2a25dc46d0a3e12ea0c2c1850afa428225dc36100ae011c23684bb09ca071427a868509a2430c5689491242e05fc0c08895140a19c44b49467184512ee255921d0976485c41a461b8122198a2abc6890c850d8618480570aae3d940b58aef1ed61ac47b184d307c21e4415184411e7201341b08ed50072320497280d30b7e006c3e787b30cf200622abc30900ae3d940b58f6b1eda0fbc7b1840d0aae3ce2206c03b0819155e7b58f6507de3d8c238861b007200d476a8e27057e07141b092430aae49cc1ea811d2a81186e0268f6b1eca0fbc7b1847111d624bc4a783590aae3b5426d89f715e5155e63f84f511a5151631785ef0cbe164a20cc4d30d9d103609a88fc87eb284c3a088bb0c35015e02b8f6685c324b49aa815f0a8909260238589155e470a02bc0571e8d081ea3d936d0e6504e638185572455015e103840d00ae04e43c4809b09a614d476a8039055617ac8758567139e421c85a906501a610642fa88b510c25042103c47100ae126c206808f0136134c09c897300f22b5444b8711212a1cb41708249103a0aac5038c49040e3d02124c7111e860fd412488ae903b2b54770881d1d9d225e269889692e704e402b840d12e5225e7a98f6d1daa0ef444b8ae112fd25ce56d84d31ea63db476a83bd0282225a48dc395148d2386344847c90bb144c0e28047197246ac1ff83e3084e3412206c057027210342cd91491c4e00d484a8f6b1eda20741178f38903b134c15488af0492331a206c057027211bc2068f5309a63db442e881d1e7121761de8ab11c260d7c2df8add1ed5207623785131ea63db41de800f1ed61f4431d86278b7e153665c91ab05c60ffc1f186732b35143634483968813283c237847c85c711bc171854c8487136cb1f400f8b12003c8e140bf88de17a417191ab0a7a15240d68d2c80af3d8c2ca813908de389c05f80030036271c9c785790e6a3db48bc804d1daa3ce41218f530e22015a121c4db077a09b444b862710f102fe09c80bf04863dac56d8f3901663db442e8ed508de17a41719560817f389c01a846f1ea6102400580930bce2bec74585e9017e196a204c50d1e720aa40598f6d077a283c13688790812132c689450d809a11bc2f4853d12d207242c1850d0a9104e609c8f668c6f13541538a508c07238432743f587ea3d0a29fc9d308d104e609c8f6485870ef432741399e8e04e4301853f0c1e01042698f3900760b0c76a891b0c6d14fe7a381390c0614fc24d8f39055220740be81c521422694afb481d9daa20744b94415a116105465c453f8a7e028c09c453f8c0614fc7a98aef1ed63ce41af898a8a7f04e430184d30a7d1946012817d00824f0c127844706fa194404248e18766453229fc09b00823d4c0b58aef24ee11fc7b685bf0a7e1544030817d004a147c0a893f10cea4bc229fc09b24ee3db4020853f21ca2384473803910f6223c76a8cb907660f341ec8a570632092c15194be93670decafc47c5ac864bd2038c1c500e1183e1bb93c285af00e426d909e80e3010491492cf030a01c44f88592848f05f41c1936b143a091cabc95f7038a0b5a301c13900823d8c2ddc0250af104e67b38f471c4e04e424d860f1daa0aac3018f39103a1f1400289730b761c3c02b49739eca134c7a9933328da3dac2a58f6c8f8b389c79c860f1daa00d47b284d315fa2bfc31bcf390c6e2bbc4d946038272183c76a82ab08e2126c0478e27006a3d94269804d16023d4c0b5946d12e62b4c7b6801b003206a433a8a5113a2502c3018acd0f8a1efc9f493a6960301340eb8c9915e63db2569ced51c4e00d404d8391102e201c43f88d121ea25ba307ce27006a3d9404d84d3038a2b4c79c82a905863d4c57e9333138e3dac0d48685032e16fc30742c39e723d941618affa7c22cfc7b683b30b92384a161c09b09a618dc57782c3210d2bf61548f650136134c7a9816b2666201c0758f6a95a70714713803509a608bc0b5895d210e427c2df951b138d25762b388dd15dd04e609c8f628be31a14236847c882f1a2449a4139827225742f88009082e3db476a84db05562bcc0f48b3f1e720ecc3429473131a21e220bc5f1001204e4023846d038a08bc4ae8417099618dc9b4837b097e05a22f8c13912ba17c42ddcad31c4e3db476a84db012e0aac579870b03d23ce402b85ba95d71c141e3497395a63a2c7138ed50126136c15586628be304e423687350be1234e02381c52346322a31bcf391eda0aa457945f188da144c00d822f0be1105e02381c501fe20d417b82d307a210bc20b45f192e6)))) (q (q (ReplayFast.packedGroup 6 0x2602485d4d51121237634488dc91e315b448548dd91ba50dc03848dd80e247ec01285ed1556071465c82b710c34f2c5ab485d9ba611a2397ca151fe906de81281b71fed19368278abb201115161668335251114be1de8b288a131a0482443c38c9a32da0bcc09321fe2ca2038c22f00e102de02484b7005206a433a86790e4e23ec4e9836508d20adc1e190e880e31a24321817900e202dc2b743f3957640721b5cb011eb102de961807180e201240e2885d016e0b343478ca1083a437c28486eb0d86418c4f79384816f012442e85bf02f202dc27a83f306d63f5c80e89e920590fce1238b30816f1a24024846d0f1a21742df84b7038a05e48fd80b704664f2caee850905460adc23481ab032a0ecc7eb9027205a3abc0499495165a40aa119c0591ee105e6119857100562abc119857128821a54015845f038a217456181790b7e27b4151852f0bde0ecc330866f09960fcc2a2872f12823f2c4898fce8e5f3ffc48990008a8b3f444a090028a672cd47f843f3a882084429983f3203e408c48990248a673d9c7b589131ed908ce119878d11ba01c62a28070846708cc02488dd0a650dae397885c84670dac119886125fa3fc2430c2331fd608cc35e836b10c21a4c0e2936b279623c40d5819507f61004983867c86d708cc024836b096e19d45798ff1059a437c36181c510ba5774650906308d21bac1fe938495e701241b584b708da08cc7f5837d9fee3fd41f78fec86d708cc5798ff10092217412388d304660df41b5885d0b7e07143448aab05460adc23481ab032a0ecc59acfc31fee3fd47528b3381265252119c557046514ce25b8aae846714cc1198545838a0e0cafb4533846601c63c6846d038a01c2119c2330a8a14ca397c049096e19e40d480290d2607149e5936b07064bf483188f12c120fec3bc81528a8b1a4c0e293cb07064bf4a5b81ab032a0fec2009307083e01647b9453390ba16fc0248533096e11b42a28049096e19d409a81c52bba322c831835907660f8c1fd831918561cbc446453395e62174024824711a614cc27a8b318bde1984337453386fa0dac0e285bf0bae14cc1d9819503561b0c2344af3859a1a3c555c1c50a1121760e2885d19724f240ec4233809208cc46e84b70f1a2aba46ec6750c85054e0a98605274d13d6a018af2848f18c43e9423389ea08ca038c0710a8a1822119c1c50d7a1a2436190d92bba11a40d58195032e0ecc1fd83fd0466091c46e858f0bde1984a018607270a19ba119c5bf038a04d42a28c8b0c120d6418c90c1111a222484590cf10f615042a88c2b0a120a8c1198a571fa615b42698aab094908ce09a823289eb11b442e85bf0bae01240e2846d096e1e3427a86890d864364aee8469035606541d9853311a6322c2be84828a671a2402481c506b243042b390a1030225c433880ff106a580c29993a48adf407455d8fee82ef024c0bb417989e248d434a856f009205e2038c1c5009232e40cb83ff07c6109c9e48071003127a6815902713d23fba597c1170046021228ec46d0a392cb605d88909653024c6374b27926a1daa361c6890d851a8e35186a4816f1a3c27b82cd016e4aea591c0bb205108ce8128fd51d5a51fc7f640b7809203ec05b82329643334c35b4b1f833a372c0cb44f58cb213d49004b1da34a08824f5c09b13d519ce3398a10863b0f6c18e8673285d2c6e1ed8377273230d415e9496963300c43924b178e0a056203fc04300fd0afe15f8b428c83190492d94d523ee4f0a586d4e1078d2c2e47a8a469613322c2c48f74960b16fc4f44b0195763de2557c1c5155d2bfe7138e8b15fb00c430d4afb81221dda579c6310bdd27a61de809b13d12b162e486ba93d32b144f4949495df3dbc7a48f571db23dfc2b88a93006238a2570ccf719dd05e623681c510ba580c2eb81788cdf19bc67449f593ea203a0b0c46f22121c441ed876702c2418a56ec057016a01644fbc71114210b8e22689f6816b21847b3407395c602d40e29243155e01cc171867326252b56237899e95a711bc28f4ad18d120c3a558c46f0d120c3c1e342e398fe071417186312486047c2804a4f812a0e52430c05700b20c0c430805900f6015a507c46f0e69281e9dc827490c3283c02b8f531eda3dac50380571ea63dac02c846f038a293c2cd8735155e218479c4aaf9a6e490c545c527242d02d60e2846f0a2634dc9218527016a14042ef91aa949f01642378513006a00947134a1d8132293a507cf6300b2283c02b8709294d283e7b1805900ae02fc7a98f6d1ed6281e76a820711fa3ce24fbc45d06ce1f124f8c2a3198d276686c93c3088e0df415889a5a93a11a24c3c987088d262e3c88987a93a33b24b9d26107c24fec274495d8eba0f1a178c29309861184178925e91fb22bc158949d09d122be86c868925722e1c6144897a0be263c4a3886a90c30d7c54581dd83ba419242bc28708d120761ea87f986de11a202ccf6700b2015c7b28f530ff23d8c1ee8f6d07de20dc7b547f980ae01647a983dd1eda1fe476a803909b6207479c82ad29522bca40ec3dd1eda01340eb950d15e51fe602b80591ea61c661ed81c516861b5cae38c228cc71c14508439b873613a686c868909d112ee00e8e8e86c31a14352405986c20c2425d8f6502d63d8c269881d1daa01647b68ed50132015c64a879105e6) (q (ReplayFast.packedGroup 6 0x245c5634421826e10842a241b38ce206cc1e484908a8b04d427780510d2a394c7ec8b7316f20a8c07784cb15fa4bec75844918bae066a210c051057a108440f8e9e88430af47ef8e3f026a02443408d991fb6245c05d8fdd0fa233bc2658cf70d8e1b8ca2d42bd8d2a01445bc8b7305620af42778cf7293a12444248469049a1a9a09bc13708423faa27dc04d00311086a708137148d0e3634781e7002e01842a886ed21320e34a508b5d096216fc85743c38e021f0a1dfc4d90556025c21082770c564cbc43c84b1121e0efca5042cd8572005c42e41af849e06bc9e14137826e0f0c7b0413787863c3c1e1861b0d1213ec09b8097026a1b0c38082cd27aa093c32783b300c21efc6f987ad11ee34743c086a6859b1b0c27d82cd078604dc80885450e771bb48a8838d19c6530a2a2c545026a025c72680311b32202c43f9131119625bc80a46d1acaa2b32361c3c30ed5030e95e80c284974f5c4c0824b1ba2264227dc4fb0786186e286901289f704dc16683c31d561dac09a8097202201842a8861b1c9a111c32782a3076619746f984fb10fd186e13e8c6b159212c480a86ed29410b361e18f6107860b322abcc2b0b6a434a25ec4b118d50f0e5868137097a0f0c205c0550add0f0e09b83c3097a15c4028846b0aae12dc0188135012e09844e3800d105a3d8c30d80511ece3a2c3769099226e184c13b82a1081619068568d608c3704d415584d915fd155e2b88e26878704dc25e8571078653842358681205e40844db806887875384340805108d612dc09a846b1caa2b241e18ebe897b12f42ab80551ec9155e25e8055121512f625e864109de3d9c028881f055604d40d084cb15fd12f63208135012e01442ab801f00621a0430d84bd0cbe195c4568567295e46c230dd4d509de107c5648eb28aaf5354422454d820600c404b861b04d2037c13c956a826f04dc7f581371615151600f8e4c826f04dc7a38f61161a014402a86b106d615c43c2846b00a21ac488489c7026a1e441f082a31c4e3d8c7b380310132202c8988daf09b216fc4a844bb897638a21e1d2bd00d104de09b83c30a8a11ac02884b71d3d151609b83c31fa514ce1a990e087870f0c235805122121ac423585451d590f0e4b98eaa80b705f49e0805a826f04dc1e1846b0d2a1a0445043c39fa604de1e18137026a404c55d86b1203904de09b85330ae2153445f869500a22de42658b7305461a0457e94d51ca9153634088f5204114ce1669010826f14cc09b45459a1e01a2299c6d100d104de34480211e1e01343c88c9507c20b0415e8d4f202a14cc26c81371c9914ce012817d2782340c0a543c38d12015468a8fd285cb169456e4179804205e215bc0211d6d003e0388059001e2b8a056c0211d4901c602c850d0aae01c402c80ad016b01547f540ad8a8a02d402c80710d861a2415b846f00924364aee854d08d216fc05684b703562aac0ca82a3076614ca056c46f00a6111c1518ff10e763f0c26982e480e302b402c9245056e126c03840ad8a8a016405683c30c4f01547e943c3856e02b4313805900aa1dac80d901520322c1442540ad815a3f6434482b709a63f7c7ee81c52bba07642df83c3154a1294464890f1a220a8c2238aaa815b189c3408689056e01642378049096e166c55582a3015a40dc20f903512961e762699556815b166c571801b0d02026c42585bf0f3a0ef44a5894110fe21f426584d310622514758879704fa20d458180ac8f3b3964819803507291d362698d108c4f151405a80590b4301547b042c9816a3dca15bc0590a1a0adc7f685450aae0adc7ea805908de012425b82c88787012402c846f096d0b2615b805900aa01f431390252046407c75683bd078614ba0cac1c50329075e23781d70cf90ade05f8058845b11bc0ebc70311c101f605a8f6e80e71a3c1cb407180aa01ca02cc05900e21a542b8857300522aac16482b7038a4f2c567405980e2168402c81d700fa01c20ebc07103ae016203ec68f00f9075e02481d70e1e1a24361822d11f50c96a6a884c859b53543b54235803e394202cc325046a01641668890864b01647b24235846a0164119889111a601c211ac059046627b4448405980b208d452382cd80921a3c16690df197e01c40e280f706021d345ae423580b2291c03888d313d9016603880592512012434782cd0f39016602c88dd00e2404411a8fd31ec21dacaef80490d86374c5ab832508d108d603880591ec208d43b5405980e20164aef80490d86374c5ab8469038a2b2a192c7070f8e1ec42df813500c24c1c2a884030a82450c192405980e2012402c82cd0d1e4a243ceccbf038a437c07b8301163e1d3641086ed088e1e7435a92db0d65016602c874d00e208d4426474d8e9a016403889ed01361a243618681083e40d4269856d08fe16fc43049ed80e208d63df870100921a2436189e9046e08d4164824d16ae4f646f949e98f7e1c04a908b57229926063e396208e9b1d3402c88dd00e222c4469c7bf2bbe01243618dd313f24c1a3a6c05911ba04d403888b120461c0403087bf0d121b0c2b6855116e2237c4738929111e0c541ac88610bca234a18ac3150e9a0ca4a1f4861838a218465c4913803e393a02cc05900921a3c16690df00e21b0c41086ed088e1f8c23487c70d6a0a7c55545e180c215842b184830bc2) (ReplayFast.packedGroup 6 0x23f47eb88fd007a00e402e8fd501763f744e2881701223a7c90e8899267912761f08df2892300e42b68a5d0102501a160c0911d41041e3c882c10cfe1d7202ec83d093a11bc01e810709aa1a0424882610a1a40dc1de804d028212dc81a8eb3134e077c81784b10dda377c84c805c899f1e1c2d1449d907a127426744d7809a1e12267c03d0072124404b92410a8e22ec08384d50d02224415e89fb205e0eac2df887f206a133c6dd87db076652cc52b44a989523acc81a890d02f1041e08388b0864b026426a86ce820f0c941e385e9267a12442f386811caa3acc254827d10fe041c32d44918d021242192c3c70d0212742488097064a00f42a384cf859240da254d0370a5e3aca24ec1351121124647e8fda864b1a04a1a84b1007a0c94a1b8491026a40a2248c039248212444808eb2892311b473589c5257a39ca192c6b10649123e35b8ddf113d122601c84db0556259c315445f9fde27ec7fa443f9bbe1acc14f9366882311b4347847c85930ef40fe42bd807204d404b880721ea490448c88bb09b60aac392882b0d9a492407241b388da205c78b92111e26271478c419f88da40dc8169211138a40e206fc1eb046d00f606f803d1ec106661de8097152619ac40782c9054642943478a7881bf00f406f8f52826f44dc30940dfa19a15c402a803d033204dc277836b026a33e421f8411033e000c25d801d01be1884743419f806204d40288695158a3a3c0d98f48826f066402a803d026e04d476d836b1f02117c7c182bd1e960ef4b1f84cb19dd04de0cc8055007a04dc028869511fa067c1b5843f082212247488f7b003a2b12208ced108223b62244c489097600742e489e51d0d1226a318aee887f38a47118411943a037c31041b381220ef44fa866a833f4e6c5704199807a04dc7b640df8b92422c86786bf094902be2df8031001a20b440390f502062bf406f849d037602bc0cf819880cb00a49fb94f5185500f601e8feb007a3c3c032846f036600f409b841120363f4c1de90110ed61c0c9aa87e50a4a269c80a41fd90fe223418b81fd04d51046032846f007a2b443b54065807a0934032412d805212dc0d4812d126e544c2f786610c0e37c2096d3c907c60ff422b89b080cb06cc01e88fd00ca04b4808809905863f4a032c03d036604dc47e8411025a404c3408e4d003e00c42e480990722205c4038d23260621fc47388d11052133c26b919f0946165c2fc855511da23a446088d9091212e4081852f00ca365c2ce44218f9e582a208d0411cb63f8400f8031012e0e6e1de832b902a479c446957485430b0422341b3836601fc0d9846d045b130c2d6921c83b7013440f41b3807a06cc0ed822d049b04d480941db807a1daa0d9c46d133e06ca0dbc09718a106ce096803d03660ef40db8179006239320dbce0d009a09320d9c03d1d5600f47e9846d0d120244096803d026e1dac72694df0e46366480c9015122e1f44457839b05460a443e58dc10d9104b601e8137203500f601e8f05219a00f409681b3026e01542b78051135e3fdc7f68ea50cfa172413e845f21b23fd44fe8ff12132107437684690f961acc258909310663582096c1b3026e00f4028881f04c213bc2ca848f00a21a540968e451d4a3fc413e81030556117c3f5872f16962cf4a0591ae836700f4782803d1f8606cc20581b7036600f47f685c919f2117c7f88ab71fe906ce01e8fc3091e014434a8b7316f20ac427681b2836f00f409b8ff6807b06dc01e80551e2500f60db803d09223c42086c09b1cfd00f621081b703b600f4028881e807b165424784ef026a29bc0968e7d077a09840288695042209f4547852f02f205dc1ac887f10fa0cac197920f2b3a4834418894528160a8420893cf086e10d498c94b5179e309459b92ff10b647b401e810d1145076e0db81371e3506de02a81db036e15ba1f9c6ed24610936018801f012e10fa0dbc421026e076c12681b7012e014409a83f3003e00c421fcd9912c10fce0ed857109d106de2358681206640dc29581b6849b076c2b8842100aa09341f983bd28e621fc04b81351b3213a2126c1370842076c2b880550c9a04d4028846b09d22b243a341db884204dc0ed84ef00aa12a41268135204d09361de859509de025c21f8359241e0a8c136824d10fd12a62779032887f0ef404b8319111a09366cc8e5283b715140ed845f077a51cc43c890f0556025c34a80552056525468885bf09964e6c4a984a883b715141de947310fa429443c890f10fe165424782ab09de025c13080510d2a04d421f83191b3242ac195832f06b2483c61a959d241a502c126949b08224f3c21b857f1caa1de437f81da8aff395c3e886c9021e2d522a2c055205a165409a82ab012e39646cc8ac910fe245c75b862b0986487413b84cb290d108621085451df21a5423583c729be01a47884545857a3be2210c4210ae2014434a8055026e15bc09a85450c36007c2bf8ac51faa33e480f457f88d606dc268857e8c372b0471f4545884201542b781350ae204dc274801f0a8a518c47e8fd48a8b1a542358fdf036e1a04a6f903689d3393c248c45f00d1108602a813709de16542108491204d06ce9cd81b309d1124602a859500a21a547eb8b7316f203bc24892fb1d5d124634a805116f2132c02a89630b2a3944018902d0122040c07187f308be))) (q (ReplayFast.packedGroup 6 0x2b462f81131fde00f408981071fda01740968ff7139a028c7fa412d80b6044c056812d0e76291a096c113025a3f0c0838fed1fe20efc33e412d8226041c02e8043007a1e147f8812d01460df2096c05b0226200c056411380ba044c62f803d00ba016c0838113033e11bc01080030002010c0eb812d0f0a07ec758412d8042010c3a5812d04f507ee1ca883e83af008434091e11d65067e2378043096e2a42089c10700b60014001805d008600f4089819f205a075c3c282c31fad075e0cf81d72039067e01080050006000402181fb09aa08ac12585c9094a2334852878527860d648b880a3033d092e0218eb70f0a3f7c0d4864f076624dca8985ef0c0a1992115c1fb03af1354238808f03ad07ee0028003008640940fd878505863f520fdc471011e407c26d81d7840207fc0fd824f27862f8c223822b17dd044e01e805d00b6041c0eb82b102261f6c383868f0086092c25b42b1807a017402d81070226075c150c73b035d075e01e805d00b6041c089880303ad044e01080430eaa0a84758868f02263ad438392bd0fb6092a089ca9109aa0084002800102250a860108a9109aa001400081131d6a262c3a583bf107d044e2b6868121ca044c759427b800a000c327874a833f3f5cb128fdc825b0ef43a3405b80ba016c096819f107a287c328419f825a016c558412d80b601740218f051e2604d40cf87851df204b478d83bd278a3c4451d864e825b010c789812d1e221e1477c81350d020e3478b419f807a017402d8f051e263c540838f11033e3c6c111c3ef01463c620cfcf111e2604d40cf8ef914760f1c3df87012786028c301419f930e2572096d4d5078d016e096805d00b6067a0edc3cd1b75067e347802502fa10749e089910356052c1a9867c80b7017456a805d00b604d4096868f083a4f04012817d132206ac0a58353112104b602e89d903ad016e0cf805b143e04b402e419f820e017401e805b05421a3c01c8043033e1a040ed901d1fae40a426a90a3075619ec25885bf04f640b20edc0430d1e0a840cf85470d0200e440b88d1117621fc029822309aa27ec15c8b251a462c3c97285990a2e16fc2e0848d117a235425c809d0562076a15ccfdd206a428c1d5867b096216fc13d90388447067c34090210446408c158c24f0ef24dda111c039102e22ec2a3892f0921076e2548fda80b7016c0ebc65100b9016e344803d00ba041c02d8547111a0094021824f2786111c1ac82b106320ecc64f817d1011016e078949d00b5067e04b80991fa904b62d281ae820f4f1402ec05d14e2017400d95e100ba007c4e38107033e429c09686810e763952096c9c7009a04b20cfc03d00ba007c0838e4f09aa271c0d4801b08e2023c02684fb13a21a040ff8e55160628e456682930f7e04b2083c1db138d017602e8f0500ba075c083803d033e135404c849b00ba3fbc1118ff7139a17247fa84a511a22064026941d26d604b47e182a30cba3a92111ce450d1e00f426a849b148e01843df81e70e761bb43598ea52b7a26543068103015625f2083c03d033e017408380990072246c7f84107807a01740cf849b1fe23fbc5238689020e3fdc1be85c90dfe0e0c3bc93e319c1041e1df81071f85067e0cf805d03ad067e02e822305721a3c7f694d50a3a104420e86ed033e436423487cb0d6a1acc0d583fd0336178c3758a888573017433e422380ba00f401c8fed1fe23fbc23684db0cfa53549088ff71fea15b466382a3055622bc7e141eb917624c424841b38ada0b5a0cfc2b903d64dba061c36d27da11a202ec03d00ba067c0d98e150d1200d40618f1308de287c1878f1514760e52061c0c31e3604d42e484091e2a1bb4111809b0735088e77c822306d22e7a204c5c909a6348c47e8a3a81871a24695849b0e2a11c43c480c30f7e01840f381071e26154477c8a3b026a0e34403880b2106023c78a9075119615a42b584d308ee1b448fc408192520202061c46f143e030a111cef90f0a005c11143c38dda1c6a0efc0951cf906ce0cf805d03662a5478841b3833e017438a803d03be3c447898e1508da04d401a81b3012608b473e422389a23c620efc19f11fa3be20cfc05d007a067c4dc805d033e1c0c01e81df0812287c286901f204a0ef412181412045077e02e819f0e0611bc204954d1fa9067e02e803d09d2098404b819f093613542768dc31ca2371c0268223205a04b41de8eaf03be2ca413e84b5096621e443f9075121e20c48458db3123e201425285992629088e02690d90d12126c3808061077e15842b19027083a1bb484c873b08d2528437286a516ba0f0c1a980ab266e088c82e44ed89aa00e409a82bd24820eac45d85c913f613b45928487206640e43bc85a289db00e409a84d5075616fc85184b1012e09ee6f994c90766524a0cfc4e900ba00f40cf813504f640b480e8e51017643641de804d2056207c1218eaf204e09f4297841d21321bb443f846910621f2c320427b833e04d413d805c833f13a404b803d007201740cf827b06560ef4816427ba9aa40720cfc0392482239c04b871506560ecc1de827b033e4092274c4e9026a23f47eb44e9807a00e402e871511fa3634274809909aa2c9497288071016348c2cc861d20ea232c8db85170bea3f5c6c8868914ba17244848fdd1fbe595449d877911421efc3b88b0689d3) (q (ReplayFast.packedGroup 6 0x3d4c7b593ad02e50a862398adc849f00e40cc84d505423da41278f6a854304d40cc84d500c600e456e824b21ce159c89283590132135401c908f2829092e2df963a8333018c0598f6282e7026426a8063007215b44fd88b5226232541ee87911d120a8c2e680e30472040c9738e2482cf092c56e406381463d940018f3902e6000c1618167026a05cc1848add014611b429281990e26075c0314213812e02647a4417381463d9456e82d700063ce40b38135059a11b456e82a10a4a3a2c048806392ca0ac2006c35901220074006882702062bf44008213037605cc03142cd82ce028c7b18add1eca0b3416bc6ed193e0a4c6ef86b5080248da166c135013213541848f6d139a361403f90b31ed6159c4e38551114e0dbc22d42cb9d1e12eca0f42b18072151c43782b10996582c82e875105464e549bb42b1900e1bb43459209090e481c2d182a30ea22082127c35f0e41059e001824f05620b0c7a9816715b90b0e56e8f391e8e06e47b142b1849e20dc523424f8562000c1278add08da028c02d81990a4a1c4c7b58add0dda3d940f582b990323ce47a38e8b054e486417491008563093c150cadd03f60a8c13d828b04723dac56e80a300063d940f590fb27063ce2145c4f30dda4ddcac585b714e62814a3a896884f744bc5068a88849f028c7b28f6b1ec627347b6424b83723d3a11dcf5f139a3d7211bd5c71a7107de55c8f4881471684051846f0e1a07da051c2e5014507ee82e882109e64a743f641998dda130c21f933c81472b740cc80a31ec5076e68990b728ca13cc29e867083333dac0f480511ea607ec3818add03b63d1c02a849b0dda08ac2588ddf0d660a440cc422b80722c3c23288c9090e419c11d422393ce22ea0fdc19f15b907de2928adc83d3000c79c41db80aa076c56e8f6083b7000c2d2846f03b61c3429241db835e1a0c2d98a471e723db44e48f6a80bb135438883f480a306bc56e400380a201740014051807a2b740288f60827f04fc1774113919243d4616405180062c6c028869508d6000c1bb9399022648320ebc0972a0506fe04d8394807b000c56d803c835f1c440cfc46f0a4906663e686550cc2140c544412d82461a5a089d3cf05de12fc190403d807a000c6b3889080874cec448403d8226010c001803d025a07a478c412d9e2204b478a800306ee10749b787c5078d04b600183ef19323c6a01ec00303d2010c0898003007a04b40cc8377083a4dbc34087c5206906661bb841d26de1f1451989cd116104b60218113007a000c0cf812d203e2734819412d86ee013426d882b116a359cacb89110546344451941138006044c23684171121044e001811308da105c41e41138006032c001811300bb01341bb841d21b20172089c0430006044c0cc812d033f359c440412d8ada1a2423684db105622d48988911011a24d4426411380060f3c8408d2f168658e417983651349041e2b680e480bb426402e40e580722b5a046c09700720aac65180e301ca1b34639862d084a47bc0df40438086000c6b3883c8087010c0018d670ed5016e44e83348087010c028846b007a000c84c852500b60b2c1bb90d900bb11a41e286ac8087010c809800303d2010c01e808d00ba000c08386810226359c8214113a022172493688c9121e359c7f1875b208d041e6b38508811b010c809805d008600f4001808d0e160de43b3408d8d02405480d808d01bf19e4508408d8d1202342e4804d06ee359c11b871f208d023649a903c80bb010c344800308da2c9a021c00300ba010c046803d00062c6c06f902d204e40748158fd71ca21d6c018891712321fcc845881912dd037e001803d00862c6c028846b01be041c08985c9025a06666b3841e825b1f7415193988227359c51941079ace22c206fd031204640e47ee84d90b920aac2ff827d157d030e19888b0815b1c144484073926a224202ec70b1209010e0018b1b0006014434a939906ee43649cd940b1a0e285c5ad403d9932000e0218f530006010c76a4003809a010c02e8073015a000c01e8f6d08de2b743478f631e8e13541de84b708fa030c25883f300b5030e14582a300b502b601e804300062b74051cd1309e617a429e84e280e700f402180a28007010c02e803d15ba3db40b58f6500e6000c0568f6309aa27342e48f6b094a4dac468941d054620644a58f46815b00f4021805d00e6006c0018f6d15ba028c7a383bd0c9e271c9cf81a9098637c2051c4d715b901ce01c8add08e20134039407f80720c92039cf6d0f0a06647a3405d807a010c56e807300863d9401e804315ba01743ed87070dda1494410898122a20b3202ec05d1ec62b7403f92671e8e135409a80391ed615b458a90e509621bb41c685510d6606bc3e38065138d01fe7b184d5013204d401c8add0d1e278c40b887f111a22ec4fd8f6b24ce3d1c1d585bf03b636ec1d983d914ae0c64151835926de030a02ed4d500722b740b58f651ed2068435885ed09963d1c04b89031ed615b439090e5213e0d642a893c326de32744e3405b8d1e037a021c043015a3c12021c0ad00b6017401e81f718be01fc78880050006010c78980a31e36088c78a878505863be2051c1f7020e028c15041078f1201fc78881f70042010c238808f1e2a134c39e81a913a21a0441e86e70f7e2b3203fc07f03ed02b602d805d0226) (ReplayFast.packedGroup 6 0xe3682e863d10410e2e24380678206019c6d94347806e0d1a1bbc02106ed0e0e3e78b1286d70dac89c93de86fb41a42974377826a0ef4049832a86db0744afb433d83d20d1419e820f06420dcc669436b8b924182160ca4505823bf21b4c01d0b0d0d962e4909286a70ef42e48f3710fa075a1a3c03b10490cf61a283d105010c96105825313610c3e13b823922150b9e02a87e485af1bfc49242cd80aa0daa165c66715c90ade15b8f6c85732aa4553428183d23432086c0970219095e01f8b2e80d307bc03441e583de0792127c6ff067908ee237884e846f008c24942318c86000a10cc02927ed084e56e8f7283e7016479e400f801e000a038c071000507a612b8a54807b07bc01e405980b2000a0e1c6070af217ba0c3c02110a505ae01a81f282cf16a40e1413f80aa3c3a084c7030a49041609a856d13ce19da051c1350781018e3198ade80b73b5402d80a31ec9016e0f480631ec20424082805b094e02cc7b38f63077e3d1a084c109027e15c4109413f80b6042403181050cc604fc0b382231eae04d411d8e8f10ea0d7ca6c8f7c82cf00dc7bd8f5b026a08ec47780910eee16f47c2413f80b6041408486630ae2084c04c80371ece0ab426c813f0b921b3c3ee81350b7a3d7209fc5711ebe38bc09a8afd04763a4a084c13f02123d8c2b889c7009e207a084c05b020a059c0b58f6d1e8e00dc04b82a7287a19aca0987a5102a202c6ab8d551eb60edc1dd82e710fe44c40848571071638945eb88830a9a0a020b5c00300b6041409f816700f204d47ab9509009e15c440f8e251d12040c0278f5b1ebe1a1c2de8f5d0fd61f445a595a3256d059e5118f46827f041402d81670ae205ac0c3813e82d729ec7b68f47077a05aa09fc099006e205c468813f0b9249b47a6943d1eb504fe7a88f87027e3d7a0c3c57108d600dc09a8f5f1c4a3d14a848f5b009e12dc2e484d9059a3a220b5cf6d1ece2b647a34167861259141278a231e9a3d442e48742820b016c48e818700b605ac277846b02ce3d5c2b88135020a532c7be4105806e0d7c082835f006e0b2ca0a416b830e016c051857102d6084e11d89c682d705ac118888d10de026401b821308d6134410c416b842605aa10cc2370b923d7c4bd8f8a84271c1436a418788d6016c28d805b030e13bc7a48f7f14463d5c09a82192879061e10c84ef0426016c01b81870b7a3544118886f1ea608dc2e48f51298e3e2a11bc68d009e017a0c3c68d08d624d209fc4d9054e026401b87250462204c36f891724921b3202dc0631ec2016c0598f6300b6061c41c8571013200dc11b81c1027e271c40b88d100061edc2df926d1ecd08ee235804f221108de02d8187038220e42b889c7013211ac01b813f136e3d4c3bb8f6a830f070402d823b0ae202644e3813f030e08da11dc83900b508de7b58f4710263d4a09fc135148d016e0318f6104763db42e48099006e016c09f82b90006118464f829305ae10a416c84570df215d435b413f800604d4523949d07b62d0c027827305e608dc16c8373027d016e01b823b1eda172402d81c101320ae6343804f0ae2271c02f405b9e8e08ec7b685c9026a016c52396451405016e09a8a472c8a070411d8f6d0b92026400186ed00b60ba426584a505722342174c6ed0d0e0d1a166c1030227044ca34423b9ec6018c7b082238d0e013c9cd8cf716f1018e05180631ec907de15181fa83af0a9c4a541678d0624d2031c0031e72018c0eb81f70446059c11d824f13f622dc48a856d15ba33842df8b4503723d12127cf5d14463d3a11dc3dd07c23d742b689fb116e01846f990cb0aa216fc29d416789aa00e409a823b00c21544872856d02cd08ee09a84d500720ba42df849c8447018c0eb81f715ba018c3ed88730fb633842b3864883ef07dc111823b0e0a093c1668a231ea10b3626a89cd0b921d047a7424f8cc608ea111c1f7049e0b3404c84d504462b72166cf5114463d7a150c5c90e81093e0fb809909aa2b7441b8f5f0447172425288c90ef241d44d485a283ef13540fb8f6b139a4ccc11182a71ea1088e09a8039044627ea0fbc4d503ee3db47a382a728d907de56e868b0dfe1de47b681350132135401c8d850b92159c252876921160a820ebc06303ae02cc0fb8f49049e288c7ab424f83ae02cc03181f71e921c0409a824f1efa0d7ca63844310de21b41d990cf122a23c2127c1d70166000c03181f71e920a9c3808add0d161f6c3bc898f0eca132c28341f7816607dc1ee8f5683ef02cc3808add007204d40fb8f7d0ada0d7c341941513ce50cc88390cf12622974478874f099609bc6a441f7826a02cc56e80390fb607dc7478a910122201c31282391346241c32441f78fb61a2c380938b24c21f843bd836f0ec9075e0318add049e0b340eb81f71efa3d5c7a48705142607aa0fbcadd0d0611b449a847d1e8a3d7437681eb21f620645a08da9047209dc395937683af07dc09a803903ae4cf490e85bf09960ba6b128f6a83af04d401c8add03ae0ba440b81eb15363e2a174cf6d1ed627243a542cd859a0ba43318f5685d32b74341846d126a3d4a172c28b04f50b367b1840d1ed5093e1278f6285874f6c9ee842285430d64a0a424f95ba163403141998792265a0b9d0cf220e36b2031c0a31eca07a40b980630166000c161417380c602cc0cc824f0542))))) (q (q (q (ReplayFast.packedGroup 6 0x3fac808901501420154016809b08de152c80c835f082604fc2828037095e10245bd80a71d551106050846f0a96117c050802d08823fb47f8809b08c9110605091d50ace11bc016848d01361194818851304220bac78a84d50881123680f902306be4dd42898f1088cb00ec53091072116191a22fc0a100aa3f4c050846f0a9608447e181d11fba47542b3844108260baa0e8cfd509a63f62050c47303a202847f74447805a185a0e8c5d103a1105e2348b570396418a1f4d58b229e4dda0e8c47303a22a84050821103a2119424d85711c8a00cc7e1809b005a270c782830f069605641f48ff10dda105c410960b0502108c21a84cb09ce418c7528613020609dc071908d0bed0fa67828e450066026c0168411088e3a920e8c47308ca02847e18feb07d200ec04d802d083a3fc42698a61220e422c83284a50ace16fc0e843e981423fac01d84651f86026c24d802d04223c140dc8ff100f2023c53083e9220e152c22f446588ca02840168473152e3fb223ecda726c64874957825309c204c2232c0a1005a119423989331fd911960508465042211cc7e18feb1fea3fb44e181e7014211cc782803b0b2a3a942b68e4502060684265847b227a30b2187d1d9061e083a239c02d187d119638395e50be23fb20efc04f29cd03c624d80f103bd083671f8a831fba00cc403835f1152419c10643f787ee3a7a22dc5730219111e14e8324887f10fc222c097012639f221fc8691d3d10ee0788f10841b0ca4876820c814357bc05043f795063f7477c835f0b0d0b0600e909e834700cc0d141e78dde487495792b3267905a60e2804702d10756500856482cf0aa426985fe821b043416040a1805a4a9405040ab826a1502050c1e901421c048e091c506aa09640b387bf00c2334c39b85610ac6075434c869d03ce528400b92db015603ea0b3c0a1238a094c8e083550e0207a43df8061053a334c39b93070ac6075434c869d03ce5284236801709920fdc32c816716ae27a43d6843902e110962b68a7e8143028420e80a10d0607a40168211084a10ec80980a103d200b410883f705460a04211907f086a10bc8b3843f026a36ec89285bf0ace23cc2a1958b2bee237c11c8347213510ee050841d01421a0c0f4802d0422109405081e9005a084421d83f7084641fc8b3843f8f0e4ddc2d182590a46126221dc1e9005a084438389b70fb6582c41084cb05460a0421187b3085e18c489292d30ace1dba212c46d08fa1bb420b88210502108c21a89b48847334cae582d0883b07a401683f30fc6334c105820f04a6575a20bc7e30f36334c35a4415a04606e478c43f78dda20841c6905d0fc6140c2908b2087e70eac410428183d200b4214828113322e2c10543ab83d200b416782bb19a628da0deca830ea6096497340a1814206f41d5802d202a404c1f9893320210fce09a82a9005a026c0e283f31c9a00cc1338a6107662054831801d1d550fce0168259235257da1d5c1bd1fa5074620b90a0837b02840de83ab007600b40e8902720560aa41af822110de21ac845887b07e624cc80e43f38552134c1f941d1807600b420e81d1205e0fdc81841d1826a00ec01694bd07660744269809b082a298220ec02d12650eae05081bd0d0a14dc1d5901d204e03ac26982a910f223241f9ca5728d20ecc6fd43ab8d0a14dc1f9901f013604d438391cb002e00ec0f4802d038a0eac1ac8c8b2bee05a42b3858f0afa394c20b85bf0bb246c42228671003a12c437b8eb1053a1ada1d5d41b04ee0a546698df716ae1f7c1c083aa87e704d43428537007600b415494bd0766074407584d3013621e44649469289a16fc43589472231074609a802d297a0ecc01d802d032a32e40e281a90b7e3ab404983f314c2239cb17854313ba393a0dec02d03a200ec7eb8fdd1fb23f6c09a835f037a1c8426989bb1fa9074638386852396005c29b803b1fae3f647ea813503a20d64645856720ca22dc0e290cb02d2329420bc1c51972065c1ec813b05010ee626380cc83a3134c09a803b03d200b4a0d829d19a62a940e8838102e257dc2b38a83213d0286050846d0a960ee47878fd3012e10721dcc46d0a9600b41dc841700763c5c7898f1907ef0d7c1fb856d037a1c74a15441788da152c04b82a7082e409c81584db06be1ea443883b3037626d220bc03b005a105c0de89c4882f04d40169031057a52f41d994eb0af2010453543b99df23f6426d84228143084403c808f082e02847e983b91e1e026c20ed013156640621dcc54b1e1e0a9c528831189b24052050c417011e1e2420e8311014208441758f151e261dcc78c40a1805a0a9c26a809b00760284813902b14c212bc1af908b0f5221c4a3483b91379028601682a709aa026c01d813526662a1481883b3057a2984257840921160284a348d5f1d690c4610880790a9618dc03c82eb06223c5220ec417011e107477c84d5084708447eb8fdd05d64cca20ec54b1df2084403c84d505d6294220bc08f2022105c2a58fd51e220a9c80f901d2046136c9994417842201e420b8f11054e294426d901e882f01e477e8fe509b628d45284411820610261538a6109b2564a1faca5f2ad90fce40c90fb012651320b9c17328290f3e1518df6878304f40b643bfa5ce082a1ddccd313810ede225834f05010eae151843a87370f54869818908d1) (q (ReplayFast.packedGroup 6 0x25c01681331fea3fac0558fed03723fc43fb841104ee0c94752414d8142003406d814d00aa079c78d8f0f041a3c641af80ab1e220c344ea8f1505460e3482e85030a421984518420d814200340f380551e1e3c6c0a682110156169478882eb1e2a252c102c0eb10f1079e050800d029a01541a3802d054e0c3c19481e726fa44046de887920320b9c05585a520ce243c342870920224054054895e83cf00b40a680a1001a025c02a8347026602ac0f390251cb240e40dc835f20662dec2088277064a3ada0f3c00d005a025c02a834713920ef472b9023082a4434818823908224d8c75a414d801a036c00680551fa602847ef8ef903d20d1c0998fdd040e3f641f482392c5221bc88380ab1faa08ac48f84b10ace366c5184133801a044e23787090299036e237802d0abe0d549aa815102ba0062055c5e90a7a25a42f485832b5a15240ec819d032e109c1e040a989aa0c42006c5d10019029e4ce8a8b1129027e0168512801b043404f800d1fae00b454b846d005a404c289803b1fde028481683bd04223c4c8788097139244043ba902b10f2419c34280a7131a409a053c46d014200b40f48525014e1c4c8ec820f0472334c10e87e92965029e3769239040a02a4669400d813e029c00694cf06aa11b401680ab061e144c78240ab86aa4bb401680a1126602aa053c113001a027c050802d12663c14187834b0b2a39140538ea5020615e40278feb0266082c06d8239044904ce13b820519a612240548ff0814f11f40534113813e165401680a1001a027c499801101571e3c09a843f015629dc78d880f10160ef4852887b131102ae09a8a85077a3adc53683f51cb100367e1800d013e0046008804f014d003604f802d0b2a0032054c28b20fd003609a8e3f00662a0c74f846d126610fc77c83f7100e0da40a680a91fa643442c884cb001902a6342898d05623f6204fc02d0152027c05491c1053a02a40558113238209dc8e282390142442c0998f1282273f5c055c0a906aa470413b83030156044c10691c50472442c0168f050ae6079c7f5420d8b92026c38a83bd026a334413588b910fe21f41af908b219e2514a34927f233e52d428786230aa217e42cb94511b9e45a2089c0a9238a08e418180ab238209dc04d8355299a07a405081131d52392c019962b0eea403c151882119a610b43f48976822702a41aa94cd238a08e418180ab238209dc8858135014229b404d8f1b1cb200cc08940ab9f860c0c05483510b9204d41aa94cd1d3e38fc55281a3041a239c055945086a302847ef43038152470413b80a11faa0c0c75e8ffd209e024c1de826b10f2419c8e28239238209dc1aa802d299a398c019962b2c52412c82686ff0ef20d4444285a3090241fa181cfd50152470413b835501425334181433d807600cc72d43039d5a3fb48128e4f01260ef409a8033003a479a055c55101550a663e686b485030d1497642538352547c49b4247805a0d3c14c820e81b7036c7f840a983d202a4976834f26c6094c234829d0142091c0d49385039623140cb86eb1339099e14e80db25d9091e3a98a66837b05fc9884113848e479a054c0a9021b00b419e40db8dda48e2054c02d01b602a47f58ea51fda15c422d85731c8a00cc0508ff71fde17242358fc3005a084478289c3020610440898ff109961a348e590d10e2502a606d802d015204342b99016821b00b408681bd0ae63aaa0dec02d037a15cc80941bd812600b409a81bd077a099c2e48f3710fa09ac13b820f06521862133c02d0ae640420dec0a1005a15cc80d410d805a15cc7e940a981b60284054903720523f6c80b8eb31e2e04d42b8943d003a3952054c10d01b602840de80a91d5a3abc75b83531cf902a60508211015240b480e90f11e26404c4a58037139215c443c902b1ca243d48688103099630b2054c13504ce0ef414085c91e6e233443e8365220209ac78780a90ae21e3c40742819e224044a1e8571003a393a133c13501423c6c80d82a713fe15c481c8e59289e2bf20dec0a1005a08447ea8fd71fa63a7c7ef8ef9026a15c42e480371c7e2a0c3968daf09963f6409fd07f03d2108c82e40db814200b401d80db206e3fcc8148fdb204217241de81351c26099c542902f054604fc78b40db8142036c7528ff71fda3fbc2e481bd03cf3f0c05081e7048f0ecc0eb41e79fda3fbc0508ff70b92384c7f883ab027d06f67e1803b04223c144e184d50bfe044c13b81030ea6391206dc03b014200b406d8ead1d5e3a7c75b8135077a52f41338a851d620a8c09f8e7c81b700ec05080db037904fe0f483f320ba1f3c26584eb0c76184c2df8cd3085a32e206dc13f01b60284099c1d7038a0edc14083e3133a225422784270a4e57dc09941d7848e32e206dc0931e363c4406d8f12827f028409f8135205a40740dc81d71392409c43c80eb205504fe15380cf014200b454283bd204a135457e813f1cb106f60508fd51fae3f7c09a81bd1df23f547eb80a11fbe172401d830303ce091e02381c5032a06b42f7862f0c12091a181c0a11fbe00ec65c81e787660edc1408f3705b60f8c45b8fdd070257320dec0cf037a01fa06dc1350b920ef406d8f372266233440780a906c9029e0f38011243a03a495740a18142179c05080d701420c0c053413f84b20efa053c0a11456117c22080a100aa) (ReplayFast.packedGroup 6 0x503423483ff034d03ee03b8261001a3adc13e8a330e0a0d540c08a09023e560c30940ad8d7a014c03b80cf0b9203ec1328117015a26145c086ed15d90606101832681f700ec0c0843d0996071441a8ce905461a0407d827d0b0a37da07dceb32bee0dfc1718d4a81a3004c021807701a203ec131903920660f9472c426384c20844131823d052e40c420f843d099620d4674933b0232290a14bc03b06d5098e72b83ef1ca503ee03b803b04c2084407d856d040a40cc1318e58840b10f4265883519d229340eb40fb9cae3ad4398903081a3010c03b8013001a034407d8a330e0a0b8c09d8349125a057c86940fb80ee011c07d8679096d03ee07d843d099633a416786ed0a4a2a244e9917f277d03ee340903505c603ea09dcc8b06e60cd415d853e81f7274c07d892c81a301dc00680d11d6e09f409d8a3281a300340238211030210f42658683038a20d467487d30cde441417b86670a621a84352825f22260e8c06841818d0201dc75a903504fa04ee1aa892c815b08dc1e985ee8027004caf688b08027010c0098b3f076601dc00680ad1c261724af68a32815b57b420f408382fa271a009c04300ee0034345808326d20dec59f804726220ecc1d38181002657b409d8a330b921bb44c1923924261fa46714083a6d209840238b3f07f601dc1bd9311074e0034af686ed040a48e2021c03b00ee40b480e80ad008640ac04190270552134c1868af7198d020e0218082849f0ffca06420394120b7a041c0770106224438282e32ace0c9c1a180fb86e60a5c19a408380ee2244171892d06e60cd467182bb0e2d010e03b870b0086409c15484d311221de4342889706b21802021c04301f6099401188910dda4cd499b825b01060d24ab7814a81f71a2c385800d0422224437685251af2093c99a801704be0c0417d82bb239243a2056d01d00ee40b4757827d01f640ac056902705521e7471d40ad80ee407407d8eaf04fa080c1aa80ad064d0d5601d8359079e0cd2101d01d1d5e1d5407d82031ca209f4130800d07662ca4448870505c6048411c958b092a184c1fe8205a6e2560c16e420380ee09f411e88910e0a0484594865d07660a8c19a8326824321e443b906710c6431c408820281f73abc80e812101f6409a090c27d040a38ea07dc03b1d5e09f403b870b203a048407d8c7b064e0d641ba8df7054620841c685250dda4174b2084eb2192230c30940fb807e00ec1d983d1078a2ca443c9075143611a408e82bb0dea096c07d896d06c10486345870b1436274c02183d108d2224415d86f11af24cdc1a4905d110a1202075c0d304c2003422f80eb0242264c0068f651ec23dac130845f06aa1fd47b64355801a3d8c21e84cb20de071441a83d1078a046439a8029035211a40cb833b05c6054a090c00d01d6034c130845f024202cc27b827a824300347b0826108be04840068f6b1eca0d542b683df12560d641b3897926760aec82e840907d104860068f631eca3d847b58f6d087a132c09081d7038a20d467483c52bee0d9c6a541219eca3d847b58f631eda10f42658047038a1f4c0eb83d1106a19bc1bf81210cce11a42c9817f21410b7e16f80472622060c16e42df859e10ac44a42dd88d20aec6c341bf84be1264ac54181808e12fa075c9b3001a098422f93470026005c9b4837b167e0fecaf693e1038a4c441e88a1b0302592c234848122520becac540e785ba4f7a069c0e708de03ac38181bf1fd602fc0068f5300ee3fdc01d8ff51fda14947f8872f05520c3457b80d2837f0b8407541af9222290490e40eb801a291c0a3871101ce11bc07581af04ca06fc292841e837f01dc00682a90d0228cc458876b206a3acc3ec874c835f03ac192876b037e06bc20f41bf80ee0aa44228681047a408481b903505be4f7a075c711001a09840cf845e81cf03ac073884b26aa176c2e78577090503ae073800d0196291a073c59b01ce169419282e11fda3fac0df8ff081cf166c00682610b4a117c23780eb08ca039c25b4465813622c2073c00d04c2117c3b5841f064a0aa4422823d10364f7c83c886b076621ec134827701cd084e0068a4681d7116c050832504c20034109845f04fa1014862823d10f2393c0758e4c88bf015c7b04213801a107c109445b801a3acc3408e8a8883286c4e981a911fd10262658408856b0ad438b442387b2094220ac91912921b243ca86e328c1104621793d2881308e453f410b8ace042a12ac4d30552026c12a8879119217dc28584a087ef026caea43f589aa119a1f9c4d51176234448f937b28d10f4e08b803f09fe52b21e0c3e119721eda1dfc70308a10ede4d78fea84ab419c83a803b08ee09549c143ab808e25621b4d29b28e10d4601d835086ab0f4c1b9892a86a70f6c0cd4351806639021a5ceab1d623ad4154856d16390d1e2368524864b00ec3f743118df6164a0b8c37302e109462348cd304a10c3e1de830396562d448f342b181420ac216bc4f725764d24165866e85632a947ea422b902a21fc40b8949077a172441d86ce841b136457e41e7859e0a5a03ac1c5009611ac2bd84fd00e905362c4870305ae153a099c4f71511027e05d8ecc801b003406b809f15a60032050c09b01263ab204fc0a1001a11bc04f40a1805a4a9405040ab8b0607240b640a1829a003402a83471f8639140508ff71e0a))) (q (ReplayFast.packedGroup 6 0x4440ca82d880e7060434081af0a6a126c7d586850dfe1de42688629293a01cc64f82750822075c16c40738dfe207403941af80f63e9a0c0c18103de01c47cc4181830206bc0f7807100d23e920d7c1ef00e23eb40f780711f4607bc0388fa9030207bc0388fa5030207bc03884d30d023eac0d78fa708de26e44258ee90b7e05c439a80350e8a3a5a0d7cfa507de1d747d74181830207bc0388fa7034f1a0454a8faa830307bc03881a70302175432288ce830303bc0c085e1119d069e0f7807104463ea4077818108da3e8c7d78fad0ada147c57481c51c66132c053803513e103ce57481c5099603cc05341819f5207bc5438181031b3a5c0488ee883033e8c7d681b31dd103be23084c3243a497c178811701dd05c628f8e3282cf20dc0b380752bda21320b3c0750e162844096c00d1e8d041e27884ef25d2394a03ac013038204b408380131d4a01d47828a59047a26ba03ac12d002626bc083812d1d4a004c019823d080a01d47f8412d8026070400981070ae211ac0b3868102e2060411e8a59025a3c5a0c0ce15144639520b8ce7d14463aca0b3c167006608f403a8171080a107c496933b06b20ecc10f9069165105c658b845a82cf1a042358e55025b1a1c49a41219e621014742411b806e4432083c00d1ea6004c083800d2a0a016a083c013020e046c006805b009611ac113800d1ece20e40068f631eda172415489eb00b60154b2281d71ed60ecca4a411f801a3daa08dc0131b62003402d84fd0f1611ac9a3960b0c722a22083c01300aa00347b241018766065207dc3491495039e073833b0312434a040c03b0ada2dc43d790e50102237a075c03b102e22ec3769337266a121c11c847729a6078202ec0290e1606a43938440808741cc52b4013801a004c02d80431e0a0174236851f1c8a21541168ea480bb004c0218f05001a016c03b8ff71fd63fb40dc82131fe201742e58fee80bb1c0c0c683f303ea296a021c00d0026016c02180eb00ba004c02180eb001a016c03b80fb0196288c0808681112228cc20f810720690406511800d00b603ec06582a700ee09ec265828b0472173434088910ada40d207dc46d00ee00343888a1312321a040658525144628cc20f8733206903ae006805b00ee09841088f1b1e1e00ec0a38f1301963c642b680eb05d63c5458e8359125a20f2075c46d15d61492021c013001a016c0218f11144622c2073c9d303521c9c2348ce30259010e006805b01ce010c02eca230ed5010e03b800d0086288c519404380ba135451180430e16224421e88808087017426a82a7006e284c4528741008622ec48c87f30b8e170c6d9891f185a06e42cc902712421ffa073c00d1e1e034c7898aeb001a016c03b8f1b0b92274c0738e7d005206a4393883d125a0d2499d82e32bda0d648698c2b076611a46718f19061a055c2c5817d0ac6260c37c93851e2a065c33a93e5144e1b6a073c00d00b601dc13e8167107a3c5449695ed06a9034e006805b05c220f2068c00d01631a0402d40ad937e1f5a021c4d50541004e069801300863fac056846d0f1a391439a823d1d4a0b5c3d58ff0815b01dc7fb8fef1fda172433e80ad1fe2059c0fa8296815b07147f78ff71fda172413086ed0d0602b401481a920c6065c8c183b31306484c08d842d253e34741f883e2815b3fbc7fb8fed0b923a940eb827d0766334459484b110fa1acc4a294588087004c0068f528027034c07580770026406c056846d008640640689015055224cc00d80b11d56099490e83251c9a132c11e80e681630aa4049827d1c7621e443f890f1062344426588350956040425880b081a3004c056846d0d062c9a056c013202601dc80d82610422404404d85c90086406402380ad202a0aa4a4a83b3038a32e40ca84f50c1620d467485ef05ee18bc0b882d2815b004c03b8043015a1dac17180a519160dcc19a8ce305761bf42348401034d02b600980772036404c80880430b9209840068eab04fa1dac37680a519160dcc19a82bb246211240d340a58dda1a0c06840738d0a22aa021c0132bda1daa009c01308da010c03980a50e6a01dc236803b0d0202b407d8337080a0d6411e878d125a395207dc46d2062107c2b6878d15d2394c265892d047a224a056c03b1d6e0d2c34d8eb2814b13dc03b827a80e711b401d8077205a40ac03990270552029475782651ca208f410e81af10d50296154809304fa0cdc71d8359112221e4382890f064e34441d984cb1ae65252039c46d0d0601ca021c0cb002700ec03b82610422010c00980ad204a408c2b680a501f6407c1548b1d008e331c1ac84cb2622322c41a8ce90b5e04642c982d30c5e0f4465c40fb802602b403b86830dda22c438282e30276034637d832d0b2502960218013015a408c2b68077204a00ec05280d1203e0aa458e81c50b09034601f807702fa075c98883c507a20d9c234811d05b902960568077001a2a440508ead04fa004c727823d0f56407c45886830e0a0484171826902760a8c0528310815b010c03b801304c2084402380d1015a03ec12a8117206240cc21e84cb213a03e40be843505a60bd412b40fb807601dc07d903920663adc2b6827d1c76446c83240fb80ee098410885c9040a3ad4818827d02cd02b603b800d015a03ec1328023022e19e40c0837306ce28cc19a8ce30576) (q (ReplayFast.packedGroup 6 0x1594299846921a606a434b81cf118a544c13b80f707663e9409380a91dd1054600b802302a2125c0434151892e11b423780c102f6045c03e8ee906ce03e40a8846b041619d435086e3043215848699157270a12c47d282eb1f5202a465341518416008c1c940f981f2005c0118151074a125c045415181f2005c01181510b621fc207cc0f9002e1fc4243807d08de0304774817b08d6434c10c834d0aca4f6c13b8fa31f1e1e7c7d4417b833206240bd8199002e008c0f0808b08de434c10c834d0b6218142b241e183c206620bdc07d08de0304401846d151a05ea0f0c3a521a505ee0cc8387100602740298189135a434c10c81a907522db44ed8af115ea169c1fc817a833306640e9846902460a1434b41d387aa09d40c2c43520c5060e0c480f984ba095a066cadd1e7501f6105846b019a01f40c280f900ee3d5456e930527160bb419f81830482074a07cc299058e093c07c818303a5061603e807504163f0a03ec0cd022e11ac23681e100fa061407c82c3213a225431f85010a460a92161c2c32c6a05f412b42c386da11bc06082d719c60b0a16bc44d06e103e608b86790cea0a64127836f03061dfc07c93b90ec90a6608b8d86830b0784066818505ad01f603b81e1019a045c105801708d611b441181c5030a0b5c56e807d023e05f4afb963504ad090612b8c970cf219d43ed869f0ec907860668105841604120e9c11708de030400b8257192e03e496c816f053209041c240f9802e074c07c4105822e11bc060801708d605f412b8c97033616ac937859301f34f1c07c40cd841611bc02d83c3019a04140f081351e2611bc0be813508d6404c815902d0366081c4488fd70696409a0f0c3c303c1041610580cd078604140f0cf051fea11b47f6846f08d63fac7fb89cd1fdd041606683c308de11ac19a83071e323c4c7878f1b0ada00ec08281e11df10c1e19a80cd02fa11bc1e1805b018200dc04c823f015a0c1c7ee834b02210cd6066817d08d611b4011902320220d0c1af856d03523622183c05b08de11ac2368681078e22c451988910ed6273481a4299802e060c1cf816e8337229cabd8608819b082c33c8675019a112c226838103360d5cafb84391ad5066e06683810cf219d40cd8779260e514419a876907ce1bdc69a419b819a0e0423786790cea008c0be8151029652e49d740cd83360a640cd83c3060e11a420180cc860f0f0c00b86790cea0dbc0c1877f074a05bc3b290c90dda5172066c17d041611bc33c86750046115429981b5080e4fc4066860d0aca195c3be857d0dfa55f214cc17d21c211a41b7877f076106c609a80ac8337096c0cd81230362117467141b18df20c1a0cdc3c30046066c22b812305e60bd417c80c9018a185499a82988337066c23780c108d20664168419b8cea19e43bf836f0ed215f423780c108ba060c91483e705a2066c0c98c9e833711bc060845d05a2060c00b802308a6008c09286710362066c13783b8851f0e748694273826a01fa127c02318460a3c127827283e329d451081f114790cfe19f83a1073e095a19fc4270046372c23483fd28190ce608b801707f60ce47dd895708d10ce61d383a504ad090600b824085074cec4674241885e10c407b420b8cf2039a093cfa519b63e3a08ac0751fa5030633a80c081a758cc61a820b23b24b8c89640d188de034c34280d11e2e0cc409340d181a6034408a800281a7034c1208f1706f203460688ee884832164069c24101a63ba2120c055000609041418689048a1a8c19c924d127e235a19ccded13e61e1a141c003024e0cfc19c41278506049c00142839dd20c2403a8ef884130914141828d04e64a142608208878b53343a9832904ee0fda1bcd2ad000504561208379275604549c043c3801a01dc02d43b59f460c6c774439b875a097a186c30d1f3d0d561aa837585fa361a117c22f001d0dae0a08070845f08bc0014367812e3b947c9434f8f8e0a6c1a781ab081d0d861ce955286ab33a49548d8686974e2c2308c9f0a6634e41a6839a864b34e4192429184e609d41488d3886872b4c80e4325864a09d219ac6ff0ef25144983933707ce1da424a8d3485cb0b943dc833504ea0cde939832485cb07ec19a825d05c90cd616287a305220ad615a8272865f13bc90e84c3052613cc247432d8d0e0cc2193ceb101223c52192c821085a1e8c12e8310846310b41184311a6ee1dfc118430d9e7e3ee417bc1350301037e06f878c857f000ca0282bf00e10bc600680b285db0f2c1eb41338b4a4d242ed813285bf091416f40c18182016216fd37725060fa216ec7db07850b662f38fa685af045c01f81c5106a0f4c17684eb046f08dc6e640498092289214bc47924fd098e14b826904c50a8603b8f4684d301dc006826915b90a5e131811f823e1e241014269aa86016a08fc00d157604d424d807700b615c42b9801b0056389c54e80330eee116408f426380ee04b212ac6fd246e377a118c38d269908b61848074837b0b1c3a493051b0e011c93983d505fa11a41b781bc84270ed41978316840b09f45168074840700347b08077203507865058012837300e492041b3939201d20d7c4ad256212aa0c0c18100e61a4c0f7823082230a4c423869680e701cc7d2846d030213444674073830201cc2a586811f561efc3bc93070c5201841f087910292) (ReplayFast.packedGroup 6 0x19c42ab80030c8a551c05e40b78352065c05b80c580d601949c28c2b0aae183442f40b7816e24dc1ec83cd00d61a5c0588003018a11a41ab830529850316035845d017b01f44d840b7835246aa035c06d000602dc225806b126e0f64129406b805206a4001802300da02c402c827700d616fc073863520c60ecc06384b1016e10a431880bd01fa03142f284df00b601f407489131fda3f5480e8f11026a1f5a074ccd114fa3be47e18fd71fbe09cc7e940c59f4a3b9406240c7816e039c31a9063085218bc31886590352576c01480c701d2556c869899d022e37c2074c0290352031c07a821881cf02dc0d4802901ce19843028607043230ac06388c501d203d608b81a9005233a46f840e9805206a405880b7089e039c330865f00d61134011805901d200ac04381bf280503a63308df10ae2140a073c06b016e112c07483d920c610e407387012581039e226844b0162008c0018357093d01ae05880b7089a000c0d48029103e4cf4261921d0bae178c06394e30a4e01ac338821921a615848ab40c5894633444658f8d1a763e5205bc29f005201f405880b7004601640d480e71872338c0bf83a9069a08649fa85650cce16c40628df081d301b4011800301d1039e07381c9005201f405b81a91856434c2ab93f502fe05543388469096e049c17d82ff0cea1bca074c5ef04a5039e07390d302fe338a073c1a9032e000c83183fd00da0f8c2ec802319c605fc1ce834d03aa086205bc0b70806011c0e2836108d201bc1ba40c58d5e1aa205bcc2b016e158c2ab90d300da000c0d48195038a05fc1fe83e3032e2d5c0e68127059619c205bc047038a03d2058c0b7035246ac05840b7816200a405b86350c62418c14e820f2516592c39a40b7816e02c406281190022021c01180290c0e4b6c2f782472516105a062c1a900520a7406240b7853a4e12058d4a514d101b601181d3016201b4144805881630a4c869807d0d2e4e142308a270566011c1ce931080db074c0d4802902fe01b41e48469050a4e2c874811080db05fc0e9899727f611a2011ca0f08de147c01180290a0a157c2ac855d000606a40368293053e094c3e685df098e031c47286b280db14140018697270a26c451384c7089e11842ef81c903b1019634b852d2709008e10c80290a2a06a40118697270a055429681970bbe174c1f54023800630ac2018219005214540ae9355053a0192001c7fd0046000c184806d1f4a01d47ea406d835200a490e84c3103e031cafa80e90a4e1d7c036828b035d008e24d80b701f6008a02ec6810199008e011805d21a606a44e9872701620c8a05bc02300ba434c0d487112a9e274c39380b1874211a2011c05d21a600a4011846f0b16553a011c49b01f60174615812708ba113c86985b50162089c011867513be338c34b8301060a1a92058c05d0646056c869405d893606a419d834100ba02c40a180290a2a057491d40b186820cec0d4821901621c442ac872708d2049c2638de50bbe065a058c3410676126c0d4805d8052017407d892280bb000c02e83491f560a04058405d816e126c073805c824f06a401480c705fa4e1207dc6790e1e1c1425b80fb063e30ac86985b50aca1954330860502aa373207dc93720c618d42f7860502aa0862073c1a907ba0f6c1a990630c6a17bc3028607043230ac9c283a706820a1423488c516850176184807505023d1c02e870510990176184807500ba3be401b8a3b016e3f5c1408f4700ee3f7c2e4884d01ce24b471f8359038208f410f83f51fa5017605b830900ea0a047a380771fbe3f5c24d802b1fa6213402e892d06923f74869843d0742057c09d81d0816f0c2403a828102c203ec50c4003850202dc00141258ae63ba2091c697022f01ac0114105856a09c207bd08b219e33ca07ac4b7005206a40a9951a81930aac10640c18e920b1c1aa407d80fa1462045c25923e502263bc86850ed210cc324408780fa0992011c023003201f6a52846f018219d40bd808701ea01f406780890dc21b6417c82d1262e10d4afb4089810e19d407a8df5010e022c3f387e900fa033c0bd846f0182005c01182d105ea0bcc09281230112031406485b90a5257c203ec0f500fa11bc0608ee9022e20d2045c10501ee03d4043817b041619d40be81250dba1bd40458439086657da045c17d08de030400b846b0046049c045849718e205bc1478384824f11bc060846b004609740cd846918e206d43ea412588de030400b8023086e0b440918bbc81ef11bc06080f5010e05ec33a86e10db20be41688429030903d607a80f70dd2049207bc01701ea049c07b81cb0d2e060c671412781ea021c235846d0cea008c0d48125018e494c3344125835211ac23680232a3618c4093812523e9049e00b846b018e03dc5df40f5810e05ec23780c1002e008c07a815109fe13ac15d81a91336418ca8d812703860ce426e8645274d0546011846f018205ec07a918d05a2048c23780c102f64d9434b40f588d611b421a86e901ea18fc9b286110a05049e32f8236810f05f404340a985aa3eca043c17b00fa11bc0608087022e01e2047c08f1f6213647d9408f89b613547da407980f211ac236808f1dd23e9417580a914a103e64e881a51599021e0118553002e008c042808704b603e40a8821902f601f423780c108d611b425884c50c1a)))) (q (q (ReplayFast.packedGroup 6 0x1740328fa500023ebc0978181023204d41f780b11f4104be0e282c708c2029a069c5d1018e01cc0048039006a3ba4097809d01a63884060818081a701cc01c8ee90ba2031c0408f3901a6550c98282c7066d04be03980391dd204bc098c0871d2d04be03980351c6503160008fae810301747d3407b80063a5a039c0651f460984040405d80aa01747d140618d060e5c03d82311041017602e846f077e01747d586811456018479c405d9f5201747d5805500ca3e9409780c500e600240058394818b0174062412f80ba3eac3318f98824f134c691937b213d017602a85d100b9031606d8faa80cb031403288fd1f4d019654a806481ab28fc256406591fa3eac2238064818b031429a820900b103160938f99025e031406a412f99be3e64093c447026a0c2406a818109de53e4774812700723e8a093c12701aa04d4184818129f20cbc0c6412781aa02cc09a86811f56205c184818109de11b47d189c529963eb206ac26100b653e406a80cc80e7033418480728247000c0eb411f889a0c4208cc0590619045e1848166822348745744101834209ea07fd0d105d103f60069618811f023caca40fb98da01d207cc269023d03d6221807481db50f403a40898dfe0222057c00d1f49007600e80ae81d301c455640e7830e01d2070c16b00e90356111808081a70bdc7cc40819f4a3e3c02a8fa7009e031c7cc85711c660204af78f38818f337c79c80c587b60a0a05ec4612912487436980ee816f00ec11f40b380062a1a058c8371f3102362398f98810301a4348849b061215c46f0813500aa11c47c78073076a1aec1258a8c80f306c403a406d8d023eac03a884c80c30a3437e825508aa10041484029aa7a310c2d1958b075a4a82000c06100da01e401480bd000211b40d094370a96132c04088411dd200e409a8fad031a15b484f85951501020603080bd005200040d084cb08da152ca1b85ed00da04d403c8e971f5a15b41e08f8f012605c401a82c0805300a405b806100523e6203cc061005203147cc8061018a00a405882451fd600b4069406d80c200a403680790a1a3e6203cc06d00523fba036c06d0256018416c800080db018401480b1018d0186030800d00da28ac03b8f6480db003403b80b30052018416683c3082608ca009c00d00263d12030c06d078601dc00680290f123d4c71381350ae2080c56e868300f201847b540798dda1c1c3ed95b10f7226040f3406d878601dc00680290f12014c0198f5300da080c56e86ed00f23dac2a587070fb656c46a28981059e13ac9df84990b6e502203cc00d00ee1e2401980291ea601b41018add0d0604d4030c35f0ada02041578551110e01848dd87291ed101b600680b300ee3d8c131809b078611ac343804b0a963dac54f804b026a205402f888d0b7e37ac86d400180063a5c03c94bb05723e9406280011dd200e426a806d037602342df85eb032612941a788c921ea038408180e71a46035454040e7826a38dc06ac1c701aa0942046c0c5005a52ec074808d0072039a074ca8101aa03b41a781c704a101b67d280011dd201e4a5d82b900da03a454080d501da0672074c0c5007200b4a5d808d01cf3e9c09a8817117627ec7c78fad057a0c0c4868fa8811b031426a8039297611bc8ea856708f6367c45a84b1226221ec4888f8f011a1aac7d4406d9f4a03140008ee909aa01e4a5d82b90b7e17ac0368a811f4e277423f406d818a13542df84a5119617ac01c880b026a3e9a000c07929760ae47d280e7018a01b400080e9150103b61e6842281d300fc06a8135005a07140be95f70c120d642b38d890356094422782ef07022c7c07f88991f5901b609a802d018a07a420e806d1f520d3c26983bb039606742df8d2308fe00d42b386091c65039e2098fa680f33a5c03c8135018f031c3408fa7019347847d540c7818e016a03ccfa51e72233c54380610f7e025401480c90a960b749838181065205247c78079020205da064c0c500c215448f08fa70f7e1c047d6856d16e24b9484188df11ce3ba401a8929111e071471985850629031e20981f2818b031423581ed018a088c06280c71f4a01a400180c5018e15c4540805508d63a5c7d38e331e72025409a802d03d24a942b9806d1f1e3ba41a780c900620e441dd8fa9102e21fc83f88d10d56132c25891b6818f0154ae98058818b3e8c05ec029016f04ac058c05908de4af4038406d879a0f641dd406b95f21a8a014d14907be475c02c8d5307ba0c2401480ec80cb1a0479c402980ea0a82011c0751f35000e0d48003004601b40358697270a019405b80c721a603140919063032e1bac1cc8131005210a44ce4029818e30ac035938521a6048c34b80bd035203140cb89a100ca000c03680b720c60e640988485019e183401186eb01620164014809d07c611542008c8b0a2633a42b2838505a61c5439f86bd01f2039c09789d716062b9a073c9cb16062ad2063c0bd016e01ac03293850d2e01b401180030352031c30386eb0ce218d483185fb089e23140738123133a04c2073c003016e01ac34b80bd270a031c4d080650c0e19c40d4806d0c6a418c2fd95db02d902f62ab80bd018f02dc0368003126e0fec12940bd804601ac05b93850986139205bc06b00ca4e140d48029016e181c2f286710faa219c0359385016202dc03286070bca) (q (ReplayFast.packedGroup 6 0x2e41d580fb9502019205cc00d1f5e0ef471980351f5200140148ee905d606dc12184db15fa194c4e783591d2e3eb40dd8567238605b40a192ec8087003471980351f52001401480431dd20bac26d8afd00f5010e3868789001a001423783ab00862a04093404d86120134512800e8157016c4c980568153001404988150036022c54040a7800a00a402a937d014d023e71983c5018901c6014868100ae026c006800500ca3ebc3258fa880cb00b418740439f4a179c7d740058152010c237802d0a26147c0f480db001a01c47748065015e023c0048005005201540008f8f00f638cc7d68faf077a090c7d4868307d204fc376823922ce019c3c3906c8153010c23787090d0a472a047c46f008600b428980db00ca0034014805503d22554774808f054602a482e838d0b4a459c2818523099d023e02a8043001a000c01689551d3211bc289851f1c6a3ba408180291f2201947d2800900023ebc4a5887921ea30b4265813f011d01961848043047600b42f385e9005214f432d90ef017234b433885492b5a06740cb839900ca04f405540b98bd228a40d68163032d01c6095804388de01c4021824900b5010e0388043016b01548e1855f0ed501c618480710086168405a805508de1dac3818ad31f46149480a82a90002055205ac0430052189a021c00b00120c24007804302be0182058c0291f1d010e02182a30612003c014846f016202d43408fab0e0602e429282ea816b00a4237805700b602e4001878d016902e62ad8703027233a46c3813b2b5102c602182a9054e2b4c02182a30612003c00180b10d0202e478b80b5083d02e6151800b001200a4237870310964d542df85e90ace149417580b9203d02c6001802900ae016c05880b48173380c84240b588262af42d2811f07d1010e05c80b515a6010c0018e27001201dc34081531c16395413e855f01f6470c72b40b995a6010c0148e3e816b010c184800f005211bc05a8f8f1c66000405c81a71f4902e67d783bd08de1e3477480b90b7e24e205ac05b0f1a3882021c0430612003c0148f8f0086014c000815a8087002c004804301de01dc435887b02be02d4136415f8d0200a47ed815d1fb22a541ca8fd482bb1a04014846f02123f6a021c309001e018402d80bf08263d8c05a804306b20d7c64585891ed5056e184800f1e72055400580b504da21e483a80090612003c23786811f561c0c42593550bd2159c7d290650a4a3ea20aac22f001602d4136887920ce0154726800900aa3e8c02a822101de0d641af8b0900b5054e00580b504da21e4833805502a605540a9800b016a09b443c90670612003c7d7938314a639620aace611eee08bc0778fae82a700340958fae816b0ef405a8faf02a304ac11740b5877a002c004802900aa00340a48a9502a202d49be8395206505461de80b102930034519414783720fca09dc583162104c60018eba8233000c15b40f580ea3e62068c003138d02d67b18077204902c6381819e804700a402a80231f89029e7d180f51e1d0186014812d1e69014679c822d1e8d00a64fb806100a202d44dc80a700a202d403084d50132046402e803b016201dc02a8ad3206e395411e8113206a0d7c524962914fe40bc43785670052422c7008548814f01440308119016a26e47f9406180c20344053806102323c5c381805d016a00ec058807700a211bc78d8f1908a20d7c78a87bb03b9029e03081191e2e11bc268406188de011c03087030f1a157c39a8081038a1b5c611834d02fe4c441d1873880c302d4058846f00c2046402e803b00a200343c687351caa08f408990352c5221bc88381c501d2029c2b382c720ca107a030c46f00c2017408c80b50076014439a8ff31fe2293c75241198d0202c205ac0b50162017402a846f02321dac381935508a2159c173901506be4cfc49890fb071e04ea05ac9f70169046602e8055040503460688f0481630174006805b0232018456e405180ba003409880510162016ca7c8adc816301440a38051016201740068a95148d02c60288a950162014402e82f1026200343408a33107a044c81a85e9040e076c20f40b1817e01460288fed02a21c0c02e814900ee04c401d846f204a13442929023203e0d7c1038f1126aa1e342b38003038a02c458e415191620526098805d001a2b7402d8061a60a0b1c030405182620174006805105c222c2098c055202204c408c413b80aa11bc4b5413180aa2a543b5411980ba00342d0410f87ce1d94b048a0681df00cc66c40e380ba01dc7228ff11fee00cc11e821d21f619f420a94d90e5d034ea32897129d2120a063c05d006e406457d8eaa8167017410880ef05e2031c0599031064e02da063c05d1e32103454a8f12816702cc75b8763207102ce26d82ad0076081c75a941f012221d44468917100e0d741ad82130d9643d408780e281630a8c0534081838a029a039c56701d101962608bd280bb019462b8065005a33f402e4065857e01760328fa50162017404a809902623ba202ec5d1018e01cc02e80651f4a020426584d509a63ba4a7b8118810302cc0638081019b04d47cc40b38ba202cc069808100ca04ec7d240b181a61744040807300ca3e9405880cd026a38cc77484d50132016c00f813b8d9e0312066c0c71f3102c62e8807308e202c409780cc81631744063808100e6) (ReplayFast.packedGroup 6 0x3e9a046c07b009203347cc808d018a1724297887f2116433c23a9468811b3e640bc806f877a0312024c005014601647d1804901463d82024c00500063aac03b804900ea02a4037808d20820cf41bb903a8153080c0018eab009201d4054813501ce14bc547887f06b2393486785fd114d02a60029012814705440068fa2811b01bc00680491ec201d4051808d077a080a051c0050499023603a8e4d006605e400f808d06563aac03a89930ed6405405d82a916fe4062046c005001a016c0468e5d00f2385a046c005001a016c1788075047a023478e81350151023603a811b14b20ef4098406f811a01bc7d1408d800a404c04680a3026a0124054c00d00b6080c0588f0e809301247e940a380920452037c00500dd02360329010809301740068f6100ee1dac024808d1c9a00940549011014602d6a4e805081530014809813500ba00347b08211017a02ec2c087fb0151028e80a808d1c9a01740068f6100921dac03b949d0a3e05f433a8679014640643bc86290157043c94d87f881470014809813504060d7c524943108c63c3a046c005009201740068f612026014c019801f047a02ac80a80b520220234342800320323aac04a80a2816b00148098049026a01740068f610ed6080c10880bd0176406406389e71e1e246407940ab800a01740068f61003e404c02481350ed60844341808d2022163405e94f90153031c787408d800a01740068f61047a007c0199013009204d43b582030b92000c7558095047e46c491290190ace0d648934051864a1e0c3d340499fd601740068f610cc61daa014c04900524ab4046802900924bac7cc4029800a023402c8fa3000a023402c8fad000a0164046805d00523e6403680508053001402c802900aa02347d28f990e0a018e002856d00023ebc2e4843d07de132c7d48a890a4a0294031960a80930014046804900b238ca024c08d009238ca014c005011a02a471b80291c8d02a600280a900de3e72054c0050c1e3e9a046c00500ea01c47eb800500e23fbc00280df1ca101c6006805500e202340548fed1ec6198c45840a980aa01c4046800d015202ac0578f5300ee3fda057c789087a0fbc2658e451fe200fc34182c706261b82055c3dd001a02ac3318a3281570fbc1ed80df260a394a054c05500e2023472680df076d023603a800d054201d471f80751faa01d40468fd2814f00343a5408d800a01d47e18fdf087a132c0e8803d19d205f409182e3004a24b41a482bb1b96052a038ce5700ea3f7406f8ff480df4ab402c406588da1e3202ac05500ca01ae236878d1c89019638c807508da1e3471f40618ada00ec88390cf232e11ec5b885430b3e144430f85f30bb90156236878d00a9015e43f892f165236e44a74055800a11b4719866d00b1013614581008087013c1ed8b431a5e571c1628d3900de0dfc0d5963902ca055c1a995c1029d00f601e800d04222134028403d9f1e0014014c22900b1004e0028fd6801f00f47744005801e0014014804300260c24036404395b60012011c0110155004e06b8050801f0b84002c00f0026001400680551f450016007802900aa3f4c026800f0026008c002807100aa406c7558f611f4608140219018809b003c009802300e201542378f611f46010c80c835f0e6a029a021c00f0169004e095836a801f004c021800f0282013450f82de8087004c0468043017e016c00680111dd2003401480d9007201c47d780051f1e3a5c1de80a910fe2234135831704ee0ca4107801b00c9010e009800500e200a402b800d015e3ebc7c780b90086036c0478267078a00d407d4057802602340308f3915ba1694038803b00b6011c002846f1ec63db47b5835f153e4bca009c08d00ae004c0078ff1143e091434486ed0b4a01aa009c0550052004c7cc4057811a015401480131f32023401486bd0256015a046c029011a032403a8fc2819301340ae804d011a032400281ef00e203b405b809b204a2a5451940ed8d020324038846f0a4a044c381905681930014038846f01621a042d280c90a4a04cc38188b1206a026c05b40c988de042478b40b1937e03b2046c1ef001e3e643408fab0e0611bc292804c80e301c43868d0100e2003451580551f46013404640718e1a00a402a846f00e2143403b8681019101c6292845e809b01340218add15a601c408f80b11c66001401a801f0d023eac3818fa9024e02fc7d241278136049a08fc07100862b74014813b023e2134014846f0e6a2a54158413d8126026c760413b80862b7403b807115a6001409d90331cb20aa440d809b017e409209dc46f008601c40238ad3153e2b7403b803b000a0ef43408179027605345078eb2827700141de803b0276394c72b82a916fe062a09dc03b077a001411e832b013628bc05f902280e32b4c0218add009a0014014807100ee04ec09e8e1505d63c6c40d83bd16fe20f40a68f18827b00a477c413b8052010c56e8071000a02b408f8139800610fa038cad300862b740268ee9007201c4774800500523e3c7d48de105d61f045498e97271e3eba038c04d1dd200e4569804315ba00140148fa51f1e37840a380710e063eaa08fc02900862b7403b8005016e3f740a6884c808711bcadb800d009a00a47c7800d009a010c05cc09701363ba405f80ae80870034026800508de38cc01a80431f5e))) (q (q (ReplayFast.packedGroup 6 0x3a4052856703ba409a038c01300e21e3402e806300920d7c00e800d047203a40be8de30ace4b6424393c713c2078a038c0050026017400180630092019c01d8071047a39447058e4f026a025411f4071800a004c02e800300c60124033803b00ee0074006962910de441c07481230ace11ec2658ce9106a19bc13780dc80cf0014009805d007601dc20694f900ca40b47289027047a58a4435891101e5018e0349505000a004c00e857100ba01dc006840b1c9e04d4019823d2c5221b48528055a1b60ecc091404d802601740218a6506be0074006804d00aa01242b880030446102c7888ead1c9e04d44ba4055809a010c009805d0076000c02a823f00c6103421d4063800a3c4c0488eae80ab0014001801300ba01dc0058135205a3c4c757901d040e11b4813851f1ca208f4081810103f6132c151880c809b0014009805d0086299403b80690092000c01d80f1047e04d48168f13228e3abc5249027009a02d4448404d800a004c02e803b001a0844728823d0206019c40684870546562c2d18dc90735010e002801300ba01dc00e902b1fea40e409a800314c6013478c80552046010c03f804880ab0014009805d003a3fd40018a631d6a013478c8091205604d4340903500ee11b4111851f0092395c05981f710350136009801d00ba0034026902300ca395c11e80d32a0a199c024921701d2011c41183af022101360028a631d6a40ac00e8ff5026a004c02e80772072003410880690b920254b0a80732361010e00e8ff500d2408a00ec013009a00743418042803b004c026801d063a2d0c02a9081118a05140ef401d800a007400983dd07b6048a00ec01d00260174006805b009a11ac3408063065a3952031c57100990116235801b008a034200ec0130ce60074009805d001a016c026846b0185007600983db00ba003402d823d0d020074005800326763acc41e841f02060ab426c880c803b004c02e800d00b61a0433983db009a11ac1ee87fd066220dc5a180f11d6640d441e841f14660a8c00e8742809b004c3318005009a004c02e83dd001a018c02d8049007620f444886811466026426a89cd0b92421481a84a50ace1c2c59f837b0d0a23341d983830ed90136002801300ba0034031805b00920f7441e88910d0222c451980cb206a15b4432902f07b634bca4e8b43009a0a1c1628369292d01b672a807d1d65018e38c801280af00344e3405580ba0844b1c929b1a5e4ea45a1404182fa00f60b490a106b21d6408540298ae2012200cc0732861004e0098151025a3e3a009c0051b22004c001803d056207bc02c800f014e00a471f803300ee00647ef8fd50b92238c8d885971b1a1b3c3118e9f0346234449e85f90966210c54c881510de132c4a480ef0d020a8c82e8fd90d8a1e4c3cc83ed0f7900f6002803d0082012401481ef00b2003c009801900063a7c71f8ef9087e068c3ab884d1fb202ec0f58fdc807b00140208049005207bc02c800f06a2004c00c8e3f047a213401e8fdd11d621bc10f962906b224b47e140418936010400280cf0052004c00c800303de01640078e3f154610fc3ab4041aa0a3be2017c4f115d100a60028029005e014c009801903de01640078003014e01dc7ef8fc300823f541b1804900fe3be408b807080830014236802f1f8607bc02c800f00ee3f7c0018e9f0026006405380411df2507c48b806d0e0a032c29281591fba3f64399804880835124002802f1f8607bc02c800f00a6004c0658070805300140178053000607bc02c8041087e3f0c036870501960564014404180060ac2017c003005e0ac4236878d027200be0298041000a004c00c81ef00b2003c42680bb1fba08fc05b802f006e012477c84f12bfa457a020c005002607bc02c8019001e000c05380770ae2012401d80b71fba21347ef8fd501d610647ec403d800a07bc02c800f1c7e08f401d801900ee3f7c37f86850ef202ec7ea803d0aa21ce41948041090e0a5c2b3876906b20dec8f28fc28083001402c89a329fa4cda01ec00503de0164007823d007600648cf88df20ea419c4d580ee8033006409a8fc2803300f400281ef00b2003c03b80551fbe000c00580090e0a0d24496933b2bda0b8c4e9835906e60ecc2348fd51fba172400c8e3f047a087c437886b2116250c2528cb70f32132c2108fd8803301040be80250252096c042814b023a31f400c819103e10156236851f00aa088c0244055800a000c0f78059001e04d402a8fc31c7e3a7c77c823d00da089438283471fb1015605e800503de0164007813500da3f0c71f80cb125a08f47ee83590849003e02e8f8f0146003c046846b00aa3e942b8809b00ae3ba4031813500d21a047d58001016214ac7d783bd03fa25fc6cc8e3880c7003c07a4057801e03d4007808d009601547d2809b014604d40348691000202c47d780f7059101560078223011900e67198b191dd1003e00786811f561c147d280b90092028caf680631f59003e007809d00f5003e23680b90092028c184805d000201b474b8f8f1f5e032c49a870500723eb4341856d1f52039402b800f220e015423d8053017b132c08840b98d022c5c7d540b19f4a17240624039809200e401a8029001d0236024808d1f4a028c07a80c5026a11b41de80b102f201ea058c03502e102a60ff82012265023604680a3800a) (ReplayFast.packedGroup 6 0x39c13e83f7005a00ec02480318ae23962016c0130046003c006802104fa04d4428402b8d020032013c00f045a004a011c00f00ea004a007c151001e003200dc1ef001900460018eb4801b0034095801a801b004c00d802725da00341a280f4801b0014006802700224bb41948fa7026a008c18b88890002004c0028fa501363ebc546802a804f0014009800d1f4e009c7d2802d00a604347cc8135011d00b6009800d0062008c07a83b3005a0d141078321052a0a6c971837308d100c60028013001a38cc5408e9701263e9c016810d1f3204d4181803500620494024402b800a004c7d3887b1196250c13583650f2e09dc25887b50d71009e0028013001a3a5c0498d711ada3e9c0868f99026a008c0158049004e2a0471980352c5e205c33591e71656223413f82790632271420d83892649009e0028013001a04347cc80231f4e04d474b8093004e022a015c005001a04347cc80231f4e04d4009800d09de3ea46d39505150200e2011c06f0025006e002801b00b23ce200dc0051eca004c03a805b00563d8c1788f6d077a006c277882f124e350c7b38e8b1ed616fc1548b3280370074009807500563d8c1788f6d077a04d402d804908be00ec0118e8b012624cca58801b0f4100ae00980430056026c03a813500b6389c2b880490076011440b880f100e23448529067008e159c2b68f6b19160d649798319044214e47b640478026026c6ad8d592362427c841894d0b821714266859f0bb9011600980431c4e016c0438075008a004c02d81c52bee0d648ed80010231011602d856701064282021c0130066014c0158683013601d409a80d1000208ac7b6402b893600ac1d98001000a048c02d402b80262b74024846b00b6012c2b88a9f013600ac1548f668057004c03a813500b619ac459803306b20d7c3b08e2c803b098400940199d6a005e2688eb28027001400b801300063aba009c0050086004c02e8017008a394411e8235112200643bc801d001a00ac205804900764074023812f0b460e2c7894047800a010c009805d002e0114728823d00321a1444886ff21861de4314949d003a0034015840b009201dc813822500aa3c4a022c0050026006400b80430d0a224437f90c30ef218a4a4e805d00ee0144055402b802e010c00c8681003f0014591401780260174021804d026a005c00f8049005601142b884ef09161a0472a8f17205e3acc0488756808b010c340801300ba003400f8049008a15c401580190d22005c0268135008601dc81b90211caa3c5c2e4804f0d7500ae00c801f00921a4400b804d026a004c02e804300ee50bc2b9804b0ae2006c0239037204239542e4803300be02540158eb2808f1a04021401f80861a0402383590026017401d8017009a04d40218077003240dc00f8f171916159c2be80d32042172487384cb09a650a4674401f802e007c009805d008601dc81b803b009a04d400c807f2042122c75980910d0a201c4c6949d205e095417286ed04ee395425e80d4803f007c02140478026017401d8017009a04d402180770d0240dc031856700ca40840238f1700fe007e00f802100d9011e0268013026a00640e2804719160dbc1c0805d28661b5c2348c2312b5019600b8043009a004c02e81350d02122ca0a8eb30042507c78b886701a5018e021804d0026017409a86810076005c03181732041018e00b801300ba010c03b804d026a1a0481b803b1b0a172478b90e72182134c1d99305205d005e00c84d100261bfc3bc805d00c6012401d804d026a010c03b801700ca01aca4e806680d71de434280490dfe01743b487650ace15f43f488db00d6117417d810480d71de466e818f0b45019e1b783811a7211a45c388f880cb1a1402e810f06b20dbc1c09433293a215a00bc01909a2005c34286ff1af2004c3bc805d00c6012401d804d026a010c03b817d00ca043c1ac836f070250cc681817513f2052a032c01300ba010c03b80b480c70064a6c8012809b006402686ff002601740218077003a3fdc342877927123fb42e494d9293a537c024862900aa3c14670856701121fe43b44055800a06f4091881d021d013600e867d00870064002801300ba00347b2801d1ea604d402d8003008601242b8804b008a1a44713942f00663d8c54e80f900be17247b6404380260174006805b037a2b7200cc005003a004c02e800d0086016c7b28f6b1ea601347b180f91eda172400c804915ba509416d4019800a004c02e800d1eca00747b5804d1ec63d4c07c8f6d06be04d402d831b00323d9a026c005003a004c02e800d1ea63d9402d840d2a0a0122021c005003a004c02e8077008601347f78ff700060154782806308da0194024856d10ca3fc4033851f1c89019e009805d00ee08f4080889b03f50196001822300c7001400e8ea50122004c02e80771fee3fbc7f685c9139a1d0c02483b71fe2013c33e939b01fe04dc26584f904ee12943e488c7096254da02ac005003a004c02e800300ee01547f681230766018c024857106360204151826f01c5018e002801d1fee3fbc00980af07de014c0608ff080ab0074009805d00ee3fdc03594f900ca3fc4079808112320a8c87d80ee809b010c02680050026017403b800300c6012401d806700e258a443690a500aa0014009805d06be0074024803b00ee003409a902d203a)) (q (ReplayFast.packedGroup 5 0x3c01d80490ae2008c007801700120d7c0198e568013005c007802300260034005803b009201a40198009110e419c10d82a9002200540838e4e802b003c3c78011801e00ec01440098002008c009800f00760124019800922e200c2005c00f001a001c00980230012085c10a81f503f2222a003c013001e008c00b800b0032025c0038011003600541af8f188037004c00780110036025c07e40118046003400780050036002c00c800700220d7c00a823d1ca2008c009800d001e00641de801116fe0aa4005800706be005411e801d020e012486d888f137500760068013004600140078019077a002c00890db1112250ca5a888d000e0d7c00a823d003a006c04d8e6319d600d403080488023004c00b8093002100760098017001a003c011801b0032024c00580071c163ad411e835f0029006e00d807d088a004a00dc013010e00fc2dd80a08033004c000809300063ada00bc023002600340078005004e000400e8151003600b411e802b0092006400b80210d022244816801f0d0a1de41de80030d823abc789852f080a21e4813803d02464ddc0bf839904bd00b6002801700423942015c005001a005c2de88908033003c0068023002e00ec02481e500310086000801b001a004c0118027000a003c01080030d02005c816801f1d5e3c4c205852f0d0a0124020887880430004011800f002600340028681002e40b41de9101023621e411c9075003e15c46f1901d1352012200bc02b002e0066007803b009215c4007800d007601243488681006e00cc01c942f0b7a399a00bc00f002600340158019002e021c03c801b078e02ec7884017801a004c34080210126005a010c00d0d02008400bd135002d006601580030046003c006801300ae04d401683bd065602840118013001a04d41de81790d021cfc2368018805b008c007800d0026000409a80ad0e7e010c0248691005e08f4022813d1d820086010802c808b0004009800d001e13bca178120805f0004734802f1c3d010e009800d001e000472c80e1012604f404f8148802b008c0098015001d00e600686811e2e02ec70c40358026008c006800f026a02b4006800f047a393c41780fc8057000c007802b006a00ec01980490ae2382a01ac0230026003401a809b026a00e41de83f703fe0caa01cc00100563ada01ac02300260004015809b006a00e41de8eb68073008c009800d026a080419540358046003c0068333007600cc02485710b7a383a015c02300260034007809b026a039c0158035004200ec02485710b7a3952010c013004600340078021026a0cac18581f9244900d600680130046003c00081350136) (ReplayFast.packedGroup 3 0xc00b8005000240e2001c00300260ef4011400380060052002c003000e0024011800d047e003a001c0010016005c0028009001e008c009800d026a40b4728902b000608f41af8eaf06fa087a005c00b001e00340098023000a00040038009010e004411f835f026a40b47578571004a05f429780492636428443c8567055d004600b80050046004400a81352055005601180070026003400480a90655004600980230002005c1de90388017003c00980050002008c0038009001a002c11f8135205a06cc789400b800a005c007800d00263c6403c902a8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43904 : (runProg 6 (evenMask 217) (s43904,get4 s43904 0) p43904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h77 h98 h116 h117 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s43904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u112 (R u96 Z3309 96) 112),Z7710,(R u1 Z3 1)⟩,⟨(R u50 Z903 50),Z4238,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1549 96),Z5380,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z6708,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z186,Z3525,Z186,Z186⟩,⟨(R Z1121 u54 54),Z4466,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1814,Z5684,Z1814,Z1814⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6897,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z353,Z3758,Z353,Z353⟩,⟨(R u96 Z1244 96),Z4718,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2024,(R (R Z6062 u34 34) u98 98),Z2024,Z2024⟩,⟨(R u113 Z2924 113),Z7115,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4026,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u75 Z1405 75),Z5053,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2227,Z6436,Z2227,Z2227⟩,⟨(R u116 Z3092 116),Z7548,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R (R Z7745 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4296,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u32 Z1580 32),Z5417,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),Z6793,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z260,Z3613,Z260,Z260⟩,⟨Z1142,Z4526,Z1142,Z1142⟩,⟨(R (R Z1894 u33 33) u53 53),Z5738,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6974,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z389,Z3829,Z389,Z389⟩,⟨(R Z1301 u73 73),Z4768,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u112 Z2058 112),Z6122,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7142,Z2962,Z2962⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4082,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1445 96),Z5128,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z6478,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3137,Z7586,Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3399,Z7775,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1017,Z4358,Z1017,Z1017⟩,⟨(R u32 Z1629 32),Z5560,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),Z6820,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z292,Z3656,Z292,Z292⟩,⟨Z1187,Z4626,Z1187,Z1187⟩,⟨Z1959,Z5848,Z1959,Z1959⟩,⟨Z2796,Z7015,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z500 74),Z3868,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u74 Z1339 74),Z4816,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6155,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3005,Z7499,Z3005,Z3005⟩⟩,⟨⟨(R Z748 u13 13),Z4140,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1490 u13 13),Z5194,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2300,(R (R Z6540 u34 34) u98 98),Z2300,Z2300⟩,⟨Z3190,Z7630,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z161,Z3467,Z161,Z161⟩,⟨Z1042,Z4422,Z1042,Z1042⟩,⟨(R u96 Z1654 96),Z5582,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6855,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z322,Z3701,Z322,Z322⟩,⟨(R u32 Z1206 32),Z4678,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z5980,Z2004,Z2004⟩,⟨(R Z2839 u117 117),Z7093,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R u75 Z555 75),Z3885,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R Z1381 u11 11),Z4880,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u74 Z2178 74),Z6388,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3044,(R (R Z7522 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4178,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u77 Z1512 77),Z5312,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2335,Z6592,Z2335,Z2335⟩,⟨Z3251,Z7652,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z7717,(R u1 Z9 1)⟩,⟨(R Z931 u114 114),Z4254,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1559 96),Z5395,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),Z6720,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z190,Z3557,Z190,Z190⟩,⟨Z1126,Z4486,Z1126,Z1126⟩,⟨(R (R Z1839 u34 34) u52 52),Z5692,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6948,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z359,Z3762,Z359,Z359⟩,⟨Z1254,Z4726,Z1254,Z1254⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨(R u113 Z2933 113),Z7120,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z605 74),Z4038,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1414 32),Z5065,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2231 75),Z6450,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3105,Z7564,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3352,(R (R Z7751 u34 34) u98 98),(R u74 (R u65 Z66 65) 74)⟩,⟨Z971,Z4310,Z971,Z971⟩,⟨(R u96 Z1600 96),Z5514,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),Z6798,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z266,Z3617,Z266,Z266⟩,⟨Z1161,Z4542,Z1161,Z1161⟩,⟨(R Z1919 u69 69),Z5766,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6991,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z398,Z3852,Z398,Z398⟩,⟨Z1307,Z4775,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6128,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2966 50),Z7150,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z4098,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u96 Z1452 96),Z5137,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z6492,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3150,(R (R Z7593 u34 34) u98 98),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z7795,(R u65 Z126 65)⟩,⟨(R u116 Z1022 116),Z4378,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u32 Z1642 32),Z5565,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z6835,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3663,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1191,Z4638,Z1191,Z1191⟩,⟨(R Z1972 u98 98),Z5856,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7032,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3872,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1343 74),Z4824,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2131 u73 73),Z6160,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7504,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4150,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u77 Z1500 77),Z5202,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2312,(R (R Z6544 u34 34) u98 98),Z2312,Z2312⟩,⟨(R u118 Z3201 118),Z7636,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z165,Z3500,Z165,Z165⟩,⟨(R (R Z1065 u17 17) u53 53),Z4438,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1658 96),Z5613,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),Z6862,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z333,Z3708,Z333,Z333⟩,⟨(R u32 Z1215 32),Z4690,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z5996,Z2010,Z2010⟩,⟨(R Z2865 u52 52),(R (R Z7097 u34 34) u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3982,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1390,Z4899,Z1390,Z1390⟩,⟨Z2191,Z6404,Z2191,Z2191⟩,⟨Z3049,(R (R Z7528 u34 34) u98 98),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4194,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1521 32),Z5333,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2339 77),Z6614,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3255,Z7683,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z7733 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z936,Z4266,Z936,Z936⟩,⟨Z1572,Z5401,Z1572,Z1572⟩,⟨(R u112 Z2387 112),Z6734,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3563,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u118 Z1130 118),Z4502,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u116 Z1852 116),Z5703,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2615 113),Z6955,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z377,Z3821,Z377,Z377⟩,⟨Z1266,Z4745,Z1266,Z1266⟩,⟨(R u48 Z2035 48),Z6092,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2939 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u77 Z654 77),Z4050,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1424 32),Z5080,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2235 75),(R (R Z6455 u34 34) u98 98),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3121,Z7569,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R (R Z7764 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z984,Z4322,Z984,Z984⟩,⟨(R u96 Z1604 96),Z5525,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),Z6807,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z270,Z3642,Z270,Z270⟩,⟨Z1175,Z4566,Z1175,Z1175⟩,⟨Z1924,Z5824,Z1924,Z1924⟩,⟨(R u118 Z2780 118),(R (R Z6997 u34 34) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z404,Z3857,Z404,Z404⟩,⟨Z1314,Z4791,Z1314,Z1314⟩,⟨(R u112 Z2074 112),Z6134,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z7169,Z2988,Z2988⟩⟩,⟨⟨(R u77 Z706 77),Z4110,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1463,Z5166,Z1463,Z1463⟩,⟨(R u112 Z2279 112),Z6500,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u117 117),Z7597,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3454,Z7812,(R u65 Z130 65)⟩,⟨Z1027,Z4392,Z1027,Z1027⟩,⟨(R u96 Z1646 96),Z5573,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2469 48),(R (R Z6841 u34 34) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z303,Z3670,Z303,Z303⟩,⟨Z1195,Z4648,Z1195,Z1195⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨Z2822,Z7083,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3876,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1351,Z4848,Z1351,Z1351⟩,⟨Z2136,Z6168,Z2136,Z2136⟩,⟨Z3026,Z7511,Z3026,Z3026⟩⟩,⟨⟨(R u75 Z767 75),Z4160,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u77 Z1504 77),Z5225,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2327,(R (R Z6564 u34 34) u98 98),Z2327,Z2327⟩,⟨Z3222,Z7642,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z178,Z3506,Z178,Z178⟩,⟨(R (R Z1091 u69 69) u117 117),Z4446,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨Z1765,Z5652,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z6880,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z344,Z3718,Z344,Z344⟩,⟨(R u32 Z1221 32),Z4700,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z6016,Z2016,Z2016⟩,⟨(R u118 Z2870 118),Z7104,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3998,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1397,Z4920,Z1397,Z1397⟩,⟨(R Z2212 u11 11),(R (R Z6411 u34 34) u98 98),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3073 u52 52),Z7532,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z894,Z4210,Z894,Z894⟩,⟨(R u32 Z1531 32),Z5353,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2348,Z6640,Z2348,Z2348⟩,⟨Z3262,(R (R Z7693 u34 34) u98 98),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z3328,(R (R Z7739 u34 34) u98 98),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨(R Z957 u17 17),Z4282,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u32 Z1576 32),Z5407,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2399,Z6740,Z2399,Z2399⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1138,Z4512,Z1138,Z1138⟩,⟨(R Z1866 u98 98),Z5707,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 Z2663 116),Z6962,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z382,Z3825,Z382,Z382⟩,⟨(R (R Z1280 u17 17) u57 57),Z4760,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6115,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,(R (R Z7135 u34 34) u98 98),Z2958,Z2958⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4070,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1431 32),Z5107,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z6460,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7578 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R (R Z7768 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z989,Z4340,Z989,Z989⟩,⟨(R u96 Z1608 96),Z5534,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z6814,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z287,Z3649,Z287,Z287⟩,⟨Z1181,Z4606,Z1181,Z1181⟩,⟨(R (R Z1950 u34 34) u54 54),Z5831,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7007,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3862,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1335,Z4805,Z1335,Z1335⟩,⟨Z2096,Z6142,Z2096,Z2096⟩,⟨(R Z2996 u114 114),(R (R Z7491 u34 34) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z716 74),Z4126,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1477,Z5179,Z1477,Z1477⟩,⟨(R u112 Z2286 112),Z6532,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,Z7614,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z157,Z3462,Z157,Z157⟩,⟨(R u116 Z1031 116),Z4406,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u96 Z1650 96),Z5577,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R (R Z6847 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z314,Z3675,Z314,Z314⟩,⟨Z1199,Z4662,Z1199,Z1199⟩,⟨Z1993,Z5954,Z1993,Z1993⟩,⟨(R Z2834 u117 117),Z7087,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R u75 Z545 75),Z3881,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1360,Z4866,Z1360,Z1360⟩,⟨(R u74 Z2166 74),(R (R Z6361 u34 34) u98 98),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3035,Z7515,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4170,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u77 Z1508 77),Z5289,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u77 Z2331 77),Z6574,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3236,(R (R Z7648 u34 34) u98 98),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z182,Z3519,Z182,Z182⟩,⟨Z1098,Z4456,Z1098,Z1098⟩,⟨(R (R Z1789 u33 33) u51 51),Z5680,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2518 113),Z6889,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3735,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1236 96),Z4708,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2020,Z6050,Z2020,Z2020⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7108 u34 34) u98 98),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R Z590 u11 11),Z4014,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1401,Z4960,Z1401,Z1401⟩,⟨(R u75 Z2219 75),Z6418,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u116 Z3080 116),Z7539,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u50 Z898 50),Z4222,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u32 Z1535 32),Z5362,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),Z6696,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7697,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u112 (R u96 Z3310 96) 112),Z7711,(R u1 Z4 1)⟩,⟨(R Z904 u17 17),Z4242,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1556 96),Z5390,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6712,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z187,Z3528,Z187,Z187⟩,⟨Z1122,Z4474,Z1122,Z1122⟩,⟨Z1815,Z5685,Z1815,Z1815⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6899,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z354,Z3759,Z354,Z354⟩,⟨(R u96 Z1245 96),Z4720,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z6066,Z2025,Z2025⟩,⟨(R u113 Z2927 113),Z7116,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z599 75),Z4030,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u75 Z1406 75),Z5055,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2228 75),Z6440,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u116 Z3093 116),Z7550,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R (R Z7746 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z967,Z4298,Z967,Z967⟩,⟨(R u32 Z1581 32),Z5425,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),Z6794,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z261,Z3614,Z261,Z261⟩,⟨Z1148,Z4530,Z1148,Z1148⟩,⟨(R (R Z1896 u33 33) u53 53),Z5741,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6980,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z391,Z3830,Z391,Z391⟩,⟨(R Z1304 u73 73),Z4769,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u112 Z2061 112),Z6124,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2963 50),Z7143,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4086,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1446 96),Z5130,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z6480,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,(R (R Z7588 u34 34) u98 98),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3403,Z7791,(R u65 Z117 65)⟩,⟨Z1018,Z4366,Z1018,Z1018⟩,⟨(R u32 Z1630 32),Z5561,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2453,Z6825,Z2453,Z2453⟩⟩,⟨⟨Z293,Z3658,Z293,Z293⟩,⟨Z1188,Z4630,Z1188,Z1188⟩,⟨(R u118 Z1960 118),Z5849,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2797,Z7018,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z501 74),Z3869,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1340,Z4817,Z1340,Z1340⟩,⟨(R (R Z2109 u33 33) u57 57),Z6156,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3006,Z7500,Z3006,Z3006⟩⟩,⟨⟨(R Z749 u11 11),Z4144,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1497,Z5198,Z1497,Z1497⟩,⟨Z2303,(R (R Z6541 u34 34) u98 98),Z2303,Z2303⟩,⟨Z3191,(R (R Z7633 u34 34) u98 98),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z162,Z3488,Z162,Z162⟩,⟨Z1044,Z4426,Z1044,Z1044⟩,⟨(R u96 Z1655 96),Z5585,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6856,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z323,Z3703,Z323,Z323⟩,⟨(R u32 Z1209 32),Z4682,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2006,Z5982,Z2006,Z2006⟩,⟨Z2840,Z7094,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z556 75),Z3886,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R Z1385 u11 11),Z4881,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u74 Z2181 74),Z6393,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3046,(R (R Z7523 u34 34) u98 98),Z3046,Z3046⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4182,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1514,Z5319,Z1514,Z1514⟩,⟨(R u77 Z2336 77),Z6596,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3252,Z7657,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,Z7727,(R u1 Z12 1)⟩,⟨(R Z932 u114 114),Z4258,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u96 Z1560 96),Z5396,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R (R Z6721 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z191,Z3559,Z191,Z191⟩,⟨Z1127,Z4490,Z1127,Z1127⟩,⟨(R Z1843 u52 52),Z5696,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2612 113),(R (R Z6949 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3763,Z360,Z360⟩,⟨Z1255,Z4730,Z1255,Z1255⟩,⟨Z2029,Z6076,Z2029,Z2029⟩,⟨(R u113 Z2934 113),Z7124,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z606 74),Z4042,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1418 32),Z5067,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2232,Z6452,Z2232,Z2232⟩,⟨Z3108,Z7566,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R (R Z7752 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z979,Z4314,Z979,Z979⟩,⟨(R u96 Z1601 96),Z5518,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),Z6802,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z267,Z3618,Z267,Z267⟩,⟨Z1164,Z4548,Z1164,Z1164⟩,⟨(R (R Z1920 u69 69) u117 117),Z5784,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u118 Z2774 118),(R (R Z6992 u34 34) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z400,Z3854,Z400,Z400⟩,⟨Z1309,Z4776,Z1309,Z1309⟩,⟨(R u112 Z2070 112),(R (R Z6129 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2973,Z7155,Z2973,Z2973⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4102,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1456 96),Z5142,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R (R Z6494 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u117 117),(R (R Z7594 u34 34) u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3437,Z7799,(R u65 Z127 65)⟩,⟨Z1023,Z4382,Z1023,Z1023⟩,⟨(R u96 Z1643 96),Z5569,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2460 48),Z6838,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3665,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1192,Z4642,Z1192,Z1192⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),Z7034,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3873,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u74 Z1347 74),Z4825,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2133 u73 73),Z6162,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7505,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4152,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1501,Z5204,Z1501,Z1501⟩,⟨(R Z2318 u13 13),(R (R Z6556 u34 34) u98 98),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u118 Z3202 118),Z7639,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z172,Z3501,Z172,Z172⟩,⟨(R (R Z1067 u17 17) u53 53),Z4440,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2483 112),Z6866,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z334,Z3710,Z334,Z334⟩,⟨(R u32 Z1216 32),Z4694,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2013,Z5997,Z2013,Z2013⟩,⟨(R (R Z2866 u52 52) u54 54),Z7098,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3986,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1394 75),Z4900,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2200,Z6408,Z2200,Z2200⟩,⟨Z3050,(R (R Z7529 u34 34) u98 98),Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4198,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1522 32),Z5338,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2340 77),Z6616,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3258,(R (R Z7688 u34 34) u98 98),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7734 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z941,Z4270,Z941,Z941⟩,⟨(R u32 Z1573 32),Z5402,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),Z6735,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3564,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u118 Z1131 118),Z4506,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u116 Z1854 116),Z5704,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2616 113),Z6958,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z378,Z3822,Z378,Z378⟩,⟨(R (R Z1276 u17 17) u57 57),Z4750,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6094,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2942,(R (R Z7130 u34 34) u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u77 Z660 77),Z4054,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1425 32),Z5081,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,(R (R Z6456 u34 34) u98 98),Z2236,Z2236⟩,⟨(R (R Z3126 u53 53) u57 57),Z7570,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,(R (R Z7765 u34 34) u98 98),(R u1 Z91 1)⟩,⟨Z985,Z4326,Z985,Z985⟩,⟨(R u96 Z1605 96),Z5526,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R (R Z6808 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z272,Z3644,Z272,Z272⟩,⟨Z1177,Z4582,Z1177,Z1177⟩,⟨Z1928,Z5825,Z1928,Z1928⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z6998 u34 34) u98 98),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z405,Z3859,Z405,Z405⟩,⟨Z1316,Z4795,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z6136,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,Z7170,Z2991,Z2991⟩⟩,⟨⟨(R u77 Z707 77),Z4114,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1466,Z5168,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z6520,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u117 117),Z7601,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z3455,Z7813,Z141⟩,⟨(R u116 Z1028 116),Z4394,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1647 96),Z5574,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z308,Z3671,Z308,Z308⟩,⟨Z1196,Z4650,Z1196,Z1196⟩,⟨Z1989,Z5870,Z1989,Z1989⟩,⟨Z2823,Z7084,Z2823,Z2823⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3877,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u74 Z1352 74),Z4853,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2159 u10 10),Z6352,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3028,(R (R Z7512 u34 34) u98 98),Z3028,Z3028⟩⟩,⟨⟨(R u75 Z768 75),Z4162,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1505,Z5229,Z1505,Z1505⟩,⟨(R u77 Z2328 77),(R (R Z6568 u34 34) u98 98),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3233,(R (R Z7643 u34 34) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z179,Z3510,Z179,Z179⟩,⟨(R (R Z1093 u69 69) u117 117),Z4450,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨Z1770,Z5658,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6881,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z345,Z3719,Z345,Z345⟩,⟨(R u96 Z1229 96),Z4702,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,Z6020,Z2017,Z2017⟩,⟨(R u116 Z2872 116),Z7105,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z565,Z4002,Z565,Z565⟩,⟨(R u75 Z1398 75),Z4931,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R Z2214 u11 11),(R (R Z6412 u34 34) u98 98),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3075,Z7535,Z3075,Z3075⟩⟩,⟨⟨Z895,Z4212,Z895,Z895⟩,⟨(R u32 Z1532 32),Z5356,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z6648,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R (R Z7694 u34 34) u98 98),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3331,(R (R Z7740 u34 34) u98 98),Z35⟩,⟨(R (R Z958 u17 17) u51 51),Z4286,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1577 32),Z5413,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2401,Z6744,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z213 1),Z3591,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u118 Z1139 118),Z4514,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R u116 Z2671 116),Z6963,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z383,Z3826,Z383,Z383⟩,⟨Z1281,Z4762,Z1281,Z1281⟩,⟨(R u48 Z2047 48),Z6116,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R (R Z7136 u34 34) u98 98),Z2959,Z2959⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4074,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u32 Z1432 32),Z5108,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6462,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3132,Z7579,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,Z7769,(R u1 Z104 1)⟩,⟨Z990,Z4346,Z990,Z990⟩,⟨Z1624,Z5543,Z1624,Z1624⟩,⟨(R u112 Z2434 112),Z6815,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z288,Z3651,Z288,Z288⟩,⟨Z1184,Z4610,Z1184,Z1184⟩,⟨(R u118 Z1953 118),Z5833,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7008,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3863,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1336 74),Z4807,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6144,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z7492,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z724,Z4130,Z724,Z724⟩,⟨Z1481,Z5189,Z1481,Z1481⟩,⟨(R u112 Z2287 112),(R (R Z6534 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3182 u54 54),Z7627,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z158,Z3463,Z158,Z158⟩,⟨(R u116 Z1034 116),Z4410,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u96 Z1651 96),Z5578,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z6848,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z316,Z3680,Z316,Z316⟩,⟨Z1200,Z4666,Z1200,Z1200⟩,⟨Z1996,Z5956,Z1996,Z1996⟩,⟨(R Z2835 u117 117),Z7088,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R u75 Z546 75),Z3882,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1362,Z4868,Z1362,Z1362⟩,⟨Z2168,(R (R Z6363 u34 34) u98 98),Z2168,Z2168⟩,⟨Z3037,Z7518,Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4172,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u77 Z1509 77),Z5291,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2332,Z6576,Z2332,Z2332⟩,⟨Z3248,(R (R Z7649 u34 34) u98 98),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z183,Z3521,Z183,Z183⟩,⟨Z1100,Z4458,Z1100,Z1100⟩,⟨(R (R Z1791 u33 33) u51 51),Z5681,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2519 113),Z6890,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3737,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1238 96),Z4710,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,Z6052,Z2021,Z2021⟩,⟨(R u118 Z2882 118),Z7109,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R Z591 u10 10),Z4018,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u75 Z1402 75),Z4971,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2224 75),Z6424,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3082,Z7542,Z3082,Z3082⟩⟩,⟨⟨(R u50 Z899 50),Z4226,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1546 96),Z5374,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z6700,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7701,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z7714,(R u1 Z5 1)⟩,⟨Z920,Z4246,Z920,Z920⟩,⟨(R u96 Z1557 96),Z5391,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z6713,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z188,Z3540,Z188,Z188⟩,⟨Z1124,Z4478,Z1124,Z1124⟩,⟨Z1817,Z5686,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6900,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z356,Z3760,Z356,Z356⟩,⟨(R u96 Z1247 96),Z4722,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2026,Z6068,Z2026,Z2026⟩,⟨(R u113 Z2928 113),(R (R Z7118 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 Z600 75),Z4032,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1408,Z5056,Z1408,Z1408⟩,⟨Z2229,Z6444,Z2229,Z2229⟩,⟨(R u116 Z3098 116),Z7562,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3343,(R (R Z7747 u34 34) u98 98),(R u74 (R u65 Z63 65) 74)⟩,⟨Z968,Z4302,Z968,Z968⟩,⟨(R u32 Z1582 32),Z5463,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),Z6795,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z262,Z3615,Z262,Z262⟩,⟨Z1149,Z4534,Z1149,Z1149⟩,⟨(R (R Z1897 u33 33) u53 53),Z5742,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z6982 u34 34) u98 98),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z392,Z3831,Z392,Z392⟩,⟨(R Z1305 u73 73),Z4770,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u112 Z2064 112),Z6126,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2964 50),Z7144,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z695 u13 13),Z4090,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1450 96),Z5131,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z6484,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R (R Z7589 u34 34) u98 98),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,Z7792,(R u65 Z118 65)⟩,⟨(R u116 Z1019 116),Z4370,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u32 Z1636 32),Z5563,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R (R Z6829 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3660,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1189,Z4632,Z1189,Z1189⟩,⟨(R u118 Z1966 118),Z5852,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2807,Z7019,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z502 74),Z3870,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u74 Z1341 74),Z4818,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2110,Z6158,Z2110,Z2110⟩,⟨Z3009,Z7501,Z3009,Z3009⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4146,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u77 Z1498 77),Z5200,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2306,(R (R Z6542 u34 34) u98 98),Z2306,Z2306⟩,⟨(R u118 Z3192 118),Z7634,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z163,Z3495,Z163,Z163⟩,⟨Z1056,Z4430,Z1056,Z1056⟩,⟨(R u96 Z1656 96),Z5586,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),Z6859,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z326,Z3704,Z326,Z326⟩,⟨(R u32 Z1210 32),Z4686,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,(R (R Z5990 u34 34) u98 98),Z2007,Z2007⟩,⟨(R (R Z2861 u52 52) u54 54),Z7095,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R u75 Z557 75),Z3974,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1388,Z4882,Z1388,Z1388⟩,⟨(R Z2183 u98 98),Z6395,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3047,(R (R Z7524 u34 34) u98 98),Z3047,Z3047⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4186,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1519,Z5328,Z1519,Z1519⟩,⟨(R u77 Z2337 77),Z6600,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3253,Z7663,Z3253,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3322,Z7728,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z933 u114 114),Z4260,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u96 Z1561 96),Z5397,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6722,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z192,Z3560,Z192,Z192⟩,⟨(R u118 Z1128 118),Z4494,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5700,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2613 113),Z6950,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z365,Z3764,Z365,Z365⟩,⟨Z1257,Z4732,Z1257,Z1257⟩,⟨Z2030,Z6086,Z2030,Z2030⟩,⟨(R u113 Z2936 113),Z7125,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u77 Z647 77),Z4044,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1419 32),Z5072,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2233 75),(R (R Z6453 u34 34) u98 98),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3109,Z7567,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3372,(R (R Z7753 u34 34) u98 98),(R u74 (R u65 Z69 65) 74)⟩,⟨Z980,Z4318,Z980,Z980⟩,⟨(R u96 Z1602 96),Z5520,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),Z6804,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z268,Z3619,Z268,Z268⟩,⟨Z1167,Z4550,Z1167,Z1167⟩,⟨(R (R Z1922 u69 69) u117 117),Z5785,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 Z2775 118),(R (R Z6993 u34 34) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z401,Z3855,Z401,Z401⟩,⟨Z1311,Z4778,Z1311,Z1311⟩,⟨(R u112 Z2071 112),(R (R Z6130 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,Z7167,Z2984,Z2984⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4104,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u96 Z1457 96),Z5151,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R (R Z6496 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u117 117),(R (R Z7595 u34 34) u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3451,Z7801,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u116 Z1024 116),Z4386,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1644 96),Z5570,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R (R Z6839 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3666,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1193,Z4644,Z1193,Z1193⟩,⟨Z1978,Z5859,Z1978,Z1978⟩,⟨(R (R Z2813 u51 51) u53 53),Z7036,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3874,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u74 Z1349 74),Z4834,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2134 u73 73),Z6164,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7508,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4154,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u77 Z1502 77),Z5206,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2319 u13 13),(R (R Z6560 u34 34) u98 98),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3207,Z7640,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z173,Z3503,Z173,Z173⟩,⟨(R (R Z1068 u17 17) u53 53),Z4442,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5649,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2484 112),Z6878,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z3712,Z335,Z335⟩,⟨(R u32 Z1218 32),Z4696,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z5998,Z2014,Z2014⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7099,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3990,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1395,Z4902,Z1395,Z1395⟩,⟨Z2203,(R (R Z6409 u34 34) u98 98),Z2203,Z2203⟩,⟨Z3051,(R (R Z7530 u34 34) u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4202,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1523 32),Z5339,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2341 77),Z6624,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3260,(R (R Z7689 u34 34) u98 98),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R (R Z7737 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z942,Z4274,Z942,Z942⟩,⟨(R u32 Z1574 32),Z5404,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R (R Z6738 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3572,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 Z1134 118),Z4508,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u116 Z1863 116),Z5705,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2617 113),Z6959,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z379,Z3823,Z379,Z379⟩,⟨(R (R Z1278 u17 17) u57 57),Z4751,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6096,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R (R Z7133 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4058,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u32 Z1426 32),Z5086,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,Z6458,Z2242,Z2242⟩,⟨(R (R Z3127 u53 53) u57 57),Z7571,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R (R Z7766 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z986,Z4334,Z986,Z986⟩,⟨(R u96 Z1606 96),Z5529,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6809,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z284,Z3645,Z284,Z284⟩,⟨Z1178,Z4584,Z1178,Z1178⟩,⟨Z1933,Z5827,Z1933,Z1933⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6999 u34 34) u98 98),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3860,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1328 u10 10),Z4799,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R Z2993 u114 114),Z7489,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z714 74),Z4118,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1473,Z5172,Z1473,Z1473⟩,⟨(R u112 Z2281 112),Z6525,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z7608,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z149,Z3456,Z7815,Z149⟩,⟨Z1029,Z4398,Z1029,Z1029⟩,⟨(R u96 Z1648 96),Z5575,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R (R Z6845 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z309,Z3672,Z309,Z309⟩,⟨Z1197,Z4654,Z1197,Z1197⟩,⟨Z1990,Z5871,Z1990,Z1990⟩,⟨Z2832,(R (R Z7085 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u75 Z543 75),Z3878,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u74 Z1353 74),Z4858,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6357,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3031,Z7513,Z3031,Z3031⟩⟩,⟨⟨Z770,Z4166,Z770,Z770⟩,⟨(R u77 Z1506 77),Z5251,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2329,Z6570,Z2329,Z2329⟩,⟨Z3234,(R (R Z7644 u34 34) u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z180,Z3515,Z180,Z180⟩,⟨(R (R Z1094 u69 69) u117 117),Z4452,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z1783,Z5661,Z1783,Z1783⟩,⟨(R u113 Z2513 113),Z6887,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z346,Z3721,Z346,Z346⟩,⟨(R u96 Z1232 96),Z4704,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z6024,Z2018,Z2018⟩,⟨(R u116 Z2873 116),Z7106,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4006,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨Z1399,Z4948,Z1399,Z1399⟩,⟨Z2217,Z6414,Z2217,Z2217⟩,⟨(R Z3077 u52 52),Z7537,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u50 Z896 50),Z4214,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1533 32),Z5359,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6652,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7695 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3333,(R (R Z7741 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4290,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u32 Z1578 32),Z5414,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z6745,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z247,Z3594,Z247,Z247⟩,⟨(R u118 Z1140 118),Z4518,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1873,Z5730,Z1873,Z1873⟩,⟨(R u116 Z2672 116),Z6969,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z385,Z3827,Z385,Z385⟩,⟨Z1284,Z4764,Z1284,Z1284⟩,⟨(R u48 Z2048 48),Z6118,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u50 Z2960 50),Z7138,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4078,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1440 96),Z5109,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6466,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3134,Z7581,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3395,Z7773,(R Z113 u11 11)⟩,⟨Z992,Z4352,Z992,Z992⟩,⟨(R u32 Z1627 32),Z5549,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2435 112),Z6818,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z289,Z3653,Z289,Z289⟩,⟨Z1185,Z4614,Z1185,Z1185⟩,⟨Z1954,Z5836,Z1954,Z1954⟩,⟨Z2787,Z7009,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z498 74),Z3866,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1337,Z4812,Z1337,Z1337⟩,⟨(R Z2105 u33 33),Z6153,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2998 u114 114),Z7494,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4134,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1484,Z5191,Z1484,Z1484⟩,⟨Z2292,(R (R Z6536 u34 34) u98 98),Z2292,Z2292⟩,⟨(R Z3184 u54 54),Z7628,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z159,Z3464,Z159,Z159⟩,⟨(R u116 Z1035 116),Z4414,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u96 Z1652 96),Z5579,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6849,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z320,Z3684,Z320,Z320⟩,⟨Z1201,Z4670,Z1201,Z1201⟩,⟨Z2001,Z5958,Z2001,Z2001⟩,⟨(R Z2836 u117 117),Z7091,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R u75 Z547 75),Z3883,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1371,Z4870,Z1371,Z1371⟩,⟨(R u74 Z2169 74),(R (R Z6364 u34 34) u98 98),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3038,Z7520,Z3038,Z3038⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4174,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1510,Z5308,Z1510,Z1510⟩,⟨Z2333,Z6586,Z2333,Z2333⟩,⟨Z3249,(R (R Z7650 u34 34) u98 98),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z184,Z3522,Z184,Z184⟩,⟨Z1101,Z4462,Z1101,Z1101⟩,⟨Z1796,Z5682,Z1796,Z1796⟩,⟨(R u113 Z2520 113),(R (R Z6891 u34 34) u98 98),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3741,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1241 96),Z4714,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2022,Z6054,Z2022,Z2022⟩,⟨(R u116 Z2885 116),Z7110,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4020,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u75 Z1403 75),Z5001,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2225 75),Z6433,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u116 Z3086 116),Z7544,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u50 Z901 50),Z4230,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1547 96),Z5376,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),Z6703,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7705,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z7716,(R u1 Z8 1)⟩,⟨Z921,Z4250,Z921,Z921⟩,⟨(R u96 Z1558 96),Z5393,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),Z6718,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z189,Z3555,Z189,Z189⟩,⟨(R u118 Z1125 118),Z4482,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1818,Z5689,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6947,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z357,Z3761,Z357,Z357⟩,⟨Z1250,Z4724,Z1250,Z1250⟩,⟨Z2027,Z6070,Z2027,Z2027⟩,⟨(R u113 Z2930 113),Z7119,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z601 75),Z4034,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨(R u75 Z2230 75),Z6448,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3101,Z7563,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R (R Z7750 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z969,Z4306,Z969,Z969⟩,⟨(R u96 Z1599 96),Z5513,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R (R Z6796 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z263,Z3616,Z263,Z263⟩,⟨Z1160,Z4538,Z1160,Z1160⟩,⟨Z1899,Z5752,Z1899,Z1899⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6990,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z395,Z3832,Z395,Z395⟩,⟨(R Z1306 u73 73),Z4774,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u112 Z2065 112),Z6127,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7148,Z2965,Z2965⟩⟩,⟨⟨(R Z697 u10 10),Z4094,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1451 96),Z5134,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z6488,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R (R Z7590 u34 34) u98 98),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3433,Z7794,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1021,Z4374,Z1021,Z1021⟩,⟨(R u32 Z1639 32),Z5564,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2457 48),Z6832,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3661,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1190,Z4634,Z1190,Z1190⟩,⟨(R u118 Z1970 118),Z5855,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7020,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z503 74),Z3871,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1342,Z4820,Z1342,Z1342⟩,⟨Z2121,Z6159,Z2121,Z2121⟩,⟨Z3018,(R (R Z7502 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4148,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨Z1499,Z5201,Z1499,Z1499⟩,⟨Z2309,(R (R Z6543 u34 34) u98 98),Z2309,Z2309⟩,⟨(R u118 Z3193 118),Z7635,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z164,Z3498,Z164,Z164⟩,⟨(R (R Z1064 u17 17) u53 53),Z4434,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5597,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z6860,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z331,Z3706,Z331,Z331⟩,⟨(R u32 Z1212 32),Z4688,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2009,(R (R Z5992 u34 34) u98 98),Z2009,Z2009⟩,⟨(R (R Z2862 u52 52) u54 54),Z7096,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R u75 Z558 75),Z3978,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u75 Z1389 75),Z4892,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨Z3048,(R (R Z7527 u34 34) u98 98),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4190,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1520 32),Z5330,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,Z6602,Z2338,Z2338⟩,⟨Z3254,Z7665,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,Z7729,(R u65 Z19 65)⟩,⟨(R Z934 u114 114),Z4262,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1570,Z5399,Z1570,Z1570⟩,⟨(R u112 Z2386 112),Z6728,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z193,Z3561,Z193,Z193⟩,⟨Z1129,Z4498,Z1129,Z1129⟩,⟨(R u116 Z1850 116),Z5702,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2614 113),Z6951,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,Z3820,Z372,Z372⟩,⟨Z1260,Z4743,Z1260,Z1260⟩,⟨(R u48 Z2032 48),Z6088,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2937 113),(R (R Z7128 u34 34) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u77 Z648 77),Z4046,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1420 32),Z5076,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2234 75),(R (R Z6454 u34 34) u98 98),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3115,(R (R Z7568 u34 34) u98 98),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R (R Z7763 u34 34) u98 98),Z88⟩,⟨Z983,Z4320,Z983,Z983⟩,⟨(R u96 Z1603 96),Z5524,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),Z6805,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z269,Z3620,Z269,Z269⟩,⟨Z1172,Z4558,Z1172,Z1172⟩,⟨(R (R Z1923 u69 69) u117 117),Z5787,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 Z2776 118),(R (R Z6994 u34 34) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z403,Z3856,Z403,Z403⟩,⟨Z1312,Z4789,Z1312,Z1312⟩,⟨(R u112 Z2073 112),(R (R Z6132 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7168,Z2985,Z2985⟩⟩,⟨⟨(R u77 Z705 77),Z4106,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1458 96),Z5156,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z6498,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3155 u117 117),(R (R Z7596 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3452,Z7802,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u116 Z1025 116),Z4390,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1645 96),Z5571,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),(R (R Z6840 u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z300,Z3668,Z300,Z300⟩,⟨Z1194,Z4646,Z1194,Z1194⟩,⟨Z1981,Z5862,Z1981,Z1981⟩,⟨Z2821,Z7082,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3875,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u74 Z1350 74),Z4847,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2135 u73 73),Z6166,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7510,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z766 77),Z4158,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1503,Z5211,Z1503,Z1503⟩,⟨Z2326,(R (R Z6561 u34 34) u98 98),Z2326,Z2326⟩,⟨Z3211,Z7641,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z174,Z3505,Z174,Z174⟩,⟨Z1070,Z4444,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5651,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2485 112),Z6879,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z3716,Z336,Z336⟩,⟨(R u32 Z1219 32),Z4698,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2015,Z6002,Z2015,Z2015⟩,⟨(R u118 Z2869 118),Z7103,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3994,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u75 Z1396 75),Z4903,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2211 u11 11),(R (R Z6410 u34 34) u98 98),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3052,Z7531,Z3052,Z3052⟩⟩,⟨⟨Z883,Z4206,Z883,Z883⟩,⟨(R u32 Z1530 32),Z5344,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨Z3261,(R (R Z7690 u34 34) u98 98),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R (R Z7738 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z944,Z4278,Z944,Z944⟩,⟨(R u32 Z1575 32),Z5406,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),Z6739,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3575,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u118 Z1137 118),Z4510,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u116 Z1864 116),Z5706,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2662 116),(R (R Z6961 u34 34) u98 98),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z380,Z3824,Z380,Z380⟩,⟨(R (R Z1279 u17 17) u57 57),Z4754,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6114,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u50 Z2957 50),(R (R Z7134 u34 34) u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4066,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u32 Z1430 32),Z5087,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6459,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7576,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R (R Z7767 u34 34) u98 98),(R u1 Z100 1)⟩,⟨Z988,Z4338,Z988,Z988⟩,⟨(R u96 Z1607 96),Z5530,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),Z6811,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z286,Z3647,Z286,Z286⟩,⟨Z1180,Z4586,Z1180,Z1180⟩,⟨(R Z1948 u54 54),Z5830,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7000 u34 34) u98 98),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R (R Z429 u10 10) u11 11) u13 13),Z3861,(R (R (R Z429 u10 10) u11 11) u13 13),(R (R (R Z429 u10 10) u11 11) u13 13)⟩,⟨(R Z1330 u10 10),Z4802,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2084,Z6140,Z2084,Z2084⟩,⟨(R Z2994 u114 114),Z7490,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z715 74),Z4122,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1475,Z5177,Z1475,Z1475⟩,⟨(R u112 Z2285 112),Z6528,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3179 u54 54),Z7610,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z154,Z3460,Z7852,Z154⟩,⟨(R u116 Z1030 116),Z4402,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u96 Z1649 96),Z5576,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R (R Z6846 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z310,Z3674,Z310,Z310⟩,⟨Z1198,Z4658,Z1198,Z1198⟩,⟨Z1992,Z5872,Z1992,Z1992⟩,⟨Z2833,Z7086,Z2833,Z2833⟩⟩,⟨⟨(R u75 Z544 75),Z3880,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1355,Z4860,Z1355,Z1355⟩,⟨Z2165,Z6359,Z2165,Z2165⟩,⟨Z3032,Z7514,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4168,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1507,Z5269,Z1507,Z1507⟩,⟨(R u77 Z2330 77),Z6572,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3235,(R (R Z7645 u34 34) u98 98),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z181,Z3517,Z181,Z181⟩,⟨Z1095,Z4454,Z1095,Z1095⟩,⟨(R (R Z1788 u33 33) u51 51),Z5671,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2514 113),Z6888,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3733,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1235 96),Z4706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2019,Z6030,Z2019,Z2019⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7107,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4010,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u75 Z1400 75),Z4950,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2218,Z6416,Z2218,Z2218⟩,⟨(R Z3078 u52 52),Z7538,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z897,Z4218,Z897,Z897⟩,⟨(R u32 Z1534 32),Z5361,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6692,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7696 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3335,(R (R Z7744 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4294,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u32 Z1579 32),Z5416,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6747,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z249,Z3595,Z249,Z249⟩,⟨(R u118 Z1141 118),Z4522,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1893 u33 33),Z5731,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 Z2674 116),(R (R Z6972 u34 34) u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z386,Z3828,Z386,Z386⟩,⟨Z1287,Z4767,Z1287,Z1287⟩,⟨(R u48 Z2050 48),Z6120,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2961 50),Z7141,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨(R u96 Z1444 96),Z5114,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),Z6468,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3135,Z7584,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,Z7774,(R u65 Z115 65)⟩,⟨(R Z1014 u52 52),Z4354,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u32 Z1628 32),Z5550,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),(R (R Z6819 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z291,Z3654,Z291,Z291⟩,⟨Z1186,Z4618,Z1186,Z1186⟩,⟨(R u118 Z1958 118),Z5837,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2795,Z7013,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z499 74),Z3867,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1338,Z4815,Z1338,Z1338⟩,⟨(R (R Z2107 u33 33) u57 57),Z6154,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2999,Z7497,Z2999,Z2999⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4138,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R Z1489 u13 13),Z5192,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2295,(R (R Z6538 u34 34) u98 98),Z2295,Z2295⟩,⟨(R u118 Z3189 118),Z7629,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z160,Z3465,Z160,Z160⟩,⟨Z1036,Z4418,Z1036,Z1036⟩,⟨(R u96 Z1653 96),Z5580,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6852,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z321,Z3699,Z321,Z321⟩,⟨(R u32 Z1203 32),Z4676,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2002,Z5978,Z2002,Z2002⟩,⟨(R Z2837 u117 117),Z7092,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u75 Z548 75),Z3884,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1375,Z4877,Z1375,Z1375⟩,⟨(R u74 Z2172 74),Z6368,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3041,Z7521,Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4176,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u77 Z1511 77),Z5309,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u77 Z2334 77),Z6588,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3250,(R (R Z7651 u34 34) u98 98),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z185,Z3524,Z185,Z185⟩,⟨Z1103,Z4464,Z1103,Z1103⟩,⟨Z1798,Z5683,Z1798,Z1798⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),Z6893,(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩⟩,⟨⟨(R Z352 u69 69),Z3756,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1242 96),Z4716,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2023,Z6058,Z2023,Z2023⟩,⟨(R u113 Z2921 113),Z7114,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4022,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1404,Z5030,Z1404,Z1404⟩,⟨Z2226,Z6434,Z2226,Z2226⟩,⟨(R u116 Z3087 116),Z7545,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u50 Z902 50),Z4234,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1548 96),Z5378,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),Z6704,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7708,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43904 ok43904)
