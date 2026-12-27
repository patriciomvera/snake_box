import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s24817 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 7895990176750040891422) (lf 1171593) (lf 1171593)) (node (lf 12819226791) (lf 7453223270889304653832) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 9224263834251578359834) (lf 7583965201) (lf 7583965201)) (lf 8121147447)) (node (node (lf 927837191354318991) (lf 9298140910026889052236) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642841239) (lf 7748524300655548481548) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 9224317884044176670758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 2080612379) (lf 891801246838079508) (lf 2080612379) (lf 2080612379)) (node (lf 8523341879) (lf 801718806916775950) (lf 8523341879) (lf 8523341879)) (lf 14832803997) (lf 3424585)) (node (node (lf 160532187676709) (lf 1157554859760517188) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502109321) (lf 891794097999233044) (lf 119310502109321) (lf 119310502109321)) (lf 1117024664285675688) (lf 5829873768000938803216))) (node (node (node (lf 1188972293469110281) (lf 9371765736944066543656) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686381) (lf 5534662810227242549260) (lf 16174686381) (lf 16174686381)) (node (lf 133605092925651) (lf 7305793448880598712356) (lf 133605092925651) (lf 133605092925651)) (lf 139105067032763)) (node (node (lf 1220629) (lf 891801246032773128) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 6124985643284297842702) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 945853786202193970) (lf 14564384921) (lf 14564384921)) (lf 3522841)) (node (node (lf 119859250970779) (lf 1157516374034399258) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564857) (lf 9002920913168100835342) (lf 1564857) (lf 1564857)) (lf 14966972575) (lf 3318163)) (node (node (lf 1384489) (lf 1157540566511796298) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 6125057705276382412822) (lf 42336231399437) (lf 42336231399437)) (lf 1135039063399170220) (lf 6715317487938654404632))) (node (node (node (lf 614427) (lf 9298077846437966217268) (lf 614427) (lf 614427)) (node (lf 29140480991253) (lf 7748308127873434304524) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 9002956954059747770404) (lf 119311307530389) (lf 119311307530389)) (lf 114852675792886373586534460)) (node (node (lf 954862087519273109) (lf 945844441829752844) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107355) (lf 7453160223793056235534) (lf 12685107355) (lf 12685107355)) (node (lf 121510733439131) (lf 7748542346939895201862) (lf 121510733439131) (lf 121510733439131)) (lf 3506473)) (node (node (lf 8117414157133615939724) (lf 882795697723179044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412161093) (lf 9002686729286012026900) (lf 46734412161093) (lf 46734412161093)) (lf 1777873) (lf 3539313)) (node (node (lf 12416524425) (lf 141303619698804) (lf 12416524425) (lf 12416524425)) (node (lf 121509793800333) (lf 7453376400973216923670) (lf 121509793800333) (lf 121509793800333)) (lf 1974509) (lf 9298275989428408090648))) (node (node (node (lf 2080514063) (lf 9372062982216054931510) (lf 2080514063) (lf 2080514063)) (node (lf 134702322458773) (lf 7231871351402665394188) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 882796794349125670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1056889)) (node (node (lf 1253401) (lf 891801246435426318) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 738668412133474318) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029609626) (lf 1062960570653573194) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375425)) (node (node (lf 7010483411371519295630) (lf 1157554857747251238) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13893181639) (lf 7305658332095684329492) (lf 13893181639) (lf 13893181639)) (lf 16443547813) (lf 3244411)) (node (node (lf 15906218149) (lf 8707502788712033533960) (lf 15906218149) (lf 15906218149)) (node (lf 14027448463) (lf 8707610884998695272474) (lf 14027448463) (lf 14027448463)) (lf 139104664576213) (lf 8043564128240474112028)))) (node (node (node (node (lf 1237135) (lf 9371765731446508404766) (lf 1237135) (lf 1237135)) (node (lf 1433743) (lf 7453232278088559411208) (lf 1433743) (lf 1433743)) (node (lf 14027432137) (lf 9003074042152501477402) (lf 14027432137) (lf 14027432137)) (lf 13872528070710259286072)) (node (node (lf 82209907429036952849072140) (lf 9298276018015710412876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855785096552530070) (lf 7748542315054057996300) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 999917328870719638) (lf 1125991174495977510) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490065)) (node (node (lf 6107144219) (lf 1157559254585868308) (lf 6107144219) (lf 6107144219)) (node (lf 12819325103) (lf 7748515294555805351950) (lf 12819325103) (lf 12819325103)) (lf 6376087631) (lf 3293515)) (node (node (lf 98967590600869) (lf 1126007669787672644) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663051) (lf 945837293527777300) (lf 1663051) (lf 1663051)) (lf 62129722466349) (lf 7822230214356251344912))) (node (node (node (lf 13490069641) (lf 8043618180232095678508) (lf 13490069641) (lf 13490069641)) (node (lf 1466419) (lf 7231763265011608305676) (lf 1466419) (lf 1466419)) (node (lf 133055269994707) (lf 882795694837497892) (lf 133055269994707) (lf 133055269994707)) (lf 138005018534075)) (node (node (lf 1243022086335823893) (lf 88519813808136) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622761) (lf 7453151216593801478158) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 1125997771565744178) (lf 16711885001) (lf 16711885001)) (lf 3359007)) (node (node (lf 51129237069837) (lf 909815645750247450) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 9002956941965119864846) (lf 1548473) (lf 1548473)) (lf 761945) (lf 3490145)) (node (node (lf 10920724719606218145800) (lf 1062964971585765458) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912724082885) (lf 7231871356900223533078) (lf 114912724082885) (lf 114912724082885)) (lf 16174932143) (lf 7822131139562495524888))) (node (node (node (lf 24740957921293) (lf 8043618185729653817398) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 7231817308207136849932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 1098968476951674916) (lf 134704470319301) (lf 134704470319301)) (lf 9445872513899808129212)) (node (node (lf 47832447000599) (lf 1157559254048997388) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845889723) (lf 675618017350172686) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066955) (lf 8707809067571555745862) (lf 122610245066955) (lf 122610245066955)) (lf 3457325)) (node (node (lf 34636696870935) (lf 1157559255659610148) (lf 34636696870935) (lf 34636696870935)) (node (lf 178126521434181) (lf 7305604288900155785236) (lf 178126521434181) (lf 178126521434181)) (lf 1712289) (lf 3309941)) (node (node (lf 12483674284) (lf 6124949611188743929864) (lf 12483674284) (lf 12483674284)) (node (lf 8117504253868195217548) (lf 909809596020375574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662547) (lf 6862900449926877265948))) (node (node (node (lf 43432789811215) (lf 8043708259921224646714) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002839869819446395028) (lf 8707610877302113878028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 8707755006783841157158) (lf 1761367) (lf 1761367)) (lf 2105593)) (node (node (lf 84628054252200188107194376) (lf 945844441963970574) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 7305658328797149446158) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 9003074072938827055186) (lf 6241869901) (lf 6241869901)) (lf 3506497)) (node (node (lf 8191210140627843072142) (lf 891810593559330866) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 9002758786880050085908) (lf 40136939708425) (lf 40136939708425)) (lf 581671) (lf 3416479)) (node (node (lf 97318390243469) (lf 5682263782215928414216) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 7748434236359582302234) (lf 14966972619) (lf 14966972619)) (lf 139104933028021) (lf 9297996768450533867548)))) (node (node (node (node (lf 1630359) (lf 7600959365160463040542) (lf 1630359) (lf 1630359)) (node (lf 3288670225) (lf 9002893888271801679880) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 7305658340891777351716) (lf 16174948497) (lf 16174948497)) (lf 2056315)) (node (node (lf 114908697059469) (lf 141303082745889) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 8707809035685718540300) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 7748524321546269409330) (lf 8120901717) (lf 8120901717)) (lf 3293461)) (node (node (lf 50031738740763) (lf 891801246972297238) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 7453376396575170412558) (lf 12819292319) (lf 12819292319)) (lf 14967070935) (lf 3162451)) (node (node (lf 1368103) (lf 945864784204152902) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1125981278891327508) (lf 120410416455883) (lf 120410416455883)) (lf 1639371844329504812) (lf 8043618164838932889616))) (node (node (node (lf 110512261177481) (lf 8043618181331607306286) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171789875) (lf 8707502790911056789516) (lf 168229171789875) (lf 168229171789875)) (node (lf 48933972369477) (lf 9002902910864219226148) (lf 48933972369477) (lf 48933972369477)) (lf 1135045111048782010)) (node (node (lf 99516339658901) (lf 725164211797442572) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 666610818095415310) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 9002902928456405270596) (lf 1794139) (lf 1794139)) (lf 3260709)) (node (node (lf 86322065875085) (lf 1157554856941944858) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515697) (lf 1062927585304739854) (lf 1515697) (lf 1515697)) (lf 1827033) (lf 3244397)) (node (node (lf 11342766245) (lf 115459526410322) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871749) (lf 9002758787979561713686) (lf 130305886871749) (lf 130305886871749)) (lf 16107815086) (lf 9371765728147973521432))) (node (node (node (lf 112711552868493) (lf 9371864823832450269238) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996995733) (lf 9002704739286475030540) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307415701) (lf 7453286337776762372134) (lf 119311307415701) (lf 119311307415701)) (lf 14093889002893577273406)) (node (node (lf 1252047979033116695) (lf 725162012908371982) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845856923) (lf 7748326143371455447054) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356763) (lf 9003074066341757288518) (lf 138003676356763) (lf 138003676356763)) (lf 3227955)) (node (node (lf 52231030431771) (lf 882796797234806822) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026937276964864197) (lf 6125057704176870785044) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1941733) (lf 3424633)) (node (node (lf 1417261) (lf 5460875831733246869512) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 7305649328194964455450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16309182643) (lf 7895918118056491204636))) (node (node (node (lf 11745239183) (lf 9298140900131284402234) (lf 11745239183) (lf 11745239183)) (node (lf 34638307680295) (lf 8707664920497642422284) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 7748542329347709157414) (lf 65426781003799) (lf 65426781003799)) (lf 3318163)) (node (node (lf 101715094446217) (lf 1157559254183215118) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091061) (lf 9002758783581515202574) (lf 16980091061) (lf 16980091061)) (lf 8389369933) (lf 3195205)) (node (node (lf 270353) (lf 1098976176418750514) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 801722105451659284) (lf 114912455614661) (lf 114912455614661)) (lf 16712081577) (lf 3383707)) (node (node (lf 130303739076749) (lf 9002686722688942260232) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972559) (lf 7748515301152875118618) (lf 14966972559) (lf 14966972559)) (lf 9298276040563618513108) (lf 9371864809538799108124)))) (node (node (node (node (lf 22541666230281) (lf 9371864810638310735902) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 909801899438981128) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 9002758795676143108132) (lf 185823237144659) (lf 185823237144659)) (lf 69827243499579)) (node (node (lf 7674566190327676371080) (lf 725164211529007112) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 1062926485793112076) (lf 8120639541) (lf 8120639541)) (node (lf 8120901657) (lf 9224263847445717893170) (lf 8120901657) (lf 8120901657)) (lf 3326231)) (node (node (lf 102265185861787) (lf 1125988427595989014) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325151) (lf 891790799464349710) (lf 17114325151) (lf 17114325151)) (lf 14967038159) (lf 3293523)) (node (node (lf 100617059377319) (lf 1098987169387544646) (lf 100617059377319) (lf 100617059377319)) (node (lf 14631403723) (lf 7748326147769501958166) (lf 14631403723) (lf 14631403723)) (lf 139104127393965) (lf 9298077826646756917264))) (node (node (node (lf 221197) (lf 9371864819434403758126) (lf 221197) (lf 221197)) (node (lf 133053122248883) (lf 7453151215494289850380) (lf 133053122248883) (lf 133053122248883)) (node (lf 64327135043605) (lf 8707773020082839044132) (lf 64327135043605) (lf 64327135043605)) (lf 68727329366109)) (node (node (lf 98966516727957) (lf 882794047046451212) (lf 98966516727957) (lf 98966516727957)) (node (lf 11584834534455804051482) (lf 6124994650483552600078) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 67626072694811) (lf 909834884787814468) (lf 67626072694811) (lf 67626072694811)) (lf 3211559)) (node (node (lf 103914386137229) (lf 141297579900954) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105521) (lf 6124994653782087483412) (lf 2105521) (lf 2105521)) (lf 1810649) (lf 3441009)) (node (node (lf 11879653541) (lf 141303082827884) (lf 11879653541) (lf 11879653541)) (node (lf 130305886871693) (lf 7453367393773962166294) (lf 130305886871693) (lf 130305886871693)) (lf 1657395039200706640) (lf 9371864807339775852568))) (node (node (node (lf 112161729937549) (lf 9371909859828724056118) (lf 112161729937549) (lf 112161729937549)) (node (lf 101716973625493) (lf 8707601870102859120652) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 7453367402570055188518) (lf 134705007206549) (lf 134705007206549)) (lf 1153061709118423230)) (node (node (lf 12282224791) (lf 1157516373229092878) (lf 12282224791) (lf 12282224791)) (node (lf 8389107771) (lf 6125057700878335901710) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 1126008766682021958) (lf 138003407790235) (lf 138003407790235)) (lf 3391797)) (node (node (lf 86441664234464075638292494) (lf 909818394999078950) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 125358554316997) (lf 7748371182666264117268) (lf 125358554316997) (lf 125358554316997)) (lf 16443613413) (lf 3539321)) (node (node (lf 11879686285) (lf 7231763262812585050120) (lf 11879686285) (lf 11879686285)) (node (lf 114912858300615) (lf 7231871359099246788634) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867061) (lf 9297870667660967264284))) (node (node (node (lf 11745353871) (lf 9371900864724097204300) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 7453367388276404027404) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 9224281855247157641254) (lf 122609976631495) (lf 122609976631495)) (lf 3482023)) (node (node (lf 7969822190145161576596) (lf 141296774594574) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 7453286324582622838798) (lf 4228341807) (lf 4228341807)) (lf 16980353243) (lf 3342661)) (node (node (lf 1319057) (lf 891820489163980868) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 882786898744475668) (lf 14564270279) (lf 14564270279)) (lf 136355549839528) (lf 3539327)) (node (node (lf 11879702695) (lf 7748326140072920563720) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 7453376403172240179226) (lf 5436448841) (lf 5436448841)) (lf 9298262528114529304756) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 1237129) (lf 7822230222052832739358) (lf 1237129) (lf 1237129)) (node (lf 1433767) (lf 738665113598590984) (lf 1433767) (lf 1433767)) (node (lf 14027448525) (lf 909811795043631130) (lf 14027448525) (lf 14027448525)) (lf 66528440148023)) (node (node (lf 1187857) (lf 9371927886321861476428) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 8707754992490189996044) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917878962176150) (lf 9003074048749571244070) (lf 999917878962176150) (lf 999917878962176150)) (lf 3408145)) (node (node (lf 32437673631771) (lf 945844442366623764) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 9224173755661961019406) (lf 4228243487) (lf 4228243487)) (lf 16980353229) (lf 3457353)) (node (node (lf 99517413531813) (lf 1098986072023400516) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 7748542319452104507412) (lf 13490495625) (lf 13490495625)) (lf 1941613) (lf 8043483056850111528976))) (node (node (node (lf 1188989886728896521) (lf 8043618178033072422952) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879653521) (lf 5682236762817187397644) (lf 11879653521) (lf 11879653521)) (node (lf 133605361361107) (lf 7453367401470543560740) (lf 133605361361107) (lf 133605361361107)) (lf 140204578857179)) (node (node (lf 29139004497941) (lf 945844441561317384) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 6567707501054132387854) (lf 12416639145) (lf 12416639145)) (node (lf 14564368585) (lf 9003074055346641010738) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 1286173) (lf 801729254693158938) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 909805197973864462) (lf 1564849) (lf 1564849)) (lf 17114587295) (lf 3408225)) (node (node (lf 26940786663461) (lf 111061479899210) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 7305649325995941199894) (lf 59928551710733) (lf 59928551710733)) (lf 1135037413527748780) (lf 7895909108658213191704))) (node (node (node (lf 1155085) (lf 9371864822732938641460) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 8707538819708075819020) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785989) (lf 945846089620799524) (lf 121510330785989) (lf 121510330785989)) (lf 9445872513900345131228)) (node (node (lf 1237015) (lf 1157540562351046668) (lf 1237015) (lf 1237015)) (node (lf 16845873339) (lf 7748308128972945932302) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139083) (lf 9002920943954426413126) (lf 138003542139083) (lf 138003542139083)) (lf 3522857)) (node (node (lf 8117414157133615890572) (lf 891802896977936420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459212463857270853) (lf 675621315885056020) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2105561) (lf 3178869)) (node (node (lf 6789194545579406164104) (lf 137449758998646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886822541) (lf 9002902903167637831702) (lf 130305886822541) (lf 130305886822541)) (lf 1974481) (lf 6198817663272125448220))) (node (node (node (lf 3154255887) (lf 9372080996614564446262) (lf 3154255887) (lf 3154255887)) (node (lf 6936804533563976614036) (lf 7305658327697637818380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 9224254833649393369126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1056881)) (node (node (lf 13745439023113) (lf 909805195020738574) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 9224110705267177717774) (lf 8389107741) (lf 8389107741)) (node (lf 9224362949183415074970) (lf 1098989367672602698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408193)) (node (node (lf 8191075032088930599054) (lf 91270270599206) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14430052551) (lf 7453232284685629177876) (lf 14430052551) (lf 14430052551)) (lf 15369543845) (lf 3309947)) (node (node (lf 12684992653) (lf 9002650693891923230728) (lf 12684992653) (lf 12684992653)) (node (lf 122609439695047) (lf 747682208457998362) (lf 122609439695047) (lf 122609439695047)) (lf 139104664576181) (lf 9297969746852769595420)))) (node (node (node (node (lf 1368207) (lf 8043618172535514284062) (lf 1368207) (lf 1368207)) (node (lf 3288719377) (lf 747672312853348360) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1098962979393536026) (lf 16174948557) (lf 16174948557)) (lf 13872528070710125068344)) (node (node (lf 82209907429036952849072136) (lf 9372062994310682837068) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 828762948696850582) (lf 8707773006888699510796) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1777753) (lf 7305793456577180106802) (lf 1777753) (lf 1777753)) (lf 3522833)) (node (node (lf 50031738724379) (lf 747686058896179222) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 8707745986390446866446) (lf 12819325087) (lf 12819325087)) (lf 8523604059) (lf 3391821)) (node (node (lf 125355869667493) (lf 909835981346619425) (lf 125355869667493) (lf 125355869667493)) (node (lf 50033081294923) (lf 9003074038853966594068) (lf 50033081294923) (lf 50033081294923)) (lf 68726792233005) (lf 7600878292670588829712))) (node (node (node (lf 11342651529) (lf 8043699245025388494892) (lf 11342651529) (lf 11342651529)) (node (lf 32439284441139) (lf 7305550241306580729868) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538430163) (lf 7453376408669798318116) (lf 133055538430163) (lf 133055538430163)) (lf 1144052860663513306)) (node (node (lf 1243039678521868309) (lf 1125988426656464904) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416622745) (lf 7748299121773691174926) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 7453376426261984362564) (lf 14564270233) (lf 14564270233)) (lf 3178789)) (node (node (lf 85837127663781805736280084) (lf 1157536165243994138) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548465) (lf 945833994992893966) (lf 1548465) (lf 1548465)) (lf 729169) (lf 3514795)) (node (node (lf 10920724719606218129416) (lf 1157554860700041298) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 130306155323595) (lf 7305658333195195957270) (lf 130306155323595) (lf 130306155323595)) (lf 17114456239) (lf 8043492068447412797464))) (node (node (node (lf 42333143965709) (lf 7896107283534492270646) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593222676) (lf 7305604284502109274124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 1125990074984349732) (lf 117112149942421) (lf 117112149942421)) (lf 9445872510601273245884)) (node (node (lf 47832447049751) (lf 88520082243596) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824091) (lf 6125012664882062114830) (lf 12550824091) (lf 12550824091)) (node (lf 122610245066907) (lf 9002956972751445442630) (lf 122610245066907) (lf 122610245066907)) (lf 3359023)) (node (node (lf 52228882915351) (lf 1125990077601628196) (lf 52228882915351) (lf 52228882915351)) (node (lf 178126521466949) (lf 7748326146669990330388) (lf 178126521466949) (lf 178126521466949)) (lf 9445732885817342951584) (lf 3342709)) (node (node (lf 1425580) (lf 7453115184498247565320) (lf 1425580) (lf 1425580)) (node (lf 8707800064226900869260) (lf 945838393039405078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662515) (lf 7379409283991684235292))) (node (node (node (lf 43433863553039) (lf 8043735281518988918842) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857884217955877012) (lf 747674511876603916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470487) (lf 9002902911963730853926) (lf 52232641470487) (lf 52232641470487)) (lf 2105585)) (node (node (lf 84122774184073) (lf 1062938032275816462) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091067) (lf 7453232281387094294542) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1062964968700084306) (lf 8389369947) (lf 8389369947)) (lf 3522881)) (node (node (lf 1318945) (lf 909824992068845618) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095364) (lf 747678909923115028) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16175112393) (lf 3473789)) (node (node (lf 130304007577765) (lf 6124985639985762959368) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439694991) (lf 9002812833374113513498) (lf 122609439694991) (lf 122609439694991)) (lf 136905641074869) (lf 9371783744745506291740)))) (node (node (node (node (lf 1630375) (lf 7896107270340352737310) (lf 1630375) (lf 1630375)) (node (lf 7583703081) (lf 882780301674709000) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 7453232293481722200100) (lf 1728595) (lf 1728595)) (lf 69827377979483)) (node (node (lf 97316510998665) (lf 141303619682337) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 9002956940865608237068) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 8707755013380910923826) (lf 5973385241) (lf 5973385241)) (lf 3326229)) (node (node (lf 6107389979) (lf 909815645481811990) (lf 6107389979) (lf 6107389979)) (node (lf 17114325175) (lf 7748524301755060109326) (lf 17114325175) (lf 17114325175)) (lf 14967070927) (lf 3195219)) (node (node (lf 3691323431) (lf 1157554859894734918) (lf 3691323431) (lf 3691323431)) (node (lf 119860593524939) (lf 6051225692985136201750) (lf 119860593524939) (lf 119860593524939)) (lf 1639378441399271468) (lf 7822320286348798918672))) (node (node (node (lf 110512261243017) (lf 9297996778346138517550) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171806259) (lf 9002650696090946486284) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158341) (lf 891802894092255268) (lf 64327135158341) (lf 64327135158341)) (lf 1144052310303523002)) (node (node (lf 117108525703317) (lf 1157509776025010188) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 9224038647673139658766) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195859) (lf 891820486278299716) (lf 67626341195859) (lf 67626341195859)) (lf 3309861)) (node (node (lf 103914386186389) (lf 1098966830100152346) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515681) (lf 1098956382323769358) (lf 1515681) (lf 1515681)) (lf 1827025) (lf 3285391)) (node (node (lf 11879653543) (lf 1126015366369067090) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 747680009434742806) (lf 112713566560397) (lf 112713566560397)) (lf 139654084542638) (lf 8043618169236979400728))) (node (node (node (lf 112711552966797) (lf 7896134305132256542774) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 693631316348059660) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 7748434242956652068902) (lf 134704738771093) (lf 134704738771093)) (lf 14093889002893308837950)) (node (node (lf 10671562903) (lf 725164211931660302) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 8707556835206096961550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 1062958371630317638) (lf 138003407855819) (lf 138003407855819)) (lf 3277107)) (node (node (lf 34636696838159) (lf 891803996489564198) (lf 34636696838159) (lf 34636696838159)) (node (lf 116561924391109) (lf 7231862348601457147924) (lf 116561924391109) (lf 116561924391109)) (lf 2007269) (lf 3449251)) (node (node (lf 59926403915789) (lf 5534662808028219293704) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 7748371185964799000602) (lf 1695823) (lf 1695823)) (lf 1126034063570387122) (lf 8043492070646436053020))) (node (node (node (lf 13892722831) (lf 9371927876426256826426) (lf 13892722831) (lf 13892722831)) (node (lf 30239992635415) (lf 9002812825677532119052) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 8707773021182350671910) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 119307280490633) (lf 78073244688398) (lf 119307280490633) (lf 119307280490633)) (node (lf 12684992669) (lf 747675611388231694) (lf 12684992669) (lf 12684992669)) (lf 8389369885) (lf 3227973)) (node (node (lf 1319071) (lf 1157559256599134258) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 7305793440084505690132) (lf 119310502125765) (lf 119310502125765)) (lf 16174882985) (lf 3441023)) (node (node (lf 8707709976289488437388) (lf 6051225685288554807304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 8707745992987516633114) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298276040563618513076) (lf 8043708243428550230044)))) (node (node (node (node (lf 40133852274697) (lf 7896134291938117009438) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 9002956938666584981512) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 747687706016137252) (lf 185823505580115) (lf 185823505580115)) (lf 1702428837122097210)) (node (node (lf 7674638256168252850316) (lf 738678858701897736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 1098955282812141580) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 7748542335944778924082) (lf 14564384981) (lf 14564384981)) (lf 3408153)) (node (node (lf 119857371906203) (lf 738678859909857306) (lf 119857371906203) (lf 119857371906203)) (node (lf 466993) (lf 9224263827654508593166) (lf 466993) (lf 466993)) (lf 17114587351) (lf 3342675)) (node (node (lf 12282306727) (lf 1157559257941311558) (lf 12282306727) (lf 12282306727)) (node (lf 14631420107) (lf 8707556839604143472662) (lf 14631420107) (lf 14631420107)) (lf 1135039063399366860) (lf 9371864802941729341456))) (node (node (node (lf 614413) (lf 9298140893534214635566) (lf 614413) (lf 614413)) (node (lf 133053390684339) (lf 5682272791614206427148) (lf 133053390684339) (lf 133053390684339)) (node (lf 102762974726248130400632852) (lf 9002920925262728740900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329235005)) (node (node (lf 116558702772373) (lf 1157532865769537548) (lf 116558702772373) (lf 116558702772373)) (node (lf 11585104751533025091610) (lf 6567716508253387145230) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072629275) (lf 9002956971651933814852) (lf 67626072629275) (lf 67626072629275)) (lf 3309863)) (node (node (lf 121506572181645) (lf 1125988427864424474) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105505) (lf 7231799298206673846292) (lf 2105505) (lf 2105505)) (lf 1810641) (lf 3457393)) (node (node (lf 101716168319113) (lf 1126029660020228204) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 7748515298953851863062) (lf 130306155323589) (lf 130306155323589)) (lf 1657395039200706608) (lf 7822347312344609701912))) (node (node (node (lf 112161730035853) (lf 9298140897932261146678) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702591025317) (lf 9002749775282748817420) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 7748515307749944885286) (lf 134704470204565) (lf 134704470204565)) (lf 2105473)) (node (node (lf 14429708439) (lf 801729253887852558) (lf 14429708439) (lf 14429708439)) (node (lf 4094074925) (lf 7305649321597894688782) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 9002956974950468698186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424565)) (node (node (lf 87421577519247) (lf 909818392851595302) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 9002749779680795328532) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 3162491)) (node (node (lf 15906250925) (lf 7305550239107557474312) (lf 15906250925) (lf 15906250925)) (node (lf 14027448523) (lf 7305658335394219212826) (lf 14027448523) (lf 14027448523)) (lf 1675405039931916340) (lf 9371657643955939688476))) (node (node (node (lf 13892837519) (lf 9298122895628379537484) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 8707745985290935238668) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631447) (lf 8707809049979369701414) (lf 122609976631447) (lf 122609976631447)) (lf 3514795)) (node (node (lf 7969822190145161576584) (lf 1125988427059118094) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 7748434229762512535566) (lf 4228341791) (lf 4228341791)) (lf 14832853149) (lf 3211591)) (node (node (lf 1351717) (lf 909834887673495620) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 7453376399873705295892) (lf 13490512009) (lf 13490512009)) (lf 131956697792680) (lf 5829855753602429288464)) (node (node (lf 11879702671) (lf 8707556831907562078216) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 7748524308352129875994) (lf 7583965261) (lf 7583965261)) (lf 9298276040562678857908) (lf 9371927859933582409756))))) (node (node (node (node (node (lf 1368201) (lf 7600878300367170224158) (lf 1368201) (lf 1368201)) (node (lf 12819226767) (lf 7231871349203642138632) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 8707809043382299934746) (lf 14027448521) (lf 14027448521)) (lf 8523800663)) (node (node (lf 9346855575561) (lf 9298239989218691383372) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 9002902897670079692812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 1062940779444273190) (lf 972895731106496662) (lf 972895731106496662)) (lf 3440913)) (node (node (lf 50029859676187) (lf 1157554856539291668) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 7305793436785970806798) (lf 8523341855) (lf 8523341855)) (lf 14832738461) (lf 3539273)) (node (node (lf 125905692598437) (lf 1157559257807093828) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270217) (lf 9002920916466635718676) (lf 14564270217) (lf 14564270217)) (lf 68727060930637) (lf 6715326490739862650896))) (node (node (node (lf 10268844169) (lf 9371864816135868874792) (lf 10268844169) (lf 10268844169)) (node (lf 16174686377) (lf 6124958620587021942796) (lf 16174686377) (lf 16174686377)) (node (lf 133605361377491) (lf 7748515306650433257508) (lf 133605361377491) (lf 133605361377491)) (lf 140204578857147)) (node (node (lf 46731190542357) (lf 1157554855733985288) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 7231790287708884205582) (lf 12416639129) (lf 12416639129)) (node (lf 16711885013) (lf 1062947376514039858) (lf 16711885013) (lf 16711885013)) (lf 3440925)) (node (node (lf 15944730714125) (lf 882794047985975322) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 9224281842053018107918) (lf 1564833) (lf 1564833)) (lf 778333) (lf 3440993)) (node (node (lf 31338833174565) (lf 111059332415562) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551661581) (lf 7453223278585886048278) (lf 59928551661581) (lf 59928551661581)) (lf 17114734799) (lf 8043483061248158040088))) (node (node (node (lf 1946296333) (lf 7896161325630509187124) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 9002686724887965515788) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 9003074047650059616292) (lf 134705007206611) (lf 134705007206611)) (lf 9445872513900345131196)) (node (node (lf 30238650343447) (lf 1157554856002420748) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325107) (lf 8707538820807587446798) (lf 12819325107) (lf 12819325107)) (node (lf 121510733373595) (lf 909835984299442246) (lf 121510733373595) (lf 121510733373595)) (lf 3375405)) (node (node (lf 1302559) (lf 945846092506480676) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 6125012668180596998164) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1777825) (lf 3228021)) (node (node (lf 12550791341) (lf 5239505895649074839560) (lf 12550791341) (lf 12550791341)) (node (lf 130306960629901) (lf 891795197510860822) (lf 130306960629901) (lf 130306960629901)) (lf 1974449) (lf 6420178592157042720796))) (node (node (node (lf 5301739535) (lf 8043681238323460374586) (lf 5301739535) (lf 5301739535)) (node (lf 9002857885867424759972) (lf 7453232280287582666764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 7453376409769309945894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105599)) (node (node (lf 84628054252200188107210772) (lf 909815644944941070) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 6567788565847425204238) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 9224471026222716846154) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 141298385207334) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570236615) (lf 7748380189865518874644) (lf 117661570236615) (lf 117661570236615)) (lf 974919) (lf 3342715)) (node (node (lf 15906349229) (lf 639585921796259848) (lf 15906349229) (lf 15906349229)) (node (lf 13893198023) (lf 7231925402294775332890) (lf 13893198023) (lf 13893198023)) (lf 134706483601589) (lf 9371765730346996776988)))) (node (node (node (node (lf 1630351) (lf 9297996769550045495326) (lf 1630351) (lf 1630351)) (node (lf 3288703017) (lf 7305712368694143107080) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 6567788577942053109796) (lf 14027432081) (lf 14027432081)) (lf 16712114361)) (node (node (lf 82209907429036952849055752) (lf 9372081008709192351820) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855785096552431766) (lf 9002920912068589207564) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401673) (lf 882803391418892338) (lf 5973401673) (lf 5973401673)) (lf 3178773)) (node (node (lf 3959676955) (lf 801729254424723478) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 9002893891570336563214) (lf 17114325179) (lf 17114325179)) (lf 6375989279) (lf 3457359)) (node (node (lf 125356406538405) (lf 909835987185123398) (lf 125356406538405) (lf 125356406538405)) (node (lf 6107537483) (lf 1062930883839623188) (lf 6107537483) (lf 6107537483)) (lf 1639378441600868428) (lf 7896026197850478526480))) (node (node (node (lf 13490135177) (lf 9298077842039919706156) (lf 13490135177) (lf 13490135177)) (node (lf 1378133375436881971) (lf 7453124193896525578252) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133055538446547) (lf 7748524313849688014884) (lf 133055538446547) (lf 133055538446547)) (lf 1144052860663513274)) (node (node (lf 1243039680132481045) (lf 725157614727577612) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622837) (lf 8707529813608332689422) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 7748524331441874059332) (lf 16711884953) (lf 16711884953)) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 945844442769276954) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548449) (lf 9224317870850037137422) (lf 1548449) (lf 1548449)) (lf 106390194915959185433296928) (lf 3539297)) (node (node (lf 97318121824421) (lf 1098993768604794962) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 7453232285785140805654) (lf 114912724082829) (lf 114912724082829)) (lf 17047617742) (lf 7822230218754297856024))) (node (node (node (lf 95118293082253) (lf 9371846809433940754486) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740197) (lf 7748326142271943819276) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319253) (lf 7231925408891845099558) (lf 134704470319253) (lf 134704470319253)) (lf 2089087)) (node (node (lf 1252047977422454807) (lf 1157562552583929868) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16845856947) (lf 7231817309306648477710) (lf 16845856947) (lf 16845856947)) (node (lf 138003676356811) (lf 945864781318471750) (lf 138003676356811) (lf 138003676356811)) (lf 3162419)) (node (node (lf 34636696870927) (lf 1157562554194542628) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 9002704743684521541652) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3252619)) (node (node (lf 1523884) (lf 8707493781512778776584) (lf 1523884) (lf 1523884)) (node (lf 8707854109071898132620) (lf 9003074039953478221846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846315731) (lf 7600770212876601507868))) (node (node (node (lf 5301854223) (lf 8855419042361449857082) (lf 5301854223) (lf 5301854223)) (node (lf 9002857885867424645268) (lf 7305712370893166362636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 891803993603883046) (lf 65426781003847) (lf 65426781003847)) (lf 3187075)) (node (node (lf 101715094462613) (lf 1157554856136638478) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 7748380186566983991310) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1098993765719113810) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 270365) (lf 945853789087875122) (lf 270365) (lf 270365)) (node (lf 12101460473106039095304) (lf 7305712375291212873748) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 15369576617) (lf 3506557)) (node (node (lf 103915460010125) (lf 9002677715489687502856) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197967) (lf 801725403986542618) (lf 13893197967) (lf 13893197967)) (lf 139104664461525) (lf 8043681221830785957916)))) (node (node (node (node (lf 891803995751956616) (lf 9298059819944828796958) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 7583703057) (lf 891787500929466376) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 7748380198661611896868) (lf 50033618231379) (lf 50033618231379)) (lf 69827377979451)) (node (node (lf 114908697043081) (lf 137449759055994) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 945832895481266188) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 9002902918560800620594) (lf 8120901705) (lf 8120901705)) (lf 3211543)) (node (node (lf 120409073885339) (lf 1157554856673509398) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 8707754993589701623822) (lf 12819226783) (lf 12819226783)) (lf 17114587355) (lf 3227987)) (node (node (lf 3691372583) (lf 1098987168514752545) (lf 3691372583) (lf 3691372583)) (node (lf 119860593524939) (lf 7231817313704694988822) (lf 119860593524939) (lf 119860593524939)) (lf 132507057627309) (lf 7896107262643771342864))) (node (node (node (lf 900812294652559497) (lf 9371783754641110941742) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102816619602099) (lf 639588120819515404) (lf 102816619602099) (lf 102816619602099)) (node (lf 46734814781461) (lf 9224263839749136498724) (lf 46734814781461) (lf 46734814781461)) (lf 2072701)) (node (node (lf 117110136316053) (lf 747686058225090572) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 5682272792713718054926) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 9224263857341322543172) (lf 67626072694859) (lf 67626072694859)) (lf 3326245)) (node (node (lf 121506572230805) (lf 1157559254988521498) (lf 121506572230805) (lf 121506572230805)) (node (lf 2105529) (lf 9224470993237368012814) (lf 2105529) (lf 2105529)) (lf 2105567) (lf 3375473)) (node (node (lf 12416524455) (lf 1157559260491448428) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629963) (lf 801723204963287062) (lf 130306960629963) (lf 130306960629963)) (lf 17047339182) (lf 7822320290746845429784))) (node (node (node (lf 94568470151309) (lf 9371873831031705026614) (lf 94568470151309) (lf 94568470151309)) (node (lf 134702322573477) (lf 6125057699778824273932) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 801732001056309286) (lf 134705007206597) (lf 134705007206597)) (lf 17114816735)) (node (node (lf 12282175639) (lf 738678859104550926) (lf 12282175639) (lf 12282175639)) (node (lf 4094124085) (lf 9002704740385986658318) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 1098987168649347142) (lf 120410684874907) (lf 120410684874907)) (lf 3309875)) (node (node (lf 52228882882575) (lf 1157533967026012198) (lf 52228882882575) (lf 52228882882575)) (node (lf 125358017413317) (lf 7305649324896429572116) (lf 125358017413317) (lf 125358017413317)) (lf 1876165) (lf 3473785)) (node (node (lf 90673421238059478307602444) (lf 6051171642093026263048) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322848423588720623630) (lf 9002749782979330211866) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 2007157) (lf 8855148809891132719132))) (node (node (node (lf 96217938927759) (lf 9371864833728054919240) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258023) (lf 801717707405148172) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 9002920926362240368678) (lf 119311441748167) (lf 119311441748167)) (lf 3416479)) (node (node (lf 119309428007061) (lf 88520216461326) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 9224119712466432475150) (lf 16980091053) (lf 16980091053)) (lf 14832853205) (lf 3260741)) (node (node (lf 1319069) (lf 97867340365874) (lf 1319069) (lf 1319069)) (node (lf 13490512069) (lf 7453367392674450538516) (lf 13490512069) (lf 13490512069)) (lf 16711753897) (lf 3473791)) (node (node (lf 1433647) (lf 6125012661583527231496) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 9002893898167406329882) (lf 5436465229) (lf 5436465229)) (lf 9298276040563618382004) (lf 8855419025868775440412)))) (node (node (node (node (lf 40134926016521) (lf 9298140884738121613342) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686313) (lf 9003074032256896827400) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 7305712384087305895972) (lf 185823505596499) (lf 185823505596499)) (lf 1702429936633724986)) (node (node (lf 7674638256168252850312) (lf 801729253485199368) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 5534689832924518449166) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 9002920932959310135346) (lf 14564384969) (lf 14564384969)) (lf 3424537)) (node (node (lf 981886983952629915) (lf 1157515274522755098) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 7748542316153569624078) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14967038111) (lf 3391829)) (node (node (lf 12282355879) (lf 108862456643654) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 9002704744784033169430) (lf 1679437) (lf 1679437)) (lf 1135039063399366828) (lf 8043744265628499492880))) (node (node (node (lf 221199) (lf 9371765743541136310324) (lf 221199) (lf 221199)) (node (lf 133053390700723) (lf 6124994649384040972300) (lf 133053390700723) (lf 133053390700723)) (node (lf 102762974726248130400518164) (lf 909817292601770020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 114852675792889672658288700)) (node (node (lf 116560313385109) (lf 891801246301208588) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107379) (lf 7231799294908138962958) (lf 12685107379) (lf 12685107379)) (node (lf 104576584825608357357895706) (lf 945863681806843972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424553)) (node (node (lf 8117288054694580748428) (lf 1157562553523453978) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445588753034933305504) (lf 7305586274501646270484) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2105565) (lf 3482023)) (node (node (lf 12416524453) (lf 1157562559026380908) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 9002893895968383074326) (lf 114912724033677) (lf 114912724033677)) (lf 1657395039200477232) (lf 8043744270026546003992))) (node (node (node (lf 918828892453732493) (lf 9371927874227233570870) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702591025301) (lf 738667312621846540) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 8707745999584586399782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1056895)) (node (node (lf 118209782210711) (lf 882794047180668942) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 7748371179367729233934) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 945866980341727306) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359035)) (node (node (lf 105014032031895) (lf 1157536166049300518) (lf 105014032031895) (lf 105014032031895)) (node (lf 5839069255) (lf 738671710668357652) (lf 5839069255) (lf 5839069255)) (lf 15906676901) (lf 3187075)) (node (node (lf 12684992677) (lf 7453124191697502322696) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 7453232287984164061210) (lf 114912858300559) (lf 114912858300559)) (lf 1675407238955171892) (lf 8043537106642709839900))) (node (node (node (lf 13892968591) (lf 9371909871923351961676) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 9002893890470824935436) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 9002956955159259398182) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 7969822190145161560200) (lf 725164212334313492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341883) (lf 8707664921597154050062) (lf 8523341883) (lf 8523341883)) (lf 14832804045) (lf 3293511)) (node (node (lf 160531650773029) (lf 945863684692525124) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027399365) (lf 7748524305053594992660) (lf 14027399365) (lf 14027399365)) (lf 136354744303784) (lf 7822104113566684741648)) (node (node (lf 1450159) (lf 693629117324804104) (lf 1450159) (lf 1450159)) (node (lf 7583965257) (lf 9002902905366661087258) (lf 7583965257) (lf 7583965257)) (lf 8523817079) (lf 7527046288075924013086))))) (node (node (node (node (node (lf 1630345) (lf 7896026205547059920926) (lf 1630345) (lf 1630345)) (node (lf 1564847) (lf 7305658325498614562824) (lf 1564847) (lf 1564847)) (node (lf 14027448465) (lf 945840592062660634) (lf 14027448465) (lf 14027448465)) (lf 7986667575)) (node (node (lf 82209907356971112272592904) (lf 9372026965513663807564) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 855785096552530086) (lf 891789699952721932) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999917878962077846) (lf 1098969576463302694) (lf 999917878962077846) (lf 999917878962077846)) (lf 3457297)) (node (node (lf 3959660571) (lf 1098966829697499156) (lf 3959660571) (lf 3959660571)) (node (lf 12819325111) (lf 7453367389375915655182) (lf 12819325111) (lf 12819325111)) (lf 6376087639) (lf 3244363)) (node (node (lf 125906229502117) (lf 107762945015876) (lf 125906229502117) (lf 125906229502117)) (node (lf 7969930299079227113608) (lf 909808496508747796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727060930605) (lf 7895918111459421437968))) (node (node (node (lf 11342585993) (lf 9371765739143089799212) (lf 11342585993) (lf 11342585993)) (node (lf 16174686353) (lf 6567680478356856487948) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461395) (lf 9002893903664964468772) (lf 119861130461395) (lf 119861130461395)) (lf 140204578660539)) (node (node (lf 46732801155093) (lf 1157559253780561928) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 7305577264003856629774) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 1098976173533069362) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 51129237069845) (lf 891801247240732698) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105535) (lf 8707809036785230168078) (lf 2105535) (lf 2105535)) (lf 778321) (lf 3473761)) (node (node (lf 22542605918217) (lf 141300801126474) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 738672810179985430) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114734767) (lf 7600770210677578252312))) (node (node (node (lf 5167751181) (lf 9298113875234985246772) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 6125012663782550487052) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785941) (lf 1062939679932645412) (lf 121510330785941) (lf 121510330785941)) (lf 9445872513900345000124)) (node (node (lf 47830836387863) (lf 1098966829160628236) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325083) (lf 9002686725987477143566) (lf 12819325083) (lf 12819325083)) (node (lf 138003542139035) (lf 9224281872839343685702) (lf 138003542139035) (lf 138003542139035)) (lf 3391789)) (node (node (lf 17044242358287) (lf 1157554857613033508) (lf 17044242358287) (lf 17044242358287)) (node (lf 178125984563269) (lf 7231817312605183361044) (lf 178125984563269) (lf 178125984563269)) (lf 2105553) (lf 3277173)) (node (node (lf 12483674284) (lf 6051162634893771505672) (lf 12483674284) (lf 12483674284)) (node (lf 8707854109071898132676) (lf 9002920917566147346454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846332147) (lf 6641539521041959993372))) (node (node (node (lf 25840603766799) (lf 9371864826031473524794) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 7748380185467472363532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 7748524314949199642662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105597)) (node (node (lf 84628054252200188107210760) (lf 909805198712061966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 7231871352502177021966) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1126010965705277514) (lf 6241869909) (lf 6241869909)) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 882803394304573490) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 8707610881700160389140) (lf 1646665) (lf 1646665)) (lf 974887) (lf 3391869)) (node (node (lf 15906218125) (lf 9224011622776840503304) (lf 15906218125) (lf 15906218125)) (node (lf 113813078204559) (lf 7305712378589747757082) (lf 113813078204559) (lf 113813078204559)) (lf 139104933028053) (lf 8043618171436002656284)))) (node (node (node (node (lf 1368215) (lf 9371783745845017919518) (lf 1368215) (lf 1368215)) (node (lf 7583703085) (lf 801715508381892616) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 7231871364596804927524) (lf 14027399313) (lf 14027399313)) (lf 1153058410180837560)) (node (node (lf 97316511015053) (lf 9298122900026426048596) (lf 97316511015053) (lf 97316511015053)) (node (lf 855784546461073558) (lf 909804098462236684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901719) (lf 7453376416366379712562) (lf 8120901719) (lf 8120901719)) (lf 3277077)) (node (node (lf 6107160603) (lf 882794047717539862) (lf 6107160603) (lf 6107160603)) (node (lf 12819292335) (lf 882783600209592334) (lf 12819292335) (lf 12819292335)) (lf 8523603999) (lf 3539279)) (node (node (lf 125356406571173) (lf 909835985037639750) (lf 125356406571173) (lf 125356406571173)) (node (lf 1486237360290627659) (lf 1098959680858652692) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1639378441600868396) (lf 9371765723749927010320))) (node (node (node (lf 13490266249) (lf 9371864818334892130348) (lf 13490266249) (lf 13490266249)) (node (lf 168228903354419) (lf 7748272099076415275020) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 8707755005684329529380) (lf 1744981) (lf 1744981)) (lf 1144052860663316666)) (node (node (lf 1243039680132513813) (lf 725162012774154252) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416524441) (lf 9002677718788222386190) (lf 12416524441) (lf 12416524441)) (node (lf 9150562459341049888920) (lf 8707755023276515573828) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3227941)) (node (node (lf 85837127663781805736230924) (lf 1062938033081122842) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 9003074035555431710734) (lf 2105533) (lf 2105533)) (lf 1827037) (lf 3178861)) (node (node (lf 101716168335525) (lf 1157559258746617938) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849541) (lf 7748380190965030502422) (lf 121509793849541) (lf 121509793849541)) (lf 17047617710) (lf 9297969744653746339864))) (node (node (node (lf 112710479126669) (lf 9298077847537477845046) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973740181) (lf 8707556834106585333772) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 7305712385186817523750) (lf 134704738771141) (lf 134704738771141)) (lf 69827243728959)) (node (node (lf 1252047979033067543) (lf 725160913396727822) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001260109979) (lf 7305604285601620901902) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245001371) (lf 9224317901636362715206) (lf 122610245001371) (lf 122610245001371)) (lf 3195187)) (node (node (lf 52228882915343) (lf 801732003941990438) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377247941) (lf 693635714394570772) (lf 125908377247941) (lf 125908377247941)) (lf 1982692) (lf 3408249)) (node (node (lf 1523886) (lf 9002641686692668473352) (lf 1523886) (lf 1523886)) (node (lf 8707854107422429315212) (lf 6125057707475405668378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846315699) (lf 7822131141761518780444))) (node (node (node (lf 10671497359) (lf 9150566947541339553850) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 7453286323483111211020) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 9224263840848648126502) (lf 47834326425623) (lf 47834326425623)) (lf 3219847)) (node (node (lf 119307280507029) (lf 1098966829294845966) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 8707610878401625505806) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 1126015363751788626) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 270361) (lf 1157554858552557618) (lf 270361) (lf 270361)) (node (lf 12101460473106039078920) (lf 9002812830075578630164) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16712081609) (lf 3359103)) (node (node (lf 130304812884133) (lf 666607519560531976) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972615) (lf 7305793443383040573466) (lf 14966972615) (lf 14966972615)) (lf 139104664461493) (lf 8043699236229295472668)))) (node (node (node (node (lf 1122313) (lf 9298077834343338311710) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9002920909869565952008) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 8707610890496253411364) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727731871803)) (node (node (lf 6493974569610265067656) (lf 725157614459142152) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 9003074034455920082956) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 891810590673649714) (lf 5973286937) (lf 5973286937)) (lf 3293463)) (node (node (lf 120409073901723) (lf 88520753332246) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 9002902898769591320590) (lf 17114325167) (lf 17114325167)) (lf 14967070879) (lf 3277139)) (node (node (lf 1324087980348211239) (lf 1098987171535028294) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13826097355) (lf 7305604289999667413014) (lf 13826097355) (lf 13826097355)) (lf 130307497500845) (lf 8043699229632225706000))) (node (node (node (lf 122893) (lf 7600959373956556062766) (lf 122893) (lf 122893)) (node (lf 102266796671155) (lf 5682263784414951669772) (lf 102266796671155) (lf 102266796671155)) (node (lf 64327135158293) (lf 7748542328248197529636) (lf 64327135158293) (lf 64327135158293)) (lf 68727732084845)) (node (node (lf 117110136348821) (lf 801729253753634828) (lf 117110136348821) (lf 117110136348821)) (node (lf 67623924949019) (lf 6051207674188580175886) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 9002920942854914785348) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 121506572230797) (lf 88521021767706) (lf 121506572230797) (lf 121506572230797)) (node (lf 1450145) (lf 1125977980356444174) (lf 1450145) (lf 1450145)) (lf 1826977) (lf 3408241)) (node (node (lf 97318121808009) (lf 129753177571436) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793849485) (lf 7305793441184017317910) (lf 121509793849485) (lf 121509793849485)) (lf 1974385) (lf 7896107267041817853976))) (node (node (node (lf 112160656195725) (lf 9371900852629469298742) (lf 112160656195725) (lf 112160656195725)) (node (lf 134702322573461) (lf 7305649320498383061004) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 7305793449980110340134) (lf 121510330671253) (lf 121510330671253)) (lf 17114816703)) (node (node (lf 14429659287) (lf 747686058359308302) (lf 14429659287) (lf 14429659287)) (node (lf 4094124077) (lf 693632415859687438) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 9224471024023693590598) (lf 138003407855771) (lf 138003407855771)) (lf 3326259)) (node (node (lf 52231030431767) (lf 909818389160312865) (lf 52231030431767) (lf 52231030431767)) (node (lf 125358554284229) (lf 7453223277486374420500) (lf 125358554284229) (lf 125358554284229)) (lf 1876133) (lf 3506553)) (node (node (lf 11879686309) (lf 6124958618387998687240) (lf 11879686309) (lf 11879686309)) (node (lf 12322848423588720590862) (lf 738675009203240986) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 68727597867093) (lf 9150296715071022415900))) (node (node (node (lf 113811198713999) (lf 8043744296414825070664) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258007) (lf 7305793435686459179020) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 909818392113397798) (lf 119311441748119) (lf 119311441748119)) (lf 3449251)) (node (node (lf 7969714099905612644488) (lf 78073983582222) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 7305712371992677990414) (lf 1564735) (lf 1564735)) (lf 14832853197) (lf 3293509)) (node (node (lf 1319065) (lf 141299190513714) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 7748515297854340235284) (lf 14027399367) (lf 14027399367)) (lf 136355549839560) (lf 3506559)) (node (node (lf 11142112670088899641358) (lf 7231817306008113594376) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465169) (lf 882790197279359002) (lf 5436465169) (lf 5436465169)) (lf 9150688575524852891828) (lf 9150566931048665137180)))) (node (node (node (node (lf 40134926082057) (lf 9371927861033094037534) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686289) (lf 5460875833932270125068) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 801730901544681508) (lf 120410953392339) (lf 120410953392339)) (lf 139105067229371)) (node (node (lf 7674638256168252833928) (lf 882794046778015752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 5682263785514463297550) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 909824989183164466) (lf 16711885015) (lf 16711885015)) (lf 3490073)) (node (node (lf 119859250954395) (lf 747686059164614682) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564861) (lf 8707773007988211138574) (lf 1564861) (lf 1564861)) (lf 17114587343) (lf 3391835)) (node (node (lf 100067236446375) (lf 141300532691014) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710789) (lf 693636813906198550) (lf 59928551710789) (lf 59928551710789)) (lf 1080994217999302828) (lf 5829873772398985314328))) (node (node (node (lf 614415) (lf 8043618184630142189620) (lf 614415) (lf 614415)) (node (lf 1482805) (lf 7453160222693544607756) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 9224281854147646013476) (lf 119311307530437) (lf 119311307530437)) (lf 114852675792889672121417788)) (node (node (lf 116560313417877) (lf 909815644810723340) (lf 116560313417877) (lf 116560313417877)) (node (lf 103916399648923) (lf 7305586271203111387150) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 9003074065242245660740) (lf 121510733439179) (lf 121510733439179)) (lf 3457321)) (node (node (lf 8117414157133615939732) (lf 747687708901818404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 8707538824106122330132) (lf 1613893) (lf 1613893)) (lf 1810593) (lf 3506545)) (node (node (lf 11342749833) (lf 134151224082548) (lf 11342749833) (lf 11342749833)) (node (lf 130306960629957) (lf 882787998256103446) (lf 130306960629957) (lf 130306960629957)) (lf 13577380161132188794928) (lf 9150548914451132366872))) (node (node (node (lf 1171471) (lf 9372026953419035902006) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 6567788564747913576460) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 9002893904764476096550) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1056893)) (node (node (lf 963870386419859607) (lf 1157532865903755278) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 9002749776382260445198) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 9003074068540780544074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 122606218076303) (lf 945847192018108454) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757857351) (lf 7231871355800711905300) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16443547845) (lf 3219847)) (node (node (lf 11611185293) (lf 7748272096877392019464) (lf 11611185293) (lf 11611185293)) (node (lf 14027448519) (lf 7748380193164053757978) (lf 14027448519) (lf 14027448519)) (lf 136905641320629) (lf 7527046286976412385308))) (node (node (node (lf 113811198828687) (lf 8855419052257054507084) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642841255) (lf 7453376395475658784780) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962176198) (lf 945847189132427302) (lf 999917878962176198) (lf 999917878962176198)) (lf 3383707)) (node (node (lf 1269787) (lf 882794047583322132) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9002812826777043746830) (lf 4228309023) (lf 4228309023)) (lf 16980353237) (lf 3408201)) (node (node (lf 160532187643941) (lf 1062957275004371012) (lf 160532187643941) (lf 160532187643941)) (node (lf 14564270277) (lf 9002902902068126203924) (lf 14564270277) (lf 14564270277)) (lf 136355549610152) (lf 7895891089861657165840)) (node (node (lf 11879702695) (lf 6125057697579801018376) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 891797396534116378) (lf 5436416017) (lf 5436416017)) (lf 8121147479) (lf 7379481342685233922078))))))
set_option maxRecDepth 524288 in
private def p24817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217400180f88d6b1994335885f0cce218c2c388270cd221842a18335053a0a7c14c8d8f10421ec441e85bb9ae2003c69a437b8cca19a443088570922199c43185d70cd6217c019858510a2161c413812b0cb60ce4197860b0ea219dc342837b1ab2229c3c78553042a17ec1b581f3030615e21bdc6650cd2218442b84910cce218c2eb865b0c161d4433b86850cd6217c019858510a2161c413812b0a8e14f44d0836b07060f421b5c04300a21e3c0b8836a806704ac332866910c219ac42f866710c6196c45289a10b761ce433b87511b1e00cc42b85d70922182a019c6650cd2218409588a51b1e0dec335885f134216ec39c86770d7a264c35a84990f6200cc41085690351363e14e829f104200cc3d846b5825622941c186650cd6217c4d085bb0e7219dc3a8869d112219a4430866710c6196c2a1853d0c1618242ea85d90d6a119c41e80e7016a1ec22ddc6650cd6217c32d85ba9343084c10a882100621e3a42ec5470a860cd469a86ff80220e1a35ac0c3025619942a1853506f6264c243847310b114ae09586650cd6217c3338863069a21442c28383114914a607f812b0cca19a4430866b10be199c431865b0a8e150c29e833b065e0284233813f0baa1f943058d8d024a1d442c385850cee209c428868507a201443c7821506d71004046412b8aa2160c332866910c219ac42f866710c6196c2a1853d0a6a16742cd86b5025614a4295848f0922125424c885910ae21343d8834d08ba117c2ea80b30fca0b8c32084830ece03ac33a8d590e6e1e3c10a85be82571ad433586670b36160c332866910c2218c32d85430a7a14d46c780a11b2217542eb85d910ae20f422e80b5016e0cfc1d8834d0f621f94426816f09e60b8c1b586750d461d9c095863f01fe137442e84b9097626821b5c6650cd6217c1fe866910c20a7c0b7865b0a8614d434d86ff0e9e03941b58609018611cc24188589b23363c05085830cca19a4430866b10be199c431865b0a8e0cec19c8d910fca05b427982e31b1a190418d829d053e1d9c3b688210f6219d433d87370d4e16fc09783fd0802010c426878f0066027a6c8cd8f014219ac333859b0b3a160c332866910c2217c32d8d910c161d3c3a887570cea19dc33d87670e721a7c6ca87b102de03a400b8d590f1e085420085be9b2b199c33288630cb602cc0588857107a13b416f86409b230a7c14c87b1016220f26c7c6b50cd6199c2cd859d0cca14f419d832f1b1e36446c9c7e500a6050a6c8c5830cca19a4430866b10be199c431865b0a860cec19a84f305c619046c6876706360a7414f867510421ec439b80fd0b7e00cc1fe884c9b1f199433488610cce218c2a1853d0baa175c23088569b1b0b8c279860b0c821d3c6c5c7690ecd35662a3833b0672014404f443b8bae1244276860b087635643a746b58d6a36226c3cd8706953626334866b0af1361e37c8d859a2206026bec6b31a0f1c8437b46b59a0e35f2339c6b50ce60d2a6bec6690cd615da683c66b0cce1674332866910c2218c19a8d850a9e17446a5883d0bb219ac333859d06720cd468381e7119200bc6be800b038536162e4854e9b0719f43504d818ba208f26bfc54306760cd407c800301f935f647886650a8e0cec19c88a7013a02143c74d7b8b9e0b3c11e42558ac2172c12a4d79848e06026bbc4b5083535d633586670b3535ce332851f0a9535c610e8183038535962048d649adf0c9c29a81669adb15541ac4d6382ea13ec6b1424b8db2092a6b5c17505d20c1c19e47ff8ffe13726b4c5630319359e2ab818c9acb0d341c34d638a26152a408c4050a263584408854b0722128c1ac48bb917222ec19e4d6189ea13dc1ac4d5f87220fca41bc6e3063920462028d5f0a951ffe21384290b9a1382033c06700d601a43ff40679022019c41b476f8ede0c726afc37307e533fe33e872c8d2b33fc34a4d5d8cee1d426adc1750a0a014c0a04d598ed21c72394c67b0e5214b23b7c6e10ee21dba6abc75f0d29355600983869aa715541ab4d5188b609926a7c2c9039d25362b1818e9297252c4a6833c8db705dc69a854306791a96097824b0d4a1d4c36d4d4d8b8e153a6a5c1831a930bb41324d478aa2153a6a2c2ed043a0cf26a1c55d0ac60f1a6a0c259035e063269ec0b91a7a02fa68acd150d2934fe1578d3d894e34d269dc253017134e62ad854e9a6f05dc25580fa9a6b05dc07d416182e60c2c0b04d338b9e153a698c7710db934be16681ce8ca719743294d2d8cc616f418e873b0e7a1b9a695c44b085534a63b487369a4f1c543b0c74d0ec134961ce80569a470dd41b24d2183be015268fc1d100a934762e58a9a9a37098405f4d1988361c6638c85dd0ce21d22397c66d0e5e163249cc261031d1bf639086fc8ce719cc37c48f98cd619942d782090ace24e401e88f89a2f17342a74d158ebe1c4a383c74d0e0d344e377875d0d99344633986b49a1f0ecc1ac4d0d99e61c42683c66b0cce341a346c75d0d19342e1188d010835342639087188e2f1ccc38b4d0783c21672682c3b10b35340e20e82331a031c6439086d499ff1d7c3674cfd814e242267dc6cd19f31d743554cf7848608c267ac44b017d1b4e39986d284ab19a433382550be51c26390870899e71d7437746fb8ebe1bea4d3c567134d1ae63af86b899e319ac33282030b5d) (q (ReplayFast.packedGroup 6 0x199c44686691116176446485570cd619a4332854706760ce42bc81bf013e229c3cd808511e208242d743a78bb2210a0c3c1870af10dae1a383459afa05f2125c6690cca222c333888d066a0cbc2ea85d90bae210c43c826d014202dc05a87f10f7205b427982e3025e126414f80e90d461da434d412b8aa235d207cc6790e75039e005809c80bb048c0e8858700920174462406b8eaa1cf438140338bf615342fa40238cd619a433386650cb6150c29e886310be2184011884d07fa1254019806b04961ec40b7829f01ce209c10785870b7e1ce433b869d0e0203e4074836b06dd03e607c80430cca092c3d88023109a151c19d8339002e006c04f878e81f31994335885f004621341fe866910c2199c43180e7104e161c32d820f0b7e1cec33c87270dce1ce433b869d0e6e19d436386a300d604ac4da85d9107a0b8412587b1053e05bc0198495066a0cbc0ea817b04da028405b80e501f21f92073c66504961ec403580330cd22184011884d0256199c431854706760ce419a832f068a176441e80e710a20fec13681f3016e0e9c02b8017003e0274410800b1ae10fee3358669030e060c2c043a78cca19ac42f866710c61614334886100462134278824b0f620a7c0358033092a0ff432d80430b7205bc2a1853d0e6e1ce433a86770e161a741d380e906d70cfc1a0c0a108cd039e332866910c2092c3d8829f02de008c42684950cd6217c1fe834107f6010c02980510fca1e3c10a836b0d061a1434386750cee19e4351869d0dce1c9c07c80e687f70d04332866910c2199c43183450bb220f412587b1053e19ac42f8023109a12541fe812b0a8e14f419c832f07a207cc19f817b03060dbc4108705042606ac33e86c2868b1994334886104961ec414f806b0cd6217c011884d092a0ff4095866710c6196c2a3853d136a182c2c2875510a219e4381834106de0d1419f83d08683199412587b10046213400b801b1ab21e3a125c0330cca19a44308023109a1254095866710c6196c19c832f07f610f46bf80a1016a02cc41e87e505be0a6430583410e9e07cc33a817b049510f601986650cd2218433388630bb220f405a8d7e87f701ac01986650cd6217c33488610256199c43185430a7a0cec19a832f104e161c4da85d9107a02d4233826d01fa15541bdc1bf031501ae3358669004601aa1a2c0430cca19ac42f866910c2008c426849507fa196c14f860b0ea219dc1a0816f0d0a1f94026878f042a02321a0c0430cca19ac42f866910c2008c42684950cce218c32d8d8d06f616143c7805110a100ce0118d530cce1994431866910c2215c2eb866b10be008c426812b0a8e150c29e8335006621441e8804302ae26d42c3882700a2014c3c787e50a520a7414f829910421ec441e802b0b75055e335866900d7154c2bb40338b0a0d044c040238256199433488610cd6217c3338863004621442c2803310ae175c4da804b1302154c2bc85fb0be2068411f85c90b9626ac4b78435045e241436682610cda251c355817e8097157c1ac40338cca19ac42f802310a20fec33388630b0a13c4095866910c2196c29e833b065e01ac19f80330f1e08542df87370cea1c2c1d3804300961f940a180b708b620f42ec89b4806719943358033002e151c19d8339013a01c403985b280d700cc00b85470a860e1c332866b10be199c431802310a216140198017025614d419d8339066a0cbc193800d00220d8c0b486db122a216440480c70f61008e01980170cca151c2a1833b06720cd41978327004620840358d65001a004404e86db0f1e00643d8406b8cca19ac42f866910c2008c410829d0066005c33388630cb6151c2a1833b066a215c2eb849109da182c3a786750e3a01ac2c388271ab21e3c00c87b101fa34d4050843d067e1bfa035c6670cca218c334886110ae175c1ce812b136a154c035402382ae04ac29589b5073a15b4011806b86ce04ac33286690cce150c29a85fb0be208fc2e485cb137226ac4b7822f0d9a19b4377834713020dd44c9847f08da2162011c12b02ae06841ce8033002e0d9c2a1842f069a35944c083450dde1bc4336866f0d6e1a04019836702561994006801306c2008c476896110aa01ac0cb452b8066005c09586650cd2218433388630a8e150c29e833b06720cd42ea85d70bb2215c41e834d1aca119c05b83d1001a004c04e8d7100a9055e01980170256199433488610cd6217c33388630a8e150c29e83350b0e1ad44138d590f1e055c1e883870086014c3f2852b06f6176441e80131ae114ae332866910c2123c1b1885886f7199c332886305c613cc335885f080208540b8866910c2196c19d837a8a53199c332886305c613cc335885f080208540b8866910c2196c19d85d709220dee305874f0ea219d433b86a30d0a1c9409680890a5a03fc0a7805f1ade20220abc6650cd6217c33388630b0e209c35a8033002e19a4430865b0a8614f419d8335065e0cfc1a688570bae1244276860b0e9e19d438e843d014203f43d880a51b2503e606186670cca218c32d853506760c9c27982e30a5a04b418e815701fe059440440338256199433488610cd6217c33388630a8e150c29e833b066a00cc2c38585104e214435a837b0a560f44021805100a61e3c3f28171042a13cc171836b0d0619d4351812d025e028429484990f62) (ReplayFast.packedGroup 6 0x19dc39c80a301ce1e6c10a84010b79028e07e805c80471994334802311150176332866911160174011c29d0046209202ec66b0cca221c333888d018e161c417805d014e01343cd8401042a05c40518131014204ac11480430cd2222c32d853506760c9c05988790922175c0a9860b126a210c3a88757016219dc33d87b90d0a1a7c07280890186051c0b28818814f00c4332866b110e199c44680a30142017402186691116196c2a3833b06721fc402b816d09e60b8c09786a301ce19d4412857f0dc6084c014809d00e201bc41c881906060a7418e40a3814600c43328667111a19a444585430a7a0cd4197826d1afe118442187b910f2176467e40a3825608a401886650cce223419786691116196c29e833b066a1744053855506b2112c6bf826d0f72210c11d8499053e0b2c0a9813f01461fc2053c6650cd604ac114805d0cd2222c2a385430a7a0cec19c815b104a15fc14e80a710f2119c05980570052027400683868167028433486651116199c446865b0165056e01886650cce2234095822900ba19a4445865b0a8614f401180a710f2119c05080e700ae02ce05980b70f72210c24c815281cf151c19d8339066a009c07381c282a7176416f82490c161b643b4874e814f00c43328667111a104c334888b0cb60cd4197843b014235fc13687b9014e210a011c6690cca222c2a18335053e0a543dc80230056035469a412b8cd619944438667111a031c2c380310cd2222c32d8335065e099442185d9053225244b98241121204ac0d08153082610ec43c844b130a0d141a541538cd219944458667111a00c419a832f04ca210c2ec894912e60904484889305320b7c02e80430cb6150c29e8535135e054c43e848f0c161d3c33a86a30ece056c22e887909da1054097863d11061fc4308813109bd056e2aa835506ea266c23689c082a704ac01883350a8614d419c846902a615541aa83750706120400781c282a719a4332888b0cce22340188335065e099442185d9135e04ac0d0889312920a6416f866b110e031c2c3865b0a8614f44c2845d10f205f424884ed0d561acc305866d0ce21d3c3a887110dee19d433b841d068e1d9c39283fd0c7a12cc296412b8cd219ac2bf85790aaa04ac3328031066a0cbc13288430cd2222c333888d0bb221f42ff89c08257151c2a1853506c60e1c0018486818f00c409586690cca222c333888d066a0cbc063815304ca0e9c4da415382a6068407e4153825600c44a386650cd2222c333888d02b621e42eb89b50066012c0ab823f13020d9c0a9834682b704ac063896f0062251c33286691116199c446842f02b626041a581550dde08fc2ec82410cda26d448286cd0e22154c2f9844d0b8e26ac4dc89bd0832106c30186170465056e09580c712de00c44a386690cca222c333888d02b6210c2ec8241136a116c482415b866a0cbc6a8826282b30e0c1aa41558696054e6be817e81fb154c6c440c7818e054c007800b01f9054e09588a50062251c3328339066a056a07ec66b0cca221c2a38339067602743cd82150cb610042df873b0cf21c9c37387390cee1d4409588ed112219a44458667111a14d419a832f064e245436d81690f72206424c829f02aa054c305852d0c760c72063c05d008600c409586650cd2199c2a1853506760c9c00b800700060004125891511da05a44da88190aa6172c0a385f30be224c412b8d7f0f720314063802310fa08d4240841f02410176018812b0cca199c446866b110e196c29e853506760ce4197832703e620bc107858705c2224407e879b00ba10043f885bf02821cd439f80ff0cfe19ec36e8689030e005c001800102b2022c48a816904520b2c40c886702a60ae20c3c031025619ac33288870cce2234197833903e620bc2c380fd0f3623144a38335114a0214476800b02b7070c4b081a7104905664b78335064e00140018961050a2454139802281fb0ce42a3833b013e000404d40838cfa1a2a018c0310106155c0c54083810600c4334866b030d020e6b3803184aa010c0bd86650cd2199c446866b110e196c018887507fa020c41781850aed020e107858705c207542df8d290d8d00c633280fd0062020c3cd40fd84aa04ac33286691116199c446866b110e151c2a1833b06720cd40ac85d90bae210c43c8183105e161c452805b016e03f448287b901c6016448a80090139056612a804302f619a4332888b0cce22342a1833b066a020c3cd81590fe2016c27982e30306210c14c815b0142028c21e415b82da1a920acc54706720cec04e805f04aa010c0bd812b0cca199c446866b110e196c2a1853d066a0cbc026882f041e161c1708891136a22940ea85610d8a1b240c7867f0cf20984354876b01fa241409f86410f72038c07f8525122a05640ad88188107020c12a81df00b1095609586690cca222c333888d0cd6221c29e833b065e095442185290a56060c1fd882f0fe2161c0a189b5016e175c43c452b8aae3622294c66504aa210c2ab86690cd614f419d832f04c2050c3f883fb0af110f607e87b887f7199412a88430256199c446866b110e151c19d8339030606fc417809f00ba1e6a12ac6690cca222c14c8667111a0b7c2ab866b110e151c19d8339066a0c9c1fd82550af206fc0d8809f050e1e6c0118171042a1004300897712ca09c469643fb8cca))) (q (ReplayFast.packedGroup 6 0x1782011c55702e214f429a87e502a613841978141082a151c1e6866b0cca16bc19c8335064e07cc024809b0046252c49e88cd03a608243ef8167020a1ff2011c415065e0ce40f980230cce12ec309891d105a074c459409b8cd6199c2c24049882a0cbc19c81f302e214f429a87e502a613840a08547079a19ac33285af118a24c44de84bb10561fbc024820901361e5a0b8c1530fca1054020821282a7054c2aa83a282a7155c42687f10baa10540a9863719e225842b389b882a71f9420a85470a7a0f34011832f067207cc33586650b5e16b433486670cb614d419a8885105a22241078209013607343cc82cb02e21004132852910821d0439c829905b617ec6ae81530c9e1824247887a909b154c42843a386720cd41978327109a0e8c45d839f1099214601d88c8909b10544c083a11189210e38486b2907b1b4c11748398262016a417c339066a0c060038300904f33e40c04825839a0e6415a84b10c35092625c8248904319ec2c8481f87660e5a40cc3d10731205e0ef818a901307443744415901210542df480f848e05fa404c7e50cd6199c2a3853d0aa216742cd87fb83ce0f223f8c03b11991fae16885f08fcb039c1f285be8fb715642a747b98866105a3d8c1e703951e6e6c5866e8f1f12d420e478d85a2073a3b8c39109b50c6e16581ce8603004c0e142f787720e5a0a9c2f7060a0c0440b884f00fe03740b4408b82e219d433880b102a6022c18d80e8827b04f40a082ef01791dbe0e7839700fe0c540b3476b8946126c1b2476986e60d5a3b3c8dd11be152a3afc5cd09ae10aa3aec2a105111d5e23884188ea715d42fb47518aae153a3a7c4d703fd1d36176821706791c86319862d09f21c823a3c8c311820cf23a1c4330bb91cf62198b688e770e8c1cf8a608dd711c437547378ede194212dc1bd04b600ba39ac42f0962106a399c40d08211cc621c87248e5b004c0068ad88e57004c0068aec8e4f341c1a54725873e0d2a391cd13046118ae319862b05d61922390c2f10c911c7e153860e851f09dc119428b851e0c84145471d8aaa0dd41aa470d888e10aa385c2b10c1d1c160e0860e8e0715942b38c668e0333e437441ff8b9a10b2047c08f00a906ce19881ff03660a240cf46ff97ea10dc5a346f7886e1062377c5c705c11b6e13b86da8ddb0e0c6a946eb84f20342374c1a702f91b9e00686e580222af2371c7130dc3355c06846df8b9e1b72342c6850ce91b762aa854e8db7090c11746d984ee08ba36bc40d01391b2e12f818e868733cc1a146c98cee1b321e0c3c106b11b1e18881688d8b0e7c1a346c388da11c45d146bf8c9a16d235ecd090d651ad617a86488d57090435346a984861a9e11786a599f60602351c6f30cf6164a350c5c704a91a7e2db85ac8d3b173c167823a8d37106434ccd0d06951a5e098811e8d2704c405f43fb892e0fea059c16f01651606249858081f70abc07d45258cbe1492330c2a91a89182e330860a8c131984304412d82da04b2328c65d0ca1021e0b88086811b05c404640e982de03a2072c16f01c918f632f863c8d231b7c36b468f8dbe1a62345c6df0d251a2639086968d0f1c8434846858e7a1c32341c7530e011a063b4871e8cff1ccc3a3467d8e661a3a33dc74d0e6119e63af86808cef1d743a1452d8e5a14b233ac7270a5919c6392852c8cdf1c8c296431d8dd20c72045c1710115150e2898542882305e4208408982e20222336c4a31ac919661548d708c970aa46a5409f82f2027a04cc1790131025e0bc8096813b05e404e413f82ea04fa04dc179013504f60ba813c828305d40a0416982e605a20b2c17302c903de0bb80f68c93199c325460f8cd2183a0b1c17302c5059e0b981668c8f199432c46458cce1922321c6670c8d190633386448c7f199c321422782f2089a31dc2f31ab5185e3a986bc8c070c742968cff0dd517fe370831c8bf70c7437686ea8beb06740e745f38ee21b2a2f8c1e7039917b625883988bc3236401e89208b7f33c42df89650ad2267a2dfc5670aca25522dec80700d21e322ddc4d5073516e630e8d270839084e10989308b0b220443f8587105516060b680a5053603a21fdc0e906da0fec350456d8bc217b42a74411843e026a07dc02b01f5089e20882270139150e2018d5e8a57102427b854a8a53198c2de414382ea050a292c2e30c7d05662aa815889db156c1aa44b38a5e14cc1e64491893a1464202854a887b090c1238b6c88771724226842a81670a7c24c852d0166039220ac66b0cd203f61ba80fc853b0a740d543fd8766015a1fdc6ed0e090e9e3958688811308542008088868b13541cc433b88b60d5a170c5530a9d0b7e2b0893885731cac35342958b96153a12ac55f0a9d092e12587fb0fd604443ed424b8496203c08288728497042c081881e84930adc681421392560e8c45941d580f60e6a0c3c56306b1056e2b1835682af1cf435f41538ea61a72097c54706760ce403b809c82571b9418e40fd8aaa15da073c66b0cca16b2063c72b0d3d02ce34e87530e4902c633c8686814f00b40698d348147156c1ac405d8832340411740319afa0d22017c5610319008e3358669006201742a98023009615e42a3854306720cd40ab802f1aaa070a025c45b0095008e011805d0baa00c43348665111619ac443865b1afe1ee424c860b0ea2) (q (ReplayFast.packedGroup 6 0xdae451895d103a0dac34f88e9007a24b426c88d491cb18dc21c82470bb923561f28537064a191c4d885b50406159c4af469f91460dac4ae881d0a6e0c94269869f007a0f9432388f510af16d4101856711ad1a7e40e84d509a6215c0bc8175125e23544aa891f02f205d4690889912360e5c1ce8d1f0a6e0c9437486af0cf61644323869e91ab228c009836a9147257440e817902ea0ff42a285370a9214fc3b3897d007a1354492436b92ba25bc2a2881d02f205d41fe8549070e215c69088d511d225144d488a3007a0da449684d900ae01544d9839d03a20d1c1b586f3034219ec2c885930b6e18dc2bd8553135923564ae896f0a8a20740bc817507fa15241c388571a42134c472803d11aa23ac44b88fb06d2015c02a839d03a20d1c1b586f3034219ec2c885930b6e18dc2bd855311dd239626a84d30a8a05e40ba83fd0a920e1c48d892f1276239402b8055073a07441a3836b0de6068433d85910b2616dc31b857b0aa624ca4b7c81d11c2264401e896b89aa249a4aec81d041225724acc569123d1d1e199832d066e0c943a384d51161239647284d513220da445148e5924e0da444c48c382f205d402a484382f205d402b48258d4a08c240ec825103a210c01f801311ae159c47a4843903a210c00989589087159c4d1481d904a14dc0b981750a920fcc46188e5131a00f44948119103a0c9442148c382e605d41928041007e234c47081190ad2235c421c203118616d2412c17902ea210c005800d00ae209401d88a092cb15a445a4825801a002c4124949848208c2421c00b001a210c4128041123e15a44934843801a002c42188a100762092450c9491169210e005800d02ea05cc08c800102f201540e8839d096234840e2808107a625844c6894312a622843748843071d25862b4856512c525760bc817302ea02044aac39100ad253e4938565126d215e0bc83b910ad252e2e58238929315a445e494783e2063a49ec2531acd24e625c841c8f0f046427d81428eff15e42bd84a9055a177c30744898f0e03143bf4485842a1004294447b891214c424241618a4605a206ec5d101ba08f40b0830b02ce11ec49c40dd8ba20c4406e81671273145c21649358972106a0f7c39907b20f8c32d81ed89f6137a0f5c1ef03d609aa0f4c1e903da09aa498c419125734341a4492387da0e5a490c46f0831247605689158d161be2486c40f0139242607180a8920b0ee40f8805891f3077c0e648f189f2191246fc1d711bd23b60d88557055a063246fc1dd0362155c0e2819f060e0634150826a91b3077c0e581cd0cce21fa44ec50311392336290811a919310cc3ca48c583be07841e848c38a2a189c32348c1862e0c340e748bb895212940ad48b3861e0c1c0e748a78c5e18cc2e38648914b158c440489d8fa21914449c2eb039922461898646911b147c1868646830f0e5c2b1818707320d54251851309ea101419e485d8a222172445c1e10aba168a43fc1df102e21d443f818e911318dc2ee479b8f3618f2443c1f5039522060e681cb0316063c43d82e5110121fe172887e910b0b4408f4883839a072c440c30910ff0864135487d8a0a050a43dc18f0552062a43cc1bb031921d60ef88170552063a3a6c4fd06790f3e12f874c87970f3c29d83ca90e70da41a34867880e0272431c1cf05ce072a430c1f90442072a42fc2030395217624e852a90b3080c3c642c38586073242bc1e700b10dce1d783730679037618880dd10ab14740b44851840621443fe830b001e05a2428c5210a4616d2426c21d05ce09aa420c2a304d520d621c8348906705cc0ba82cb023120be0ba81771a751e56380834a80cf05cc0ba882f11b600f44918067038a0462380cd0d0835019e0bc8175007e25ac01b88b707fa00f449181730236135402b839100ce253c2b3897480cf25b44b385450a6e05e40b985490026003c0028969070e2434240889d06d211bc03387948d6f1c0435b482f801a002c4b48569129d20b60ba8177017520ae2e88428904b263440ec56912b120462ce859f05e2140c32147fd8406073a3f8c49b0fdf146419e47e98616145c08b81648fcb0bcc09f47e38936107c24147df87620e5a3e8c2f50b3219123d1c6450f2f1bbc324474d827202e22f1c5e30a9d1ce626983988cd7080c3d8466987860d52333c1cb06120732332c5c10b61198627b84fd0855196e02d8057043e0272327c5390276111c2f6c0bf01760aac69a43c58aa20f142f0c5c10b3d16fe1db83968047008c3a6452b804614aa248c0230921161601188108a97008c6b145478046198229ec0231ad50cf6011854a84d7008c19e426984d60ca413441db83b6072a29ac39d0bd9123e2c7858d03a20e74412441580922072052c8470f5e02943f14105820a1fa21d1c833106a184c418436186960ce66838748866b0604197c6bd08350c9e348823085b707440e542998ba210b2109c4330d35083e3e880c50f4505c626b811a82a710dc423412f85a20732073c5d10475008e011866b0cd215dc2df836101cd026e139822e809321c408187f880471f940118cf1134e2572011c0230fca151c29e809b1a86077c02481cc813719ac33285bf0b5a19a41b0882f0afd012601185bf0cd619942d785ad038a0164003812e804719942a68667004618b4168866511f219ac2d78cf10412) (ReplayFast.packedGroup 6 0x18d416c81050fee0a7c24c83a30c5e01a410582150fc2169c3fa40698c6a18bc14f865f02ea05e43c181730fa605ac2fd85ff0e1e1d042f980b11a5a1fd42d285a70fe61f84286806907ae15a40fb43a382ea05cc0438537064a26ec323824b02e605d43e9850f0cbe05e43c1816b07461fd410a84010bf6180c3ac86390c150e8e0b981750fa6143c32f81790f0605ac32887730eee1de46ae85fb0c16082c31c87e10e5216a41fb87f2820b18d404581050c5e021c0ba81790f0605cc3e983a31156006c00c87ed0aea1f721d1c001000623ec0a38918820b18d42a2853706660c94323860f0b8e18c2043c537064a184432380868207022409280e4816305e40ba8783090a0fdc3fa85a50fe5022e0b9817502ee1eac08187a4810f14fc19686110c8a05e40b9816b02ea05dc125865d082a0414405879110e21f9c3d9850f09e617f410a8211041621b441183a30ae215cc2d4886f10ca21a424c801b07fe01a433a808b0162049404345fd82ea1f9c29f832d0c22191443884f305c605cc405850f060a05dc3d981790f2219740b586130bf61de4329861510da17f4437856f10ca0ffc24b86028c2b05ac2fd874102f212143c8461382e6202c28781770f6605e43c8865d02d60a6c14f882310de15c443684010aea14a4432873f092e1ca220ac17302ea186430a8414820b05cc0ba8613020a2032433c05703e5215e10b81f29097016c02b800503b2219a420c84116b610d461347e589f61f92420c433086e2d4a40ec4fb0281206e37786469027014c43e409f843e027a402c4a708b911562278455067920061d883988fe308240e747b78732100c1cd47a78596094c11b823b0a9a0c6c0e6818d042e0c3c0ee88408a470b2c0e642058a46191a0fdc20503f609aa3c2c23b054208f23bdc3b307291d1e120869f830208c4330c1d1056a07322dec55d110107fe20185cd0cc217340ff87f10855122621f8d5288ff10d420d445f888211dc213436b896a083e20d8d270c35032e3ef851307310196104878c80c70dd42aa857a808b0dac209853f0a6e011426d84dd02e605d41688118808b01941c88843008a0fb4032404588be0dac25880c91066083c1ad84130a8a14dc0bc817302ea05dc08c82b5008a22b423f8481115e11bc3a38d03091222d406580630406200223fc00f12c90116064817502e6046415a8833041e00dc022800f1145011601b835b0826151429b848111a211bc0228d0288bf117c1f2806488bf01941c8884307da2072064c0c9006e00f445840c9915a00e446940c5856a08c2052c2030b61019e219892b0f71019605280c5019214dc1b58413096205e40ba85bd07fa01942a9853f0dde153c26f85cb08be019c2b3890a80cf05e40b9817508e2107438d869100aa046415a828f00cd117e1b5817902ea0ff4032845f002611fc13b856512d111fe2b2891088bf14fc29b836b0826137c0ba817309621a7c08c82b50016236c468828988e2340a064c55306660c9414a8288818b0dac20985450a6e05cc0bb80c906d616f40528553082614dc29f80c505ee05e40ba83fd082615140b9832d0a7e05dc26c81190c8a11fc2e582350bf202e422f447f86660c9423f40c58dde137a032c4130a8a14dc1998173064a05dc06288f5007a24dc4198065019211fe00782868193037c008847e80cb00f449b88330a8a14dc199817902e60c940bb84830512245c34f80cb0f0a019424480c90ef5032e0bc817302ee018406584888f0b05cc0bb87a70192206a34fc17902e61a7c3c5806110091a7e0bc817300ca01b43c240c5930e104c2a28537066605cc2a4832502ee0034000847f070e2674454800b001222f41b4828d122e212c40980c50f6d16f6474836b0826151429b833302f205cc192869f006e00f446588b1106622dc42b8483051222bc23882770b79215e2b3800f11691a7e29b8325115a23d401c88d309b2191c42b40a5814a0e5c46380090d3e0dac2098907115a00f448188b0918f0dac0528397073a104c2a285370962120c46a800d06ca1a7c4838375118e232445c48d5814a235400588ff0aca2072483c36b082600e401b88d31207136441985d291ff232c01b88f511d3002c00688d592c226742b38952917b11b42378916814b0e5c1ce82f702f205d41fe8d2110a60dac20985450a7e11741998175065a05dc25880a5130623bc01e89331066099406089070ecf10d43ca40a58a7e0cb4324836b0826151422e8537066605d42a48177096223243b3897f128200f449284d91066262445e82650c6e090c06080a511fd22f64b888c912cd228631b8d18808b05e40b9817502ee011240ec8bd006e23823a3c46f04e6340a107c8b7006e236a022c20f008a122234fc5490a7e1b742a7855107a10dae1b5800d11410dae40e836b007200dc34f436b86d62074456803d0e8d22861b588d5007a00e445088ac91ab0dac40e874711aa00dc34f800b11d213544ac48e9903a0dac3a380370d3e002c2b4895e91ab25ac4c848a180162282429c17902e608241f680808d3f23a426a88d286d720744ae836b0d3e1354002800712de23544ac45bd8b7a214a46ac36b12ba001c4b78005007a228e2b488d68d3f05d40bc805503a22574690817311d2251401e892d106625b434f8825056a046234fc17502ee08fc12080b91205)))) (q (q (ReplayFast.packedGroup 6 0x23d458c83e50b7e14361cd836506f215ac19e85150b590b6628785270ace13bc47a8b3316320f9416c85bf07362cc426484d3067a143459b45278ace2c6459583e507360e5c258839d0a4b1a6420b450f89de2bcc46b8ae907ca0b642df839b072e0e741a580110dea2ae438b850f08d211c41b28aed06f2132419e450f89622bbc57888d7082e2bb426484d3067a2bd4286c63f08ea1dac31b888e8a17038405e44ef87b60eb41cb44eb88ee10a2273c42f0a9a2ccc5958439156210a405e842b0a22128406b848689cb15a424b44e38882152a24cc1d1110d125e2b28af289272b642b38ae083ff134c39c81ff0735123e0208ad4871b341c684834b071a106a244c193045d026e121809a88cb0b2c11d446388ca14e4231448583020ffc2ee44158c6e164a200caeb15ca2b2c12184b71a150ffe33f86b087f72be41cf8afc87ef2b041cf8ac487af2bac57a8aef096a0e9e1cf88c887470dcc1f28397000e0e741a581550dea069c33f89e11112279a1b9cb1b06de2c52060c17702ea0304467436f8c6e17743a487450e96341c33d87611a220d2c247858903010d060e6833b8cce0b4a18ec39d06950b0e0f182c286330edc19e430589be0122181c24305ff0adc25c8d0a85fb2aac21c8b2885f71dac22e42f99a6a34dc16ec4a106c90b661f282f685ab14c426f429f872e0e6c1ce84b10f290a76351834a84972b6c1258ade853710cc21a8aae852707640fe81ca84970f941cd839709620e74464421582de0fea108c30910fd082e1b88372823b100c08e40cb8762032a102c55f067507de1bf8488839307842de41ab8a221f8a0b5c2030b690586165812081f705dc07d40f98aba03e20a8c2f31025053e2ae8946829b0c64102414b863205820a4c55b0cd104ae28187d082530e741cb41278a820f42092c5c10af1047629d8541080a0d541a9855f08c1044615e81fa8217139429784e2820f172c2fb410589f2190a081c2eb0c3e190a07cc1f1031503960f081c88167090c38c8418811b15442e08576811716ac317404982e605d408e81cf041201242f880c88113191c043c5c10b5d020e1f6839a80d30ee41cc4049809205cc0ba811d126e05cc0ba811d0092073c1018567123d01260bc817302ea021c02480690222042c3c080830faa085420080890116092c17e86510eea03e4294408b811205d40248069022205e40b9810b0f02020c3ea84010cc605ac196853f0116121439f872909d6139c3ec87cf0ada1922045c17502e605dc3cf849905f61f5a044c175009201a4085811102e60cb429f808905b20b543ec87c70c9217bc2f1408980d20124088810b02e605d4285824b0a121f342d587c505f205dc3cf82fb0fae0a7c0bc878101061f54200821502d634b2041c04900d2042c088817302ea020c2858509049616943e64083809201a4088810b0112020c0b9817501621f6416c84eb0cbe05e43c081770f3e021c2a2833302d61ca429686710eda1b046c186830c7a175404587cb00360dbc19f808d0c1e1f5a046c5d502e605dc0ba879f0a8a14fc14f85d701d20d043e7408b8baa02240b9817501621f640bc878102ee1e7c199832d0ade15cc3eb87c3053e176400c8211053a1f1c074817b014209b2044c17302ee05d43cf849709321f2c2b787d6810701a40b980490222042c0ba80b10fb20b6432f81790f0205dc3cf808702d6149c1fb83ff0f9a1f2c2d285a90ade092c3e287d705fa082c14f873680d301240b9817500d204243e44069821e01260b9817500d2202c041886d00920c14181824b0b4e20c2024c17500d21f9c0b9880b010621b4058804905c613cc0bb87b3011a21bc24c829f020a05e43c8808702d60224125850f0ca21ddc3bc87290bf60fdc10588690b5220c2044c1790f2205cc405816b0b4e16944188869041614341fb8602810705dc03487b3011a21bc24c829f020a05d43f381790f2205cc405816b065a14fc04180490c8a19242e3808b01120b7441f85ef0a9d022e0b9880b02ea0c14045824a811302cc20082150c060c740938129074e031c044814701c902ce10a80b28107085424c829f05c6020c059c151029e052c18e83a7018e040a041c2e309e6100410a8499053e180c296814d0292020c044812501650236082806902ee1ecc0ba81790f2205cc40580870a8a0ccc0fb808d05360a4c14b8823109220fc2b8810710da092c200850f0c1e05dc3d981750fce05cc405816b0baa17ac2f4886b009213bc249879a820b01a40b9880b010e05d4196853f0cbe22543cb8048811b01a417f81f7074605dc3d981750fce05e43c881731016021c0b5832d0a7e0cdc18e883702560e9c06381051b16185c4328415104600642c0886b07ae1924024856f09e614940d5886d02f610042c3808d1052010c0f9441580d20bfc0fb83a308290bfe0b9880b02ea0c1417f824b020e21220fbc17500d21f9c0b9880b065a14fc16e82e3107e07dc024441582ee1ecc0ba87e702f21e440b5831d020a15d44324105818e0e9c24b810487af17542f3804909e618f21d1c1790f22084410a88230ae221b217dc5450a6e0ccc192881b0c1d07de2f48648820f151429b832510361c7a082c01b07fe03a4092808c80d3041c0ba80690ff202c629f832d0f45022e29b8325103501a60b981750fa60bec0bc87830116) (q (ReplayFast.packedGroup 6 0x143a125c24b15b918561cd83970a2213dc26f461395e210cc57645f587c60c622b5c0550dae016a272c26505de02ea0cec0b3033a1392141c5a1044e016213fc2ab094234d20cec19d085e1e0c3cb882d04fd06762a88783033a0cfc141800f000a193c1b98797049e19442fa8d8086e715240ba866286df0bbc176856b06e50ce619c88e4833b1e0c0ce88ef04fe1e5a0cec7830c2a1e5c2a6819d06dd0dce19582ef05da027402a427f849e153432881cd047a073c13f802285070a0c1b982db0e7d179e1cc83970a26137a1b9c2830866197c39f42838aa20dcc11f85e715b62c441418b148bcf0dcc11f85fd001e179c5938b1d05070a0c39245e78aca2b242b289210e2233cc30c43738aa20dcc5948b17001e184a1b9c23f0a9a179c56d88e116260dcc3bb87590c3d179e2f3854d05861cb40cec2cd033a34ba3bbc54d05861dda242c6370909179e2f3878306de1e5e3c8872d84ca06d4150872c8f230bb417281cc86df08fc2a6824f06de23ac32881cf033b067411e436f86de23ec3fe8651858a19423c1c2690f0209b40da827b0e591e0615e82ed03991de6490836912551dde134826d059a09ec11e4775881a0f1a30dc6370c351d7e3ba875f0bc51dd646b823f15ea18dc3b981d10cce0a4c0e682e504d60aac12780bb02620b4a3b9c1810b2615c633d86ae89cb13942b8461f962e2c5430f8af68edb340420c4759849e0b3469781cd047a1cde187802285fb15a458b40c18ad22c62059c0c1016610bc2a6873705fa10a421580bd00261284288800f090d0bf600982fc891f04e40f1805485fb10bc39b869305fa123c2198ad100822c7217ec2fd0e7d123e2478b2085fb0bf42b2874188662cca39fcb1708662c4a39ccafb08662bfa39bc0130e52159458b8439154d1ca6599843915611c3e2a08663878e196a174c11505d115ae02d840d00a9139e183826a86330eb418c42fd89ce15942b5429b85360bf2174c2e9027d188631082eb0c8519761cd87b70fdd058e28b816281ef03dc3d64653862a05a2059c0c1002602ca31cc17702ea02e2318c21b013917ce2f98aaf04822bfa30ccb310e4a2c8a059c5510166198a271c233034209bc0cf40b38c32030405986150ca6001431c870f0486138c39486310e49138e32984e30e1d18fe0e88d8489c7090c27182838df2344414144e386960d241ce8399072e1ce431f884b06e60da44f089e70c6e13bc27188468c33198c2a8865d018202cc30a800f000a194c2f986190c721c3c39b85dd0bb61cfc3008b2313ca2b2439280e312391cfe11786a70daa162c39347378e961a7e68886910d3d1cb6101819e8e532c4438cc56516451c3e57b86c98aca2c02351c17f107a1ac233ac5c3081215fa31fc4f90c7d19a610188628ca30af4328465d8cba198e58b865f8aca2cca32ec0c10cba02ca328c26b03f2194232ec6150ca617cc1018863039607440c086b31a0e0d2c1ce8399072e0d1442584bf027d194e2a680e7047209ec13f819d0c2e194615e81cb0c7b07641354639962a15945984619954e1594558461791ea1594470461595b617f62b28ae08167030400980b28be7090c1238aa28bd31c041a440b381662c4c16dc56516550a0e10182db0301066e36485dc816703042f485f3033615440598b11162a1c9437a8717001e17f420c40b38aa202cc5908b2f0e4a1bd438b89210c2902ce2a685510aca0a0c00785650aa202cc1fd8abb0bf714f41a540b3966217ec059428384722cc459182830e4a2b2429ec6f50e2e24820cdc5e9067e15342a88617162e2c5430f8af70c3208e411d82d904f6066c22e84a7094a128c05c857f0b8a14f230fc2430c3e0d2c318c6f91a221a440c0866119ed187e1ce83990962106c68c87110b16209a059c243083202cc3888cf919e606042c5834a8c33003c55f854d017a08e42fe80e104de106468a80ce8c2f159400785fd08321c44679834906d200144f24615801e2b1a2f9c0c10bd2003c2f98aa7153a11bc20c871119e60d241b4800513a117ce19f84630be62c5c309cac708de10643888cf306920da400289e28be717f42f9460b8d221d1a301c46f158917f62fd8abf08e22c622fdc56508de2b222f9c24708f621122f4c5e903221cb22f7c2d908b917a656d85e795ba179c37a87170832003c2378ab686bb1c6c37c841906ba0d222f3c34906d200144ea45e380822b2a2ecc3690691175e16685f08b1304c416c845d094e02e216cc4f509fa0e62060c4e505b216242eb8567018210bc2a68af115d210cc21c8aed154210a405e80bf08fa11e423a813b067a0ddc2e1800701f634d4159857e8baf10bc5998b2308722ac405f85bf8262010456b458989260b6427285710b12159c2c38af115d615342a88aef0e4a1be4348804115961b6c2328ae48b132ccc57985511646153459887250df216242dec01115911626348804115ae119404d8b008b0f004455c458196462cac20c871119e61c942a88b308ae32ba4296c56716310b6627282d90a5314a42b3852c818310bc4778439018115ae217854d162e10cc21c8b13154e10a405e842b0942035c26484868a5b10bc277854d11ae2bc4574843307ca2bb42df839b08521324296452989de23d45998b190a5210cc1f28b2b0b7e11e4296c47506790b66272850f05b211a42b3852989de) (ReplayFast.packedGroup 6 0xf458848fb87d20e6a18ecd07063a168a475c00b162d1c96121869f0a6b1c6c37c853481371c9404d48db837e359a469c00d11a610cc01e8b3491a70f9407f841307360e5c30a84b1073a0d9420d836706870d0c38842ff856e330c4698433126a0bfc38d823f0d2208cc6b3827303623192309c41301fe003446b82b7072e18541ce861306ca09cc1b382330daa341c1a348d7856e24d401e871b0d2208cc1398ad906062bc246ac03914c5234e61583031985232e01e8ada918f00f458b46138866104c635800d007a184a45ec00d18d522de0068af4916b004c58b48ab8e361be440646238736188c2d641bb8c6a06ea2f1c63b073106ee0e885a2822711bc13b85e30226043c0dd828e8bc711bc2f1841c8b7f16fc38948a98aca15a43778c869147159460f47d78fae307a450c56719890aee69882ba8e0312d438047258f5a1b52380c7010e4922560058b1a8d7f08241f686bf0c39223e2b38c96911330cc4ce888791b22a1a43fc56717011b0e61986c304ee0922144c277051121c625c8cc690df159c2b48b8090db2ffc435c041198921a601e8b1890cb137c1cc484b807200f451a484997ae159c5e74845807e00dc537483f83ca040616081cc8157040405542238446027241ecd15083120de2e0857a8913122435e476d88e210cc3b686da906b079c1dc859e906309dc238824880bb09dc238805c905b10d41cb839b073a12c434c847e9053038c0674827874229a21e2c1e7078903de05080c3002e038c07b4823808200f458e482189f2166a40dc2430d3d0c0e21983028bd312e42f44305864a14fc19682d3060916462c8817c9027091c450480d886a14d2405c96311b229aa3ebc9750fad200e46b88d914491fe60ee86ca872b14ec299840909be0e523fbc03b148d1fd6238876d051d1fce01f803b14491fbe15a81ce8fdb038c042877c8fcf159c64f47e383be063a3f0c56718a11f7612288888fb323640ef88c28faf236453a4127824e120a094c3d302511eae2ab87aa80d71824035836c8f131e2403088028fab038c05647d38aa632523e8c5510aa62cba3e7c39d068d1f362a8855319a11f2e26c80688f93048c05747c789b20e623e2c03914590f5e07183d68f8717d426684c306c51ece01e8af68beb0e6c2fa83988f5b341c6848535869614d420d47ab8aa630c23d2c55318d51e7e21b841a8c57153431546518aaa19423cbc53102d105be2a8879e82db15443cb40a982da05bc05447a38aa21e8a3cfc5570f3d1e8e2a98c828f3f154c622479b8aa21d0a3cbc55317991e0e2a8855317151e062a8855319bd1c9e0a387268eef00f4526475f8aa2154c65147598aa2154c60447438aa633a23a0c1d31af11cfe34686cc8e5b0bcc0e64729886e24821aec43506b91c9e23980d08dc30e7439346d98e96239236bc4d907351af6120817e8c173444305462787da1fc4104839b0c4e16d2328c5530aa232fa31fc273046506ee37086ce831306ec12c81888c7b18dc3a14619847e05fa2f4c4330bd116462b885908bc71c4c68185bf9aae169e08680d08b1b19ec2c6438188a20e022c0c245015914f62b28b0e87030e041a9450f8d7a203a286c369106911f61b4843307f510061b4843507f714f41a443f7859a07321ebc247087202b448a834a86ef208437943738412072a084c109015d092e1ce879483df015402c8505027d06760ec81cc81670674009819d016615440f7854d049610bc214847d06e6124c0038376874704c405d43778a9a10bc214827f06ee159c3948b230b7e02ea1bbc42f15e22bbc5758439073e1d7c55043738a9a10a423a847908fa10ac25f800704fe0d8c1968175066602ec136436386320cf41ec839684970d8c2b3823f0496124c003836316462794598839f034e05521b1c24b092608fc5788aef15d61c9437c86f51a2219fc0c085dd03a218dc57a812f0bc5092e0f7823f09260d6c125856707ca0e6c26983a31665092e1ad850e83df0f5c008833f06c6001c11f81ef06620ccc15482ab055a093c125849307ee0dcc0c081d10ad604ec1bb80590cea0f1a1bbc227013a0ddc2bf43f78c26159c39643738d621b4c3598d07069618641fb86d907f5092e19f800706b6092c1b982b5080206040e8856b027613bc1f2850c88031acc3588d070da61004118873886e707341f2839700a616020f7c33f000e0f5c1b7826503de0dcc36b41ef800e0f5c1b782650c9e07bc419863d0a4507be327800706de004419f85a7059a07bc1db86510a8a117441645a78c9e1534146823c87af001c134829b047e15343c0826d06620a8411e82b5059a0b2c2d383d70ace2cac5988b3316462cdc1b5c63706d5169e14d835b049607bc1ce83ad076e0d2c04e813f0df218fc02a41ef83de0e5a2c0c0bb0ed61174294c53b09fa196a293c00706dd10061a5839d07ca0e5a1b1c469067e149c24985290022001c1b1827f06de0dcc36b826505520ab42bf82270b4e100409880bb00ae13f420583c688030ad423484010e7e184a200c4690b02159c578840115d9169e2a681cf0b4e1c841eb873f8ace16062c0872d8e822caa36bc24f0c9e1946149826a86e714fc1b9464f8a9a0b1411e861f861e073a294c52708d2153414d82690f0209b4150823d059a0f5c2b3858087af2bc41eb8aec8a4f11a41ad85290a4e))) (q (ReplayFast.packedGroup 6 0x157c34f46438b9210aa039c057080e01cc32d44ff8aa217042cf859b05ea13fc321472589361972367c4f50936144419e469f8d3e0d5a35bc85d075e12441cd469f86b22174215449986ae0d5424d874c86c70ecc1aa414589320f941cd84b1072e0e7402281450d660a7c219842f105a00342b3809b01860d8c01e8b010c322cca1b1c00707ca00341b1861918162e3c347c2cb0b1118662a9829486c7010c1b1855316e21f5c5f68a0f0d26069c30c436397d62dbc16e813106c51266003800d0ace0f941cd8397053e12c41ce81450d66212c1f28397073613dc04d80c308260cfc022849908661a7c01b8433001a159c20989e50d1e154c2a785cb16011a3e39c8adf0d1e2b5234fc5670d3e154c2a78d1d14e91a7e53989cf14b62944347c8090a4517d60df893c8bbf10cc29a402f84c200ba04dc5690bbe159c04d82730bea10cc3d686bb0daa08bc119823f056a073c0fa81970342359a2fac09b02f6043419f87ab17fe17d4429820907da22042d8839b072e102c26288c48beb026c0bd87ab163205ec01b88888bbf030c04d83e508260cfc1cd8397008a13dc24cc1c90aae1262293c1310ad5126646c83d10a660e562a0840909060d9204dc1910ad2026a17fc405072908862a6877e824b003429341138aa2049204dc1130136005c11083e5073601144168397073604342b38849099e0bfa1b1c29701750bfe1ce84b106f20d9423482ff16b90b761b184cf0be9088608680c317a200541f682090fe20e6c1cb85b110c6072c3328117044207cc0288080828b341c6848347028a107214bc4ab05b90516234836706c9044e04d8273034e126411982b5039e07340fa81d10d6e065a04dc09b0226245460841138226001c00689d7021a27d40618a0b08e209dc14b843507ca27ac1cd84b1051200dc15a85891391044e503800115d204345ed891718d61e94636847104ee0a5c217843516c2153c2ef803714c5026e139810d01360514003800d13e6226c4ea83e507360e5c25884cf06f20d94234841d1a061c4c01b82b51aae271c0e680d100a6044a1bcc3790a550bfe20e869b0e3610bc17f41458136159c619409b8136001c086814508d211c41f2839b072e0d941bc80450a56133c4fe414584e6043414b842f086a0f941cd83970962107468187130e360ad46ab82ff039a03444f481510227051408c409b8186044c00a868f08e2026a2c4c131039e1a5c08c8207099e05a204dc0c3002a026c139810d16322ffc01b85890aa6153c54384ef0d3e14d4455842f0bbe2e0234fc99d1a221a4434f82330e8e08fc15a8b810d2e1a4c26784c508a60cf22c4c229067e2a142c48535115610bc36745898452104c68886910d3e1d1c11f8b7f0b121b3a368c13102311a3e086827301360a5c2178435022608a429680370d1e1afc36785530a9e21fc2efc55302621a4c05d85df005600b42be46cf96fe04c434980bb0f221b0e15582648d7f159c543468f8ace2ffa089c001022628521b1c5f5098a0d8a17fc2730d1e1a4406782ff045d16fe2178692852f14d4498869b0d1e1a441fc80cf045e0a5c12082148b4f07f4135450b8b8e1f6a124c2090f62298a094c3670f9d044e3f883ed056a0e6c2588288821f078416f410d825204340208113021e00f40058b2282530434089810f08de0924377800b000a00f459b812913c909260868113021e092401e800b13ca11f459943fb856a1ff2124c005021d04a61b48129127108ae2b28c1a821f04342b48113021e306c2ab80391015043e08680410ad2044c63b846f122e169c3478d110d221a7c2858747049208ac5058b6b06d204a41fd841d085e043a2d3c71b127222a4644450b807a0004579430383a20ad40e3410f821e1a3c3488231019a0bfe11f850a82531c4c38886fb19e60d7c09483468493169c119410d821a004c08682ff08e209dc01e824906061bbc44a430388e209dc01e88eb08661fd42df841885ff043401e800b1631043608682ff0aa63534181847104ee092401e8567116d0c0e181803d001a2bca181c2730aa6353400680070c261b0c24c8233056e0c0a24cc1a70d9e1b3435c8cf9032e12643744613807a2792181c03d166d0bfe08682ff08e209dc12485670aa6353463742ff821a31b443586ef04e6336425c82b710d208cc36887610d7d026e219809a821b0bfc18184330c2611c43b687f508321a6c01e82b50e26355c086800d039a2b640f0855710060e9457746138c261b0e01e800d15c223d42ab88d91095184e2198725008200f40068b2288f7155c3ec42ff860610cc07f82ff10da11c43fa8419007a0ad43898d57021a1fc4574410d821a1baa17fc2ff0606184c20980c308f610cc114828b01fe1b0c23882770fea1a6c15a839d073213343b7810d100d1b0e4ce8c330aae00e44434613886601043b6872519890c0e181800d0c2600f42b38af08c2700f4599430399aa159c63542ff85fe0c0c3098433082608a42e9854f001a00f42ab88d715c5184e02086c3082608a42e987510c250c0e418843300820c0c3b6872519cd20c60bd80410c261b0e671883119c9184e17f83e50c26234a17fc6c300820bfa361c919082608a42e989170ea2030c3618c34923333544188cd6922f10cc39242ff85fe331a48ac00713fd241e0e88772920734d429c814091ff) (q (ReplayFast.packedGroup 6 0x1ce2211c01b0e6d105600d87ac87ef006c36743e78036139a1e4c01b0d6d0de600d837885bb006c16e438780361f0a0ffc01b03fd0c6600d8318867b006c22a41118036044219bc01b0f4d07a600d81e883d7006c0f541c9803607220fdc01b03f50cce00d88de865b006c441432580362132182c01b1101084600d82108603006c452420b8036082a0c3c01b030d008e00d8022852b006c295426d80361242135c01b0b0905de00d8d7282eb006c2a3410380360cf2058c01b04d5027e00d80b1013e348a058c3a9072d027e367839a8093014404f401b8b4a006c4748617007a253c00dc10300360cb4192817500920b4c1ba80b082eb14dc29f817509c213742e686dd003505d60ba8537087a1514269848300360f94691417582060c1400d859508461b72081c01b0206158c2a78103105e006c2a2853f0b96174423085948207004c21e801b000e0ccc19b8325051a070c2aa8375020615f42e585950bd608e20b9c5c10b39006e0b981750c4a006a081c54506660cdc30783010af903262ac8294808b040c2ce401b82ee011400d8083019105e62e68d4681ef12d43b3401b81ee006a0bbc26d003614fc2a480f70791006e00d84b102e605d40bc803d02ed05e608d89248037006c0bbc17711b9006e2cb801b12fa18ac4244177801a25e40058638803705cc0ba80450036046c3fd401b808a104c1f3843d0a8a14dc0bc854902ee00344bc848108de1e743de8001113e0e1c00d887684db09b41fb84150f8e1e2220ac26d12f6210c01d88b884db10543cc877d10a609b41fb477d8f321df2136c17302ea05c4136477d808a00ec3be89288fff192c01a479991d203fc07b80c887ef1e643ff83f7106603dc02088be906720cc3ff83f7007a248c456483381ee1e621fbc3f710661ffc3cc885381ee22c23ffc7ff10a600ec01c892890a720cc1fb47ff82e605d43128923008603223ccc3f710661e2642188b9007224921fbc5a507ed165e01f897a882b01141cc43f7864a0cb4169859687cf10f41fb89130f1222bc02280370736234400583e708291e2621e83f7122605e40ba83fd121e03de07b884287ef0e241fb800d087a244421e87888dbf18dc3cc40f781ee230a316c6370ee518ae26a877c8b4b05cc0ba862488cf07444124415882a242a1fbc43d11a200fc48940b18dbe0d9405883e507ed02c636f83650dde151429b833302e605d429f860f0b4a119c02481cf023216ac04683e501621ffc26e84230c59169636f8365000e004c377843d0a8a0ccc0ba853f0aaa165468b85770afa118469e86590b52072a233c6df0b4a173423384288b4b0b4419985450dde183c36f8007002623a40bc81750a7e0cdc22e85a50a9a15f40e18d210191169619985450dde183c1b28007002614dc29f83370a9e351c3a881c307ca15fc3ff85a50c55212601e89248dbf011436f47fb924a00f446e46df8a6e10f42a284830ff61b7c2aa854d08ce10aa3fdc43d0a8a14dc16683f70092134c24146df887a151429b8d1709050fde2a4853f0b9e1b7c6998d47078e155c0bc8175065a0cdc43383f68f13002c2b4890a8c7315a44a8443d801e18e400889530ace10f231cc00f12c1119e2a28333065a14fc2a786ef0aae099431c84668efb05cc0ba811a8de70ec42764673856a186a312c0450235165e02280488b2b0dd46a943058a6e0c1221ec011133910562b4891084db14dc0b981750a7e046c08c82d109b503de19f85490a7e23140e8839d02e605d407b8415008a012408d8001000e165c424833f0a8a0ccc0bc8173065a14fc21e846704da165401e88fd1266091c21c87888b2b233c4778d79087219ca21ec17502ee18e405d823f085e361a20ac00501ef105402280f6882b0cfc2a4853f0ff60f1a07bc17302ea046c19f85490a7e23140e8859503ce020c07b8897007a226207bc39d02e605d408d808307360f94024877d0b2e03dc3128369068e1bcc33d8565138626fc20a89b681ef0124199832d059a099431c80f70aca24dc01e88f481ef151429f833f08ce0ccc196826512a6250c4cb8901001e10f421c80f712211df62b48625924e00f44704597865a0c94377861905a5165602481c5067e152429f88c5065a0cdc0f985970b2a01242a7877d0c4a16ba3bec537064a191c2d7401f803e1df2425cd0710e5212649f8569128520c6077845301750f063ae83c10ed20cf23aec45108ae0cf238fc0f501791a0627e84608cdf1a343ea45f9894a183a222c4a90e3d0dee32088f1088a19120c2c4a1094e10a20c1c183030a17e2131c55706f5059e187830906420c7c13682630b9608f20b2c1650012059a11ac2350eb912ee25d8bf910e2330225dc66f199e12ec5fd466f896e12d460044bd8cde1a0425e44118ac6062a026c2f3009a104429d814088230134208480b800605a2404c1df038d06de0eb81b703151116222864289cf0a84273473785420fdc39b8d2e81c3038421780bc8a0302e405e85010281201e2e5823a8faf159c67347cf847e1f523d6c4f50a2a0cf22d3c2070b4d1eae43085ae84030b1410081ce8f4b31cc62c83a514c91e462e8842a8e4b0b64392472d8e5a046216ac4f505aa11823bfc73d18b6317c21b8b5e8e7b1dfc39e8b648eff10e421a8c7c8edf07740e6476d8ba208e23a6c1d703f2072a39cc5c90852) (ReplayFast.packedGroup 6 0x4c008809b8f46026c0b6416f82de1f4400687cd119e05bc00587d082df23640b7875f11ae148a0fcc5530aa228720b7c8d703f21e8c02f816f0ca200f43ac80370856234c0e581cd056a0c9c3c1883907c60ee410d87430a4e026c001816c91af34440b78651067e07440c0823f007a235c3ac41f983f2236601e875883f305bc3288d1103f207440c0823f067e235e21582bf0ebe09043c1803711a61a4c44282d9094e154c22e41f980be05bc0e581cd03f20ad401b803d0eb20afc3af83270f06234c002852691a71544468c553152d233e2b487a291871f4445fc00b001a1e8c2b487cc896f12dc3ca42bf8a9a193c15f42eb86120baa399c1e30399014602887328b330bd42cc885691730aac01145e185460aa43b641998546066204cc40d01310fb62a885e08107020c49183ed0fe208243f480498396012404048b78aae154461748b197a600f456e48af8f6e0e641da8102915b051c37548a987d6040a452c3b31245227e1f481028f3f2b2c0208aea8d2b1a54147432784820c9a287c50f0f3d226e084879e913307e42b5427f84fe02fa44bc4bf020510562518414833308640cc81c283df085c10d81ee90a3112c6a9412189ae0482062c3e5018920d60ee8834865f10dc19742b388b60aca38fc2590e3d10462a98410803f007c28d484989aa0d3229fc5550a7d1eae2ad8d04846b0c1c11a476f83f21eaa310c2bd0edd146e27b88488813128c20444f989f2188228cc00b10a112060fc81da882306d4306857883d302c40f481b908210fde24083f68a131c4434687131aae038c21b80ab0199128628c851b0b69126e24d84a0871714241c5468587da1b5a2ffc569150511ce58f8b0b074228c21c5c38b09d21a12236c46d08e631b42378c7e88e711c42398c6685770aec2ff48958d4a2bb2441c4f70a22040a42ac21b01611f7e2b28be28d4b2b2c5728ab9021a2b9a0cdc19b0461006e22585d1003511963528cf68853132c08141bf87061bb446d81bf016a00d215fc2cb063611940e6413382660afc08c427f84fe10a23dac243033633da065c55b07621f7c06587928377220c0dd832e8f270d641aa840509a50cbe1978d7881f303e40138904842315742f882110f611dc6165823a8e1b0b2c11b45778652078c38643e3826201521ecc3750aaa15dc252859484170f8c1ec84d31066082c1ac46b5839a18bc28186b482430b443c6812100f20c5442a401f8a6214e43b8401d96f22e245b88b43021a2d3a00cc019003e1e4a00cc01d00321ed2449c49d093e0232240c5330a821202444c5571a2d221e1d48102844b15f411281c2910b04c405c429d874a074c14e4883886e091c68c4813886e204a3f2c0570fca0162062c36508120e5a057c0af0246031408f488187ba0e5a43fc52100fe194a43bc51d0d9d21c62a68428907b1e241cb43df87de0f7a375c471107a1baa436c4fd020501de203807690d7095c4a5486986de0992433cd4303150c461838311023104fe0ef81cb025e0b0c0f78071043615ac04e853b027d218e2ae82f7077207c448283ed044e167a42ec1b90315214e1268022847b173c11e484d84fa093c11b4549849e15222cbc77f034e165a1f3c2e507cd21262898403020520d60eb88c101611cfe254860e8de70c1c0c7818d05460c92166c22f0e7e1f5211ec2cd047708ec424823c8bef1ec441a85a905ed0d362258d2b0a9a0e641a6835689d7110427543c98a4216ea1a6c34d0792109a159c5cb0abe17dc10280bd04720acc06a86b680ef01dc318411d80d20bdc28983b90de6156c08e80a30946358408148498542073c0e688b300450a1e1508287063e0992140c281058a08da421c7f9031a063c10e80b0908321ec41bc4dd039520ce1aa83570806134a272c4e5017920be08d86cf023d1fee0988697001a1b3c08d47c382621a4c002827e8f7b16c418b85ac8f5b036c090470d839a072c16382c10e191e9e195833104c91e7626c88848f3330b41218cca8857153426a842b08591e4604880568e1b07e405844c189821c3209ec13d017509fe13f80ba8857153426a84910855128625080ba8f1304c403947858a26150c1a98359080a15341f98429097e09b214cc29909221e423bec23702ea0732232c23b0f0a008a211c5cf1af6108c232476784362432207c40f00520272279c2af03850b8e00484ac825b13cc171812c8ebb190417a8892862f0c5c323444388860d64221854d08550bae17580b08e730b9c16480b08e6f172422684288e5b0dfc6a947258006052a1a8c55506a112b615984ad1a691b3e18581688d6f00b469b440989fa10240814049881a012234fc4ad0566183a32ec5c10b5918e63ef855b100209ac379462b887e040a045c6d70f1a1364168808a8c4b0e5c1358398889310fc25581850a9a0d5a21ec4490879185e2a888368bd712a420281028b4f090c57845a596e62df459e8b6d021a2d22236cbab176611b45d7459d8ad233321efc3df020500c601881808b2f21046128c4108722d621eacb85048232721c5c3f507160f522c2c44b0035152616581cf0046148a2a3c2cb04791516160872c8a7f100c29bc37d06a914ae19482a90a01139e5ee85671805006e214801b0d3d137600d85a68933006c24c44d380361d721e0c01b0781124600d872488ab006c32e443d8036))))) (q (q (q (ReplayFast.packedGroup 6 0x58c19f8099001a137c18d865302810aa60b18013001a133c284852480db188c1f2839709ee0e7400880130136058c19f8099001a01b429985110a2a133c1e883650b6a11ec1b381c383ea22c434c83470df21a4437886b9000e070c01e8b2d0e562bec15b863e83872f7c5f489f9034e09cc0cb406d8132188c1f28397113a13dc1ce80070022004c0b184df06f20d940368c8118f62ebc3958c53006e299c16e8293093e0e4c63f85b708f63054093855318fa1b6c31b872f0d99049e2a7857d0ba6070c154803280db01b400881630ace2f2a036c3e5072e0de404c84f702c6137c311800d00da03462b38b2a80db0eac0368163072901b634483e506ca11a404d827301a20f941b283970022058c19f806d00c2049c003801107ca004c00684ef05260274145878a87570f941cb801102c6003435d86d5072a09cc119822f056a08fc0e681cf042e07d432981970a8a04640d080531ace07ca1cac56719410e4e04c83e50b6216b43af831685f3132444b4279876a0eac081409b8136058e1f2839707ca058c1b2839b09920de20b1c09907ca11e423a839b1106102c3de409b835e004c04d8c5a8283133c27b809907ca148c18d82cb062e04642d681510262102c1e8409b8ace32f204cc09904f20f940ff86d7001a188c04d40ab806e2a4a04dcc05007a2c9a04cc27907ca0e6c26184cd002207fc1cb839502060a5c25886d7001a058c1c980070026105c17c8099086a188c04d89e115a62bbc59880e308e202ac375409b886a1b9c071803d13f5026617c841707ca1b5c0a081ff00220e6c26184cd072e0e5408182970726001c006809b05ee142c1d880990c2618a656680391451184e01e89f70dfe1fb4524409b84f20f9436b800d01362c2c01e8bf281370f941cb839b0986133400881ff072a040c13c86d7001a0e4c40f8769013600dc01c8ad2882f0f9436b801104f2003420b8ac5156a0bdc01c8a20882f0f9436b801104f200f45cd82f7006e28ea13cc3e5073613341cb827908d218a213cc3e5072e0e6c26184cd002207fc1ca810305f20a5c25886d7001a058c1c9800704f2149420b8ac9007a2e7a20bc6d7082e184c4fe441781c61b8c56b841701561ea220bc435086e2c3c3508b328157105c388868d01551b8e071803d0dc61b9e3d4806d0f751b8e21a843717ee1a846054525980e00f4595427985f20f940ff80110dae003413c8525105a1a665cc803d1585149613c83e5002207fc006852515862eec40f80371481149613c82f907ca0e6c26184cd002207fc1cb8395020612c41c980130dae10743888cf90a4a1a8440f87690ac6159c5d08bb10e8228f2292c011172a00f437342798dde09e2284c5670a1109e617c83e503fe1b5c13c882d0ace004c284c72b007a2f7a13cc2f907ca0e6c0ff84b10dae00340038013035e142413c87cd17e109e613c841d0e26355c4148a1113ee276421b88ac8a13317c5ec8a0518b6142420e42f987ca0e6c266839705f21494314c37906c914961f2839b002207fc258801302821b5c0068469035e2d7c59d8b77154a2d1c5bc841d028e09e43714387806e00f451b42f987ca0e6c26681ff072e0e7425881410dae00341bc836508d21bbc17c8387007a2aaa1c3c525007a0a6a17ccb4b0d322d320a0c3e5072e0f9436b8141000e004417c8781072602ec31d8387002607fc3d1871f04ba093c1f2839b09620e1c29883b3073a1b5c00681cd056a18a42a7837906ca11a43dc87d1100e1e0c60348078d322e74605828917d51f4601e80b28f731e6c3dc47cd807a2c223cdc79b007a2c3a3cdc03d0f351ee65f88b9517ee0a245f247a387ca1b5c0a0800700220be43c08393017618ec09288368f37159c57347838ace2f7a34cc4330d321ee23c0c3e50282001c00882f90dae0e4c1cd84c302790be615582f882830f940a08329072602f414b8011000e34d21c9c3e5072505061f2814107271dac0ff809f05b21bbc22e414187ca1b5c05e80bf052e0e1c0a0881d0a0a0e4a311c3e50aa2199432e85c10ebe0c5c311854e8ebf0f9428a839a835f0dd42aa835707ca027a0d6c1ad035e02c22c9c39f0b251d6612b88068d030d5c34083548e870b1405846bf95ce00dc530465185b2128c08145ff807a2892193c041007e288a0fcc5af0b62147c323417f82fe076e2b486be82ff29ac2b28a6282db1594535409b82fe026c0b68551001a1d0c518417f82fe154454c417f8aa21594541416f83b602c204dc55103f205bc4e6809b14d2234412181a70d4609cc193409b8ca2026c15a88d1039a07e40e886a904ee2a620b7c16f03f205fc04d82b511a209cc35481d1039905fe0018a428137026c2aa8a7a82df0014534409b8ebe1b3467c8781152205bc5458759007e28c40fc809b02fe069c00089cc82df10ac527803d02de28c400685fe8f031a4436a88d10866177c1c68a8a8ebf234467b81f8813707e4121809a8eb300fc0b74743807a0afc52743278ad20c9a328c00f14850c9e521801115050ace12b82b283f3155c2a88a5882df29a40058a3082db1544538409b81361e0445f803f0fa1026e04d8759007a230a04dc65108560afc3cd875f02da0014001809a82db19440b7842b0f3622ac3c1816d11a600dc461416d83f20afc3af842b0f3605bc37c8651107a0e741a383690f9a) (q (ReplayFast.packedGroup 6 0x1064246841a845f08bc1188271057512f634987350d2d123628384e9091a0fe425e449f859e01b401b803f093e15a453f449f893e001c12189cb080a1b9a090c2d109ae04843a747218ad232aa34ec6970d3a1b4238fc2d10f1a1a5c36884d1062a202a34ec4d10ca50c4e12e8692859f0b3c189803f0e5d0c4e03685990846130a090c7ad02410b3e2b4874100da166426187e70aa615442a6806d03221a746bd82cf05421c84189871f05191d060368d330fcd1cf612084048e5f159c580472b8ace2f2238fc01111411c5e31d80ba8e171374382cd4f01611c062b38a148dff159c65c45998ad2166237bc565193d166601e806d00822c4411e86ef000e2be459089dd048610142cc46f38ace3372375c5c100c51b9e0088a3e8c7f159c591459980222b0225fc041007a1f1224fc6ef151901b60ff806c84170004041406d897e082c03685691859082e0ff84bf04161664313806d093d16660458569097e082c0ff806d17f512fe2cc8627097d12be1a3834b06ce10bc25746278f8e1e74029812e897f189c31f8019097d189e2cc86510c4d09ae13583628ca3229431846278c7e15a431386e70ca2245c00c86788dcf00645f346278452006437340838012020a2ccc6270ad218fc04580190b311b9e11e8be68dc700dc5824699886a09046c346798dde2ff2337c6231691194600c8bee8b33292c01b8ace81171f1c3c6812f0b32022a31fc6270ad2082c01e863e813f155404f85948c8b00dc52b463f80322b6a311c4350c1614d2309c5651919082e2b48612813f082c04f46138032184c3118627047a18fc3188645007a2c12322c9170f6518fe37788c68c630ecc40f83990aaa09ac1aa46238c4e188a315c6b30daa1d1a311c0390c2b00f4515461383fe006401e862716250b5e2b38ccc85770b5c15d41f990c207e2175c2030cca021c44687fc82e70bac0b945e588e21e3a2f0c1d31b0d16b62e78d468b4300ec529459f8b920b82261c47507ba167c00584c28b3f167c23a83dd0016159401f8ace8b3f004c23a459b852602c21aec60b06b9165e1e180a28adf10d4380452583ce0fb2284c03f007602cc19344678fe2082415a8467039512fe2b48bd087b311bc3c740fd9aa6023430b84510e15018e03180fd07b21c2a24ec6170e0a023223ac47517c612fc24e44e78872055225fc4bf07b9130e01f8ad6897f00fc0068ad688eb159c23a83dd001a00fc56544a38ec21d12094c61702520fb224fc56917f512762b48bfe88eb15945ed44618cde1c42222c617088a044a221c24308090f96129828110850ed612983b487bb0f941ee8bf8882f154c20ac5d10a9d10160d382730d450f9600984e687bb159460143b58eda1bcc07343ab8ac21f621cac25910f10e4e201886c86f3101432843778a3e22421b8c1f107d90bd617a88f1073101de03b839686cb16a42d0435787b6227a196c2b7046109b6196844b04da0d4a082c55b0f562004082859e86870f74454433b8b3e166c082c2f502090cb6225887106b10bfe251849d10550bc625f8442859b0e5c1cc83db05f10aa62b18816852f13f4315422789ee13f421342138ba208ea0e1c40d0c6106be28b865282c710fc17c414582561914178894c8283112c2134139848a09cc16641278ba208ec2f082bd058a0c94196409b8a761504230837106ad02661d7888680c317243ed40219052345437b40198022188c04c806d00320f941cd809b02820e5c1bc836509ee104c26f889d09620e740038013067e00841c984830356102c2e28297093e0f441d1847b024e154c39e8794804301b40308020813701b401083e5073612c41cb839d0026006419f8413001a1444267836506ce026c1a386f50e2e10742388145112a033601e8be281370f941cd851106ca0d9c30c801900da0f941cb839d073612c401080cd0866004c1a386f50e2e10742388145190d008604d801907ca0e6c1cb84f7067e008204dc019000e0f9404d82dd0ed60a5c1d1839b05ee133c0a08099072e2274149839d002601b4209813906ce0d94234849f042611ec0938553105a2d0209cc01907ca026c16e876b052e0e8c1cd84b1072e0e74009806d019a10d459c85671685026e04c83e5072e0bdc44e839b096213dc1ce801900da104c00684df0c2a14541b285b50b5a0d9c10385b70ade026c30c80cd085e10d4019812509ba0b4c12e81cd05522cfa066c3430835026e3ca809b08662e7204dc795086600f45634061828a006600c806d082602641f2800d0026185404d881f0f360182062c139067501865ec856717ed00661f2839b072e13140d780190043188c1e8840b072500660d7801300322ea42b38bbe8033031403683e505ba1dac14b83a307360e5c26781af0962001c0098413001a0de41b2839308d2127c113841d02c600840d080190afa155c2a9859680431c4c33c8d5700c200845af40618e26355c33c856716f20086071802100c20332062c1af002600340628ae682c728142b38a12813706bc04d40c58ace2c3a04dc06d082602641f2836505fe0e6c1cb84f70c460f42036c3e50736026c0b1833f01320f94006801300220e5c1ce84f700da1dac22e86190aa606ac1c9854f06ca031420585e506ce10542b984cf031a070c2da42a983a20ddc1a3406d8c46026c03682a902830f941cb84f70022) (ReplayFast.packedGroup 6 0x1354098845f02360f2418c83448b4f15945d3451d87ee121c28e811a8b430f8c03786d08b330e8c1558868823b032c08e45938896028a284c4370fb913e62b28c4a88eb0ecc3c4881e87eb0b2c2f842f785ee17c21b2c5d1030a110412780bc82df13740b7434984f20b3217bc2f707721ec403481e709f20d92181c397027a112404c41af87ea0d2405481af01a211d40d3803f001a00442ca8b37159210bc1398d771a120c0a23ac007007e00344f243f58ace0d261a48013001a11d21c6c00917650d260d780d10026003400883750b2a10bc1a4803f15422ae410285a700b90d26120805d007e2ae20d7c0d1035e003400883f50692159c28481a7007e010401d8ac9156228d456b8273080a04c411f8303017e10bc1c6452d807e2cda284c00708cb00fc4f243f5801a06bc2b3828f807e2c3a0d7c0d100260fd4006801108ca164c23a86d500220034114803f15721a94147862b056a1fcc55081cf0d2e06bc368446581a20e24377852d0082130c09781d108ca090c01f850888cb11940c043f580260fd22c9cd09007e2bd457985e5157114b6219803f15e114260068af087eb00341fa4351886a0e3219ec33d06a10346284800d024600fc06843038d76065c0fa83028a13048c009800d007e2bb2268c50b0efd12f601f803b144d110e21a8b5c882b1cec4134123801a048a1f7c0410b410c5e01c83dc852f199418b865c85170a5c12084bc824700640914129806e291a091c12909a20fbc094852d0246004439541238246155c20a80c30a5a142409180130aae04a42c9828b0a9e1f642e481c9079616646738c9f151e338c67082730c6e0e9422145998ace14b22c9c52d02521bfa2bcc011175914b609481230026155c3ec803714c914ae01e83dc8a132224091450784b202c202dc8f905d2016a091c0190245140e26a8298824704a409184d1802613421ffc3ff11c9048e09185d10ee2127a091c1290032048c64f81230252006400987e08247048c00980190252134631f8aea824700440918013025200643958bac86071acc36a817d060608ca091c0190252048c00984d11825048e0948123000e159c00c8a19080a090c2cf8ce28247140c0948019002631dc13b8007141200dc53282930b3e31d412186db0d521b540e886870ad6149c091890916c5140e00c849e89d31cfc2bc44d784822d8a268c5671879101e20387e4897b091460c429796a2090c5b44129825200fc14b856708f612ae01d8a3488871d74427441784b2359a14bc443082e04a42b384430ba20a5c01f8b0f0a9e1dc428444438b3e110c01f81290ace16f2221c0070885125631b8592852f0a5c0314443892a04a401f8b01166627942218ae08933312431b8c46892b159c094447985960cdc0b086210f0d0e2e1c4838a88eb00fc5794129802604a21fac03f15cd0e2e01f879e825304a42ab803b007e200a1aac03d17c104a6009812907120484020847485eb0fd41c5406b892a01aa095c12b05e903f610280fc865718941aa4105876204120f7c32b03dd107e157852a828b140c0a242f1875e0bc2193c03b064d0fde20f83f681f303e443140a78956029a174c4fb05d102a60bd80a8837710dc0dd412982520fbe14b843d00c50a5e1ba85550b860a5c23c8498852f348c38e83ef052e1652094c011002600fc57384bd00262b9456c859f15e2090c57a8ab907120a2c57982770db61aa435186d50d9a07440d08d070cee04a4577839f11ca18dc0e9804103961d74550884f144a130c00381c307c512f61c482cf0ba21dc224fc03d09851236299866284eb097435b40a98152019413a44898aca283a232c38d0d6509d613a806d059f010426142758ad209d214dc24308c909d603680a9001a2282117c03714fd068e2b4888e815315a403682cf0152068c2aa85990986159c58c85bd04e604bc6a681d10d522cca0d1c569007e0b3c054855500da159c6628007143235346718011048610145e440a9834602a4167806d0b32130c117812f03a209d42b48b0484eb1bbc58686a904e61b92117c2cf00da166426182750ad20a6c117817108362c4a117c12f02421fac0e88aab164e09041cf86ef045d0a6e090803b145d09d6167806d0b32130c2b48413045209d429683490536106e008841985a21a743c64349886a09041c686b30daa122214dc12f0fd61bbc0e88aad0be60a6c1cf8d8684eb06941a4824304e90d2601d86ef146509d6003803b138a10140088a20845f0a6c6c341a5807628aa0d1c0a900da16642618b0702422c7409781d1034615a458841a391ce238c30880070dde277459086e9086609c435940a980da166426182cf093e02a401f82d10f1a04bc0e881a516ea1aac13981a31771069634b86d109a2194c0d1c0110e4102a601f806d0b32130c1678275048204bc09081d103021acc34380a90ace337430889a5048210d413886b30daa1af40c081a5034608ba13ac49f00da1664261827505a21e340908b830d2e1b442688653002215a466041718262135c3a781710d2e036c43b427580da1664261849f059e0b443c6812f0586067413a823f06921a5c368888509a20c5432980ed01610d2612182290dde0f5213ac1d1059e01b42cc84c303021a9c35982751a122e1c15dc6970da212f42588315083622e421783a284e3341c684834b0692))) (q (ReplayFast.packedGroup 6 0xa6c2cf8b4c803b17dc2b2801c818b0ba419884c3018a10f4101885f039e074415a829b070d03160628041155103160078203039e0ad406283870082208c3508ac116462c9425c8288870f0104590433185d20cc41a8c5f7153d0cc617485f7007218c450f42e9893e17dc3188386818b031441142bb953a2aac0868aa4849715944f241a58bb232da09dcad1007228ba062c241086e18ac3438d09113501ce002807300262b6c37f801300e62b6c0628c2d02761d9c322413b80e6004c33c8ada818b01cc0098c1d06a22b6c4658bd1001e2e8c0628c21027600dc52b81310b120ad428c811b09620a24619413b95b62d5428c820310be10d40e7803714ae13bc149866f013a12c4174824b00ad031656d84070c8901ce00980c515ee01cc39a40cf87461b0c349407380e6004c0628af70e421d9c09d40738026031439d8073000a004c0628af7019e2f9c01b8a6d026215dc007876b0b1207140ec82c7016206d40cf83e7054a221209dc03714d9033e00980c50f6501ce00980c515ee1cd400280c500262db41a88c9115ee033c01b8a6d080e322c41685430406073c1748072819f004c06280cf15ee00dc53680e18a3219bc42f40cf802603143d98be6818b0014009813b019e03841fd8b110576003c062844d0e6e1f0c0d240c5802604ec1a88b1b019e0fec58880e10576003c58b8243007628ac062813102d62c541988b05073e18dc483852681c3004c09d80e087f7033c0098351027603841fd884909031d9c3a043fb802604ec1a880cf16362b3c15b885f03a20a6c2cf8b1684eb116c102869304ea0e8a15dc2cf162103862fb8aa6819f004c09d8b130bee2a9c101885f045e003c0e781d10d122afc15a8825047e2c6423882770fea0384067427f8b92113413f416b826210f42cc415389b614ec27b865a8277001401f8013027617dc5bd81530406217c0e781d1001e0ad4412803d047e130c09888850d2634f469f816a818b12040f385f10a4e03142b5422f8daa1acc101885f039e074415a84e302f9054e01f822e8277054c2cf813a855f17242de8642827700141a880130e9e101c01e85f70bde04ec5fd85770262003c3b581d103b2162415a82c7038a2094058823f110a0abc0b5c2a5033d04ee20383fb001e04ec098876b057608fc44286931a7a03d4253413b801e080c42f8669039e074415a82d3104a0c84460823f02d634f41f4863b027621921fdcbef195a04c4007876b176e0aec11f8693085e32cc1fd87f48bdf17bc5be85190406217c00781cf167a19bc15a84b105122e02337c75f073117de120820310be07443f788248bdf2fbc3378bfa894f10bc14f87890726007c46643c982360f24417446387660d12198c3310f4e34f20a9c0130e9e054c01e876717fa09a6101885f039e07442fb415386a2004c3a78769007a00140098351080e19ac3ae815319962fec3cc8cc90c6e09a4098876b03a21dcc1ce8073072d09a66568ccb16fa09a42318439108d054e0098351080e19ac3ae84a70486245c5f78caf0c6e054c09882bb0ed5054e134846302a62dca253cbfd1962188c5bf81310ed60aec11f88850d26129c2f742bb83a220940c082b50d66073c68482ba8ed722640e544078766207c3b58399068a1e14181840702c51dae1d9881f000a1dac1cc8073022a1ff23b5c3b3103e00141cc81ed80e6144c0f6476999ae18c465a8917199e00f46008767868a135428c885f0ebf014c08d474f802600dc1a882eb007a292c101874590be19a400781cf03e60b1c0d9474185d613543db834507a21464282811a8bef0ad414d45598bee156417b472f87621f1a1a8c35100261cbc39dcaf70e6b00fc647472f86a2004c57b863f0e4300f45f346e3806e00f4525435186a21b8a37fc03f18551b8e0098adb04061e3433cc03d17a10d4600983508c2300dc3bb435186a2184437186790c6228aa371c63f0e8219e61c486e28c230d4433c80050dfe16945898aa713b609040078abf0c561a1c3ea86a1086e2c5a2d2c03d0e4d0d4633c83510c7e169439d8b048b4b07fc31f85a50c461cbc58945a583fe18fc2d2435186a22c1401f8caa86a319e430887210dfe0d44660898b131e2c4421a803d04e218aa1a8c721007e2c4c1a8862a8dff048437f88fe8e432dec01f8aa68b4b003c2d2467980261c8433c800f0e6a28ac20c8acf008218c45884735801e1cd431f8741807a18c45254735807e29fc395c419093d1c86009803b0dc700dc01c872b162119e639086e300261cd433c8b0514ee003c20c873b807a2fba33cc73b021a1c9c31f89170cf11cee39d863f001e2afc01e8b968e77003c5e0803f157d1cd65898a81001e1064397c03d17f51b8e390803b00261b8a395c63f159d1b8e371803716262c4448b86ef162d1c9e42c84c28e431bfc090812303fe23fa090c12103fe130a37fc123007e01040908ace8dcb159465046db82be136a2bdc56519b90ffe1ff8d7889d313a42bd429d8c6e0a72366c87d023d110e2218c288b33112c2cc8cf48d7b1f941cc46bb80e20f8a35ac3ad110114de1de85368607112c178834d0f0a132440f83028d530c6c42b85228d4f172c3b846338d6a171c31946a584ee1c9a34ec3c30292079c3d8876700b1198e29c853109b518fe313808a8bcb0e5c1cd84cf013116f6248842c88bf) (q (ReplayFast.packedGroup 6 0x40a0dac849060506ce19581f70752026417c88fa820b170408241a5888204f20cfc01d028d0586332808707d2230432340458b8215342f881e7078a01120a3c5690455038601b8a868127024c1f140c583a2149c261401d803a08f4100820310be03140e7819f036a0c92062c2030cd2080413d81f9016102ae01e8bfe814b0c6c0b0887f073501ce28b8168803b01cc00e88a300e600742fe80a5003a080c28c80e10156167c00280c50a8a003c42f81cf058e06cc05881b5033e111411a82a506f607cc44281a4818b0294039801d0406130c0e782b5001e0312052c073003a080c28c80e1015602940e7800f000a19a424082d3118222cc04385af033e167c1bd857309f208bc2d3856514062f5c24c8369028e2052070c073003a0384052824b0aca310a125c00f0b4e080c0e78005001e217c334810d0aca2f5c50182c708fa1de40d98c49085e110c058825d08221a4c2e081f281c301cc00e80a5045d02ae039801d01c207fc1348073003a029412580aa84d301cc00e80a504961c9c134810d00e60074052824b001e01045d2426980e60074052824b007e308a125c22f049600f431f8bd2849718fc3778005001e00f45ea89f308fa2e4a117c5651851069601f8a01187e2e9461c8b571876038c31b82450f5d031601f8c3d174a1a5435240ab807e30da052c0a501560314039801d01c3159401f8c3c818b01cc1ad84068157029431885a4814b01cc00e80370aca297200ec0050039028e01e80371491022e1e180a2803b022c062803f00e6022c37b80a500e6007404582eb0f9602aa052c03f014a167c039808b01c20294309848900e6022c3728073001e022c2b28bb5003a080c0e782c700e6003c334808b08021de401b842f03662dc453a831301610296070808b003a01cc24481a50dee07fc26a85bb068a0f4c1f4861306d20aec37886fb06be15942348ca71952329421380a5072611045b841a580e6022c07084890c26003c3728565194e11f45da40ab8aca02aa070c03f01c105ae2e986dc81c3022c039856501c104561bf883281c3327c31880ab806e29d2045c1150156022c03980e10b3e1bbc0b58565161e2cac2b2803b034a19ac51a41a58aca0da4117800f1a0e342459b86c50c061e3a0b5c9df13ce08bc0078d0907b2274a070c01d011602ac35080730aca080c334885f0bee073c0078ab105d60b1c13a80e0822b022c0b5801d015601cc08a871882d705ac05580730aca2cac2b28b0f13ca23dc479800f045e0da456486fd1a0e34242378779068e10741af843105e905ae055808b003a01cc1ad85650d422c8c10184070c721d12055c08b0b3e02aa08ac5c90856153a070c1b303e502ae01f8073003a02ac08a857b0406073c15a885f03a2003c2fb8825045e08fc68480370aca2f2454780e1170d045600e808b00e60d6c28c82030cd2217c00781cf03a20ad4163855303660bac41281f3016208fc277866f0c1a06d404e88f1022a00cc2be866d00ad03862df892081571bbc045c08b04ee01ca045c03f04d2022a052c3390a19022e052808b003a01cc50b8203045e217c0e78d0703a20ad401b8825151a08fc1ea869302d610bc0d240a5803a0294039808b04d202ac5948203045e1e34684800f166a0f6456340ab84d22c82051c4ff01450296134801d014a003c039808b007e336c5e3822f0cd217dc6848b85124210bc06740a5811600dc01f8a8c81170074039808b014a02ac32f853d09aa038412542bb86d20d1c1ce834481c30da41cc881b073a0382055c2690ece00dc2b28a9a814b022c00e8073014a02aa070c6f9068d02ae13489e316522c341b4862304062abc11781cb039e341c0e882b50bb20d1c412842f073a08fc05f811507310296134808b003a01cc05280ab01c20aec65d40e180e6007404580a5015601cc00e808b01c2007403982bb845e146410181cb052613bc683866f039e027443981151a4903861178d090576107425880e0857711bc16d40ab943628442bb862313da20f4067800f073a10bc2fd89f0814b02ac05282bb073a0e5c1e982e906d200dc11786fd001e0d7c2378a4485d300dc53e42db801e2ef215dc03714fa212c11740a5806e273a045c073003a18e4045835b080e029210ec4cf11f5029610181cb0cd207cc430821d0ede02941bb819e81171f1c1d9808a8537173469c41218762164a00ec01d024201cc2b28bec824300f400e80c58d9201ca00ec01d00e6048406284c30576080c42f81cf03a20ad414d859f15a90316062812100e6167c13bc2690cbd0316090801d001e0314101885f0cd2073c0e882b505360e1c174800f040a116c2af86a106b20b4c31d83210d6e02ea062c121003a01cc42f81d10406073c15a800f045e2094684823f05b603142b28ac88243003c01e83310242080c42f8669039e074416982b51166067c0d0859f02fa1ac4369829b04662e7413b8c0a866301cc01e84c3003a0aee0078203039e0ad442f81d1045e2094684823f057615945cf42bb818a159460340c588de248420e842f0962178c05f401d801e031400e82bb09860ba4101885f039e074402082b50536167c59042e98082208c560810d160d0aee00e8351003a031400785f7057607fc42f8ab303a20adc412859f0be50076062800f00e600f400e85f70406217c0e781d1056a) (ReplayFast.packedGroup 6 0x159c091809f00822ffa07cc085014606d43fc80e5072a0ddc46080f9031d06d60018084834b0404164418f824613742da82cd07d2012c1ab40f981e614e40d24085810a155c3ec80a30106027c18187f90ace0ddc1f7409f824605da042c5570606021204bc123192d021604f80a307ce03e40c787d9010a025a0c7c09f03c207a40c740978ad2159c0518123163102160da83e70146027c3fc837b01f215a42b38123004607b404b8cb300460f2c2b485670146048c04f819102ee05fc0858cd919aa28541d080850dbd06d61f387f90146048c04f8191068200540eb8835016222cc26e854f0282073c1ed83e90616060c212842101ae1c5c1cc418381be03bc1668227020504ee20585b281f3113416f802f08761cdc0da85c903060bcc288881d09f623c407c84e081b7141406d811a814704ec2fa80a28277028c2ab81b68147155c09d8001014504ee051800d027615a42b38023196504ee0518569001a0cc423d8083150200ec66040a38fb2028c184813a81470df43ec80230612028a1bec7d906120cc41b8c01904f50c9e01f84aa843300dc59141b784a60d6419b87f9064e0f940db41c783ae062c10c81c686b3155c3f143318ace15a464b855706061fe41bb8bff021a2f1401e8009163106de0db8500864f096420f818c8203077408043098ff20c0c1bb42c989ba09da13dc4bf064e0f7213bc1cf06b2072a102c00d007e2bea0f4c5c1102106de4818d3c836b113468d41ab8c2e1cfc089409f8aae027a051c0a30c51043e2b38019197103963fc81b7072a02c204fc7f9060607b438540238046027c05483a8813f039401181b50356027c08741ab860616542288007002234d438e80630816134c22b8187079e19240f483df0caa348c2da81ab061218ba087c0e5004606d413d40e58046158c18187f903da0814058810f059209dc26e80e484ef0b2432b82070b5e05042e183f30a5e144c453423582fe089601b8b1883f30ef43c8411584ee04540fc865507e21972102c7f9060607b40fd87048403057436841b58b8e158c22d8205005e09843a9418787860dc20a0c4dd0b69043e2b187f90606061c1d883af060208040eb8835099a1ce4453401b8aaa006a011c023021e0024428837d089635b40fb8123041206d4113814103f2146c0dfc5150b6906d62508486821f008c091810f02d7159c2b481be821f008c09181b502ed012e24382268047008c0b5810f009505ae01183c502d507b60eb885c8277184409d40238046082c01181ed044a0ecc40f83990a2600b429d809509be04c41fe402d8a260e04269854b06a600b405d42258046089411a802283db008c0f68225046b00642b4823504c700dc01c8ace846b18545254225846a08062aa8201065507b61d9881f073211d40f640c58afa1a7c01a40b7858e221407880b0804702dc011845b0b2a0efa05bc023016e116c2ca8176816f15a4011845b0dda165405b8331096a155411282090fe2072c15a81d1018a1ba438042258ace06fa06cc6650a3e021a011c6dd016e008c2e940c58d661abc38487610c3a19342da83d307e20e3c1ce8792804715a42b38023198a0034003871d0dd6018c13d8b2314320e7467085b70b8a069c01e80c50b21008e01185670322036413d8195807605fa06cc0d9032a00040dfc03f1631065600a814584120c6c16740d98b2a114402081450986093c15d870c804700442b38569198a0104261831b0596081c0fe81cd109a008c058870d01b215120bbc5691141051600383750aaa018c3078224822b0eec1be84ec8217159c2b48cd2816f0dfc0cf80b70216082413b855b0cca021c1f8853f022a05da085c569185d02de05b83a90b06012c13183c50b06158c3fc864106060f541ec8145037e07ec2b483fb021612ec2008cc30c6e0652200c569032a18dc3ec803b150906560c8883b032a216c14283070fe10fee181856307cf1fe41bb41bf828a0f640c881bf00290f6618185630ff20044004856916221f641bb832687ab0c0c2b187f9028a15a46638377008230021e2c5630ff2094c0c781d7066e35a43f1841f01620b1430f8236877f159c2ce40c18ace03021d4c37f070f06442b3814718650dfe006819e816f017c0cf85830322012c1bf8019016d0dfe0b58563037e0c0c1f28014816f06fc02585630b2a1c740318457081602dc1e641b9806e2a1205bc8170fc6077c0dc80b70ad50dde26e8841039e0d660eb8351858e02c2131c3030ac61fe426e81870602080441a83e90b69051618185630b2a114422b8144837f05641318051037d0d1e2b187d8828b1fe426e83df108220d42da404b88b60814017804b04c215d40a280328673159c2b48cd88663159c66c4325867e105204dc12301350bee09182fa850f0bd4143431385ea3052181c1bd082d0bd6005801c85d70a6410984b10ce50ba614981e70a4d067e0cf801d092509562e5825484d314bc246419f803a09a40cf8c11007e006460942778ab609da16dc01104e90aee0088131110a001c1528d3c84f7165422b871d06ea03f403185c3079909e6008872a84d300fc1344277877e115c1ac4269833e159c6198019187908ae117822a84970b0439942358a620fa42f2422f87d217042a881130c2e12a42f58279104222ba115c39b052e145432e420187520ebc0fcc4d30e5a)))) (q (q (ReplayFast.packedGroup 6 0x2eb416d8c59021a0f7420d815285b70b6c29543bd98ee048c10143a78faa2eb21c9c00100410dd612882ff98ca0a8e2b28c7684a329940f5c037023300340104073823e01cc08c41b189ae31420d6cd0b1915062e3818c7e8293163c2b88180828700740d8801d0aba07840c540b38aba35040f581ad0315008601083bd02862baa010c14901920ef4575825115ea008457380b3061909461de8aeb08460e2a0a4c25102922b9417f8aed00422b9c57783bd15d60e7c3f9838b047a001c57a815301ee2a820a4c3bd15d608a40a1c3a704a1008601083bd15d609441ba81490fe500860a18251033e00841de8aeb04aa06bc572414380420ef40a1825080430c3401081bb84a2004455c8af300320e4c575402195e600841e289d680432bcc1518af303760bfc5768aa107822b942c3843708e21d5c010871104de1a341c587cf0e190e4e0618555078a1fcc1c58537002a0f041c982cb15c90f1600382a2878308a41d3c7f315ca06bc23d819e8377006457540b385fe2bb425a83a700762bbc51280b30422067a059c2ff15da00ec51284b511920e742ea833f02f602cc0dd8aa10716079c41c41bb896a23241ce81ba877b2bcc00c82a286670ef419982fe877b17443a8801c8667048c06042fd96420ccc17a8af100320bf2199c08502c22bc2186c30d15e2159c599430d8cbe22d2133c563059221d43f18585031e099a17fc12304a10a8e2b28ae884a3125c57440fd86ea03f2124c42f00b908be52f803715c908ae0068248843b319c4648c6a8407159463241ad8aba06b204ec08309de0a4c1d9809d0d790706120882481cf0af412880e682df07340e781e509b9058617a885f04060ccc0e74141816223040a0410182c204040e0822a8203081c2a8816f03ca04040e641278ba2049c17f8185006907de23b827d01bd028e0b08207107e0b2c051854909ba08dc151822e82b307dc04c81588267087418d86a90ca604ca138c5bb09aa0d141ed882f026a0f42084cd090d0e11fc21a810904e102261868088877712c41974111839604440e643b598d2074c531406d810a01b21d8c24308cd06b60d681eb0d9506ae3a881b10b8e044c47681aa87071bb41c1808d094a127206cc0a904b5022606c8088875f00643eb800d0ace14b21d4c56518a90e565d58019175a2eac01f800d15710e4e1e086d10a2e1a5a059c0b315cd09e60688aeb04f20e0663a8a650f4a090c21985e082a7048c008813104d2054c3fd40d182460344638431d8be2079c15a87b519ee18d418e86d486fb1424305874a86f7090421a8d0b00760ad42f88a6286ef2bcc01b8a6a8687298c198c03715d10c9e5b081bb18d509fe643856518d504a62b28c88807300e40948aca807300e42ff42638ee20b3a12dc08506fd09362b88494844b04c422f84d5079107f60988001001209fa048c06f012210a408d41bd896a06f20b9cd4719d5026e1c38085810a0eac04d410183fa05ca04dc09b00320934080808483af003401f8aa28137159c04285610fb2026c0eb8a8f0433003410c41438ac21f640a141d7810a15843ec856701360034193414382461654008871d089e12cc24183931a45026e04d83ab0109040612d81a4813715a44508569008200ec042825b0ac2292c0808376810b050c00c847b010a050c04d8225147200dc0eb42258076021404d8143007e003450f4143810a21bc04dc47b013600640e485690136076c0a1820b04c5050e0a1809b044a155c2a78413061e174a112c5670ad20894666430986c203e2112c5690ace026c0c883090416089218bc5d30a9d06ce105855703650c3e3e386d709b20b443c685ab0c6504e626488fa813711ec1bd856901362a34661800d006e2c8204dc37b0ad2159c1be8cc5013604e418b830f048a10dc0578331074a0cfc006803708e50c3e0a1800d006e2be209cc143086e0d0c53781390dcd026e1bd85670ad202141878cc5013629e40068037160d0df6187837b0ad22a24660800d006e2c721bdc47b06ae00342b38326866307841984357832206521a1ca7f000e272a198c1cd056a066c11886350daa1b8444540af848a10e41a588c90df212c43458691015d0c3e0a1817b0246159c2b480970686091404f830f068e0cc43ec88b711f21cc415a8722861f0c3c04f434382463352198c123038d0c3e0c8803b0613048c0bf43038ac61f8c43a824b04cd0b262a687d884f718dc12284390335058e687843f08c60bc41d983430ef6058c04887e4824b04941334027804e01520ebc00d1551050e0eb814283db13740f641d78032155c3ec81d7049b15a42b38a8700722ffa0ebc2c903dd050e04281b5049a09ec04281b508f204040a185230636075c18a86530162214c13e870c828714bc28b814303d1093631082090fe2072c16281d704990b2616587f0849b063405841ef8c4211e4291831b03ae0c5405888530e1a09f436384cf014907b631081cb039e075c3a141b583be18843ec82bf0c9e072c1ac81ef036907a6165811e838f159c2b48cb2837b12e41ee418d8aae09340de818c8137158c04d83750b2a1c7434084fd117602341e641b7886e118439441b5849a02c20c7c2bf0596188443a85471012071c18780b081f310e42ee40a38736133c14b4085814602142ab83b4810b155c3ec8085072a03e41f380a30ad2) (q (ReplayFast.packedGroup 6 0x2c40168015107a11d416e801f01ea0e8c22982fa805b1b441638545000a072c0ec80b1052201240ef801d033e189c3d888f103a20ad426784c50962009c12b81310142005c00380b701e208fc0ba82ad04ba0e8c21783f700a20e5c02b8095005a040c2458031020a06043578761066a31ec30d8c80806302046c3818100620fe4358867f0ad2159c035836d042a176c3e086830f7e332c4ca8999178613c4235867080a301442048034800b1b4416382b50a8a133c25880490c4e009c12b8131008603fc05081c507c620e410d839d07660ee418c81c30162126c00b8007000a03cc05b829104ba06240da83a3047e0ab40cf842f00aa01ec040c569035a32b203dc4af02aa1be437a856903261a4433f822d1922324c64c863d19290156245810500aa12bc6c381550dea083433f85dd0bb606a43608157018e0ae43aa80e9025a182430087a080ab316c6858c4c8093189c01381310002002441e807b003e02cc368804900e2071402a40278262009c26a822500f7075408d40278262035c2238441004e024402b808102be040c205807900f502ce3f487f0810304c406b84470882009c048805700aa1b4408d851b038a0202013c0d70882111c09881710166009c05a8057012a040c265869702360534290813b838a16d205ac0270166000c06b84470896014412f80b50e4a079c1e38403027502d6226844104ae04c4368811b05ce132c14a81d9016e02d43ff425f84be0714368425f8ca614cc0f383c6804f097c059800301ae113422084470246095c09883e303ee03ac0138029110a040c26586970a3a0b9421682650a9a0ab42be425f8166035c223813103be20e4075802710cd02ce059825f010a054c00d415d81a60574283888484bf035c2208447089604c405982e904d2040c0758123002a113412b81fd110a1e9c6a482ad0c9619d42e18057081e15fa0fec0ed01a61b44173818583b20d42059c01d000a061405981f10646149a0c2c005003a035c2208447089604c4134810303be03ae1f1840d1071035e12b825f03fa03ac1d1873701ae10ec2e481850a22048c243425f8d2604c40ef8d2105be097c16482111072099c260877484af04c416581e90da2145c29181cf03b2078c03c8653062a213405840cb8046032c00d42538d262014442425181a604c41f181f700de15ac69a83230f2d01ee03d85b08493361c62e862d18c508e629c8531043f136c41742038262015c10f8838804b04c434b86d10a2e136c29c84f509ee0e8c02b80d3004a17b20fec69307460aac0fe80cf1a920b942d041f7804a0f8a0e9c1cb039a0b0426e40d581aa08da075c0cf02621a4c1d1831f05ca0dbc0758072836b04c41888285054a0a84442411180821fda073c0e705321ad417c83650162076408841b1807e0e4a0b1c1df06e503e6082801b01f2054e01f802081f303e445e41218082006a08cc03f0035043601e820b0041042608481b481bb084c15e82c50532140c2e8800309de0a4c04182f9016203740c281f68213094c1ac410784160f12082c01904fd03f601b8083004103e62b28c8681c704842ad81630c7102b62b28047003215942ea8c6718de041436e83b518d2174431b8c4f048606043b986b1073a1b4c1a2832d17b5011e1bf8c108037080c00d80470dba316200dc01b18a202b463a82b3175a004417f40ad808e31640e983748037006c11c8c1280370bfc0238c59000e31dc504855500362d8c0088595175a10bc07187570e221a342a780ad0b96091c63a40478472304c084810705fe043463a811916c6091c2bc80fd14121f541eb867d0d0e0e743588749030203e400681d10b16011c31a8c7305062992086c61902130bfc0848b63086a08e460981b101fa282462885790faa1a1c315410998a208e460980fd067e042463a82a318ca04341ee831d1a8e0034639838104f2054a084c553067e04242a74107886631d42a9843516c610bc3ac825710d6041c183860d051a035405e423988f60dd20e9c25503a60ef463880fd0abe314463b87d918260a8c16d8c65036200442ca82491759074e07e82ff001a1a72086c11918a204342bc41198232074c12883c1057608e20e9c01b18b210cc11f82531826074c1e0c01b02110e9e0048020856704241518c65074e0acc5b143a7854631940038a0901c610dc2c0867d0d0e094435886d505921d1c609411987ba0a8c08c8c6482130a8c632810918b10c76151810918c90ace00d8c510022001c128812318e20b246098293001a008434e83c1007a31cc63a83dd0486106412580cf0a4e31e421781d109090426128833f000e04240068011004200f41ee841905d2054a084c251024631c40038a090592304c2a68b63056631d4123810918a2173c63c831d0e9218f40228c72863b048c63884350d0e00441d34109848e10d44ad8957063a18ac3058c730db20422159c12318e22d8c21a82510592304c2e58c51036231dc02e857883a70cfc15981d31a8e1e946c342b3800e0034010803d047a351c0a983dc83a729940e98d4718e5046601e811884070ef463840fd800e0bfa00dc0fd003631c207ecc7704060acc63a85550b2a03f400880630e3a34cc2178c73175a16dc1ce8c790eae18dc2c68714878b00dc01043c180420b6c14981e70a4e14aa16dc2ff001a008401b8a650022) (ReplayFast.packedGroup 6 0xbc02ac05517b501262ad83c3030e304402b8c67023a012400d4057887a05e4045404980ae01245ed800f005e0c9c25a8c6e80af0f0c2ad85970ada079c2d14055808600f41158ae88093104c08e8120806300c400d85d100821dc45ed40318062011e23d8c108063011c0188bda808f003c26a834503fe118c5b08069055e0e746378c5718d203e421c836111c900c60208c65005700f41058ae880270c4c0918c10801700ac005803100261f2c34280338aca0dda005c02b0b5a002c01880330fd6297a019c02b006207ac017402b8152021406c838680271fac00d80650fe5002e01580330016004c00687f3003500ce00c800a8057002c00987cb003606bc091802b001e16b4268850b008e034401980110729011e007855d03e2053c43d81248067306c145805c801700bc0058142806306ac17a402f8fd601941a1402b805e00ac2d681c905ea1a8401886eb189d00c6018802f03920bd414d86a101f21cbc00d802b048606bc6368c6700662d8421b805d007e0e9c5d54033805600bc01881c905ea1cbc00d81af001e04541a14031805e00ac0e482f5008d00be35080a9039200ac2b386eb186500ae2b481c905ea00ac35080f88057072417a829b003a16b40e482f50752072417a872f0036054c015824303920bd42ea802f0aca00c408a81b716d500c61c18a0a805f15941c6402b8b5a072417a829b181a067c18986a1022a0e0c07c828b16a227fc0db8009174100160188a63074a160c209830f18de01245b08337189e00140958055073212c410e879504c200bc21780bd00660d0c01582e280ab0cfc2c1830f18de01245b08337189e00140ee80570f6e015446281c5026a0b6413b8259017d015e19f80310b0601245b08a63074a104c25884c5043a1e541e88261005e10bc2a080bd0686002407d40558f6e047c09a88c4809300c453183a5014210d40248795039a12c40ee86cd073100c60078b61075600c41ce81df00b60e62002c1cd03960ad40e48c69060a158407c84330c6e083c0cd84b1048a0e6c5b0800514c601f41e24051874200b2024c43506961be434882b50d360b2c62782330c0e31b2018c02d05fe104c07c821d015e12c462783990596028408f8151039900b60188c4f005a054a018c0f7084631ba016c027005a000405080f7027e31ba016cc110d3203dc0e8812f18dd009e01d8a62804b00340a9401f96c20904627401d86b6062a007c0270262001400e801f005a115c00786d102360b4416384db0a6600c400e801f0046001417a8048801f007400f8023000a00940078049803600fc0dd40319a42158c15480e50445009600f8005004e106401286cf0a42052c018802d003a20e41a7845b004e095c18b4031803e009c002841902760092016c01d04ae0e8c34982ab005a034c053825104ea056c0f180ce805b0e8c34982ab0da20b04163859a803f0074002802702620004004801f0062046c016866308ae17b2018c005004e007400f80250582002413a813103f2095c0af806f09a63484067402d805a009c00f8005026201ac08d402d800a009c00f8025038a1aea00fc78d05a201e4368401d800a009c098801d003e0e8c442802d08321e3416187eb05a207ec34b86d104ba131c03a845d00ae15041e3402d803e22141d1800504ae04c4018804900aa0b0416380510a7213f427a84591072080c08d864b01620ab40164051800a007c1d1804900aa0b1c1608885004e04c402883e3107203ac04783c701621ec412e807508ba198c08d4051800a007c1d1804900aa0b1c1608885004e04c40ec81e70162097422e85410cc60f1c08d806f00ad0126018801f074600740028027026214a402481e704d2087a024c027003e22140988031074614a4002801d0472117412e81d28063007c44283a3003a001401381310002092c01282c7006208e422e825d0162076404940318a5e13d4417401f800a009c00f800103ee03c438f824b030a009200fc01d000a009c098804903ce007c20c8269105e136c33185290bd9007e02481e303b200140138065003e03d4028401f80ca00c400e801f0092076427984ad000a009c09885ed00aa0714016811b09ea01ae26d8513037d00b600e81310bda057c0164055804e1a5c36884f50db5014633180b1058e1a5a016c00d00de015c016866d0206102c2bf4049803a001409883e3107203ac01683c70f6201c40e14031803a001409881df042220e407581f7078e00b629c84fd0bd9007e09882f500161d340ef81f70ad5007600f801d0006001401381310746221401681d903c6079c058825d001214a4387845c805b0e8c001800507c620e407584fd078e1ec400481c2803f0074076801f0582166a00fc0d30da100761638200800b009c12b81310c4e012400280690d2e046c1cc839b0f6e0ad418582c1073a0ecc1db85210206202c0b4883101de00440078253074608fc21782930ad605740e8819f1b0e060435886d3003a15a412480f8803b08c464540058092189c2678005022e17c40e681cf033a23e40e881e30ca60c54058819f003a07f400880030746221441e8475085e08fc12e839d1b0e071c1248104800b133c262802704ae04c42a28005000620f423a83191062126c077825301be0a840d28264800b1b441638545098a01243138027000a072c0ef81d9003a))) (q (q (ReplayFast.packedGroup 6 0x11e002801b073e011c52a81e10649011e0ef81e7182d00e600281188057001400d802b007600e2015c1470b3e03e40158565008d012e00280910035011e002801b0122315201cc1230aae00ce3ec817e805700142e88771002b01e4261400582c200cc09c80050aca0054040815901f900560b080050aca31840198161009a174400a82e101f100560298033008e135402685d10a9e155c105819f002a05840ff809300562f845a2804b0071014e0b0810c809b00142b2816118aa00cc0b0804d000a159400a816116d600cc002856502c207fc049802b00a618dc6424053848a10e4019804709aa00140b081ff0126066c15b87de808f00142b2801502c200cc0ff809300560a641cc82af073a03e46428c5516d618dc21c82450611001600a8161006607fc0498123005631a45b0800518ae014c02384b105320abc627827b01f1014e00a8161006607fc0498123056a084c0e68c4f056e2f6c26a834502a2047a002c03303fe048c0028161087a03e46368651036602b2023c1610066011c026c59f01f1011e0b080150066048c5b0802b18d207fc049861b08721d8c3ad8d070cee0d2c4728047018d012e25188e48073058401981ff012600ac28182eb17c100d601b817e802b058400a8035010600cc02584d50071012e01a8083002a058401c83990066005404c802b0f6e0f4411381390a72036c025403582c200540198001005600d401c404b8246012c08140358006000404c805d04e10056019859f00b200cc0ff80150002003c0298441017602f417780350396199c1a0812706ca215201ac05300660134093864b070a00d2029c05300650166019801501e6014e09c8074802b0584019812300b200540298399099211ec00780dd059a13bc275844108ee03bc2e480bd09ca0a1c1908165030501664918053810600cc0b0805900a60edc1d681e303b207fc23d800f0246005403385c900d217440e782d306160c844598139028209940c18391092202fa034c03302c2048c00a805900a6078c09c84dd063203b422080ba80cf13ac17c84550859016600781ff0246072c3338067091e01641a083ad0532174417c80e709d60052033c071038601da019c00502c200740194061847a1a9c2af809480bb14bc29984cf103100ae0028161005600cc002816100560072019c01918cd00ae030855103fe048c08085c102720d2403482971126109c1c8833a800b05841058005047a024c30c80f9006600ac15a82cb00ba18dc010806705ee00e2033c02b000a0b2c1aa405d8866083c25c806a805700ac002c00500320ea4627402b839a0744015807d006608f411d80930a9a172c07c805d00ce177c688817d0302068411f823711660a34153806b0bd20d9c2be406b97c6159400c8bda80cf00cc11d85cb01f210cc2a681cd039e0744015807d0bbe0a7c688817d0302068411f823704fa16a4274405d80ba00cc11d85cb01f210cc11e8093039a073c10b81d1005601f4033806b030208fc140823704fa0064058816f03c631a414e817e80d708ec2e580f9006634442ef40678476082c2e580f9039a07440e7802b00fa02941dd80a5099e00ac329854500322d8400780a30d51017611d85cb01f208f40e681d1005601f4019841306b60174052846d0962019c19783690aca282c5b5800102021a3c099405d806608ec2e580f9086608f404981cd039e085c015807d0aca081c02e80b1109a09f45b5870d0efa20b42d4822080bb078c0f28a6b053a3212019c03300de00ac209805d0032043403582cb0fbe2f6a035c389019608f411d81cd039e153410b806b03e6003c04a406b863e0ca417682f3017208dc06a828c80bb0064035805d01a201ae11e8413103e0ecc1cc820b04d6157c014c2bf013a1f9416a802906a500ce0028c4d000a082c2aa832b076608ba015c03300de00ac0848019011e01ac5b0882d015e2f6c18d80b700fe11e2057c019011e00ac08488d480d70cdc035408f805615941058021016e0332015c47b005500ce18081dd006606340f640338ac61f64015c005020e297a002c02b039200cc01580050032158c3ec805c800b00cc015808f015e31a4002806a81a315941058376818f298c1d28c688067082c015847b006502be01585570fb2082c35f402b815e082c00c802b001e00cc1a1402b882608a403e80c700fa01bc1058021006e00aa057c20b004200640688565021a2f8a046c00f13d500ae046820b003205ec17a802b14c618fc00780af0766024c5b08c6906560df42af80f8811b05ec17a808c805705ec17a802a81a300f45ed40cf811e315a063c019018e033c5b040c7867e031a067c4350a6a00643058c4e818f159463f8c5518c20d745b5405b80b6298a04cc2f1069a112c42484c9027a112404c826d072d028e00580a2816f02cc0f740b5821e071a059c2c9031d02be071811c814f017c0cf40959a1e0ecc16c85e6812704a40478c6e8123090c2338152811f0064012801a811b1594040c65114d501f6105819e80f7175c0454079821a048203ac319059901be63085650032315a015c02b17b501ae5ed847b11a901a627f866d011a185c15885f880bb082c1a1405b80763194105833080af003c02ac04117b500be01783f500a900be0248c57189e08446088559003600bc63784b506f62d840078054805f) (ReplayFast.packedGroup 6 0x1401681a7005e1acc00785671712203c676402f8002001437980011a0e001430c800f0ace2e246768731087205cc675834b008a0e8454a402d80360084005402b800e0052014c01b001a002a00ec019002b006c005c00b000a00940d1400b800a0214005819f00fa0514615400b800a0074011886f005600a40058031002a12d401580050ace00c4085861910263352015c005047a0ce2014c0c9003a01ec005801506ae0012005c01d0056082c00582bf0655002e015801d00161b8c002820b0181002e0008399000a008c11e80610052002a015c00504160304015801d07661b8a015c01d07660014011820b071200c416586a70a4607440a8811f09620cbc0dc82fc803b000400e802e803f159c002401d803e00b4002800f004a159c0198015005621bc66c80f70ade0072019c00500da082c0198339001e007c2ac8005010a01f42b38025005a068c5ff886f19a61a9c2918cd503a20ffa019c03d0181007e00f81db0009007e00f80050416159c0c8823480630004017c2d7000900b60e380048057021411e80a9183d009e64f823d19cd00960b08011800a0044007886f004a0904233801b002200142b38235004a00ac30586f90e36009c002801102ee203432881c6805700040028011077d009e007800500220094437824108ce05aa012c01101360012008c025001a001400c8085033e001c0088567001e2e1c5e4873d1431009600281af04b5006e2b48004801f0584012800f004e130c0208025004e006c006800f000a130c2b3803d1645009e00c801a804b009400d8019000a159c547801b000a159c00c8218804b006c01280050042159c01d81af14e9009600d800d000a02140088025000e0b2c18d8523040e01cc179885709ba093c38682a70332044a012c00d06e1008612d80048037006c00285670ad2331400285670ad200ec020817f001e2ffa00fc03b002900761ce85250215006e00285690ace082c58c803d17fe003c01a401395fa149451340038c6e163a000c0050ad2159c04281231866048c00980050ad2000c010801b0002020c00a8023003a098c00280a90ad2000c009802106e6074400e854f04121fc40918c990fa6322c506801f0dd20934649401b800a15a4001801300420074091801b04160052010c12306662bda00ec013000a15a42b385d1012d006e00d8389002600142b481230dba098c645401b803608243f880050246007c085401b8036153c1b981d10712001405480130ad2048c1318c990fa60ffc5b6401b802600142b480850246067c60e820b0ba21dc41678c2a802700142b48567010a048c6198003000a15a42b3812300260ec458c4013800a15a42b381230b3e3352001c03f0036000c00280130ad2159c0918bc5192e037407040038036001402f85690ace048c001863101c1000e00d859f000a021405380130ad2159c0918bc519aa071c00e8243068a00dc1ce8a870006003c50a886f034e139a00ec0050ad2159c0554013807a004c00dc09f0009004e00285690ace048c009801b0ba21dc45ff40138186001404280a700be15a42b3812304e600742cf8cd517fe04e412184d5068a00dc20286a3105e1edc5438a15034204dc02780130205007600285690ace048c2158bfe803700142b48567012d00560bb800480270e14062400b86c60ecc40f8d0f0c4a0fac1bc4009908a12f457c400582c2001400d81b1000a006c0a98021002a007400980050036002c60680650fe2024c00482b5096a2e841448c1a8017005400e801300160094002801b001201943f8820906e6024c15a81d10752009c01d8015038200aa013c4b508de1e3c2dc87130e2a1c6c32686fb0e0e1a442da894907a60f841f8803b06be0e3c017836706d20e7419e802c8043002c2b0802506b6001400d803b0065007600585cb0ee2005600280148017002c009c013003a0092005c00b004e001400d80210222058c1c5402180f22f3a005c005003600ec012816d0042009c002801b001600c40ef837302a500c6002801b033e303c1b98065008e03dc049400b81f2008421b80a1004e001400d800b0072067c60b87f100ca0ad41b580928043009c07c8021005a00c40078b51007302cc181403182da0092005c1c90016022c52a4021800a006c010839d008e0fb41cf8325001e2d9a010c0050036232425a8093007e0082017c08d1391009e002801b059e009c01c802180ca0082016cb5f001e2982015cb39001e28f2013c005003603e404984b50082130c01f802106e6074419780250aca009c012835b000a065400d4027801e2daa012c0050036009400980050036319c015803116c200b4067855f005e024c03c8bdb0d4e31b4627804918221f640134049896a182c38d87650f1e181c30286ab0cc21872017c02d019e1a84015402d80622d840098c67000a006c21a802d18d200bc53183a100a212dc5ed402d873e01040168bda8063001400d8055001e016a015c0050036009c0098c67000a006c0158c5702422f6c0078b61005a0e7c0178c688057004c63380f9000a006c0248c69068e30440158c4f047a024c25a881300ae2d82015c0f9068e012c6084013800a006c0098152803f05e40448086802700ac209804d0026048c002801b007601045318bdb0062003c627801f08cd01361b9802b0246001400d81df004d)) (q (ReplayFast.packedGroup 4 0xfc00740018012001400a8001001a159c14780b4800300540038005002a003412a8001003208f400180850986159c0cf802300160ebc0de86eb0082338c4098ce0801701045c34003800a159c042800d033e09540118019047a148c0e8800b13de2e3c5c886e90dd6018c3578b8d0b6e19ec001400b800a159c042819f00160c3401f8ce28017091c21b8d79065e1acc25886870f9207a2000c001002a00140118019047a021400584c3001a0954291819f03a2159c5c48ced19de1bac031824719d616dc31b81488017000400a800d10450026004802b000a00a42b384650036002c00c80050ace2862004c005010a006c005837f000a06440088567002e00b400d8009002e003e00d800b0032327a004c005032200442b3800f00160e24009800d0011004e00581d700860014054800d003a160c654800d01ee00fc1ce8012803b00742b7803f15f9007601f8b02802f0074002823d005a006c0058017001e159c01081a7001a2ac45918b370c3212d4287830c802f001404280a7034e0074114802d002e06440078567007a130c165852306361a9c0e881f5042e05f435686b10d7219fc0cb826f046e08fc176865902ce02c4156803f004e338c31e811319c100b600d800b00320004002801b001606440168011040a326a016c0010c32) (ReplayFast.packedGroup 0 0x520004012801f1602))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24817 : (runProg 6 (evenMask 217) (s24817,get4 s24817 0) p24817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h85 h116 h119 h123
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24817 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5229,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u85 Z1185 85),Z6798,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2050 48),Z7460,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u51 Z3008 51)⟩,⟨⟨(R Z350 u69 69),Z5809,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1398,Z7002,Z1398,Z1398⟩,⟨Z2237,Z7617,Z2237,Z2237⟩,Z3352⟩,⟨⟨(R u5 Z620 5),Z6198,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1579 32),(R Z7126 u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2387 112),Z3654⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6552,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1859,(R Z7263 u123 123),Z1859,Z1859⟩,(R u116 Z2680 116),Z4751⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5362,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z6885,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2112,Z7522,Z2112,Z2112⟩,Z3141⟩,⟨⟨Z459,Z5994,Z459,Z459⟩,⟨(R u96 Z1440 96),Z7040,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),(R Z7716 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3439⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6300,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z7149,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2436 112),Z3756⟩,⟨⟨Z989,Z6604,Z989,Z989⟩,⟨Z1931,Z7307,Z1931,Z1931⟩,(R Z2784 u117 117),Z4909⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5623,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1315,Z6925,Z1315,Z1315⟩,⟨Z2166,Z7549,Z2166,Z2166⟩,Z3184⟩,⟨⟨(R Z511 u66 66),Z6074,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u85 Z1500 85),Z7060,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2328,Z7769,Z2328,Z2328⟩,Z3514⟩,⟨⟨Z721,Z6362,Z721,Z721⟩,⟨Z1723,Z7185,Z1723,Z1723⟩,(R u112 Z2481 112),Z3832⟩,⟨⟨(R u116 Z1035 116),(R Z6704 u123 123),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1968,Z7362,Z1968,Z1968⟩,(R u119 (R u116 Z2867 116) 119),Z5054⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5706,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1353,Z6961,Z1353,Z1353⟩,⟨Z2185,(R Z7595 u123 123),Z2185,Z2185⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z565,Z6134,Z565,Z565⟩,⟨(R u32 Z1534 32),(R Z7093 u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2345,(R Z7810 u123 123),Z2345,Z2345⟩,Z3614⟩,⟨⟨Z771,Z6432,Z771,Z771⟩,⟨(R u67 Z1798 67),Z7218,(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R u113 Z2557 113),Z3869⟩,⟨⟨(R u85 Z1128 85),Z6743,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u119 Z2013 119),Z7418,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2978,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5257,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z6810,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2067 112),Z7480,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3077 u52 52)⟩,⟨⟨Z377,Z5814,Z377,Z377⟩,⟨(R Z1409 u123 123),Z7009,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R Z2241 u123 123),(R Z7632 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3397⟩,⟨⟨(R u5 Z627 5),Z6224,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1600 96),Z7130,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2403 48),Z3668⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6566,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1871,(R Z7276 u123 123),Z1871,Z1871⟩,Z2750,Z4831⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5459,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1254,Z6891,Z1254,Z1254⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7529 u123 123),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3150⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6022 u123 123),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z7045,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R Z7732 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3460⟩,⟨⟨Z680,Z6318,Z680,Z680⟩,⟨(R u96 Z1648 96),Z7155,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2461 48),Z3762⟩,⟨⟨(R Z1014 u52 52),Z6634,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1951,Z7322,Z1951,Z1951⟩,(R u119 Z2823 119),Z4930⟩⟩,⟨⟨⟨Z261,Z5658,Z261,Z261⟩,⟨Z1330,Z6936,Z1330,Z1330⟩,⟨Z2170,(R Z7564 u123 123),Z2170,Z2170⟩,Z3208⟩,⟨⟨Z522,Z6092,Z522,Z522⟩,⟨(R u85 Z1507 85),(R Z7066 u123 123),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2332,Z7777,Z2332,Z2332⟩,Z3531⟩,⟨⟨Z736,Z6392,Z736,Z736⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7193,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2485 112),Z3848⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6718,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1972,(R Z7375 u123 123),Z1972,Z1972⟩,(R u113 Z2927 113),Z5062⟩⟩,⟨⟨⟨Z309,Z5727,Z309,Z309⟩,⟨Z1357,Z6966,Z1357,Z1357⟩,⟨Z2189,Z7600,Z2189,Z2189⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z591,Z6142,Z591,Z591⟩,⟨(R u96 Z1548 96),Z7098,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z7824,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3618⟩,⟨⟨Z775,Z6498,Z775,Z775⟩,⟨Z1822,Z7224,Z1822,Z1822⟩,(R u51 (R u49 Z2591 49) 51),Z3875⟩,⟨⟨Z1133,Z6749,Z1133,Z1133⟩,⟨(R u119 Z2017 119),Z7437,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2985,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5269,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1218 32),Z6845,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z7492,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3105⟩,⟨⟨Z383,Z5934,Z383,Z383⟩,⟨Z1413,Z7017,Z1413,Z1413⟩,⟨(R u48 Z2254 48),Z7698,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3418⟩,⟨⟨Z634,Z6258,Z634,Z634⟩,⟨(R u96 Z1604 96),Z7137,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2428 112),Z3697⟩,⟨⟨Z936,Z6574,Z936,Z936⟩,⟨Z1899,(R Z7292 u123 123),Z1899,Z1899⟩,(R (R Z2757 u50 50) u53 53),Z4854⟩⟩,⟨⟨⟨Z186,Z5537,Z186,Z186⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6896,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2138,Z7536,Z2138,Z2138⟩,(R Z3156 u117 117)⟩,⟨⟨Z497,Z6042,Z497,Z497⟩,⟨(R u96 Z1457 96),(R Z7051 u123 123),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,Z7738,Z2295,Z2295⟩,Z3493⟩,⟨⟨Z702,Z6332,Z702,Z702⟩,⟨(R u96 Z1652 96),(R Z7165 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2473 112),Z3813⟩,⟨⟨(R u116 Z1019 116),(R Z6646 u123 123),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1956,Z7329,Z1956,Z1956⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5001⟩⟩,⟨⟨⟨Z289,Z5679,Z289,Z289⟩,⟨Z1339,Z6943,Z1339,Z1339⟩,⟨Z2177,Z7580,Z2177,Z2177⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6106,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1512 85),Z7075,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2337,Z7788,Z2337,Z2337⟩,Z3557⟩,⟨⟨Z740,Z6410,Z740,Z740⟩,⟨(R Z1759 u97 97),Z7202,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u116 (R u113 Z2549 113) 116),Z3860⟩,⟨⟨Z1095,Z6731,Z1095,Z1095⟩,⟨Z1976,Z7402,Z1976,Z1976⟩,(R u113 Z2939 113),Z5067⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5745,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1371,Z6987,Z1371,Z1371⟩,⟨Z2205,Z7605,Z2205,Z2205⟩,Z3326⟩,⟨⟨Z605,Z6160,Z605,Z605⟩,⟨(R u96 Z1558 96),Z7104,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2362 48),Z3633⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6522,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,(R Z7246 u123 123),Z1845,Z1845⟩,(R u116 Z2672 116),Z3881⟩,⟨⟨Z1140,Z6776,Z1140,Z1140⟩,⟨(R u119 Z2023 119),Z7446,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2993,Z5164⟩⟩⟩,⟨⟨⟨⟨Z158,Z5284,Z158,Z158⟩,⟨(R u96 Z1232 96),(R Z6861 u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7498,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3121⟩,⟨⟨Z401,Z5970,Z401,Z401⟩,⟨(R u32 Z1426 32),(R Z7029 u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2261 48),Z7704,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3430⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6290,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),(R Z7143 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2432 112),Z3704⟩,⟨⟨Z967,Z6591,Z967,Z967⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z7300,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2780,Z4874⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5558,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6909,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2156,Z7541,Z2156,Z2156⟩,Z3175⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z6062,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1487 u21 21),Z7055,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2314,(R Z7746 u123 123),Z2314,Z2314⟩,Z3500⟩,⟨⟨Z714,(R Z6344 u123 123),Z714,Z714⟩,⟨(R u96 Z1656 96),Z7175,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2477 112),Z3828⟩,⟨⟨(R u116 Z1028 116),(R Z6684 u123 123),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1960,Z7354,Z1960,Z1960⟩,(R (R Z2861 u52 52) u55 55),Z5028⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5697,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1347,Z6954,Z1347,Z1347⟩,⟨Z2181,Z7589,Z2181,Z2181⟩,(R Z3260 u123 123)⟩,⟨⟨(R u67 Z555 67),Z6120,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1523 32),Z7082,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,(R Z7796 u123 123),Z2341,Z2341⟩,Z3564⟩,⟨⟨Z746,Z6418,Z746,Z746⟩,⟨(R (R Z1763 u66 66) u97 97),Z7208,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 Z2553 113),Z3864⟩,⟨⟨(R u85 Z1124 85),Z6738,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2004,Z7413,Z2004,Z2004⟩,Z2959,Z5071⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5801,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1380,Z6993,Z1380,Z1380⟩,⟨Z2226,Z7611,Z2226,Z2226⟩,Z3335⟩,⟨⟨Z614,(R Z6164 u123 123),Z614,Z614⟩,⟨(R u32 Z1574 32),Z7120,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2377 112),Z3641⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6534,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1852 116),(R Z7255 u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 (R Z2676 u115 115) 116),Z3886⟩,⟨⟨(R u85 Z1175 85),Z6786,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2041 48),Z7453,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2997,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5240,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z6804 u123 123),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u112 Z2058 112),(R Z7466 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3009⟩,⟨⟨Z353,Z5810,Z353,Z353⟩,⟨Z1400,Z7004,Z1400,Z1400⟩,⟨(R Z2238 u123 123),Z7624,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3393⟩,⟨⟨Z621,Z6206,Z621,Z621⟩,⟨(R u32 Z1580 32),Z7127,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2388 112),Z3656⟩,⟨⟨Z920,Z6558,Z920,Z920⟩,⟨(R u116 Z1860 116),Z7265,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2734,Z4763⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5368,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z6886,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2115,Z7523,Z2115,Z2115⟩,Z3143⟩,⟨⟨Z471,Z6002,Z471,Z471⟩,⟨(R u96 Z1444 96),Z7042,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2279 112),Z7724,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3452⟩,⟨⟨Z671,Z6306,Z671,Z671⟩,⟨(R u96 Z1645 96),(R Z7150 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2437 112),Z3759⟩,⟨⟨Z990,(R Z6622 u123 123),Z990,Z990⟩,⟨Z1934,Z7311,Z1934,Z1934⟩,(R Z2785 u117 117),Z4915⟩⟩,⟨⟨⟨Z247,Z5624,Z247,Z247⟩,⟨Z1316,Z6927,Z1316,Z1316⟩,⟨Z2167,(R Z7550 u123 123),Z2167,Z2167⟩,Z3205⟩,⟨⟨Z512,Z6076,Z512,Z512⟩,⟨(R u85 Z1501 85),Z7061,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2329,Z7773,Z2329,Z2329⟩,Z3515⟩,⟨⟨Z723,Z6366,Z723,Z723⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7186 u123 123),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2482 112),Z3842⟩,⟨⟨Z1036,(R Z6710 u123 123),Z1036,Z1036⟩,⟨Z1969,Z7367,Z1969,Z1969⟩,(R u119 (R u116 Z2872 116) 119),Z5057⟩⟩,⟨⟨⟨(R u5 Z303 5),Z5707,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1354,Z6962,Z1354,Z1354⟩,⟨Z2186,Z7596,Z2186,Z2186⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z567,Z6137,Z567,Z567⟩,⟨(R u32 Z1535 32),Z7094,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2346,(R Z7815 u123 123),Z2346,Z2346⟩,Z3615⟩,⟨⟨Z772,(R Z6442 u123 123),Z772,Z772⟩,⟨(R u67 Z1800 67),Z7219,(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R u113 Z2558 113),Z3871⟩,⟨⟨(R u85 Z1129 85),Z6745,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2014,(R Z7421 u123 123),Z2014,Z2014⟩,Z2979,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5263,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1209 32),(R Z6816 u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R Z7486 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3078 u52 52)⟩,⟨⟨Z378,Z5815,Z378,Z378⟩,⟨(R Z1410 u123 123),Z7011,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2242,Z7688,Z2242,Z2242⟩,Z3399⟩,⟨⟨Z628,Z6242,Z628,Z628⟩,⟨(R u96 Z1601 96),Z7132,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2404 48),Z3672⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6569,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1873,Z7284,Z1873,Z1873⟩,Z2754,Z4841⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5476,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1255,Z6892,Z1255,Z1255⟩,⟨(R (R Z2134 u73 73) u97 97),Z7531,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3152 u117 117)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6026,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z7046,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),Z7733,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3488⟩,⟨⟨Z694,Z6320,Z694,Z694⟩,⟨(R u96 Z1649 96),(R Z7156 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2465 48),Z3763⟩,⟨⟨(R Z1015 u52 52),Z6636,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1953,Z7323,Z1953,Z1953⟩,(R u119 Z2833 119),Z4932⟩⟩,⟨⟨⟨Z262,Z5666,Z262,Z262⟩,⟨Z1333,Z6937,Z1333,Z1333⟩,⟨Z2171,(R Z7566 u123 123),Z2171,Z2171⟩,Z3210⟩,⟨⟨Z531,(R Z6094 u123 123),Z531,Z531⟩,⟨(R u85 Z1509 85),Z7069,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2334,Z7779,Z2334,Z2334⟩,Z3536⟩,⟨⟨Z737,Z6398,Z737,Z737⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7195,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2487 112),Z3849⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6723,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1973,(R Z7381 u123 123),Z1973,Z1973⟩,(R u113 Z2928 113),Z5063⟩⟩,⟨⟨⟨Z310,Z5733,Z310,Z310⟩,⟨Z1358,(R Z6969 u123 123),Z1358,Z1358⟩,⟨Z2202,Z7602,Z2202,Z2202⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z593,Z6150,Z593,Z593⟩,⟨(R u96 Z1549 96),Z7099,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z7825 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3619⟩,⟨⟨Z777,Z6502,Z777,Z777⟩,⟨(R Z1839 u52 52),(R Z7225 u123 123),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u116 Z2666 116),Z3877⟩,⟨⟨Z1134,Z6751,Z1134,Z1134⟩,⟨Z2018,Z7441,Z2018,Z2018⟩,Z2988,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5271,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1219 32),(R Z6846 u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z7493,Z2083,Z2083⟩,Z3108⟩,⟨⟨Z391,Z5942,Z391,Z391⟩,⟨(R u32 Z1419 32),Z7019,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z7700,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3420⟩,⟨⟨(R u5 Z638 5),Z6262,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1605 96),Z7138,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2429 112),Z3699⟩,⟨⟨(R u51 Z945 51),Z6584,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7293,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R (R Z2759 u50 50) u53 53),Z4861⟩⟩,⟨⟨⟨Z187,Z5540,Z187,Z187⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6898,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R Z7537 u123 123),Z2144,Z2144⟩,(R Z3157 u117 117)⟩,⟨⟨Z498,Z6044,Z498,Z498⟩,⟨(R u96 Z1458 96),Z7052,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2307,(R Z7739 u123 123),Z2307,Z2307⟩,Z3495⟩,⟨⟨Z703,Z6338,Z703,Z703⟩,⟨(R u96 Z1653 96),(R Z7170 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2474 112),Z3823⟩,⟨⟨(R u116 Z1022 116),Z6650,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1957,(R Z7330 u123 123),Z1957,Z1957⟩,(R u119 (R Z2838 u115 115) 119),Z5007⟩⟩,⟨⟨⟨Z293,Z5681,Z293,Z293⟩,⟨Z1341,(R Z6944 u123 123),Z1341,Z1341⟩,⟨Z2178,Z7581,Z2178,Z2178⟩,(R Z3236 u55 55)⟩,⟨⟨(R u67 Z543 67),Z6110,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1515,Z7077,Z1515,Z1515⟩,⟨Z2338,(R Z7789 u123 123),Z2338,Z2338⟩,Z3559⟩,⟨⟨Z741,Z6414,Z741,Z741⟩,⟨(R (R Z1760 u66 66) u97 97),Z7205,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u116 (R u113 Z2550 113) 116),Z3861⟩,⟨⟨Z1114,Z6732,Z1114,Z1114⟩,⟨Z1977,Z7404,Z1977,Z1977⟩,(R Z2942 u123 123),Z5068⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5746,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1374,Z6989,Z1374,Z1374⟩,⟨Z2209,Z7607,Z2209,Z2209⟩,Z3328⟩,⟨⟨Z606,(R Z6161 u123 123),Z606,Z606⟩,⟨(R u96 Z1559 96),(R Z7105 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2364 48),Z3635⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6524,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,Z7248,Z1846,Z1846⟩,(R u116 Z2673 116),Z3883⟩,⟨⟨Z1147,Z6779,Z1147,Z1147⟩,⟨Z2025,Z7448,Z2025,Z2025⟩,Z2994,Z5167⟩⟩⟩,⟨⟨⟨⟨Z159,Z5286,Z159,Z159⟩,⟨(R u96 Z1235 96),Z6866,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7499 u123 123),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z403,Z5974,Z403,Z403⟩,⟨(R u32 Z1430 32),(R Z7034 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),Z7705,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3433⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6294,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z7144,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2433 112),Z3706⟩,⟨⟨(R u67 Z970 67),Z6592,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z7302,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R Z2781 u117 117),Z4875⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5579,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6917,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2159,Z7543,Z2159,Z2159⟩,Z3177⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6064,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1490 u21 21),Z7057,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2315,Z7751,Z2315,Z2315⟩,Z3505⟩,⟨⟨Z715,Z6346,Z715,Z715⟩,⟨(R u96 Z1657 96),Z7178,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2478 112),Z3829⟩,⟨⟨Z1029,Z6686,Z1029,Z1029⟩,⟨Z1962,Z7355,Z1962,Z1962⟩,(R (R Z2862 u52 52) u55 55),Z5029⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5700,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1348,Z6956,Z1348,Z1348⟩,⟨Z2182,Z7590,Z2182,Z2182⟩,Z3264⟩,⟨⟨(R u67 Z556 67),Z6126,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1530 32),Z7086,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,Z7800,Z2342,Z2342⟩,Z3566⟩,⟨⟨Z761,Z6419,Z761,Z761⟩,⟨Z1765,Z7212,Z1765,Z1765⟩,(R u113 Z2554 113),Z3865⟩,⟨⟨(R u85 Z1125 85),Z6739,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u119 Z2006 119),Z7414,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z2970 u50 50) u57 57),Z5072⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5805,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1388,Z6996,Z1388,Z1388⟩,⟨Z2228,Z7613,Z2228,Z2228⟩,Z3337⟩,⟨⟨Z616,Z6166,Z616,Z616⟩,⟨(R u32 Z1575 32),Z7121,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2378 112),Z3644⟩,⟨⟨Z883,Z6538,Z883,Z883⟩,⟨(R u116 Z1854 116),Z7257,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 (R Z2677 u115 115) 116),Z4734⟩,⟨⟨(R u85 Z1177 85),Z6788,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2044 48),Z7454,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2998,Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5250,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u85 Z1188 85),Z6808,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),Z7469,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u51 Z3016 51)⟩,⟨⟨Z354,Z5812,Z354,Z354⟩,⟨Z1407,Z7006,Z1407,Z1407⟩,⟨(R Z2239 u123 123),(R Z7625 u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3394⟩,⟨⟨Z622,Z6216,Z622,Z622⟩,⟨(R u32 Z1582 32),Z7128,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2389 112),Z3660⟩,⟨⟨Z922,Z6560,Z922,Z922⟩,⟨(R u116 Z1864 116),Z7269,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2748,Z4772⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5389,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u96 Z1245 96),Z6888,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2121,Z7524,Z2121,Z2121⟩,Z3144⟩,⟨⟨Z472,Z6012,Z472,Z472⟩,⟨(R u96 Z1445 96),Z7043,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2280 112),(R Z7725 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3454⟩,⟨⟨Z676,Z6310,Z676,Z676⟩,⟨(R u96 Z1646 96),Z7151,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2456 48),Z3760⟩,⟨⟨Z991,(R Z6623 u123 123),Z991,Z991⟩,⟨Z1943,Z7312,Z1943,Z1943⟩,(R u119 Z2821 119),Z4916⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5632,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1317,Z6929,Z1317,Z1317⟩,⟨Z2168,Z7558,Z2168,Z2168⟩,Z3206⟩,⟨⟨Z518,Z6084,Z518,Z518⟩,⟨(R u85 Z1503 85),Z7063,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2330,(R Z7774 u123 123),Z2330,Z2330⟩,Z3527⟩,⟨⟨Z724,Z6374,Z724,Z724⟩,⟨(R (R Z1734 u2 2) u33 33),Z7189,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u112 Z2483 112),Z3845⟩,⟨⟨(R u85 Z1070 85),Z6713,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1970,(R Z7368 u123 123),Z1970,Z1970⟩,(R u119 (R u116 Z2873 116) 119),Z5059⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5712,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1355,Z6963,Z1355,Z1355⟩,⟨Z2187,Z7597,Z2187,Z2187⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z588,Z6138,Z588,Z588⟩,⟨(R u96 Z1546 96),Z7096,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2347,Z7816,Z2347,Z2347⟩,Z3616⟩,⟨⟨Z773,(R Z6444 u123 123),Z773,Z773⟩,⟨(R (R Z1812 u97 97) u115 115),Z7220,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u51 (R u49 Z2589 49) 51),Z3872⟩,⟨⟨(R u85 Z1130 85),(R Z6746 u123 123),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u119 Z2015 119),Z7434,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2982,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5266,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1212 32),Z6830,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z7490,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3093 116)⟩,⟨⟨Z379,Z5816,Z379,Z379⟩,⟨(R Z1411 u123 123),Z7013,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2247 48),(R Z7695 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3412⟩,⟨⟨(R u5 Z632 5),Z6250,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1602 96),Z7134,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2410 48),Z3684⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6570,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u5 Z1880 5),(R Z7285 u123 123),(R u5 Z1880 5),(R u5 Z1880 5)⟩,(R (R Z2755 u50 50) u53 53),Z4843⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5479,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6893,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7532,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3153 u117 117)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6030,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z7048,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),Z7734,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3489⟩,⟨⟨Z695,Z6322,Z695,Z695⟩,⟨(R u96 Z1650 96),Z7157,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2471 48),Z3764⟩,⟨⟨Z1016,Z6642,Z1016,Z1016⟩,⟨Z1954,Z7324,Z1954,Z1954⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4984⟩⟩,⟨⟨⟨Z287,Z5671,Z287,Z287⟩,⟨Z1335,Z6939,Z1335,Z1335⟩,⟨Z2172,Z7578,Z2172,Z2172⟩,Z3211⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6100,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1510 85),Z7072,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2335,(R Z7780 u123 123),Z2335,Z2335⟩,Z3553⟩,⟨⟨Z738,Z6400,Z738,Z738⟩,⟨Z1749,Z7199,Z1749,Z1749⟩,(R u113 Z2508 113),Z3854⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6726,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1974,Z7389,Z1974,Z1974⟩,(R u113 Z2936 113),Z5065⟩⟩,⟨⟨⟨(R u5 Z315 5),Z5743,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1359,Z6983,Z1359,Z1359⟩,⟨Z2203,(R Z7603 u123 123),Z2203,Z2203⟩,Z3318⟩,⟨⟨Z594,Z6152,Z594,Z594⟩,⟨(R u96 Z1556 96),Z7100,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z7830 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6506,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1843 u52 52),Z7239,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2670 116),Z3878⟩,⟨⟨Z1138,Z6761,Z1138,Z1138⟩,⟨(R u119 Z2019 119),(R Z7442 u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2989,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z5275,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u32 Z1221 32),(R Z6854 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z7494,Z2084,Z2084⟩,Z3109⟩,⟨⟨Z392,Z5951,Z392,Z392⟩,⟨(R u32 Z1420 32),(R Z7020 u123 123),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z7702,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3424⟩,⟨⟨Z654,Z6276,Z654,Z654⟩,⟨(R u96 Z1606 96),Z7140,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2430 112),Z3701⟩,⟨⟨(R u51 Z954 51),Z6589,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7297,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2776,Z4862⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5541,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1281,(R Z6899 u123 123),Z1281,Z1281⟩,⟨Z2145,Z7538,Z2145,Z2145⟩,Z3158⟩,⟨⟨Z501,Z6050,Z501,Z501⟩,⟨Z1466,Z7053,Z1466,Z1466⟩,⟨Z2312,Z7740,Z2312,Z2312⟩,Z3496⟩,⟨⟨Z704,Z6340,Z704,Z704⟩,⟨(R u96 Z1654 96),Z7171,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2475 112),Z3826⟩,⟨⟨(R u116 Z1024 116),Z6680,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1958,(R Z7351 u123 123),Z1958,Z1958⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5014⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5686,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1342,Z6946,Z1342,Z1342⟩,⟨Z2179,(R Z7586 u123 123),Z2179,Z2179⟩,(R u119 Z3251 119)⟩,⟨⟨(R u67 Z546 67),Z6114,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1520 32),Z7079,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,(R Z7794 u123 123),Z2339,Z2339⟩,Z3560⟩,⟨⟨Z742,Z6416,Z742,Z742⟩,⟨(R (R Z1761 u66 66) u97 97),Z7206,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u116 (R u113 Z2551 113) 116),Z3862⟩,⟨⟨Z1121,Z6734,Z1121,Z1121⟩,⟨(R Z2001 u55 55),Z7408,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2946,Z5069⟩⟩,⟨⟨⟨Z334,Z5760,Z334,Z334⟩,⟨Z1375,(R Z6990 u123 123),Z1375,Z1375⟩,⟨Z2217,Z7609,Z2217,Z2217⟩,Z3331⟩,⟨⟨Z607,(R Z6162 u123 123),Z607,Z607⟩,⟨(R u96 Z1560 96),Z7106,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2375 112),Z3637⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6526 u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1847 116),Z7249,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2674 116),Z3884⟩,⟨⟨Z1148,Z6780,Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z7450,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2995,Z5183⟩⟩⟩,⟨⟨⟨⟨Z160,Z5305,Z160,Z160⟩,⟨(R u96 Z1238 96),Z6875,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7513,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z404,Z5986,Z404,Z404⟩,⟨(R u32 Z1431 32),Z7037,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),Z7709,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3434⟩,⟨⟨(R Z668 u69 69),Z6296,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1642 32),Z7145,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2434 112),Z3708⟩,⟨⟨(R u67 Z979 67),(R Z6594 u123 123),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1924,Z7304,Z1924,Z1924⟩,(R Z2782 u117 117),Z4889⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5597,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R Z1306 u73 73) u81 81),Z6919,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2162,(R Z7544 u123 123),Z2162,Z2162⟩,Z3181⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6066,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u85 Z1497 85),Z7058,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2319,(R Z7752 u123 123),Z2319,Z2319⟩,Z3510⟩,⟨⟨Z719,Z6348,Z719,Z719⟩,⟨(R u96 Z1658 96),Z7179,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2479 112),Z3830⟩,⟨⟨(R u116 Z1030 116),Z6688,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1963,Z7359,Z1963,Z1963⟩,(R (R Z2865 u52 52) u55 55),Z5042⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5701,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1349,(R Z6957 u123 123),Z1349,Z1349⟩,⟨Z2183,Z7592,Z2183,Z2183⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z557,Z6130,Z557,Z557⟩,⟨(R u32 Z1531 32),Z7088,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,(R Z7801 u123 123),Z2343,Z2343⟩,Z3589⟩,⟨⟨Z762,Z6420,Z762,Z762⟩,⟨(R u51 Z1773 51),(R Z7213 u123 123),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨(R u85 Z1126 85),Z6740,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2007,Z7415,Z2007,Z2007⟩,(R (R Z2971 u50 50) u57 57),Z5083⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5806,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1389,Z6998,Z1389,Z1389⟩,⟨Z2230,Z7615,Z2230,Z2230⟩,Z3339⟩,⟨⟨Z617,Z6174,Z617,Z617⟩,⟨(R u32 Z1576 32),Z7123,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2385 112),Z3649⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6542,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1856 116),Z7258,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 (R Z2678 u115 115) 116),Z4744⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z6791 u123 123),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2047 48),Z7458,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u51 Z3004 51),Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5252,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z6809,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2065 112),(R Z7472 u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u51 Z3019 51)⟩,⟨⟨Z375,Z5813,Z375,Z375⟩,⟨(R Z1408 u123 123),(R Z7007 u123 123),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R Z2240 u123 123),(R Z7630 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3395⟩,⟨⟨(R u5 Z626 5),Z6222,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1599 96),Z7129,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2402 48),Z3665⟩,⟨⟨Z927,(R Z6562 u123 123),Z927,Z927⟩,⟨Z1866,(R Z7270 u123 123),Z1866,Z1866⟩,Z2749,Z4778⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5453,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1247 96),Z6890,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7528,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3147⟩,⟨⟨Z475,Z6020,Z475,Z475⟩,⟨(R u96 Z1446 96),Z7044,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R Z7730 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3456⟩,⟨⟨Z678,Z6314,Z678,Z678⟩,⟨(R u96 Z1647 96),Z7153,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2458 48),Z3761⟩,⟨⟨Z992,(R Z6624 u123 123),Z992,Z992⟩,⟨Z1950,(R Z7318 u123 123),Z1950,Z1950⟩,(R u119 Z2822 119),Z4929⟩⟩,⟨⟨⟨(R u5 Z257 5),Z5636,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1327,Z6933,Z1327,Z1327⟩,⟨Z2169,(R Z7559 u123 123),Z2169,Z2169⟩,Z3207⟩,⟨⟨Z519,Z6090,Z519,Z519⟩,⟨(R u85 Z1506 85),Z7065,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2331,Z7775,Z2331,Z2331⟩,Z3528⟩,⟨⟨Z735,Z6384,Z735,Z735⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7192,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2484 112),Z3847⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6717,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1971,Z7374,Z1971,Z1971⟩,(R u113 Z2924 113),Z5060⟩⟩,⟨⟨⟨Z308,Z5724,Z308,Z308⟩,⟨Z1356,Z6964,Z1356,Z1356⟩,⟨Z2188,Z7598,Z2188,Z2188⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z590,Z6139,Z590,Z590⟩,⟨(R u96 Z1547 96),Z7097,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),(R Z7817 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3617⟩,⟨⟨Z774,Z6494,Z774,Z774⟩,⟨Z1818,Z7222,Z1818,Z1818⟩,(R u51 (R u49 Z2590 49) 51),Z3874⟩,⟨⟨(R u85 Z1131 85),Z6747,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2016,Z7435,Z2016,Z2016⟩,Z2984,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5267,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1216 32),(R Z6837 u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),Z7491,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3101 u123 123)⟩,⟨⟨Z382,Z5841,Z382,Z382⟩,⟨(R Z1412 u123 123),(R Z7014 u123 123),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u48 Z2248 48),Z7697,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3417⟩,⟨⟨(R u5 Z633 5),Z6254,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1603 96),(R Z7135 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2411 48),Z3688⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6571,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7290 u123 123),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R (R Z2756 u50 50) u53 53),Z4848⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5480,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6894,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z7534,Z2136,Z2136⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6038,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z7050,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2292,Z7736,Z2292,Z2292⟩,Z3491⟩,⟨⟨Z697,Z6330,Z697,Z697⟩,⟨(R u96 Z1651 96),Z7164,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2472 112),Z3810⟩,⟨⟨Z1017,Z6644,Z1017,Z1017⟩,⟨Z1955,Z7325,Z1955,Z1955⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4989⟩⟩,⟨⟨⟨Z288,Z5678,Z288,Z288⟩,⟨Z1336,Z6941,Z1336,Z1336⟩,⟨Z2176,Z7579,Z2176,Z2176⟩,Z3224⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6102,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1511,Z7073,Z1511,Z1511⟩,⟨Z2336,Z7781,Z2336,Z2336⟩,Z3555⟩,⟨⟨Z739,Z6406,Z739,Z739⟩,⟨Z1755,(R Z7200 u123 123),Z1755,Z1755⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z3859⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6728,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1975,Z7398,Z1975,Z1975⟩,(R u113 Z2937 113),Z5066⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5744,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1360,Z6984,Z1360,Z1360⟩,⟨Z2204,Z7604,Z2204,Z2204⟩,Z3320⟩,⟨⟨Z595,Z6158,Z595,Z595⟩,⟨(R u96 Z1557 96),Z7102,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z7832 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6516,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1844 u52 52),Z7245,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2671 116),Z3880⟩,⟨⟨Z1139,(R Z6762 u123 123),Z1139,Z1139⟩,⟨(R u119 Z2020 119),Z7444,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2990,Z5160⟩⟩⟩,⟨⟨⟨⟨Z141,Z5283,Z141,Z141⟩,⟨(R u96 Z1229 96),Z6860,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7496,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3115⟩,⟨⟨Z400,Z5958,Z400,Z400⟩,⟨(R u32 Z1425 32),Z7028,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2260 48),(R Z7703 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3428⟩,⟨⟨Z660,(R Z6286 u123 123),Z660,Z660⟩,⟨(R u96 Z1607 96),Z7142,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2431 112),Z3703⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6590,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z7298,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2779,Z4871⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5543,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6902,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2146,Z7539,Z2146,Z2146⟩,Z3163⟩,⟨⟨Z504,Z6058,Z504,Z504⟩,⟨Z1485,Z7054,Z1485,Z1485⟩,⟨Z2313,Z7745,Z2313,Z2313⟩,Z3498⟩,⟨⟨Z706,(R Z6342 u123 123),Z706,Z706⟩,⟨(R u96 Z1655 96),(R Z7172 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2476 112),Z3827⟩,⟨⟨Z1027,(R Z6682 u123 123),Z1027,Z1027⟩,⟨Z1959,Z7353,Z1959,Z1959⟩,Z2840,Z5015⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5692,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1343,Z6950,Z1343,Z1343⟩,⟨Z2180,Z7588,Z2180,Z2180⟩,(R u119 Z3252 119)⟩,⟨⟨(R u67 Z547 67),Z6118,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1521 32),(R Z7080 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,Z7795,Z2340,Z2340⟩,Z3561⟩,⟨⟨Z743,Z6417,Z743,Z743⟩,⟨(R (R Z1762 u66 66) u97 97),Z7207,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u116 (R u113 Z2552 113) 116),Z3863⟩,⟨⟨(R u85 Z1122 85),Z6735,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2002 u55 55),(R Z7409 u123 123),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2958,Z5070⟩⟩,⟨⟨⟨Z336,Z5774,Z336,Z336⟩,⟨Z1376,Z6992,Z1376,Z1376⟩,⟨Z2219,(R Z7610 u123 123),Z2219,Z2219⟩,Z3333⟩,⟨⟨Z613,(R Z6163 u123 123),Z613,Z613⟩,⟨Z1572,Z7119,Z1572,Z1572⟩,(R u112 Z2376 112),Z3639⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6528 u123 123),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1850 116),Z7250,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 (R Z2675 u115 115) 116),Z3885⟩,⟨⟨(R Z1173 u55 55),Z6783,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2039 48),(R Z7451 u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2996,Z5184⟩⟩⟩,⟨⟨⟨⟨Z161,Z5306,Z161,Z161⟩,⟨(R u96 Z1241 96),Z6884,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R Z7520 u123 123),Z2110,Z2110⟩,Z3138⟩,⟨⟨Z405,Z5990,Z405,Z405⟩,⟨(R u32 Z1432 32),Z7038,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R Z7710 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3437⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6298,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z7147,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2435 112),Z3735⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6596 u123 123),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1930,(R Z7305 u123 123),Z1930,Z1930⟩,(R Z2783 u117 117),Z4904⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5603,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1307,Z6924,Z1307,Z1307⟩,⟨Z2164,Z7545,Z2164,Z2164⟩,Z3182⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6070,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1498,Z7059,Z1498,Z1498⟩,⟨Z2326,Z7760,Z2326,Z2326⟩,Z3512⟩,⟨⟨Z720,Z6350,Z720,Z720⟩,⟨Z1712,Z7183,Z1712,Z1712⟩,(R u112 Z2480 112),Z3831⟩,⟨⟨(R u116 Z1031 116),(R Z6702 u123 123),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1967,(R Z7360 u123 123),Z1967,Z1967⟩,(R Z2866 u52 52),Z5044⟩⟩,⟨⟨⟨Z300,Z5704,Z300,Z300⟩,⟨Z1350,Z6960,Z1350,Z1350⟩,⟨Z2184,Z7594,Z2184,Z2184⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z561 u73 73),Z6132,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1532 32),Z7092,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z7809,Z2344,Z2344⟩,Z3613⟩,⟨⟨Z765,Z6422,Z765,Z765⟩,⟨(R (R Z1787 u3 3) u33 33),Z7217,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R u85 Z1127 85),Z6741,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u119 Z2009 119),Z7416,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2976,Z5093⟩⟩,⟨⟨⟨Z346,Z5807,Z346,Z346⟩,⟨Z1397,Z7001,Z1397,Z1397⟩,⟨(R Z2236 u123 123),(R Z7616 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3341⟩,⟨⟨Z618,Z6194,Z618,Z618⟩,⟨(R u32 Z1578 32),Z7125,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2386 112),Z3653⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6550,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1858 116),Z7262,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 (R Z2679 u115 115) 116),Z4745⟩,⟨⟨(R u119 Z1181 119),Z6793,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2048 48),(R Z7459 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u51 Z3007 51),Z5225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24817 ok24817)
