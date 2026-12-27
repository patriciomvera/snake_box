import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25368 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 6862945487022662680606) (lf 1204357) (lf 1204357)) (node (lf 3288719401) (lf 137449758998564) (lf 3288719401) (lf 3288719401)) (node (lf 122609976631495) (lf 891790796243107854) (lf 122609976631495) (lf 122609976631495)) (node (lf 3424537) (lf 1126008766681628722) (lf 3424537) (lf 3424537))) (node (node (lf 3154370575) (lf 9371909854331165917228) (lf 3154370575) (lf 3154370575)) (node (lf 67624193450035) (lf 1157562559697469558) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241869853) (lf 81368424267796) (lf 6241869853) (lf 6241869853)) (lf 3457359)) (node (node (lf 1252030385236410391) (lf 9372081032898448162936) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1459212463857270853) (lf 7453124193896525578252) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1974473) (lf 9224263832052555104278) (lf 1974473) (lf 1974473)) (lf 7379382255796850196496)) (node (node (lf 12819095695) (lf 891801246435426318) (lf 12819095695) (lf 12819095695)) (node (lf 1712209) (lf 945832894810177548) (lf 1712209) (lf 1712209)) (node (lf 139105067032763) (lf 945847186716393510) (lf 139105067032763) (lf 139105067032763)) (lf 7526983234382605828120))) (node (node (node (lf 92918464454789) (lf 6862999530218191224862) (lf 92918464454789) (lf 92918464454789)) (node (lf 168228903354419) (lf 108856349114401) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973401673) (lf 9076707889463073259534) (lf 5973401673) (lf 5973401673)) (node (lf 3178789) (lf 945866977925742660) (lf 3178789) (lf 3178789))) (node (node (lf 82209907429036952849072140) (lf 9150485879449511854132) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 666607514057605128) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 9224263830953043476500) (lf 6376087631) (lf 6376087631)) (lf 3408225)) (node (node (lf 1253401) (lf 909815644542287880) (lf 1253401) (lf 1253401)) (node (lf 40136939708425) (lf 675616914483101708) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174932143) (lf 4563746852) (lf 16174932143) (lf 16174932143)) (lf 7526983229984559317008)) (node (node (lf 1368103) (lf 141297176576020) (lf 1368103) (lf 1368103)) (node (lf 14027432081) (lf 675618011847245838) (lf 14027432081) (lf 14027432081)) (node (lf 140754468946140) (lf 945847188998209574) (lf 140754468946140) (lf 140754468946140)) (lf 8855211858086892765208))) (node (node (node (lf 352271) (lf 7822320299542938452008) (lf 352271) (lf 352271)) (node (lf 34638307680295) (lf 141304022384682) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 7453160227091591118868) (lf 16711885001) (lf 16711885001)) (node (lf 3309875) (lf 945864780647383110) (lf 3309875) (lf 3309875))) (node (node (lf 1220629) (lf 9371909859828724056118) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 747672312182259720) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 1107967979624366102) (lf 17114587343) (lf 17114587343)) (lf 3178869)) (node (node (lf 14698143901) (lf 76968632786956) (lf 14698143901) (lf 14698143901)) (node (lf 14631403723) (lf 747674511742386188) (lf 14631403723) (lf 14631403723)) (node (lf 1675405039931916340) (lf 115454224400420) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9150359758868735950864)) (node (node (lf 97318121824393) (lf 88520619098132) (lf 97318121824393) (lf 97318121824393)) (node (lf 119861130453138) (lf 945833992576598030) (lf 119861130453138) (lf 119861130453138)) (node (lf 2105597) (lf 7248314410) (lf 2105597) (lf 2105597)) (lf 7379517368183718068248))) (node (node (node (lf 112710479126669) (lf 9371756731943835041836) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655849) (lf 909835987185123398) (lf 3825655849) (lf 3825655849)) (node (lf 14832853195) (lf 7305658332095684329492) (lf 14832853195) (lf 14832853195)) (lf 3260741)) (node (node (lf 99516071190661) (lf 9372026965513663807564) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564857) (lf 1125974681821151240) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 82467935895574) (lf 2105567) (lf 2105567)) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 1107974028415385612) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12322848423588720623630) (lf 909804095509397516) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139654621749462) (lf 91264028852262) (lf 139654621749462) (lf 139654621749462)) (lf 6346382606463792283672)) (node (node (lf 59926403915789) (lf 17247322148) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 78069889318926) (lf 48934106587207) (lf 48934106587207)) (node (lf 3375377) (lf 115456506216490) (lf 3375377) (lf 3375377)) (lf 6420178592157042720796)))) (node (node (node (node (lf 10000375941) (lf 6420241643651337650206) (lf 10000375941) (lf 10000375941)) (node (lf 3288670225) (lf 141298384584742) (lf 3288670225) (lf 3288670225)) (node (lf 118211661586583) (lf 78073110757390) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375389) (lf 1107996566926999602) (lf 3375389) (lf 3375389))) (node (node (lf 113811198713999) (lf 9298276000423524368428) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845889723) (lf 630578721870413832) (lf 16845889723) (lf 16845889723)) (node (lf 14832853205) (lf 81371108622356) (lf 14832853205) (lf 14832853205)) (lf 3293523)) (node (node (lf 87421443301523) (lf 1157503178686709768) (lf 87421443301523) (lf 87421443301523)) (node (lf 1630279) (lf 666609713080860684) (lf 1630279) (lf 1630279)) (node (lf 1646761) (lf 9076707893861119770646) (lf 1646761) (lf 1646761)) (lf 5829873768000938803216)) (node (node (lf 270367) (lf 1157540562485264398) (lf 270367) (lf 270367)) (node (lf 5436448841) (lf 666610812592488462) (lf 5436448841) (lf 5436448841)) (node (lf 1144052860663316666) (lf 1125991174495567910) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8043492068447412797464))) (node (node (node (lf 92919001391241) (lf 7896017198347805163550) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140480991253) (lf 111061479538730) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 9076743918260092289038) (lf 8120901717) (lf 8120901717)) (node (lf 3309861) (lf 115455969345604) (lf 3309861) (lf 3309861))) (node (node (lf 114908697059469) (lf 7822347327737772490804) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091061) (lf 7748299118475156291592) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 9076707892761608142868) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 48932092846101) (lf 141296371925000) (lf 48932092846101) (lf 48932092846101)) (node (lf 14027399367) (lf 76969169682444) (lf 14027399367) (lf 14027399367)) (node (lf 16107815086) (lf 7248101412) (lf 16107815086) (lf 16107815086)) (lf 8855148803294062952464)) (node (node (lf 100617059377319) (lf 88520618491924) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 7305586271203111387150) (lf 1728595) (lf 1728595)) (node (lf 14093889002893577470014) (lf 9224480013630762303526) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 7379481339386699038744))) (node (node (node (lf 1946296333) (lf 6641611587432091074604) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258007) (lf 17247928370) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 747678904554389524) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 1126008766682005574) (lf 3506491) (lf 3506491))) (node (node (lf 46732801187861) (lf 8043699252721969889338) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 74771354435592) (lf 516157) (lf 516157)) (node (lf 778273) (lf 7453232285785140805654) (lf 778273) (lf 778273)) (lf 3252619)) (node (node (lf 12550660243) (lf 76970377617420) (lf 12550660243) (lf 12550660243)) (node (lf 42336231399437) (lf 891789696731267084) (lf 42336231399437) (lf 42336231399437)) (node (lf 69827109511223) (lf 945864778902454308) (lf 69827109511223) (lf 69827109511223)) (lf 7379517363785671557136)) (node (node (lf 11342766217) (lf 141297310793750) (lf 11342766217) (lf 11342766217)) (node (lf 64327135158293) (lf 1125977980355772430) (lf 64327135158293) (lf 64327135158293)) (node (lf 3350935) (lf 909835981346619434) (lf 3350935) (lf 3350935)) (lf 7822257240352062128152))) (node (node (node (lf 112711552835717) (lf 8043681230626878980140) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825541145) (lf 141300532674630) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356811) (lf 747678909788897300) (lf 138003676356811) (lf 138003676356811)) (lf 3211591)) (node (node (lf 117110136348821) (lf 9298122900026426048596) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548473) (lf 9224263824355973709832) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 82470620250134) (lf 2105565) (lf 2105565)) (lf 3408255)) (node (node (lf 12684861581) (lf 1157506477624295438) (lf 12684861581) (lf 12684861581)) (node (lf 14027448519) (lf 1107962482066489356) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 91266713206822) (lf 2039929) (lf 2039929)) (lf 7379400274593406222360)) (node (node (lf 11812577420) (lf 17247535140) (lf 11812577420) (lf 11812577420)) (node (lf 65426781003847) (lf 78072573673486) (lf 65426781003847) (lf 65426781003847)) (node (lf 3490065) (lf 135247849947178) (lf 3490065) (lf 3490065)) (lf 8855148809891132719132)))) (node (node (node (node (lf 40133852274697) (lf 7600833264370896437278) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702697) (lf 91266713174049) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 7748524301755060109326) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490077) (lf 7785513010) (lf 3490077) (lf 3490077))) (node (node (lf 113261375783055) (lf 9372080992216517935150) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124061) (lf 639585917232857096) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 81371108769812) (lf 14832804045) (lf 14832804045)) (lf 3359067)) (node (node (lf 118209782161559) (lf 88519813136392) (lf 118209782161559) (lf 118209782161559)) (node (lf 1468220762757857351) (lf 666609715228344332) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727060930637) (lf 91262283989028) (lf 68727060930637) (lf 68727060930637)) (lf 7379400270195359711248)) (node (node (lf 1319071) (lf 88520216444942) (lf 1319071) (lf 1319071)) (node (lf 5436416017) (lf 666610814739972110) (lf 5436416017) (lf 5436416017)) (node (lf 2072701) (lf 891803993469665318) (lf 2072701) (lf 2072701)) (lf 6420241640352802766872))) (node (node (node (lf 756688309946753156) (lf 7822257243650597011486) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 64324987297813) (lf 115459526115370) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 1125977980356362254) (lf 8120901657) (lf 8120901657)) (node (lf 3408169) (lf 7785513028) (lf 3408169) (lf 3408169))) (node (node (lf 7674638256168252850312) (lf 9150539922645040398388) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341815) (lf 747672307484622856) (lf 4228341815) (lf 4228341815)) (node (lf 8523603999) (lf 82466190950422) (lf 8523603999) (lf 8523603999)) (lf 3285391)) (node (node (lf 84122774184073) (lf 1157503178955145228) (lf 84122774184073) (lf 84122774184073)) (node (lf 972891882211819656) (lf 945832893064970252) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1657395039200477232) (lf 4563812388) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 6641602564839673528336)) (node (node (lf 12215238823) (lf 88520618704916) (lf 12215238823) (lf 12215238823)) (node (lf 185823505580115) (lf 675618017215954958) (lf 185823505580115) (lf 185823505580115)) (node (lf 17114816759) (lf 115454224252970) (lf 17114816759) (lf 17114816759)) (lf 6862999526919656341528))) (node (node (node (lf 5167751181) (lf 7379508371979579588652) (lf 5167751181) (lf 5167751181)) (node (lf 105015642742935) (lf 141300532297796) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072694859) (lf 891794094777729044) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440961) (lf 111058459918410) (lf 3440961) (lf 3440961))) (node (node (lf 1243039680132513813) (lf 9372080998813587701818) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 499745) (lf 74774575661064) (lf 499745) (lf 499745)) (node (lf 729169) (lf 82467935830038) (lf 729169) (lf 729169)) (lf 3449251)) (node (node (lf 119859250970780) (lf 891789696731193356) (lf 119859250970780) (lf 119859250970780)) (node (lf 100344827939109294114947084) (lf 1107962482066276364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523800663) (lf 111057922768932) (lf 8523800663) (lf 8523800663)) (lf 7896107262643771342864)) (node (node (lf 3154485291) (lf 88520752922646) (lf 3154485291) (lf 3154485291)) (node (lf 121510330785941) (lf 7305658328797149446158) (lf 121510330785941) (lf 121510330785941)) (node (lf 3514795) (lf 1107994367903711274) (lf 3514795) (lf 3514795)) (lf 9298059816646293913624))) (node (node (node (lf 918828892453732493) (lf 9298077842039919706156) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639145) (lf 111057922768929) (lf 12416639145) (lf 12416639145)) (node (lf 14698569931) (lf 81368424202260) (lf 14698569931) (lf 14698569931)) (lf 3457353)) (node (node (lf 7822230220957885309074) (lf 9372081013107238862932) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515697) (lf 9224281838754483224584) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 945838390623371286) (lf 1777825) (lf 1777825)) (lf 3539327)) (node (node (lf 121508719730837) (lf 747686058359308302) (lf 121508719730837) (lf 121508719730837)) (node (lf 13893198023) (lf 891789699281633292) (lf 13893198023) (lf 13893198023)) (node (lf 13872528070710125068344) (lf 91264028917798) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 8043483061248158040088)) (node (node (lf 1433647) (lf 111061479538724) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 78069889384462) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277077) (lf 115454224400434) (lf 3277077) (lf 3277077)) (lf 7379481341585722294300)))) (node (node (node (node (lf 1188989885655154697) (lf 6641611579735509680158) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879653521) (lf 17247387690) (lf 11879653521) (lf 11879653521)) (node (lf 9076770979996205891734) (lf 9224263827654508593166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440927) (lf 108858899480644) (lf 3440927) (lf 3440927))) (node (node (lf 26939175854093) (lf 8043600170231632674868) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094009373) (lf 7748272096877392019464) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 7453376399873705295892) (lf 14832738461) (lf 14832738461)) (lf 3490139)) (node (node (lf 819742003801809042) (lf 141296371318792) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 14362935495) (lf 9224038646573628030988) (lf 14362935495) (lf 14362935495)) (node (lf 1639371844329504812) (lf 945847186716147748) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 6420178585559972954128)) (node (node (lf 29140078370853) (lf 725162013311025172) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948559) (lf 666610817424326670) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792889672658288700) (lf 909818391979180070) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7600833261072361553944))) (node (node (node (lf 900812294652559497) (lf 6641602578033813061672) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12349513876) (lf 10805477418) (lf 12349513876) (lf 12349513876)) (node (lf 14564384921) (lf 675621310382129172) (lf 14564384921) (lf 14564384921)) (node (lf 3522861) (lf 909835983628353606) (lf 3522861) (lf 3522861))) (node (node (lf 14161191059) (lf 9372080995515052818484) (lf 14161191059) (lf 14161191059)) (node (lf 12819325111) (lf 747672307753074696) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 909809593067274262) (lf 14967070879) (lf 14967070879)) (lf 3457393)) (node (node (lf 7969822190145161576584) (lf 76968230133772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1486237360290627659) (lf 747674508521160716) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727597867061) (lf 7248166948) (lf 68727597867061) (lf 68727597867061)) (lf 7822194185559232315408)) (node (node (lf 22542605918217) (lf 945844442366623764) (lf 22542605918217) (lf 22542605918217)) (node (lf 119861130461395) (lf 78068681310222) (lf 119861130461395) (lf 119861130461395)) (node (lf 1056893) (lf 137447141163050) (lf 1056893) (lf 1056893)) (lf 7822230218754297856024))) (node (node (node (lf 42334217805837) (lf 7896017206044386557996) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287310998) (lf 17247862852) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510733439179) (lf 1107966880112738324) (lf 121510733439179) (lf 121510733439179)) (lf 3547567)) (node (node (lf 117110136283283) (lf 9372026963314640552008) (lf 117110136283283) (lf 117110136283283)) (node (lf 401441) (lf 909801896485994504) (lf 401441) (lf 401441)) (node (lf 106390194915959185433296928) (lf 82470620184598) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3187075)) (node (node (lf 10478020867438799912972) (lf 1157540562351046668) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 990906280989769868) (lf 909804095509250060) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204444672215) (lf 115456506216484) (lf 140204444672215) (lf 140204444672215)) (lf 9372026932528314974224)) (node (node (lf 24741897609229) (lf 141297311449110) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551708308) (lf 747675611254013966) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211529) (lf 111058459639850) (lf 3211529) (lf 3211529)) (lf 9372026936926361485336))) (node (node (node (lf 3154255887) (lf 8855392013067104190508) (lf 3154255887) (lf 3154255887)) (node (lf 12416622745) (lf 115459526393938) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 81371108556820) (lf 1810525) (lf 1810525)) (lf 3260747)) (node (node (lf 30238650343447) (lf 9372026973210245202010) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105521) (lf 639588115719241740) (lf 2105521) (lf 2105521)) (node (lf 974919) (lf 7453376400973216923670) (lf 974919) (lf 974919)) (lf 6346364587667236257808)) (node (node (lf 10551960982613844549654) (lf 78069889245198) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 122609439662223) (lf 909804097791148044) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827377979451) (lf 91267250143270) (lf 69827377979451) (lf 69827377979451)) (lf 6420178589958019465240)) (node (node (lf 105015105872015) (lf 17247862820) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 78072573739022) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 909835981346619442) (lf 3211543) (lf 3211543)) (lf 7527172387765978988572))))) (node (node (node (node (node (lf 1196164) (lf 7379454321087469649950) (lf 1196164) (lf 1196164)) (node (lf 7583703087) (lf 141304022384676) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068499) (lf 909805195021025294) (lf 135804653068499) (lf 135804653068499)) (node (lf 3473689) (lf 945866977925742642) (lf 3473689) (lf 3473689))) (node (node (lf 9961593105864873607183) (lf 8855419034664868462636) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 67623924949035) (lf 630578717441228808) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 891794094777843732) (lf 6241820701) (lf 6241820701)) (lf 3162451)) (node (node (lf 1252047977422454807) (lf 17247862817) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 178125984563269) (lf 7748272099076415275020) (lf 178125984563269) (lf 178125984563269)) (node (lf 1974441) (lf 7748542320551616135190) (lf 1974441) (lf 1974441)) (lf 7822104113566684741648)) (node (node (lf 14966579343) (lf 909815644944941070) (lf 14966579343) (lf 14966579343)) (node (lf 5436465229) (lf 945832895347048460) (lf 5436465229) (lf 5436465229)) (node (lf 140204578660539) (lf 91266713419814) (lf 140204578660539) (lf 140204578660539)) (lf 7600770210677578252312))) (node (node (node (lf 110510650499205) (lf 7379508364282998194206) (lf 110510650499205) (lf 110510650499205)) (node (lf 168229171789875) (lf 108862456250410) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901719) (lf 9224281842053018107918) (lf 8120901719) (lf 8120901719)) (node (lf 3195173) (lf 111058459639876) (lf 3195173) (lf 3195173))) (node (node (lf 82209907429036952849072136) (lf 9298059832039456702516) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 6124985639985762959368) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 7748542319452104507412) (lf 8523604059) (lf 8523604059)) (lf 3440993)) (node (node (lf 13745439023113) (lf 945844441561317384) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135164195684672269221896) (lf 7453160222693544607756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114456239) (lf 108856349114404) (lf 17114456239) (lf 17114456239)) (lf 7822131135164449013776)) (node (node (lf 3154452519) (lf 747686058761961492) (lf 3154452519) (lf 3154452519)) (node (lf 16174948553) (lf 675618012249899022) (lf 16174948553) (lf 16174948553)) (node (lf 1153060609606779068) (lf 9076743931454231822374) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9150359763266782461976))) (node (node (node (lf 614415) (lf 8855355982071061905448) (lf 614415) (lf 614415)) (node (lf 65425170161715) (lf 10805084210) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564270233) (lf 7748308132271480815636) (lf 14564270233) (lf 14564270233)) (node (lf 3326259) (lf 945864781184254022) (lf 3326259) (lf 3326259))) (node (node (lf 29139004497941) (lf 9372026953419035902006) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325175) (lf 747672312719130632) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 747680004334469142) (lf 14966972575) (lf 14966972575)) (lf 3277173)) (node (node (lf 12550643859) (lf 88520081621004) (lf 12550643859) (lf 12550643859)) (node (lf 14631420107) (lf 9224119711366920847372) (lf 14631420107) (lf 14631420107)) (node (lf 1675407238955171892) (lf 7785185316) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7379481334988652527632)) (node (node (lf 11879653543) (lf 141297177231380) (lf 11879653543) (lf 11879653543)) (node (lf 1744981) (lf 78072573624334) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 7785185322) (lf 2105593) (lf 2105593)) (lf 9371765728147973521432))) (node (node (node (lf 112711552868493) (lf 9371765739143089799212) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 909835985037639750) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066955) (lf 7453232284685629177876) (lf 122610245066955) (lf 122610245066955)) (lf 3293509)) (node (node (lf 117108257235077) (lf 9372062994310682837068) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564849) (lf 7453376393276635529224) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 891795194289471510) (lf 1826977) (lf 1826977)) (lf 3506557)) (node (node (lf 10537312397) (lf 1157560353560641548) (lf 10537312397) (lf 10537312397)) (node (lf 12322848423588720590862) (lf 945832893065232396) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654621749430) (lf 891803990382428198) (lf 139654621749430) (lf 139654621749430)) (lf 6420169582758764707864)) (node (node (lf 90673421238059478307602444) (lf 3355738145) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 65426915254355) (lf 891790796242894862) (lf 65426915254355) (lf 65426915254355)) (node (lf 3408145) (lf 1108000964973576234) (lf 3408145) (lf 3408145)) (lf 7379409283991684235292)))) (node (node (node (node (lf 81373256810629) (lf 6641602572536254922782) (lf 81373256810629) (lf 81373256810629)) (node (lf 7583703081) (lf 91270270189606) (lf 7583703081) (lf 7583703081)) (node (lf 135804116164759) (lf 1107963581578117134) (lf 135804116164759) (lf 135804116164759)) (node (lf 3391773) (lf 115455969345586) (lf 3391773) (lf 3391773))) (node (node (lf 113811198828687) (lf 9372062976718496792620) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451705696443) (lf 5460875831733246869512) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853197) (lf 81371645493268) (lf 14832853197) (lf 14832853197)) (lf 3342675)) (node (node (lf 100615582834835) (lf 725160912994074632) (lf 100615582834835) (lf 100615582834835)) (node (lf 47834058006599) (lf 6124985642184786214924) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081577) (lf 9224281846451064619030) (lf 16712081577) (lf 16712081577)) (lf 6198808649475800924176)) (node (node (lf 270365) (lf 78072573599758) (lf 270365) (lf 270365)) (node (lf 7583965261) (lf 6124985643284297842702) (lf 7583965261) (lf 7583965261)) (node (lf 1144052860663316666) (lf 7453376409769309945894) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8855148807692109463576))) (node (node (node (lf 110511187435657) (lf 7379517371482252951582) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412517) (lf 111059332055082) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 9224317870850037137422) (lf 5973385241) (lf 5973385241)) (node (lf 3326245) (lf 115456506216516) (lf 3326245) (lf 3326245))) (node (node (lf 97316510998665) (lf 8043708256622689763380) (lf 97316510998665) (lf 97316510998665)) (node (lf 12684992669) (lf 675614713715015688) (lf 12684992669) (lf 12684992669)) (node (lf 6376054815) (lf 9224281845351552991252) (lf 6376054815) (lf 6376054815)) (lf 3539297)) (node (node (lf 84628054252200188107210772) (lf 1157560353292206088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14564270279) (lf 76970377641996) (lf 14564270279) (lf 14564270279)) (node (lf 139654084542638) (lf 7784972324) (lf 139654084542638) (lf 139654084542638)) (lf 9297870661063897497616)) (node (node (lf 100067236446375) (lf 141297176625172) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033618231379) (lf 7453160223793056235534) (lf 50033618231379) (lf 50033618231379)) (node (lf 115457138711704186634616894) (lf 4563812394) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7527055291976643887128))) (node (node (node (lf 5167521805) (lf 7600842279266732589100) (lf 5167521805) (lf 5167521805)) (node (lf 93696104730989123407757334) (lf 141303753916466) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978131) (lf 81366679322644) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522875) (lf 945866979670638666) (lf 3522875) (lf 3522875))) (node (node (lf 1243022086335823893) (lf 9298077849736501100602) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 516153) (lf 891787497708011528) (lf 516153) (lf 516153)) (node (lf 761945) (lf 747680009300525078) (lf 761945) (lf 761945)) (lf 3375481)) (node (node (lf 14698143891) (lf 88520081833996) (lf 14698143891) (lf 14698143891)) (node (lf 59928551710733) (lf 909804095509184524) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147479) (lf 108858899480612) (lf 8121147479) (lf 8121147479)) (lf 9371765723749927010320)) (node (node (lf 11879653513) (lf 82466190925846) (lf 11879653513) (lf 11879653513)) (node (lf 64327672045589) (lf 747675606287958030) (lf 64327672045589) (lf 64327672045589)) (node (lf 3416479) (lf 945864778902454314) (lf 3416479) (lf 3416479)) (lf 7527172385566955733016))) (node (node (node (lf 112711552966797) (lf 8855337969871575646252) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 1157560357452955718) (lf 8120639529) (lf 8120639529)) (node (lf 14967070923) (lf 9076545763175022510100) (lf 14967070923) (lf 14967070923)) (lf 3260743)) (node (node (lf 117110136283269) (lf 9298140914424935563348) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548465) (lf 7748542312855034740744) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 82471157121046) (lf 1810593) (lf 1810593)) (lf 3441023)) (node (node (lf 14832345229) (lf 725162012908371982) (lf 14832345229) (lf 14832345229)) (node (lf 114912858267791) (lf 1125976880844406796) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440393785) (lf 91267250077734) (lf 66528440393785) (lf 66528440393785)) (lf 7526974227183351070744)) (node (node (lf 103365905588364) (lf 108856349065249) (lf 103365905588364) (lf 103365905588364)) (node (lf 47834326425623) (lf 78073110544398) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522833) (lf 135247850012714) (lf 3522833) (lf 3522833)) (lf 9371657643955939688476)))) (node (node (node (node (lf 40134926016521) (lf 7822194193255813709854) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702673) (lf 141298385190950) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 891790798793261070) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522845) (lf 137447141638194) (lf 3522845) (lf 3522845))) (node (node (lf 113261375897743) (lf 7379517383576880857140) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107771) (lf 639585918440816648) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 81371645640724) (lf 16980353237) (lf 16980353237)) (lf 3391835)) (node (node (lf 100615985488019) (lf 74769609531400) (lf 100615985488019) (lf 100615985488019)) (node (lf 118211393167559) (lf 7453151215494289850380) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 91264028819492) (lf 68727060930605) (lf 68727060930605)) (lf 9150287701274697891856)) (node (node (lf 1319069) (lf 141296774578190) (lf 1319069) (lf 1319069)) (node (lf 7583965201) (lf 7305577264003856629774) (lf 7583965201) (lf 7583965201)) (node (lf 68727732084845) (lf 9224263840848648126502) (lf 68727732084845) (lf 68727732084845)) (lf 6641602569237720039448))) (node (node (node (lf 900803498022609028) (lf 7896107270340352737310) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103366442524820) (lf 141301337702442) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564384981) (lf 1107963581578510350) (lf 14564384981) (lf 14564384981)) (node (lf 3424553) (lf 135247849947204) (lf 3424553) (lf 3424553))) (node (node (lf 7674638256168252833928) (lf 9298113875234985246772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341807) (lf 74769609555976) (lf 4228341807) (lf 4228341807)) (node (lf 14967070935) (lf 82466727821334) (lf 14967070935) (lf 14967070935)) (lf 3375473)) (node (node (lf 6789122479188201341064) (lf 725160913262510092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1663051) (lf 76973598867468) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188794928) (lf 108856349179940) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6862963493724590800912)) (node (node (lf 1384489) (lf 909808493555621908) (lf 1384489) (lf 1384489)) (node (lf 185823505596499) (lf 9076473702282449567758) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445881521099733975230) (lf 7248166954) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 7379508360984463310872))) (node (node (node (lf 24740957921293) (lf 7527082324569524437036) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322663) (lf 111061479538756) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625001034) (lf 909808493555646484) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3473729) (lf 9224480033421971603530) (lf 3473729) (lf 3473729))) (node (node (lf 86321931657363) (lf 8855355999663247949896) (lf 86321931657363) (lf 86321931657363)) (node (lf 466993) (lf 1107960283043020808) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 891795194289405974) (lf 1056857) (lf 1056857)) (lf 3473785)) (node (node (lf 119859250954386) (lf 891801246301208588) (lf 119859250954386) (lf 119859250954386)) (node (lf 114912724082829) (lf 1125976880844193804) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 111058459639844) (lf 8523800631) (lf 8523800631)) (lf 9371846788543219826704)) (node (node (lf 3959791659) (lf 909809593067249686) (lf 3959791659) (lf 3959791659)) (node (lf 120960776315090) (lf 7453232281387094294542) (lf 120960776315090) (lf 120960776315090)) (node (lf 3547567) (lf 1126008766681628714) (lf 3547567) (lf 3547567)) (lf 8855355973274968883224))) (node (node (node (lf 918828892453707908) (lf 9371864818334892130348) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639129) (lf 115455969345569) (lf 12416639129) (lf 12416639129)) (node (lf 16846119123) (lf 891794094777778196) (lf 16846119123) (lf 16846119123)) (lf 3490121)) (node (node (lf 7822230220957683957892) (lf 9372026971011221946454) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515681) (lf 945830696323792904) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 82470620397590) (lf 2105553) (lf 2105553)) (lf 5756068777307456864272)) (node (node (lf 8117414157133615890572) (lf 78068144414734) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113813078204559) (lf 891789699818504204) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315055288) (lf 891803990382493734) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9371648634557661675544)) (node (node (lf 25841409253391) (lf 115454224138273) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151174) (lf 891790796242960398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293461) (lf 7248314418) (lf 3293461) (lf 3293461)) (lf 7379508363183486566428)))) (node (node (node (node (lf 1188989886728896521) (lf 7379481342685233922078) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686353) (lf 4563746849) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 7748542316153569624078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3473695) (lf 108859436351556) (lf 3473695) (lf 3473695))) (node (node (lf 26939175854089) (lf 9150404814656219037748) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107741) (lf 639585921125171208) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 7748524305053594992660) (lf 16980353181) (lf 16980353181)) (lf 3539291)) (node (node (lf 963857191877664914) (lf 88519813251080) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 14362984647) (lf 675616912335618060) (lf 14362984647) (lf 14362984647)) (node (lf 1639378441399271468) (lf 91267250044964) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 6641539514444890226704)) (node (node (lf 160531650773029) (lf 1157507577538592788) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448465) (lf 666610817961197582) (lf 14027448465) (lf 14027448465)) (node (lf 114852675792889672121417788) (lf 9076707902657212792870) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7822194189957278826520))) (node (node (node (lf 122893) (lf 7379508369780556333096) (lf 122893) (lf 122893)) (node (lf 12617949332) (lf 17247928362) (lf 12617949332) (lf 12617949332)) (node (lf 14564368585) (lf 675621310784782356) (lf 14564368585) (lf 14564368585)) (node (lf 3162419) (lf 909835984165224518) (lf 3162419) (lf 3162419))) (node (node (lf 1237139) (lf 9371846809433940754486) (lf 1237139) (lf 1237139)) (node (lf 12819325103) (lf 747672309497905160) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 945838390623109142) (lf 14967038159) (lf 14967038159)) (lf 3482023)) (node (node (lf 7969822190145161560200) (lf 88520081571852) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 120410416455883) (lf 7453232280287582666764) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528305913909) (lf 135247849472036) (lf 66528305913909) (lf 66528305913909)) (lf 7895981161854204739600)) (node (node (lf 89462576903014139050622984) (lf 945837294265974804) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 981902380739747986) (lf 78069889269774) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1056889) (lf 108856349327402) (lf 1056889) (lf 1056889)) (lf 8043591147639215128600))) (node (node (node (lf 86321394720901) (lf 8043591158634331406380) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107986675685179542) (lf 7785185313) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139091) (lf 747678904822841364) (lf 138003542139091) (lf 138003542139091)) (lf 3178821)) (node (node (lf 86321931657349) (lf 9372081006510169096264) (lf 86321931657349) (lf 86321931657349)) (node (lf 1056817) (lf 945830694041829384) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 82471157055510) (lf 1827037) (lf 1827037)) (lf 3219847)) (node (node (lf 10478164982626875768844) (lf 76973061971980) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 990906280989769868) (lf 945832893065084940) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140204444672183) (lf 1126015363751493668) (lf 140204444672183) (lf 140204444672183)) (lf 9372080975723843518480)) (node (node (lf 59926403964965) (lf 1157560354231730198) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960574963860) (lf 9076545759876487626766) (lf 120960574963860) (lf 120960574963860)) (node (lf 3260681) (lf 1107996566926999594) (lf 3260681) (lf 3260681)) (lf 9372080980121890029592))) (node (node (node (lf 25840603766799) (lf 8043744281021662281772) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 17247928428) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 81371645427732) (lf 6241869909) (lf 6241869909)) (lf 3342667)) (node (node (lf 47830836387863) (lf 9372081016405773746266) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105505) (lf 639588116256112652) (lf 2105505) (lf 2105505)) (node (lf 974887) (lf 7748524306153106620438) (lf 974887) (lf 974887)) (lf 6420151563962208682000)) (node (node (lf 10551960982613844549646) (lf 88520216051726) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 13893165199) (lf 909804098328018956) (lf 13893165199) (lf 13893165199)) (node (lf 68727731871803) (lf 1125991174495420454) (lf 68727731871803) (lf 68727731871803)) (lf 6641539518842936737816)) (node (node (lf 12819226791) (lf 17247928356) (lf 12819226791) (lf 12819226791)) (node (lf 135804250415315) (lf 78073110609934) (lf 135804250415315) (lf 135804250415315)) (node (lf 3277079) (lf 945864778902454322) (lf 3277079) (lf 3277079)) (lf 9372026939125384740892))))) (node (node (node (node (node (lf 9463472261) (lf 7600815249972386922526) (lf 9463472261) (lf 9463472261)) (node (lf 3288703017) (lf 91262283989025) (lf 3288703017) (lf 3288703017)) (node (lf 122609976631447) (lf 945833992576860174) (lf 122609976631447) (lf 122609976631447)) (node (lf 3490073) (lf 111057922768946) (lf 3490073) (lf 3490073))) (node (node (lf 96217938927759) (lf 9150666019036560490540) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751533025091626) (lf 630578719186059272) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241755165) (lf 909808493555761172) (lf 6241755165) (lf 6241755165)) (lf 3195219)) (node (node (lf 1252047979033067543) (lf 725156514947497992) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 178126521434181) (lf 639588120148426764) (lf 178126521434181) (lf 178126521434181)) (node (lf 2040009) (lf 909809595349286934) (lf 2040009) (lf 2040009)) (lf 8043465042451602014224)) (node (node (lf 8191210140627843072142) (lf 1157536164438687758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436465225) (lf 76973599457292) (lf 5436465225) (lf 5436465225)) (node (lf 139654890217690) (lf 91267250290726) (lf 139654890217690) (lf 139654890217690)) (lf 7822131139562495524888))) (node (node (node (lf 92919001325701) (lf 7600869293167915466782) (lf 92919001325701) (lf 92919001325701)) (node (lf 168229171806259) (lf 141300532297770) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973401625) (lf 945833994321805326) (lf 5973401625) (lf 5973401625)) (node (lf 3227941) (lf 1107996566926999620) (lf 3227941) (lf 3227941))) (node (node (lf 82209907429036952849055752) (lf 7822338320538517733428) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 666607514460258312) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 909808495837659156) (lf 6376087583) (lf 6376087583)) (lf 3473761)) (node (node (lf 31337759301653) (lf 1157540562082611208) (lf 31337759301653) (lf 31337759301653)) (node (lf 12101460473106039095304) (lf 747674506507878412) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17047617742) (lf 111055640805412) (lf 17047617742) (lf 17047617742)) (lf 7895918111459421437968)) (node (node (lf 3691323431) (lf 1157516373631746068) (lf 3691323431) (lf 3691323431)) (node (lf 14027399313) (lf 675618012786769934) (lf 14027399313) (lf 14027399313)) (node (lf 140754468700348) (lf 9224317884044176670758) (lf 140754468700348) (lf 140754468700348)) (lf 9297933715856727310360))) (node (node (node (lf 614443) (lf 9298077839840896450600) (lf 614443) (lf 614443)) (node (lf 30239992635415) (lf 111055640870945) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711884953) (lf 675621315213967380) (lf 16711884953) (lf 16711884953)) (node (lf 3522871) (lf 9224317901636362715206) (lf 3522871) (lf 3522871))) (node (node (lf 46731190542357) (lf 9372062982216054931510) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226783) (lf 9224119709167897591816) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 747680006079299606) (lf 17114587295) (lf 17114587295)) (lf 3309941)) (node (node (lf 14698127507) (lf 141296639754252) (lf 14698127507) (lf 14698127507)) (node (lf 1679437) (lf 76969169731596) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 135247849619492) (lf 2023543) (lf 2023543)) (lf 7379508356586416799760)) (node (node (lf 101716168335497) (lf 1157560354097512468) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158341) (lf 78073110495246) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105585) (lf 135247849619498) (lf 2105585) (lf 2105585)) (lf 7379535382582227583000))) (node (node (node (lf 95118293049477) (lf 7379535393577343860780) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639449) (lf 1157536168196784198) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356819) (lf 7748380189865518874644) (lf 138003676356819) (lf 138003676356819)) (lf 3342661)) (node (node (lf 117110136316053) (lf 9372081008709192351820) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564833) (lf 891787500258377736) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 909809593067388950) (lf 1810649) (lf 1810649)) (lf 3359103)) (node (node (lf 12684861589) (lf 1157562552583929868) (lf 12684861589) (lf 12684861589)) (node (lf 114912858300615) (lf 76973062258700) (lf 114912858300615) (lf 114912858300615)) (node (lf 136356019486902) (lf 909818389160345638) (lf 136356019486902) (lf 136356019486902)) (lf 6641530511643681980440)) (node (node (lf 103365905588364) (lf 4563697697) (lf 103365905588364) (lf 103365905588364)) (node (lf 48934106587159) (lf 909805195020812302) (lf 48934106587159) (lf 48934106587159)) (node (lf 3440913) (lf 1126015363751493674) (lf 3440913) (lf 3440913)) (lf 7600770212876601507868)))) (node (node (node (node (lf 1122313) (lf 7379472335485979164702) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 909818394999078950) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 1125977980356034574) (lf 135804653068487) (lf 135804653068487)) (node (lf 3440925) (lf 115456506216498) (lf 3440925) (lf 3440925))) (node (node (lf 95668115996815) (lf 9372080991117006307372) (lf 95668115996815) (lf 95668115996815)) (node (lf 1548349) (lf 639585916293333000) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 891794094777991188) (lf 16980353243) (lf 16980353243)) (lf 3359063)) (node (node (lf 100615985504407) (lf 1157506477221642248) (lf 100615985504407) (lf 100615985504407)) (node (lf 5302198343) (lf 666609713483513868) (lf 5302198343) (lf 5302198343)) (node (lf 16174882985) (lf 945838392368316438) (lf 16174882985) (lf 16174882985)) (lf 6420169578360718196752)) (node (node (lf 270361) (lf 88520216379406) (lf 270361) (lf 270361)) (node (lf 5436448785) (lf 666610812995141646) (lf 5436448785) (lf 5436448785)) (node (lf 138555311210682) (lf 7748524314949199642662) (lf 138555311210682) (lf 138555311210682)) (lf 9297870665461944008728))) (node (node (node (lf 110512261177481) (lf 7379535385880762466334) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412501) (lf 141300800765994) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901705) (lf 78073111085070) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 1108000964973576260) (lf 3162407) (lf 3162407))) (node (node (lf 6493974569610265067656) (lf 7896161325630509187124) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091053) (lf 675614714251886600) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 945837293393559572) (lf 8523604047) (lf 8523604047)) (lf 3244397)) (node (node (lf 84628054252200188107210760) (lf 639588115115261964) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 119310502125705) (lf 891789696731217932) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657395039200706608) (lf 135247849406500) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 6346436645261274316816)) (node (node (lf 11678318759) (lf 141297176690708) (lf 11678318759) (lf 11678318759)) (node (lf 1522266157846528083) (lf 7748308128972945932302) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 14093889002893577273406) (lf 108856349179946) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7822203197156533583896))) (node (node (node (lf 3020136461) (lf 6715425585324827770924) (lf 3020136461) (lf 3020136461)) (node (lf 101717107859607) (lf 108856349327393) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626341195859) (lf 81367216193556) (lf 67626341195859) (lf 67626341195859)) (node (lf 3350935) (lf 945866980207509578) (lf 3350935) (lf 3350935))) (node (node (lf 1243039678521868309) (lf 9298113878533520130106) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 516129) (lf 909801896485928968) (lf 516129) (lf 516129)) (node (lf 761937) (lf 9224119716864478986262) (lf 761937) (lf 761937)) (lf 3408249)) (node (node (lf 102265185861778) (lf 76974471544844) (lf 102265185861778) (lf 102265185861778)) (node (lf 59929625468997) (lf 945832893065019404) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147447) (lf 108859436351524) (lf 8121147447) (lf 8121147447)) (lf 7527172381168909221904)) (node (node (lf 828759099802173576) (lf 88520752775190) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 64327135043605) (lf 747675606824828942) (lf 64327135043605) (lf 64327135043605)) (node (lf 3449251) (lf 108858899480618) (lf 3449251) (lf 3449251)) (lf 7822320290746845429784))) (node (node (node (lf 774704907479523460) (lf 9150485875051465343020) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120639513) (lf 945866977925742625) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 9224119715764967358484) (lf 16846151899) (lf 16846151899)) (lf 3408201)) (node (node (lf 6641530511650192507012) (lf 9298239993616737894484) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548449) (lf 909801899304763400) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 891795194289618966) (lf 1777873) (lf 1777873)) (lf 3473791)) (node (node (lf 14832607389) (lf 88520215789582) (lf 14832607389) (lf 14832607389)) (node (lf 14027448463) (lf 7453376395475658784780) (lf 14027448463) (lf 14027448463)) (node (lf 113643749955258445950812216) (lf 1107976775717437478) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7600761203478323494936)) (node (node (lf 12617883788) (lf 141300532297764) (lf 12617883788) (lf 12617883788)) (node (lf 65426781003799) (lf 1107963581577904142) (lf 65426781003799) (lf 65426781003799)) (node (lf 3178773) (lf 108856349327410) (lf 3178773) (lf 3178773)) (lf 7379454319987958022172)))) (node (node (node (node (lf 40134926082057) (lf 7895981169550786134046) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686383) (lf 3355787297) (lf 16174686383) (lf 16174686383)) (node (lf 8191327264458147414166) (lf 891790799330131982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3359007) (lf 909835981346619460) (lf 3359007) (lf 3359007))) (node (node (lf 1187857) (lf 7527091336166825705524) (lf 1187857) (lf 1187857)) (node (lf 4094074909) (lf 7305550239107557474312) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1107966880113000468) (lf 14832803997) (lf 14832803997)) (lf 3440987)) (node (node (lf 118208171532435) (lf 88519813185544) (lf 118208171532435) (lf 118208171532435)) (node (lf 117661570236615) (lf 7748299120674179547148) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129722466349) (lf 891803990382395428) (lf 62129722466349) (lf 62129722466349)) (lf 6198817656675055681552)) (node (node (lf 1319065) (lf 1107974028549603342) (lf 1319065) (lf 1319065)) (node (lf 14027448525) (lf 7453151216593801478158) (lf 14027448525) (lf 14027448525)) (node (lf 68727329366109) (lf 7748542329347709157414) (lf 68727329366109) (lf 68727329366109)) (lf 7379472332187444281368))) (node (node (node (lf 900812294115631236) (lf 9372026940224896368670) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12617973941) (lf 17247862826) (lf 12617973941) (lf 12617973941)) (node (lf 14564384969) (lf 1125977980356427790) (lf 14564384969) (lf 14564384969)) (node (lf 3506473) (lf 135247850012740) (lf 3506473) (lf 3506473))) (node (node (lf 10134659219) (lf 9298122882434240004148) (lf 10134659219) (lf 10134659219)) (node (lf 4228341791) (lf 74771354386440) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 82467935780886) (lf 14967070927) (lf 14967070927)) (lf 3408241)) (node (node (lf 7969714099905612644488) (lf 666609719321985036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 50033081294923) (lf 747674506776330252) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974481) (lf 111055640870948) (lf 1974481) (lf 1974481)) (lf 7379472327789397770256)) (node (node (lf 26940786663461) (lf 909815645347594260) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410953392339) (lf 747675606019506190) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105473) (lf 7785037866) (lf 2105473) (lf 2105473)) (lf 7527082313574408159256))) (node (node (node (lf 42333143965709) (lf 7600869300864496861228) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968320663) (lf 115454224400417) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844770185298) (lf 945837291111481364) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3506497) (lf 115456506429522) (lf 3506497) (lf 3506497))) (node (node (lf 117108257235091) (lf 9298077857433082495048) (lf 117108257235091) (lf 117108257235091)) (node (lf 466977) (lf 1125974681820938248) (lf 466977) (lf 466977)) (node (lf 729121) (lf 909809593067323414) (lf 729121) (lf 729121)) (lf 3506553)) (node (node (lf 119859250970770) (lf 909815644810723340) (lf 119859250970770) (lf 119859250970770)) (node (lf 121509793849485) (lf 76970377756684) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826975031351) (lf 1107996566926999588) (lf 69826975031351) (lf 69826975031351)) (lf 8855355968876922372112)) (node (node (lf 3959808043) (lf 945844442500841494) (lf 3959808043) (lf 3959808043)) (node (lf 990910679573217428) (lf 7748380186566983991310) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3383707) (lf 945866977925742634) (lf 3383707) (lf 3383707)) (lf 9298077831044803428376))) (node (node (node (lf 1171471) (lf 8043708252224643252268) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 141301337915474) (lf 16711622839) (lf 16711622839)) (node (lf 16846119115) (lf 909808493555695636) (lf 16846119115) (lf 16846119115)) (lf 3539273)) (node (node (lf 7822230220957885309060) (lf 9298276023513268551766) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2105529) (lf 5460875833932270125068) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 82471157268502) (lf 1712289) (lf 1712289)) (lf 5829855753602429288464)) (node (node (lf 1302559) (lf 88520215838734) (lf 1302559) (lf 1302559)) (node (lf 13893197967) (lf 9224263826554996965388) (lf 13893197967) (lf 13893197967)) (node (lf 2056315) (lf 909818389160411174) (lf 2056315) (lf 2056315)) (lf 6198817661073102192664)) (node (node (lf 97318524477583) (lf 115459526115364) (lf 97318524477583) (lf 97318524477583)) (node (lf 103366625961301253300994070) (lf 909805195020877838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3326229) (lf 7785185330) (lf 3326229) (lf 3326229)) (lf 7379517370382741323804)))) (node (node (node (node (lf 1188989886728962057) (lf 7527055295275178770462) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 10805084202) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 909805197302775822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490079) (lf 1107994367903711300) (lf 3490079) (lf 3490079))) (node (node (lf 26939175837705) (lf 9371765743541136310324) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107381) (lf 639585921662042120) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 891794097328144404) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 963870386017198226) (lf 88519813398536) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1646665) (lf 675616912738271244) (lf 1646665) (lf 1646665)) (node (lf 17114734799) (lf 1125991174495322148) (lf 17114734799) (lf 17114734799)) (lf 6862900443329807499280)) (node (node (lf 160532187643941) (lf 81366276644884) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027432137) (lf 9076464695083194810382) (lf 14027432137) (lf 14027432137)) (node (lf 114852675792886373586534460) (lf 9224281855247157641254) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7895981166252251250712))) (node (node (node (lf 352269) (lf 7822230227550390878248) (lf 352269) (lf 352269)) (node (lf 103366442524820) (lf 135247849406497) (lf 103366442524820) (lf 103366442524820)) (node (lf 16711885013) (lf 675621311321653268) (lf 16711885013) (lf 16711885013)) (node (lf 3195187) (lf 9076707920249398837318) (lf 3195187) (lf 3195187))) (node (node (lf 14161207443) (lf 9371864823832450269238) (lf 14161207443) (lf 14161207443)) (node (lf 12819325087) (lf 7453232278088559411208) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 82470620135446) (lf 17114587351) (lf 17114587351)) (lf 3506545)) (node (node (lf 10671595667) (lf 141296639705100) (lf 10671595667) (lf 10671595667)) (node (lf 119860593524939) (lf 7748380185467472363532) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727329169461) (lf 108856349327396) (lf 68727329169461) (lf 68727329169461)) (lf 8043555114444149587984)) (node (node (lf 10920724719606218145800) (lf 141297177165844) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117661972979858) (lf 891790796242845710) (lf 117661972979858) (lf 117661972979858)) (node (lf 1056881) (lf 111055641018410) (lf 1056881) (lf 1056881)) (lf 8855247886883911794712))) (node (node (node (lf 112709673787525) (lf 8855247897879028072492) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651826838) (lf 17247928388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853203) (lf 747678905359712276) (lf 14832853203) (lf 14832853203)) (lf 3195205)) (node (node (lf 99516339658901) (lf 9298113888429124780108) (lf 99516339658901) (lf 99516339658901)) (node (lf 96718788214909369626001440) (lf 909801896486141960) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1107967979624415254) (lf 1827033) (lf 1827033)) (lf 3375485)) (node (node (lf 10478164998020239958036) (lf 141296640294924) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 120960239378572) (lf 76973598982156) (lf 120960239378572) (lf 120960239378572)) (node (lf 136905775308983) (lf 1126035154961088548) (lf 136905775308983) (lf 136905775308983)) (lf 5829873772398985314328)) (node (node (lf 59926403964941) (lf 2818867233) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960776315028) (lf 9224119712466432475150) (lf 120960776315028) (lf 120960776315028)) (node (lf 3326217) (lf 1126010965704917034) (lf 3326217) (lf 3326217)) (lf 6198817663272125448220))) (node (node (node (lf 43432789811215) (lf 8855401020266358947884) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 141303753916524) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 1107966880112787476) (lf 6241869901) (lf 6241869901)) (lf 3457357)) (node (node (lf 47832447000599) (lf 9372063014101892137072) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445588753034933305504) (lf 639588117464072204) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 581671) (lf 891795196839772182) (lf 581671) (lf 581671)) (lf 6641512492847125954576)) (node (node (lf 86441664369572614550765582) (lf 141296774184974) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14966972559) (lf 9076707888363561631756) (lf 14966972559) (lf 14966972559)) (node (lf 69827243499579) (lf 891803990382641190) (lf 69827243499579) (lf 69827243499579)) (lf 6862900447727854010392)) (node (node (lf 11745419407) (lf 141303753916452) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 1107963581577969678) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326231) (lf 108858899480626) (lf 3326231) (lf 3326231)) (lf 9372080982320913285148))))) (node (node (node (node (node (lf 10000343173) (lf 7895963155152276619294) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 91270269976614) (lf 7583703085) (lf 7583703085)) (node (lf 135804116164807) (lf 78072573886478) (lf 135804116164807) (lf 135804116164807)) (node (lf 3522841) (lf 111058459639858) (lf 3522841) (lf 3522841))) (node (node (lf 113810124972175) (lf 9372026947921477763116) (lf 113810124972175) (lf 113810124972175)) (node (lf 16845873339) (lf 7453115184498247565320) (lf 16845873339) (lf 16845873339)) (node (lf 8389369885) (lf 945837291111596052) (lf 8389369885) (lf 8389369885)) (lf 3277139)) (node (node (lf 1252047979033116695) (lf 725157614459142152) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 178126521466949) (lf 639588120685297676) (lf 178126521466949) (lf 178126521466949)) (node (lf 2039977) (lf 909809595886157846) (lf 2039977) (lf 2039977)) (lf 9297843639466133225488)) (node (node (lf 1318945) (lf 945844441963970574) (lf 1318945) (lf 1318945)) (node (lf 5436465169) (lf 5534689832924518449166) (lf 5436465169) (lf 5436465169)) (node (lf 139654890217658) (lf 1107976775717650470) (lf 139654890217658) (lf 139654890217658)) (lf 7895918115857467949080))) (node (node (node (lf 110511187370117) (lf 7822230222052832739358) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 111055640805409) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 945833994858676238) (lf 5973385289) (lf 5973385289)) (node (lf 3260709) (lf 1126010965704917060) (lf 3260709) (lf 3260709))) (node (node (lf 79724190736521) (lf 9371864822732938641460) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 7453151213295266594824) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 909808496374530068) (lf 6376054863) (lf 6376054863)) (lf 3490145)) (node (node (lf 48929945329673) (lf 141296371859464) (lf 48929945329673) (lf 48929945329673)) (node (lf 12101460473106039078920) (lf 76968632811532) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17047617710) (lf 115454224187428) (lf 17047617710) (lf 17047617710)) (lf 8043492064049366286352)) (node (node (lf 1324087980348211239) (lf 81366679298068) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16174948497) (lf 675618013994729486) (lf 16174948497) (lf 16174948497)) (node (lf 2089087) (lf 91267250618406) (lf 2089087) (lf 2089087)) (lf 6641611576436974796824))) (node (node (node (lf 1155085) (lf 9372080988917983051816) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 115459526115378) (lf 65424633258023) (lf 65424633258023)) (node (lf 9150562459341049888920) (lf 675621315750838292) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3359035) (lf 108859436662854) (lf 3359035) (lf 3359035))) (node (node (lf 46732801155093) (lf 9372080996614564446262) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325151) (lf 74770146476040) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 7305658333195195957270) (lf 778333) (lf 778333)) (lf 3342709)) (node (node (lf 14698373277) (lf 88520081686540) (lf 14698373277) (lf 14698373277)) (node (lf 59928551710789) (lf 76970377691148) (lf 59928551710789) (lf 59928551710789)) (node (lf 69827109511255) (lf 909835981346619428) (lf 69827109511255) (lf 69827109511255)) (lf 7822230214356251344912)) (node (node (lf 12416524455) (lf 88520752660502) (lf 12416524455) (lf 12416524455)) (node (lf 46734814781461) (lf 1107963581577854990) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 137447141310506) (lf 3318163) (lf 3318163)) (lf 7527109335172172431384))) (node (node (node (lf 112710479093893) (lf 7896107278036934131756) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 141300532609094) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 747678909252026388) (lf 14967070931) (lf 14967070931)) (lf 3162439)) (node (node (lf 117108525670533) (lf 9372081009808703979598) (lf 117108525670533) (lf 117108525670533)) (node (lf 2105535) (lf 891787500795248648) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 945838390623223830) (lf 1810641) (lf 1810641)) (lf 3383707)) (node (node (lf 14832345237) (lf 725160913396727822) (lf 14832345237) (lf 14832345237)) (node (lf 14027448523) (lf 76973599129612) (lf 14027448523) (lf 14027448523)) (node (lf 1144050661371592886) (lf 945847186716180518) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6862891440528599253016)) (node (node (lf 12617908397) (lf 10805084196) (lf 12617908397) (lf 12617908397)) (node (lf 52232641470535) (lf 945833992576647182) (lf 52232641470535) (lf 52232641470535)) (node (lf 3457297) (lf 7785513002) (lf 3457297) (lf 3457297)) (lf 7895918118056491204636)))) (node (node (node (node (lf 22541666230281) (lf 7527046288075924013086) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702701) (lf 1157536166049300518) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 7453376396575170412558) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473693) (lf 1126015363751493682) (lf 3473693) (lf 3473693))) (node (node (lf 113260302041231) (lf 7379508373079091216430) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124077) (lf 639585916695986184) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 909808493555908628) (lf 14832853149) (lf 14832853149)) (lf 3424599)) (node (node (lf 118208171548823) (lf 1157507576733286408) (lf 118208171548823) (lf 118208171548823)) (node (lf 5839069255) (lf 666609714020384780) (lf 5839069255) (lf 5839069255)) (node (lf 136355549610152) (lf 945838392905187350) (lf 136355549610152) (lf 136355549610152)) (lf 6862891436130552741904)) (node (node (lf 270353) (lf 78073983500302) (lf 270353) (lf 270353)) (node (lf 7583965257) (lf 666610813532012558) (lf 7583965257) (lf 7583965257)) (node (lf 139654822838458) (lf 891803992932794406) (lf 139654822838458) (lf 139654822838458)) (lf 7379454317788934766616))) (node (node (node (lf 110512261243017) (lf 7527109338470707314718) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864357) (lf 115454224187425) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973286937) (lf 1107963581578444814) (lf 5973286937) (lf 5973286937)) (node (lf 3309863) (lf 1126015363751493700) (lf 3309863) (lf 3309863))) (node (node (lf 7674638256168252850316) (lf 8855392017465150701620) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 675614715459846152) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 81371645968404) (lf 6375989279) (lf 6375989279)) (lf 3309933)) (node (node (lf 84628054252200188107194376) (lf 725157614727577612) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 13490512009) (lf 909804095509135372) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132188794928) (lf 137447141097508) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7379454313390888255504)) (node (node (lf 12215189671) (lf 81368424128532) (lf 12215189671) (lf 12215189671)) (node (lf 185823237144659) (lf 675618016679084046) (lf 185823237144659) (lf 185823237144659)) (node (lf 14093889002893308837950) (lf 111055640870954) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 6715425574329711493144))) (node (node (node (lf 5167620109) (lf 6862999537914772619308) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669479) (lf 108862456250436) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626341195851) (lf 81368424153108) (lf 67626341195851) (lf 67626341195851)) (node (lf 3375425) (lf 9076743951245441122378) (lf 3375425) (lf 3375425))) (node (node (lf 1243039680132481045) (lf 9372026955618059157562) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 499769) (lf 945830694041763848) (lf 499769) (lf 499769)) (node (lf 761889) (lf 82466727870486) (lf 761889) (lf 761889)) (lf 3424633)) (node (node (lf 119857371906194) (lf 141296639967244) (lf 119857371906194) (lf 119857371906194)) (node (lf 59928551661581) (lf 76973598916620) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528440148023) (lf 945866977925742628) (lf 66528440148023) (lf 66528440148023)) (lf 7822320286348798918672)) (node (node (lf 32438747504683) (lf 82467935756310) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307530389) (lf 747675608032788494) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 108859436351530) (lf 3482023) (lf 3482023)) (lf 7896107267041817853976))) (node (node (node (lf 918820095555379332) (lf 7896125292435443646508) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416639157) (lf 945866983227408458) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 81367216242708) (lf 138003407855819) (lf 138003407855819)) (lf 3424585)) (node (node (lf 7822122132367603810436) (lf 9372026969911710318676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2105533) (lf 9076707886164538376200) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 909809593067536406) (lf 2105561) (lf 2105561)) (lf 3506559)) (node (node (lf 121506572181645) (lf 141296773922830) (lf 121506572181645) (lf 121506572181645)) (node (lf 122609439695047) (lf 7748524300655548481548) (lf 122609439695047) (lf 122609439695047)) (node (lf 13872528070710259286072) (lf 1125991174495354918) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7895909108658213191704)) (node (node (lf 103365905588364) (lf 111055640756257) (lf 103365905588364) (lf 103365905588364)) (node (lf 65427317907527) (lf 1125977980355821582) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195157) (lf 111055641018418) (lf 3195157) (lf 3195157)) (lf 6641602571436743295004)))) (node (node (node (node (lf 1188972293469110281) (lf 8043555122140730982430) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879686289) (lf 10804936746) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 9076689875064563744782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3408159) (lf 945864778902454340) (lf 3408159) (lf 3408159))) (node (node (lf 9346855575561) (lf 7600878312461798129716) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 7453124191697502322696) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1125981278890917908) (lf 16980353229) (lf 16980353229)) (lf 3473755)) (node (node (lf 118209782210711) (lf 74775448076296) (lf 118209782210711) (lf 118209782210711)) (node (lf 13826064583) (lf 666609718449569804) (lf 13826064583) (lf 13826064583)) (node (lf 68726792233005) (lf 909818389160312868) (lf 68726792233005) (lf 68726792233005)) (lf 6346391609265000529936)) (node (node (lf 1319057) (lf 1157560353694859278) (lf 1319057) (lf 1319057)) (node (lf 14027448521) (lf 7748299121773691174926) (lf 14027448521) (lf 14027448521)) (node (lf 68727329366077) (lf 909818391442309158) (lf 68727329366077) (lf 68727329366077)) (lf 7527046284777389129752))) (node (node (node (lf 900812294652502148) (lf 9372080983420424912926) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103366442524820) (lf 7784972321) (lf 103366442524820) (lf 103366442524820)) (node (lf 16711885015) (lf 9224480000436622770190) (lf 16711885015) (lf 16711885015)) (node (lf 3522857) (lf 7748542346939895201862) (lf 3522857) (lf 3522857))) (node (node (lf 1220755) (lf 9372026952319524274228) (lf 1220755) (lf 1220755)) (node (lf 8523341883) (lf 909801896485879816) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 891795194289356822) (lf 17114587355) (lf 17114587355)) (lf 3441009)) (node (node (lf 7969822190145161576596) (lf 725162012774154252) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6107537483) (lf 747674507313201164) (lf 6107537483) (lf 6107537483)) (node (lf 68727597867093) (lf 115454224252964) (lf 68727597867093) (lf 68727597867093)) (lf 7527046280379342618640)) (node (node (lf 31338833174565) (lf 945837291111456788) (lf 31338833174565) (lf 31338833174565)) (node (lf 118211795902611) (lf 78068144439310) (lf 118211795902611) (lf 118211795902611)) (node (lf 1056895) (lf 135247849472042) (lf 1056895) (lf 1056895)) (lf 7600869289869380583448))) (node (node (node (lf 42334217707533) (lf 7822230229749414133804) (lf 42334217707533) (lf 42334217707533)) (node (lf 855785096552431766) (lf 115459526115396) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765696389844770185290) (lf 81371645378580) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3522881)) (node (node (lf 117108525670547) (lf 9298122893429356281928) (lf 117108525670547) (lf 117108525670547)) (node (lf 1056825) (lf 74771354501128) (lf 1056825) (lf 1056825)) (node (lf 663585) (lf 945838390623158294) (lf 663585) (lf 663585)) (lf 3539321)) (node (node (lf 1286173) (lf 945844441829752844) (lf 1286173) (lf 1286173)) (node (lf 120960239378634) (lf 891789696731332620) (lf 120960239378634) (lf 120960239378634)) (node (lf 7986667575) (lf 1126010965704917028) (lf 7986667575) (lf 7986667575)) (lf 9298077826646756917264)) (node (node (lf 1417261) (lf 141297311383574) (lf 1417261) (lf 1417261)) (node (lf 990910679573217428) (lf 747675610717143054) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178761) (lf 111057922768938) (lf 3178761) (lf 3178761)) (lf 9298122867041077215256))) (node (node (node (lf 2080514063) (lf 7896161321232462676012) (lf 2080514063) (lf 2080514063)) (node (lf 12416622761) (lf 115456506216481) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 945837291111530516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244363)) (node (node (lf 1237015) (lf 9372081014206750490710) (lf 1237015) (lf 1237015)) (node (lf 1450145) (lf 639588115316588556) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 1125982378402545686) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6198790635077291409424)) (node (node (lf 52228882882575) (lf 88520215904270) (lf 52228882882575) (lf 52228882882575)) (node (lf 14966972615) (lf 7748542315054057996300) (lf 14966972615) (lf 14966972615)) (node (lf 69827377979483) (lf 945847186716246054) (lf 69827377979483) (lf 69827377979483)) (lf 6346391613663047041048)) (node (node (lf 11879702695) (lf 7248052257) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215052822) (lf 945833992576712718) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162391) (lf 135247849619506) (lf 3162391) (lf 3162391)) (lf 9371765730346996776988)))) (node (node (node (node (lf 84122371432581) (lf 7822203200455068467230) (lf 84122371432581) (lf 84122371432581)) (node (lf 1378133375436881971) (lf 17247535146) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1777753) (lf 909805197839646734) (lf 1777753) (lf 1777753)) (node (lf 3522847) (lf 1126008766681628740) (lf 3522847) (lf 3522847))) (node (node (lf 44531361882121) (lf 7822320306140008218676) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107373) (lf 9224011622776840503304) (lf 12685107373) (lf 12685107373)) (node (lf 6376087639) (lf 891794097865015316) (lf 6376087639) (lf 6376087639)) (lf 3375457)) (node (node (lf 963870386419851410) (lf 141296371531784) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 44535120453701) (lf 675616913275142156) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114734767) (lf 3355787300) (lf 17114734767) (lf 17114734767)) (lf 7379409277394614468624)) (node (node (lf 160532187676709) (lf 88520618442772) (lf 160532187676709) (lf 160532187676709)) (node (lf 16174948557) (lf 9224038647673139658766) (lf 16174948557) (lf 16174948557)) (node (lf 139105067049149) (lf 945847188461338662) (lf 139105067049149) (lf 139105067049149)) (lf 8043555118842196099096))) (node (node (node (lf 614413) (lf 9371765736944066543656) (lf 614413) (lf 614413)) (node (lf 1499191) (lf 141303753916458) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 7305586274501646270484) (lf 14564368537) (lf 14564368537)) (node (lf 3277107) (lf 9224281872839343685702) (lf 3277107) (lf 3277107))) (node (node (lf 1728659) (lf 9371900852629469298742) (lf 1728659) (lf 1728659)) (node (lf 12819292335) (lf 7748380183268449107976) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 82471157006358) (lf 14967038111) (lf 14967038111)) (lf 3539313)) (node (node (lf 12550660253) (lf 747686058225090572) (lf 12550660253) (lf 12550660253)) (node (lf 13826097355) (lf 747674511205515276) (lf 13826097355) (lf 13826097355)) (node (lf 1675407239156768852) (lf 111055641018404) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 8855211853688846254096)) (node (node (lf 10920724719606218129416) (lf 81371645354004) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119860996235410) (lf 909805195020763150) (lf 119860996235410) (lf 119860996235410)) (node (lf 2105599) (lf 115454224400426) (lf 2105599) (lf 2105599)) (lf 9297969744653746339864))) (node (node (node (lf 95118293082253) (lf 9150395803058917769260) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974220062870) (lf 909835981346619425) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139083) (lf 747678906567671828) (lf 138003542139083) (lf 138003542139083)) (lf 3227973)) (node (node (lf 117108525703317) (lf 9298140910026889052236) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564861) (lf 74774039003144) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1125982378402332694) (lf 1827025) (lf 1827025)) (lf 3391869)) (node (node (lf 10478164998020239958028) (lf 141296640360460) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1695823) (lf 891789696731480076) (lf 1695823) (lf 1695823)) (node (lf 140204310192311) (lf 91262820892710) (lf 140204310192311) (lf 140204310192311)) (lf 6198808653873847435288)) (node (node (lf 59927477723173) (lf 10804871204) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 78068681359374) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 115455969345578) (lf 3162383) (lf 3162383)) (lf 6346391615862070296604))) (node (node (node (lf 43433863553039) (lf 9298122878036193493036) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 141304022384748) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 1125981278890704916) (lf 8389369947) (lf 8389369947)) (lf 3359055)) (node (node (lf 47832447049751) (lf 9372081028500401651824) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 7305550241306580729868) (lf 46734412161093) (lf 46734412161093)) (node (lf 2040049) (lf 891795197376643094) (lf 2040049) (lf 2040049)) (lf 6862873421732043227152)) (node (node (lf 10671546511) (lf 891790796242821134) (lf 10671546511) (lf 10671546511)) (node (lf 8191291231262545068174) (lf 9224281840953506480140) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204713140443) (lf 909818389160558630) (lf 140204713140443) (lf 140204713140443)) (lf 7379409281792660979736)) (node (node (lf 855780697969049742) (lf 137447141048353) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311441649815) (lf 1125977980355887118) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408153) (lf 108859436351538) (lf 3408153) (lf 3408153)) (lf 6420223629252828135454))))))
set_option maxRecDepth 524288 in
private def p25368 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179612280d68b3b1b4c2b8452d8a72229a075c30301d33af40cd40e58c161b842ff40e18b9e1ae206fc6bb0ce10366002800281af17142e185c10b7e16d427784e9118e230c46280d711760e3c21680e101be1f0c0c6826d01b2218c10385130a661adc2e6860101ca14b409740e581ca011c2df80df0f86035c45d84f305f60be4006801101661d2a072c5bf0b8a230c06b88bb071e170c46285c1118e036443185130b6a081c29986b50b96182c53d8539113a037c3e1818d01c20bd4177823d01d220fc3fb40d98b7e03842e188c50b82231c17a82ef01ca14e444e823d01b203ac001452d81820f72152c5d30c6d03962df80df0f86171446185c1118e13cc2748a7b0a2222f4072852d06b903962df80df0f86035c45d800d00223b143a540df81c216fc2e188c505f20bbc2ce85e5117e039406f889d0fee099c15281ee917f038427784e907b9179607085bf0b8623142e088c705ea0bbc29c889d01ca08da2cec0e10b7e171446185c3118a170446384ef09d2218c2898a7b0a72227407283dc8a5b011c2df85c51186170c46280d7117610b41c785b504da15c436785cd054a06342f287f700be1d2c10680a4854b011c2df85c51186170c46280d7117610b42e088c70b6a167446085110e96018c45e40e18b8216fc46385c3118a22fc29b85c51186035c45d84f309d20bd407088bd06ba011c53d851310c6018c035874b0fee3b3413382a51139038628882ff14b1035e2df85c3118a171446185c1118e038445e85111d9e16fc2e288c30b82231c07088bd0a2214b400684f305f60be44eb80d7016625743a580551d92039c3fb40d781ae275e296800d09de13cc19885bf0b8a230c2e088c701c222f428884e905f60bd44de813b07aa1f0c09189d7017a102408e40d7801216fc2e288c30b82231c07088bd0a22170c462800301ae036429c889c9dab02e4769c00900053b4603480029d9f22fc29b8a7a9d9702ec00140e181c23b3c53d40d78b7e170c46285c1118e16d40048ecb0006036406b889d0fee099c2ce4ecf8b7e170c46285c1118e13cc27784e90a6e14e445f889d07ba0d740048ece81c314b400685bf0b8623142e288c30b82231c27984ef09d2144c07088631d8a1d2c1ae804700d201ac3fb8ecd117e3b2c460853907ba2274767c0d900053b2e296800d0b7e170c46284ef05f60bd421887c31d9604ea460c5c10b7e231c14d8487031e170c46285b511813b362e085bf118e0a6c243818f0b8623142da8537085223062b888c10d993b262df85c511861704463851112ba01543fb89279d72000a41fc5c10b7e231c243829b02bd14b62df85c51186170446384f309d214b4289851110c622f41ae804700c601ac3a587f7031e0834243829b107e178c460c5cb0c16057a070c5bf0b86231427782fb05ea09b41338ecf0f86227409d8e7f01c239a241fc04700c61d2c0c78ec88a5b16fc2e188c50b8a230c2e088c70b6a249c766852d0d6e17343678ecf107e22fc29b84290ae120fe2df85c3118a249c767832f0b8a230c766852d0d6e17343198a67118210c43e1802f107e13f40de4ecf84d609b441f802f0f85230649385bf0b8a230c766852d0d6e173436786011206170c46285c1118e16d427784e90ae215bc29c88c107ba227409680e50f8514b62df85c5118616d42964ecd8416083441f802d0e953b2e06a8002918303dc2a285bf09de13841978a6708360fc44604ec987260292763c20d072614ca2cec29b090e15c42ce86cd0dbf1b8436f4ec589e60bec17c806301653b0676083069d870c04760c6651d7f17240cf4ebd8c52198e34e86629d77174c30349f9946a25740ec89f89d7313a417d82ef016e05ca75bc2831ccd3ad62e285bf0a493ace0bf814e8baf1b642eb4eb188120c6a757c0bf00053ab6118819e9d5711441d84ea98b7e130427b4ea78902127c74f4ea585ba15bc74686509d470e741984e9f8d4e05820a1c143000511ee2db847b0afa136474f85aa9d43136473c8e9f9d121a7a74dc193091e3a6a372c5d50dca39e274ec19305420ae417e4e63857e398a74dc4b509ed3a664a5894f05f926864d0899f05f93a5e19d837e9d2b0cec1ad4e9385060892748c4230d4d3a3e2e986aa9cc706a412b45f99cc617e2746c5cd0d9d1a9e26c860b0dc21a822e8c5d10d4e1362745c2dd1cf2193c744c6e70dc9280e36d85f893d327a44f382fc927724f449d82fc9403280450182fc9d0f065473f84ef05f90a9615282348267065409949a58c220b742e886549347268c4d282fc9433286450b82fc9413281c50482fc9d0b0ecc33bc6770bf13a0e21f8e7e935726a44d582fc9d03065422181389cff065409c4e7d8172000a323c6e70c8d39ee2d885248b5f16dc25685ae9cf316dc2d74e778dc2182a329c5bd0a620b7435c86bb0ca51a36373868c8cff1b9c33f46898762171e34485430b8e1b122fdc6b10bf539d6098841a8cef1b6c342465b8d9219da315c65b0db218ea2e4c5c90c5539ce72d86828bdb1b642f64e718a7214dc737c2231cca0ec2736c69d0d1139ae02b895c8d0f1ac43434e69816a000a733c3b3044a3996344869d0c81398e36d863c9cc3031c4e14e5f8c76188636c86209cbb08ac111463f8d6218fa72dc6d90cb539662e185bf080e1582334c6db0cd1395e1c7820b0a61) (q (ReplayFast.packedGroup 6 0x211c3ed826b086216742f288f10d6a223402f87fd09a20a5474388b88d6b16fc2e088e50136145453d8a5911c2099c4de45e589de13a41ee8e7d07a516762e085bf0b862404218804709de13a40318061000622343fe829909a223c41ee80b907a5134606284830b990e2e00685c10b7e170c480809b05f613cc27784e905f21344266839307161d6c47280af005a00ac0318061008e211c3ed888d0ffa09ac14c85cd018a1b7220dc09b0b8216fc105820d108e00b43ad42678b8216fc27784e9079a1ad206bc0d70b7e170420d87db0262170c48088db085a026c1c785c50b6a0bd4177850f005208f43ad88b9041a099c29886b90d7605dc2ce441b81ae03dc2e085bf0b86240446d842d001a16d40c6826d025a181435486d50ae205dc1e5c0071cd105de2e085bf0b86240427784e905ea0bbc11e83dd117214ec47840d78b7e170420d87db11b600342e285c30a1e072406b81770b9617042df84ef09d20bd4177823d11720f2c4e180c70d6905de2df85c108361f6c27082e705f6061441b88db001a05dc4fd40d78b8216fc27082e705f6061441b8e8701ae22e42f283cb02ef27240bb896e879717042df84e105ce0bec0c288370462266c4b4817782ee0f2a20dc5c10b7e138417382fb030a20dc2e285c309de0bd409b80070a1e072400180d78b8616fc17a82e70172238c12b856701ad0f2e0c485c10b7e170c480842d01360e3c2da84ef09d2138413680fb11ee106c2a2856f0d9e1b5436886a90d46181426c812f07961b7606086b587ba23c2322c6bd0d5217a230fc20d07260282308c5c30b7e1582305c6a90a9f1af429840d78b8216fc2e1890109de138417a82e7082e096447b80d70a9e03fc4ed447f8b8216fc431847f11ed174e354861088ff03f44ed42438ba6187a04dc2ef013613a417d85bf0b8a090c3fd817308fe001c493447f88fe16fc2e284f305f20bec04d80b30eb2182c17781e48c1714b404d85c50b7e221c3e18e6a8bab062c2ea46018852062c13680c50bab04bc072815c8b97001c001456d85de0b9c1454539876a0f52121c24308ff026c14bc4f309d20d72121c09b0b8a16fc17c82ef0a5a07bc44387c300b2257210ec18b02b9026e2e085bf0b8a23fc2e188fd008e19143ec818d086209b474388b70486087412188ef0b7e171404d88350c8a1f640c68143052e000c46786dd028a0ad42ea88f90c2a12940bc42978b8216fc2e288ff0b8623f474388b70a720a5c47785b50286000c467814511f211fc2bd8598848717042df85c511fe170c47e8e87116e14e4477809b106a19143ec826d0862011c2da82f505ce03dc07c80d704b215142b686cd0b96182c30087fb02c6090c0014601831a121c0618a748b9b063446245898da2180208ac4f305f60be404480b0813717142df85c111fe170c47e82f505de0b9c04d811504b2044c0018009046622dc29c89fb138608a452441158b7e171432287d90b8223fc2e188fd09e613bc17a82ef117a16240018005046622dc29c81151cb20cc446c8a5d14d116262df85c5117a19143ec8243817e045204dc5bf0b86158c04d41158b8216fc2e288ff0b8623f427784e905ea0bbc11b83d70d69026e06b8ec90b7e170c2e288fd022a000c4e2854f11e6026c525421d8ff6121c0618a7501ca04aa04dc0f70b8216fc2e288ff05de0454001800905ea08cc45b8297138a00142e188fd0c8a1f641368431031a16d427982fb05f205fc0588759043a04ac4d68969121a1804121809b0b9a194416e421d8b8a16fc08a800305de002417a8233116e19143ec85c111fe030c3fd806500ce04fc0a0852d119e23e42c487c30af608747094a4b89de138417d82e7030a106c0d781b10116142418b41158b7e170c2e288fd09de1384525854f11e6045405f8416949716fc2e286450fb213bc27080bb017e276c20b8ecc938b292c2e285bf05ea0bbc004823313fa271411488b69d9323bc76585bf0b8a23bc00180b70b8223fc2e188fd1d9222dc29c85e49d9b03f44794ec985ea0bbc1194e8785ea0bbc11a48ef8b7e171432287d90b8223fc2e188fd09de13a417a82ef00120f7411e86b591de1ad445b46459d0e02ec762800284971b5c12585d30c893b1627782fb05ea0024002813a9d0f0be417a82ef05ce3a1c002800305f60bd427780b7026d1a9e353815e9ceb1b54732c6a90c092976494832114b939862e285bf03fa149a53ac29b02c1284e05c83bc93af099c2b845e59492284c17a82e713b2095c2f245e792061a7a2e7c5cf0bcd240e373861491c713bc27080b9016a1052470c5c10b7e170c48088f108520e2c53d8903018216d427984ef09c2296417f83c511b629d419880b9001a14241de8847041609ac29986b70b9a1804367812f0ade1f6c2a28e74918b04bc072816091870ebc460ce65044122fe09880b5023920fe5338a7507d229f23e1c5c50b8216fc3e1883f11fd22f600480b7000522ee2288eb6914f3af4182489d81c6000a439c4150ac1218e2e185c10b7e24042a788f6907f145444647f78b8216fc2e288ff09e60bec17c82ef016607bc3ad888d00ae14544ae47c38b8a16fc2888517110d14b62df85c511c21704472852d0a2621cc3a5c2ef05f2079a35ac5391cc114b62e185bf11c6170447282f505de08d42968a7a8c6f0c1c2ffcebd0339) (ReplayFast.packedGroup 6 0x26a2b8c5bb0ae115be2dd856e82bf062c0af4159831605620adc18b02b505860c581608b5716dc2d545ad8b6e16b22d4c5b70b5102960c780a48143063c050412f831a04ba095c18d025504b60c6812c8b3316e42cc459b8b72166a297c5bd0a5d192e32c864a8c73196431c46138cb2184a339c6a90d31193635486728c3b1aa430e46438c9a190a2fec64d0bf917d632685f48bbb19342ee45f38d3a17ca340c6bb0d0119f635d867c8d1f1b44347466f8da219ba349c6e10d251a4637386908d4b1ac436145f18d6217c2351c6c90d59176636d85d88d431b6436044d98d56136234fc6a509b119c635184d88caf1a8426c46558d3e136216ec65505b905e60c4817882f706240bd40a3831e028a298c38f0a6108de25f8236852312d414842d38b820b4a23fc19708fd07ae0cb81ea80af065402b461f831e187a06bc48101ad19462de8ec68c9f10ec75140b3832e02ca056c197015902c60cb80b0815f065c057418583220612319c5bd1cad04ee0ca813a826b065409a4137832a04da2d2c5c10b4915ce2e185728b6716fc2d945a18b82168220bc197082d05de0ca81768c2b06f416e86510c231b44319460b8b221632303c2dd09b23a3c32b46058c9e0b72301c2dd0cb2195a2f5c37b063517a605d817f02a9179e2b1825510e5178627c8a808b6b001476545a389d2138405f84768b3b02ec0bf811e8ad705fc04945678afa15ec029454f8b8214b44658577119114ce0c580c504d204ba1c5c12f064a0e2c30345318b7a082c299417389e21394153817288ff085c057441b82aa0f0425f8184882f0e9c10d80b085a70abc2d14291872a3a5a133c39d091613da11ec5bd0a6108de0ca810f030907ae1d280ae82fb064c0b940f5842e07aa078c0f5000203c20bbc11104e6015a0aec43509760e5c27b413989b2179c0be40d783160a440ae409b884a03ec0954097831e0154242816080cb08ac1188c8280af10e409b405380ae22f404b805300ea17042df809b01ae003405380030eb601940c7820d0726028c3fe85e1028604f40a286e711a220dc47d8615056a12940bd40d785ea0bbc2df85c109de13a41ee88f10b86240420d85bf0b820bec17a84ef02761f6c04b89291386048c76589d8812f0014004823c80af17042df82f905de035c02b800703ca05dc44689fb12be076451d405781ae00342e085bf00063ae402b87fc80cb17042df84ef09d20bd417783dd11e2025c0648064812f17042df84ef09d20f7447885c312020bd4177841b1385015e2e085bf0b86240417d84ef09d20bd417780bb016e04dc1ee82370fb623c445c8483052a1802029c0570b8216fc17d84f305f2014c3ad80b1001a0cbc1694053812e264c0bb81390172099c00183c3012e25bc4be899302ee17042df80070012038c073890912621f6c3fe8011001e014c074c0e90609099e04b89930b8216fc2e1890105ea0bbc478853b046a22e209cc09712fa264c2e085bf09de13a42a78988812f015c2e085bf0b860bec27984ef05f20bd4133832f01621d6c11e8417027211fc087810d118e159c431892b012e17944b1447f80ae099c197823d05f60bd42778417027202d42df85c109e60be4058875b09d220dc03e88e706e20d5c4728ed30fed105e2e085bf0b8624043ed843104da015c133832f047a030404d84f305f20bec058875b072608340c785b508fe03dc20b812a88ff16fc2e084f305f20bec02b8267065e02c43ad84e105ea0b9c0c2883700f601f444888e7062623dc30880fb08fe243c463800f04ba06a4423423d8b8216fc17d84ef09d20bd4177823d027605dc1ee88b90fb6270c06388f0882f182c302426784ce0b4e04d85c10b7e236c1c785c3120210b402b8309064a19cc35486d50b6a0bd417782d3047a05dc4eb88b885a7170c02b85c10b7e0c6404d88db071e24042168309064a19c435d86030ce61aa435e86d505f613bc27082f505ce03042ce8185106e062416980b9080e172c494813912561f6c2b5812e85a717042df85c31202026c2da84ef09c2105c2a2856f05a614c22cec057063202d420485cb0b39099e2e085bf11b6015c17d84f309de13a417c82f5001a02c43ad80970022099c3ed8139063210241e988f10bca253c4af83c512b1179605a8ed28b3b247c49485c10b7e13bc27489250a9f0f4c1e288f0883714ec03242678b7e170417d82f509de04ec3ed85c31202026c008841b1252099c4864065846e22e202bc06500ae035e27985c10b7e13a41ae87f711c9019603282fb00ae13bc27482f501ae002400180b5017204e41e98e8701e9035e2e085bf00ca1ff427982f905f6015c05880d70eb5106e2188393041a063c00880a5064e17ac1c5c6590ce9035e2df85c105f60bd4277813b0fb613cc274833107ba236c4788011018a2432032c5c10b7e13bc27480d700060024033806507ba1ad444640d78b8216fc06b88db09e60be417d805701621d6c0b180010b8216fc17d84ef09d2138417a813b0fb63b2c05f814500220f5c20a88fb124a23c41d588f681af015c27784f30661015e06b841b071616fc2e0859d0eb6063c006854f0d5217a405280470b8216fc27984e905f20bbc1ae81ef11ca015c446454f81ae0e2c20d809b0b6a153a2cec0d7001a17042df85c312020bec27982f9004602bc016802b008e))) (q (ReplayFast.packedGroup 6 0x21de21a826690e30b0408b84bf030921be1e68304908b17d4345483f907e0c1a421c345060d20fe73983b08fab0a2c0a647d394c213f4506475788661d5625d82fc8e9716c42b0455d8aba238a39bc0bd08160ef2297c10d026d081e103852e8cf312f4161855f0b651946222827d027517fe22281368bcf001c002817c8bc304dc1ec83dd017a102c24483c08b8b104418d40e581ca04aa2e1c46f068117062458491077d05be272816f07a216fe07980ef04f239fa2d1c355067d071e0e3824f035d014e02988f28af3014c464446580a61192144c0530511099e029826682bb014c0ae457780a63a6a27bc0531d390bf602984f68477014c17e423984760ba411c456d8cc61b122b3c19f0db60ec22a9c6430445153e2ff83048a5b0f1435644f387be1b22274c0bf08e6053a1a5c14500050be6053803285eb0d2c45742ef82be187c173c5cf0c1d07be0028eae828f091411041158cc60c12029c053022a17142df8525028e26141bd8e611391051e0298115008228b208ac04503de287c279805309d20d5c1738a350b8a16fc293852505f20bbc0f38147000a3b1408a891905ea14b428987d30eaa004400788d30a12210a296c5bf0b8a1494293811509e6014c27483570b821f543ab8011001e234c284884485eb246417782f903ce1cdc3cb8011001e275a0a3c4f300a613a40f7835705ce000c7578147146629042b685a308a20bd21a5c51310ad0bd62e0852d11be15e42a742e7946a0d1c50f41478b8216fc2c28587028e01ca0f7c045146a25141a582e70b7e1714292835f03de011417782f505f217042c38a190b0a09fc224805309e613a41ad85c30a5a0ce433c863f044a08fc2a98563147d07be2b3857703de00fc4b241ef83de164c0228a3483df014c27984e906b60bbc17c81ef0b8224f44384577807e257a2b3c2f905ea0bbc173856706963a641a3856794b20d244ae45519d1a19c2277c3c50609138631f8220852f058c03940538e960a5c2e285bf00a619442938a251386179c27c8a3e80a7194414b85c50b8616fc02985271386179c53584e109de15442a5888a89df299c0ed89ec89c3138427782970b8a16fc02985271386179c2098a67131213a452883d314d227b41e281db10ed014e2e285bf0a4e0a5c4e185e70ace014c14b89c30bce076c27c89fc80a7138427782971386179c2098053131217142df852506ea15dc1f4883e8aef16fc2e285250b8221f444085670a2221bc19d858510f615dc2f0456789f229f2029c5c50b7e149c2e085c50ace170c4448053052e16fc27784e11386179c209887f0a8e14941ba883f8082265a2b3c5c50b7e149c27484ef052e0f4c4c485c109c2270c2b38a5914f60f142f38413107e23a22f3c5c30b7e13bc27085e68acf13a4277829707a626242e285c10b7e0be417a82ef05ce076c4fd89e90a4a0f14476851511ba0cec2c288eb13c2159c14588cc93130a5c2df85c50a4a0dd44c480411465106e0048163016e03ca14bc29705f711c41a042979d6a0dd427984e91d6a0cec05f835d052e0bec27082e7030a106c0a7806702850a5e05e800313f202f427784e914020ed41a0829700120f72500c471077d27e605e8471078123560f3806c91a717142e088d30a2623524f0c2f905ea0bbc1738a7f1402076c520493d93f228244f081dd127928260ed81e1128901660c5829900b21a9a4edc179048613624ecc2310339275e07589e09393299427e8a0e938b396c18249c38b8a16fc17c82e703fe0dd429249bd845618da328c5c50b7e0dc429246458ca2191430f49ad829a016c046499b88a20eca4c9c33b08ed25f627e8a0892f70fac361496f805e09ec09d4969887610cc18a496392f625f427b495988e6253e05f83be9263024c0478213016524ae090803692530c7418c4927847e06ba492c3c30779247e23980bf0781243e4ac895705f924361a386c292130f142a14901878a31a247fc43f026d23f61d7831d07be0c62479c4091d620c641cb88f291f7198c18348f98a0614a247bc347060d23ce18c83c106561192478c62b060d16962c7858505461692477c005006d239e290850e91cb0cbc0e48317063206b40d783f90a42143c471c2750ae5097e1b48329062d096e12f82e104b5238605c83d1077d236e27c84fb1b19119622d846509ed23660e381ac85c7071c12681ae83870b8c17881f7038609640d548d18c7e0892467c1f71197070c0d648c9829e064c0b584f6918f14240d748c58492218a45cc1b9033522de34383b291233a3437546818d021a7a446c22b033d221e22483b290e709fc0a64863845608820b3c1670015211e0ed819e906f1ac42d64835849208823fec1b3035d1fee0d881ad03021fde13882588fb7038411e4289850e0a223ecc69f01be0c923e1c22d04411d6e1d080b085130a2417e47598d4218ea373c34706051b861a383c7060d1b760d981ac8db739b431446d983fa06b2368c37b062d1b3e11486ba8d930f2411688c28ad707f42b546c3878e1ab2360c22b0d77088435cce5f033d1ad632f86a30a351ac62e886ee8d5b0ebc355ce73060d1aa605b816302a519ee11286430cf51a7600480f2883702fc20d438b885e0e2a34cc18b1d3d19660c58ea688f70adc23d460184e2398a268c42b09a116e624186008a6710ac299409b831a) (q (ReplayFast.packedGroup 6 0x206c03c896680ef26c417682f305ee0b944d081970322064c27a84eb00ee259c04781a701d6075c038833b06ad069e0cb819305da0bdc1a2815b83ce01c2063c1930036002403480010322053c0638471136a01144d440c78002064c0c8801b001201a40a6814f032a1da44d884f109c613ac4dc83d50f9a120c1e2815b0ba61b8c0d380c708ed069e2ba85810fa20a6c2cc40c7832a06443bf80770322006c0048069032e259c050c375011d01a600d8009000213c42718197032213d42758195018e1dfc03b8069022a258c10f808f13a228740228a5308e20dcc52b8a4f082a0fac3e74069832a06440638193003600240008069029e069c3e683c7014227d20d3c1910326053c27884eb07aa028623889f1008a277a034c1950322031c0c9801b000a002400084f109d601a40a781a70f9a02841ea41a7878e248c050c4711242011448a4069832a0644063877f03261da400d807700120bcc17681a7060a197433285d90bea00740678209052a06643ca80690f9612141c6815f05ce028210fc19503261da4179819105da046c29c87cd034f032411987b2822b06444f440c7800206540c881150036001448e812313a204640078009018e13c427182f3032e0bb427a84eb1082290c1198229104620ec03b81a9011a258a08ac01b032e064c0008009000a031c08a80c3018a0c1433285c9033e075c03881a7001e065c0c88193043e241c0478915008a248419d814e843f010448a41158002006c0048005034e003c06382f303260bb408a891a834f031c179819103260bb417b819513f61f8c3f681cd034e06a408c87f501f208cc0c987f3045227320d3c19303221f8c06382f3032e0bb404687f100f625dc08ac23304521fca063c2f3032e06440c982f7032a2444091800f138e046406387e30fda07340d4808d022a1fc2063c1950322244409189c70232003c179819705ee030c063883b104607340d4808d111e045603d896c818f0bcc17682328037065c0c8801b0e3e064c3f1862f13ce20ac3e088d1100606a440d808d00f224ba01cc2b305b9006e0008191032621cc00d87c11296065c0c980390e22279c062894712a60454320403980361f044a582f305da0bdc17289f911a200e449f862f13c208fc0d380c70c5900e63e088d10036252c179819705da0bdc1728195043e241401c893b13f6275c0d489e0843f006c10f87c1000206440ca81230cd5006e10f87c1000206440ca801b0cce19ae49b811b07be27f2333c0fb13f9006e499801b032e1d1417982ed0469006e00389051296064c0ca822701e20f0c333801b0609199e17282f705e60bb449d81970332079439a421f8f82252c0cb8193032a199c3358e5b0c7e1e3c468871113ce28044aa8933060a0f0c0788227043e251a3c7c6690cce1f044a582f305da0bdc172878f1266031e063893a92ab254c4a340c79cb6188418280c703391e3e17982ed05ee0b943c7893a92a7030c10f48d1832e06540d9800f007224123e0c94b0002065c0c88193032a1c043b4877f0c5e279c4a387c11402258412a893712aa0f7c18c895307d6255c1de83c311a127164e2866691a32344330830492ab041403b85fb125e19ac4aa4961832a064c3b481911402279c3e0894713da112400082f305ca258412c811b07be399c4ab840909f2254a500c0010322064c43949e78c5e08fc3fe8001032a064411f8119126e252c179819705da0bdc172893b13ce2414003893313f61c043bf89ed01fe1f3c29c87cd01920674311866913fb01dc4aa892e93f70314061854e93cf252c17282f705e60bb449d8001032a064411f8119126e0034005878f0cd2176400e80fd12aa250e4978041128525560cb8191011e0d7c4a18311008a254c1b989548f1f064c0ca86230cba27f2317c94b00020bcc0cb819105da0bdc1728195127e279c01c890513f624cc49d81b90e5e200c3c789f90c5e069c11f80f9023224da317c193032a18bc31686630c4227f6182819d0786089c07849f9832e06444fc49fb832e06544f380390182002a29cc4f109d614e24f6c191000227a60c9814e93cf24fc0008191032a279c49989e9047e046449b8245128d27a60d98197032206544f487010efe27b44fcc1f100f6023449749ed92960bcc17682f705ca24ec0d3862f0c5a198c3108305019206724f4c1b312960bcc17682f705ca0314061854f1275279e17982f7000e07324f0c19503261da40c887e3000204643fa80f9126d275e0c981910fc6065c388808d0fe201ec49749c988e20cec4af84149083000427882f30322064c17684eb05ee0b940ca8e991416247400489e7039a26c40dc87ed0f1e048c06289d11082053c29c811a8097065c0c9804b009e1c4246fc39b11bd09de13b826f035d270e247817c83db0cbc18b41e983d20bac0f6441d841a0e4c11e4419883a137420c4997898a06124c4c43b08660c624c2c3af12cb39cc182495f86e60cfa4aec6df0c6125161ba833e927b09440d8491987d60eba479c3cd060a033c476c5f50cc923ae13981ae91bf084c04480ae91bb0f1441f4583896e160c2d94877862e0c6c259887691a7164c2a148cd893205f2464c5d90cba0c12444c1fd0361006e444801a9117104408e48898bba19922efc5d70bbd2206190830290ff048c00e487d839206b243dc5830cf1) (ReplayFast.packedGroup 6 0x24da447c65f008a2f9c4828b8c8cbf01145f1465b922a21dc48e893b068e23dc32f865b008a25d45f18be7080e223a48ecc0f183a2f9460d81db080e24a248ac91d122a24fe60f8937808a2faa48ac877126e245449dc04517d124561a388f70cca190c022891517bd24de6078c1d17ca076c49b83af07be24a64918a97037224a407449378d0618847568933917a2e52497cbbf008a2eda491c32f063124861e18c0f183e306c1e6840714262e5248ec3c308361fc248dc6631cda0c1c19b83b0922b08ac31b8911834a08821edc22b028d0f661ed84e507b1243e11886210d423ab428b8908920b101c50948ef868e25b447b865f0cb6223e05f83bd07821224224846706720d7c18a896906520bf2446c079111d210e5fb88431119223e27e8877979601145e947f989fa2f622e2cbf5068e2fe2172cbab068e2eba03cc2e50ff221dc44788ef120a01e42b38c1106e217145d68843048a1b0203cc877120a08ac485807917ce30ac4838c24921730646098be3120f0a0c2714905982a01e461348ef97ee01e45f9488f97a201e45ea47f985ca13f43fc4843911e2f9a3fccbcb176a2f645e68bd50456159c5ee828309c62f5a3fac195032603c44b345678b622192172c2e50b6211d442042e58ace210c3fc82e5078a2fac5fd8c15186a0dc42e28283176230b412281ed03b6089454e8e5f11710b961728bfb0fea2fca172c2e508920d041a1834506e20c1c60a8c191826198411585930d4a2422172c3b10d06396c1838345067e0dc460a8c1905ca304a2b3c8ef0b6213f45e58bb517b22f341e2822b17ae21040ed84490acd23be27e884397962ed45ec8bcd17ba0f141158283044639bc32084490cc6210c1a0484190820d0246ac3210372153a468c35505f9223e0ed8c2490ef2ef403c8bc090e72e5c1e68c2690cb11bc2e1884186aa169241dc0ed1d0603ca419c33f06860d14224883e8d6b1ad4183482b8d46197a3fccbbd178a1fd61b887f3867e0d0c1a2844911b91fc61e283c7173501e61b880788fa711243e947ed97a21f8e1b8833f0fb721dc1a147d586e218b23e9c34506811f460688ead0f9f055c0eb80728dbf063436f47cd857209622f0c43f0bc101662428058871706341c5447b894611ea17bc18d05ed13c61c284f082df00240b742f9800a0be23a6c4310e99035621f80d4852f002414b452f84e614ba163c2c7132d157621b855c8bff09f42ff47cb888625ba169c49b05a51f0613d81368f1f0e6c0574769860e0d141a088f7177d1d5e0ce822b04522e6a0fbc1f703611d4e216856e8ea3080c11e421184220afc0d481fe8e9f0e6c05880d9015d1d36136856e8e93104418c47458afa0adc2d545c78456171c1d747438b62163a2c5c5230b151cbe20383c08e230dd41a147018022219236fc26d08623a92335c6df0b35199e2d687db0dd91546070841c85ef16ec13684310aa215ba06ac0d5026d0bb617b82ed0326065c46a462f89fa07245da462d862e0c6c18e83df1309160e2c18c57078e350a2c1c3c50792313a2c0c18b031e0624384802b0fc514e6259841489e3108425384d889d302bc47780b089c7076c06342f384aa2222170c319072e0c6a167c9c506210b261a0839506850a5611b8439021e0b8409b41e780023aca0adc3950b820f043ab83be81cb0f1c1d84079880e0c6a03bc5f10c4d006e00d8077032e0644047808d06f607f403c4081832e064c17684f509d60bdc1ab815a80ef039400dc2c9052a0c24040833b09e2065c0c984f503ce01bc002833100360b9c1848321120e010403b42c986ea020214ac08106ea020414a837113010a56040804106e2288a025c2290acd006e025801a83cf0b3c4a14081867e0d14164808105da0bdc22481e7052a0b9c46e8a3900822642173c4f109c613d4275896300822872172c22b0b261a22167c03d007625d2165c3eb048a1b22164c4f509d60d72025c1970326012c3a680490ff1087e0cb819106e6023a0e6c593079a08c42a141a786e20cfa075c1b901d50206040821f034e073401e82c905e60bb417b82e508e2243a164c2ed05ee079c14a41cd839a020214ac1970322064c038833b011d087e0408041039b11c451841a7810211c44c340e581ca0114021897481cb28a40208982818f1ae411140818322064c17682e5018e01140408a30818f06440c982ed05ca29bc040c0bf09d21f5203cc07905e60bb417b82e512fa288a03cc0450fa501de5118321122901a610e81791206182200dc4f1032e064c27581950036002403487110e0201dc06283dd0e9d01de0cb819100d21c7c0ca870103261c4400d800900020b9403b81150a7201e43a78999090610ac08c808101ca05e4258814d018e1d4a072c6170c3239dc2c48161059e04aa063c55f0b05020616482cb01ca058203cc0690036002417982ed05ca0bdc4d08005121601e40dc89a3036606b404081fd12cd020600d8009034d01e60cb81910e3e065438080f90e920bcc17b872f039a06a404687430102259a03bc19703221c7c0ca870102361d4407d899880d300040c88193029e006c004800500d2242c063800f05e60bdc000819100ee200c0e684f109c60bcc0cb819105da0bdc172819500f206a408c882b133203f441981a712ce023c4d58045139226d20d3c041135101e60cb8191011a)))) (q (q (ReplayFast.packedGroup 6 0x16c404088b504a608ec2d8874f0b0e13dc14f86dc8e9f0ab415786dd80e2105c3a78e7a89d3210c05f88cf038e13a40d781b10366141c31b854f0aca158c2e283b50a46242c18688a889d3094c12a84e88b872e645c78415172913a60018005108613a427b85c30476260c4c6841512ed170e14f80710162105c3a7845d09da14941ee887b077913a6274823b032606440a644e988ce05a40c2814c88df0494317846f182a2e6c27c8c33185a159c61a8bfb0452241c5f5446f80f20494317884309d222b4463886508de170c1a183450a461b7431b44e990860d9c4678567118e2e645fc8c3117d20a0c11186410c7617cc331862101a2033c18383050eae3ab40ab8121068a0c740d981d709d201c2463c84305f60d1418386650cc2172435285430ed2164c5cf47698ed23ab2456cc1309f230ba3b4c1cd03b62fba317cbbd09f22f1c5e18bb91daa14e65e28b89045a14e45df88f70cca198432186a50442150c2a0823f0b2615a44948bc88a732e245e2822d0ace2f242c985430d8a198c2388768824b01e409285390c5e22b460d8c27184a2fdc1158414915b261c3f147fd8cca196e2e486430ff914e645e87d50a72307c3178b9b0a972fec1148c2d082b23dc1a38665082a18da29cc8bd0faa18bc1ec88430a72196c33286610b92190c34386a5033a15040d981af047e0ebc110854b174a231c5fe465b90860c1c18285c505ca0c7447488c705c60c642b983df11620d445cc8c2f0a9a1b2229cc8430a72199433085c90c861a1c352819d033e0ebc2a181b303ae0f7c0d78319047e140411082f517f114e629c865a908708ac1188b8e8a7308c41838305063a0c641ef83af0d0617b429c80cf000a0724495474b84561ff229cc5ed0462033c487812315351056321837e824b01e43178125184a105460d88f70cca17244218c26882b304461284f91852309c29c80091cd22fdc115841b111e0f4c219843d0e961054615823f0b2608843acc7590a8514e66088c2509f230a46138b9707b208c442186290c4e198c3528539039a23d4615453998220c1c1828345063a0c3c1908341115a2a6429c8005039210e401b4125917a0492494c5b10ac5245631486410ffb0dfc0ce46d397ea171e0228bde882b15942b18433097a105220cc6610d0e24621a8c22b075e171c34186211cb6067c28b8306863f198c7368914824b01e431783d9024a0c7c5ca8b93173213e447b8b9d0cca19842e4868712322e1c12a8b8f035e06cc3ab431f927e08c418f8351181e304c5f983470cfa18dc31d837f8366249c1104351846213e448e85c90c8627640d981af047e0954369431f84620c7c6078c1317520d1c370867d0d86199431d85f5019e2fcc07e8220863f08c448e85c91d5a075c1a8831f08310d4648e85f501a2055c06784f90d860ebc1a284850d0601c472d86a1060a1504186838905ee22a424e839b06fd049603c862f024a0d445cd8b9317322e3c27c822b173a23d45cf890717190d461a88c1517f613e448e82291866172412a87fd03390d460d0823106a224a472d867d060a0c3c60949298c761a0c1d8844906820d1418386370cc206cc35281af0a8208fc12a854b0da708845fe435184621b0c1d783450d060d042f686211cb61a84487844901a2033c4ec8ead060a24242a0898f13162fe400a8269040a0a6473886c905621852092c12517262e1c1f583af0d06396c1838305068a0c74190833f06a22a2a092c3d9024a30545d883eb0d860ebc1a28683067e396c182831d06422a741a8c005039206b401b85210bfe143a092c231024a0f7c1a88419063e2ea45f9867d0c76088411f80fd0aca17fc3dc467d9cb6243c183441998260fac5d7435186a22ea41f68c1686a313e41f58bb2863f24741f585c91d5a076c5d1412584620ccc36183af115a0d143418419068217b472d86a1121e151429c80d1019e0c142a08c13175e107c2428125063e15bc1a8867d0da518be497896d0fc618ba463c74904aa231a490c1c9006d18be3178bbc91eb095446bc5b1116b06bc3ebc5070ac518be5e08bc509f218bc5e383d9111e0f4c21d80c1083e10cc21f843d17861d2c2b28bc90b4209542c98ba107d61f5c46b88f5116a0994190856f1cea04ba317cbc50c5e248420d8b88908316c4420492189f22f1c48e86431772227e11688ad04420c3c11f889f0a0a159248ec68b0cca24561d7830f060918be20d83df075e1a0c72d8305063a0c84546862f000a00dc0bb81ae920b0c8418248e986560ffc18c488f891212441a045a384be0bf203cc0790b46223c27d8876911f3084355c04517d9196e5ca88f71731168e32d80790d56223c27d85a28feb0f0c4c883cd0fe9168e1e1836712e22f645e883c5079a0dc45ea8b8b0b460d0c509846311d1223e1b389951866305c44783c506e230a42d1840111d30fe417e46ab8cb601e43f686ab07be13ec447c367132a305c1b885a306860c54195850105fa12dc29246ab8fda1aac27d8367132a30cc60b83710b460d0c617846308de0bf44478c368d5713ec60b8c2906e20d0c19f8449068a1aac1d647ed92e21fb2447c5a107f225a42c988e88cb701e432d436786ce0d4c19f488d82420072443c35f110e0d0a32dc4fd09f22f6a0adc46f0b86056c1a14079911a01e449789150cb60f0c490888f079a) (q (ReplayFast.packedGroup 6 0x18844a9c041117a0d040008c7b028a01cc0eb819f045631ba49dc0bb1879242e1a28309116e242c49d86c307d6252e02080bb196124ee18488b7121624ec4a14947839223ba4a1c0bb117a30e249dc309116e242c1a2830189fa0fac48783c5075e1a1c342866114060c04495c31d064222f40008c49154207240d78921047e0484082490f917a315a485c90b121d24a605d88bd188d243e1a284fd121e0f1c48e8643008202ec66789278452238c11081b3124e330a487c041117a02ec61d490b868a22f41f586ad078a1b0c0208c7a910f221c18848fb816e02ec62248f9991202d467448b790860654473837511a20d0c224834509fa20cc3d983c518d22b0c05a8881199619841f588b691e702ec65948d183fa23e436c48a182462282421c9450329159e05a8cea86a30f141a84195832a011c4684195917a011c03c8843032a231c2b388b4832b0ea40ca4843808e01e45dd8c091086301c5f88c0d120e2f82477c255035d23b6314819e91cf22f43a348e5878a03a246ac1c9124d1d1e3a380a711aa023c38848e3878e08a431b407784620f2403b433b845a033a047c33b0296023a46ac001068205140374747808e1d1c468c07918011d1e05f81958176011c46380790e8e2fc46048b91174e0f241f589190d9239b41228195179d231e0238079180922d627c8c0a915f076c36746db8db6276203bc0cf00ee2762451ce4d1946228c57548ad864221ba455cc5319722adc4528d3e91530c841e28418914b0c841e3841988320c123e0c0a700021f02451cd030462048c71088a1864223ca449c123108b0f241188919108a033a3e0c2f90f8200d243dc231079a033c476830690e7359c46a8ace90cb084c11d483583661b623fbc3c9068211241d886830bda18843e8c00104621f423fac3c5078e327a3e7c3c70eb51ece1e388328eb70dd44194747808e01e45dd465f826604dc22180348c8b10cc1ea462f808a2efa189c1ed039206b40d7855d062517160ed819f0c52168e3318e6d06cb23f4182435386a60bf41b2833e8b0b0f7c491457786de0d4a29bc06d0eb601ca148c001065e00da03cc29100f109e613c84391cfd14d62b681cc8a1f10cc1ee429185223b4c11c42bb92320c844b24291816e08e2133c19f0a361a8c31241c38cbe303a0c9c4fd1821020627e8bbc80f301e40c98080832b170c314864106fe143a0c9c3c308361fd41e182bb032618bc186819503860a4418c831b05c2248c1dc83bd0aee02c425a800104ce01ba148c19305760c343fa83c3080219141df845d0b45064e2c28193052213e460a83cd17250a4661983cd1739064e15d83c30c8a0efc22e874707860aec32283bd08160fec2e183bf09661fd417e81ef12b2171409a890b0b420c8420584b3038e233c29a8291032606bc28385090f66208c4508893114603e429b8bb0852308fc129855f0d7608ec29281d702d20a441cd80708ed3076c35d435386a623423abc1b10fee06b23aac1c9035d1d1e5fd83cd171d191605f82ba8b8b2a2c1e68a9c8b0b2f141e68b8885771fc443942b985720aea29cc32d0631065605e840903290d5e1a182c90ea90aee15d81b086ab088407e80ce866f139c27683dc85cb16c42c241c5838a06ba0d5c273026d069e3dc80fb104d06561de83550781064e0c282c7058a158c28381aa824b0b140c24081824a01e404081a7001202e40c982e507f21004204840701720cda0c9c195032603b219bc25f11ca05bc17e42e58172284c18d82e107820f444c484b50aee0bf40ca80ec834f01e404081250a7218bc17286650b92190c18681a70a1e06cc0d681af0b86067c0eb85c5066e0b841ab849109160ee219bc30d11c60afc204825905e20c4c18b81ed06520cdc05885c10932000403645c583ae170c0d6830d0c5e171418d892305c2191403886dd842602c2322c577077212541ee45c583ae0c340d788e3035a0afc204825905e20c4c18b81ed0a020ca419b80b100e2125424d88b3114a22bc3a385170c89170e4218b9b04522fea189c31311cd143e0ce875710862fea1aac48907b9069e0d3835306aa0f7419b831b06760ee219bc40908020bf44ca899112d623144bb430d87f20cac18c42e58c5e0c1c1828345063a0c6418b840906e21714172833704920c3461688f7183d0cde61788f718410c3642185c309d20c3436e83370a86033c001850f002a001454d474f853e01c2317c40706320c6c28285090ac2148c0d64539978a25b45c48bc30a722f1c5dc822d0fc62efc47b88ef0cca10243218835174114e629c8bb88103020476a81248a97076c761446f89f22fb2040c079024a18bc23780811736152c60f408188de01e404081248a1f088435d86410a2e23ea040c62f10860204456850f082a303c27c8c208a1f2fcc27c8bfc89d30674270c4e10c4d0cde00086dd0b8603443e786ba8103210c0408345060e18dc33286610366172432186a5035e150c2a0823f0b2215a427483570922122c1dc855f0b0a0cda274c535073a143a19bc8430b8608843b48bf8861b1b1436386630c8613a2040c84301021d3c0d781b10366141c0e486370a9e158c2e285b10a46242c186832111560cdc54b474f817e0efc1e08433080621c41ee84e70af11b762f885f30cc21904274c30704421712040c8cf038e02fc001800509d2) (ReplayFast.packedGroup 6 0x1b2446a8d168603012c629894318aa0d1c18041df817602fc07c804b1ab2243c6a9834712c61b0a07cc0b7017603e411588f90c5219043628915033a067c72e822112aa08140ef82b104c20f340e682850a82191c27e85bb140a181247cc22b017602dc05f85f30cc6182c45088a391ee0f344b248a18096000465188a3079a0c1406784fd063a04844908d9481f3012c6ec8347017602dc05f8de119b625ec63d404b817e012a027c1c90db1012e02780f90096228401e8b309143013c07c8d26845f02ec686404f845e013c07c804b007a23e2117c04f045e00f405f80f900962d8a117c04f007a02fc027822f045603e402580b704720f6458a83cd170207a40ed8856845f02fc027803d01f2012c5c1404f817e03e4027822f108702ec67347f7816e02ec621422f845e013c07c804b0fee08ac6df8cd7016a377c0f483d9047231dc0f083cd10ad1fde07c804f0a3302ec687422f809e012c42180bd1639013e05f804f01f236fa027c22f11421fdc05f80f9009e18a428c404f8be6198c0278969816e321a027c231009d146605b8c870a32382a3fbc0bf114208bc07c804b0fee08ac2f98663009e259605b8c76809f0f34068804f060d2286450804b168923e605f8b5a914308bc115804b00021fdc2f98663108602e458683cd1142033c1828a8302420c7427e89211669210e07c804b16991fde115864107b6210a117c0f9017e378207cc7f7045e0ea407c804b108b00f45aa47f7845e0ea407c8daa845f02dc11747f384623842117c3a9045e00f402583a901f208bc58787b300820dd457d46af878a2462117c0f9045d1a6e05d8ce88d2f02ec67545678176333a117c0b7108a259411783c7123a17d42e485671a521fdc1188ead009a03422b3c84512ca08bc1e3891d0b921ecc01d87f70a3202ec4b4451983c23ab2117c5670fe623e430586af0c520f1427e8333069e1ab418383e107ce0c3c32e85d9007623744b581e10a3614640cf819b0b2a164c105822f08ae1a6c34b82a51d7603840de812b083a00624b2c4f900962c9c5868965169e247418f82310bea1b1406880cf0a86150414dc487053625be3a686cd12db39dc0af484587d621144b78345069e0cfc69486e3063e18a401d805112da3ab46f3496f8a961ab2422c3eb09fa012c0008b2712ca20cc48c835f0d060b3c18e8321161a2d3c422867d02422a244908b3e92db0dd45cc49618bda18ea07cc961007a03e24b5c375171125a61ba8ba081f303e44b0804b1656012c59987f306ea010457b4967806207ac01b454b878e152a371c3c7078a32ba339c6730dc525961e383c5162d258607c8d2101f2012c6958d29164e0d3c4b080b5078a1ab44b1c3eb196125861ec889f8b060c7c32086ad07be0fac05d823909f232fc660889f1871249e72f822291cf08a458b40f9816e13f407c804b11ce02ec07c804b007a39b4493860b1622255c5904927962e249c5b3495787922462493c3c7063d239e01e862911ce08ac48a819f03b62cfa473cb17108e2e1245bc2a50d7d21ce115822918f5210e3148915033e209e6b481e1166903e605b80f88c170f1418f454b878a31ea07cc3d90472152c114804b0176182c1a0814b108608a427e83c7123a0c7c41385f50c86254c067822101f2330a305c22900960d1430588439b8607a45a38dc10792078442b460b89fa0f1c361891d07d6190c493454b817631c461d8c7918f60fac1a84195878e2472025c0bf009606546f880bf0a9621cc0ca804b061238ac4218d411c520d1411584e3120e076c13f8e2f04ce11d4305454b832a012c3a3437f9a4219041bf854a90e7012c0ca80410e8f02fc6df454b87b635820cac0bf117a21cc0ca804b06121d1c4218db11c1a34dc6438adb068a08c41e683210a96382a439c04b032a16360208db0832b02fc184858d10860d1447381950096255c43984fd12163462439c8bd045622dc33286630b92190c48a819f1cba074c63b83cd10e5255e6ac8de115e6395444086650b92211c05b8cac92ab316c1ed8c3a8b1b02fc45e858c92570104693458d809624ac4aa858d09fa25822c6c22d079a255c32086c512a6088c2a18d2704fe0a0c2c88d5b08ea16324abc3cd000217cc33180cf115a0c14020812112ae2b3a4b0c0411acd255e18e892092ab010463b492b8082378245bc30711020f34554489388ea0d0a047c2290339012e05d88b700960c24495819510860dd41a1814b011e11d404980a703fa224c65a8ce119e633dc66889298452241a449c04b09fa24a46898893157524ae025892b00823342495c8b7009613f449580411ac20dfc6d54953845224524a5c1db1d5924ae7368919079201046e148478452211a1bfc6410c5234841148dc306fe2762468c29902bd22de45b8309032a13f4025837511a222f462f492989fa012c6c2890b86ea234245bc04b016e010463845678ace322a025c90b061222dc025894a92170c2445b890b068224a422483c700960fac1d686830d42010423a8d2b1a3e34a4697822d0b262422494c04b1286012c485833f06be0d041f58449076613f43428669140624ac18847f78176336a025c309116e242c1a08929078e1fdc02084490002051403981d7009636d2494c95512160c2445b8929078a0c7c314895292ab0fac485834108920c2445b83b30d06))) (q (ReplayFast.packedGroup 6 0x2fc71b490d8fc60dc400d834290f70de41b582fc881b10343eac37906351b8e18e86d086ab0d5407e80bf008a37821aac0fd12d603f402580bf1c8629e43f142ed868a0c0207cca4712ee03e45fb41478fb6254a07ec0b705da01143ea86e3114218b41aa80fd18f21f6c0a3837b17f1051e3218d2912a608a40a38d688dc703f437147d5809603f417680451b991f461bb831a86ab010c176430188ea0d02176c2ed06021f443ea83550e8d1f5607e8c1c8fa31f5407e83c7043e02dc5cc430186021f42421c0411a491f4607e80411bad0d5607e83c51ca10c0617687d5078e0f1407e830085db0d54176804b01fa38e2176c2ed01fa012c3ad8c1286ab03f402580411b990bb61e280fd0096391a07ec2ed068e0d5437086650b9203f402587d1008a347c6da89d910f606cc090812305222b1a3e8cdad1bfe252c69942ed8fa203f41768bf510860d5246bc03d16b1210e0258df90fa70f1c3a347d181fa0bb402086ad808636ba234c07915f10bb6176835501fa012c6d680410f9e2fca22fc53908d2117c1a94355816e0d5407e804518dd0c4e189892286ab03f41aa82ed12f90d5602580b7190503f607e83470d5a0f1c1aa8229045a0114695474786f618b2356c0fd068e02dc3e883c5008a23dc3568c4b0cc60fb43a347d181fa02dc0228c7a8aef011463943558d860c1c33285f50c860d5229cc3430aee0d021fec2bf03fd03f61fe83c5009614e411687d101fa1f6c32086c50442242411f8249048a164c3a38d171aae235c6aa40fd9a8e03f46e447d1878a20cc1b887d08e8f0f141a883df0e8d1f461e288330fa608b41e2804b0cfa03f43e8863b07b6358a3e8c6af1229087e10f80f887fb0ff43e888431aa52286345866506c9210e1fe87d1078e03f46ec47db878e168a07ec22903b6211c36786290be639b406780fd075d1f4e0258d2300820dd45de47d18fa21f4c1b887b28fa7012c6a647d1878e012c11486af0c5219044a98847044209146b18a070fc514e63e888a1016e012c29c47d1878a012c1a883df07da1d1c33186af060a0c7418c80b719311d1e11586290c821b1448a819f07b608842a081db047e15a42b28d6c8d5f198c73684f5860e1f4c1d844eb934a025a176c00106e21f8c19f84eb09ea0bb41ae460b8a0239ea29ccc51133e1f8a1fec943016e012c64f89c10fc50cae19583fd06310a6e1fe853881f3257c1b987da8097012c14d80f91a71012e14d804b01f21a6a2cac0b71275012e025829b01f202fc705404b8536012c07c8e111be60f1429686af068a0d2434185950bda18843e880451689165607c80451301012e02580f9053638122b3c3c907610a6e14d80f911e60a6c07c8567017e34da2b3c04b053603e469a83eb016e31344868d30853703e43a3829b063f02ec670429b863e0a6a1f3c0bf10850c7e07c80450acd0a6e025898d12e20a6c1e282310cfa1a0c27c860b123a0ec41d786c50bea0f9c0e685430a82033c2ca831f08ad263607c86968e8f03e43a3804b130f37bc4c1c0451b551d1e07c874713060d1c2968045017e36c24c1c0f9008a36d23a3c0f900961d1c4bb83c50d5e1a0c33e897c8a5b0fac2964981816e31ba4bec0b7190925de05f8e028e8f03e40258e06859702fc05d8cba81f31d1c07c82cb12cb01146904963817632d23a3c2cb01f2012c69f4695817e02ec678437f89fa330a1a6c0bb016e30ea18fc89f0d290b2e16580f9009602ec677804519a10b2e18f82cb01f201143a3431f869a08a418f80f91c620f244b1837e869b0c7c07c897b007a2d9445e8c9085970c7c025896512ee0c7c025834d0596255c6cb8e6d12a50d360258e51063f0c7c4be834d008a0dfc07c874686ff03e44ab8e6d06fd25f61a680f9008a25ee05b8c70869b0c7c07c804b12ee0d3442386291cda255c05f8e2092ef03e40258975816e323a1a6c0f9009636f218fc0f90096388c0228dc281f30d3418f80f9009601146a8434d869a03e418f804b12df011448cc0bb19710d361a680f9063e012c2cbc045017e353a1a6c0f9063e012c1f58975078e1b0c48c8045069e0d343418d5309f217b4350822d01a2033c48485410b2e25ba4bac04b008a228605b8c52863f03e4025831f114201144b8c0bf0176340a065c18b031a032a450c0f9008a228418f804b12cb02fc72548a181f2259411480f701820c7c02588470c5217cc331896b017e22824b5c0bf1c99259607c8045063e012c476c0bf016e328a18fc0f911da0f1c18f80450452258c02580bb1a090c7e1e38847063e18a24b1c9190d061a2c31089558c86067c0e9822291db255447d80f903b6258c115860b11d90a6e05b829a92c703e405b804b008a329a4aac0f90096255401e804516f222f4652495587d603e40258351008a250e05b8ca6860302dc657422f817e08ba07cc30101f2243e05f8dde913f3a343a6430186020f1c07c889f1a52243c05d8cd8921f08b416589191ad223e67368914913f03e46f347f7817e1fda180c0f9016e31e214dc0bb1881077e6938d67045210541e68de081f3077c07c804b017e02dc05d829b068e0f6444f803f16610a6e5978d4f18a632e41a7897a83bf03e4023804b017e02dc05d81df06020f3411688f911ee199433085f50d4a033c06885430a8213e414d48f99a9e22ac65c83eb0596) (q (ReplayFast.packedGroup 6 0x20b640b89b7102501ae002817704e6063c0c4806b00be1c8439285b5026e110c21f871f1d5e1c8c17f89cf14aa0fac18c8a4c81a7001c0698002903f0aac02f80f4903b007c001481b905a073c40d478d929207644f246399062073c40f4521903a073c417451783b6077449c4515875629ca23fca1103e6262a13bc05f08fd078e2fc818d0312078c0e7877883c717e413b818f0312063437a821311be011c03081e30f0109de0c78189031a1bd41cd82eb05560a8415782a7015e1ddc3be878d0ef601840e787810ef2145c108820793ce1dd20f1c4d705b20b440c681870312084415f81ff0a421dd411d82770f161dec28a820703321afc31c81e28a5702bc109852a93d30eec4d7870293cf06644fb49e18f1e14aa4efc1ad04ad27261d389c8937f063c0c48499091e1c8439389b785fe0eac52a49af935e29544db83cd14ed26be4df89af0792296a4dfc3c5078e26fa080c1010bdd275e085800293ab0c6451041138226000a451c0b70b9517e62fc8a15146e08ac4ee45f9847e285445189a70bf20f2c4e548a39146032a4e8c0071cf917e60c681890bf104065018100927b06340c5818f03121d7400f870883f707ec49e45f9844217e4080488f9b2e35fc1a78b3a86af223c1ab49cd9d0a041a480c9011b0236141e48c5e920327344808c64939b0f341e38da09393086c0574215857e085411d435788660d5a4d6c489086612cc17e49218dce35a241fc64301a2088c0ab827f02a51abe3578d628a730f144c2441b878a24821edc1630a6d0d0e27e8343121a14e21a1c9ad00820f6c4868c1506ea0d0c224833f068a20fc122803d0836089c35d89c783b6391a4d6c3db0feb24346e74079808e01e23f1c001135905be05c816e8a7327044a28375068a0d0c22488dd1a9911ae3f18d2286a70d4c235853888370f0c3fa841b16e527160b1814c93832ef4230c0411a450d4e29c846106a526e601e89b580762f8a4d8c0f9000503b60b180ec935711d43544999878a08ac4cc898103a63afa4d4c3751125269627c8d548d5f13e46b643db878a1abc1ed47e393be1f8a01ac1ed065e0724003803487d30fa44c249a389f2376a4d0c4f91a59267e27e8d1091f323e407249998d5e397227ac68b0cca0f1427a499789f234ea4cac4fb1c79191e3238284819b062c0c680cc83f3094c0fc81b0932337244c7c03f1691263627d8dd08d5f1abc3204469878a11a44c0c6650d1613d24bec3c50d5d25de27e8d5e806b06b446f80348d8b36bc50b87e28c5b18b41bd86c492e308a40ef85c90c862446488808e92d708a40ef89558b9225524afc0431a49254e0228cb091430f1423488a09297048c082493b808a00fc59a4919808a35b2487c4fb1ac924262fc822091f70914479c2290442190c0ef48d3808a34a2463c03d1601228e4b0822086cb0f141b247f7879a39322a9c55303bd1f0e0228cde8dc313ec6db46c580862f7a270c4e1011d1a6e115890681fb0dec36c80fd0a1a0c5a34bc0450cfb010c5e54649808a312a316c3c70c5918ae0208cd48b8b01045fa459589f63822294c4fb1bb5146628c804500862eda28cc843177d140670180451b61121e6a78415808a349a1f3c4fb19510dc61bd81ec86ab08b4469434d8586095a17ac49706b90b2e022804317cd03f61bd81fd0a5103e605d804b01fa03e416580b7187d0b2e05d804b01f203f467e80bb009603e407e82cb078e338c65b8cd3108e18a433186af0dc233e2165c0bb017e33ea117c22d1a9903f607c80fd0b2a03f407c869b01fa03e41f383c707520304117823907b21a5c118867d0d06077c3ed83af0b921b141ef8ead12120c640eb850105e90a4e20885ea852317240ef422f81fa03e447940fd817603e407e88fb045e03e407e87f705220f1411585c506990a4605b8c46845f03e407e80b7187103f605d8293045203f40ef864304461724047819f078e17d40678121028e03e40e981b319860a440dc8aaa81fb03e411780bb06e20a4c11483cd01f20b2c1a388f7082a03f431b8665034a17244238354859703e4165897086e303e405f851885970dc43f1834308e22752149c0f9052602ec65e42938596077c321862b0f8608b411182b10fb61b1448483c70bea034424382930b26228c0228285007e19242e9815e91470b2c1e3862d01f20dc448c462b81f202ec65f42cb81f20b2a1aacd67017a330a0efc3c7114103f61e687c30c5623da07cc0bf01f201140ef40f981fa03e469341df83be03e407e89f50fc6353a0efc0f901fa012c6a440f9817e012c07e81df06aa36c4020804501f10d5605f8dfa83bf077c1aa80fd114602fc463821f1c96011448748a38086252a3a5c4070bd511a62e486430e950d5607e80bf009639020efc3551276254c0ef824507b61b0432081db03c2198c234821f01fa02fc4518dd492430f3463b41df817e077a48ac3cd1285077e07e83550456245433185f312a624ec463821f1242011405b81df18ed248600088ed1b2a0f3406783050242048c18e892115d5231e463803d17cd24563148915033e076c6b349539276010c07e894b817e010451887e31ba9250e09180ce918f231c581493b81fa012c49d82450d82076c4a1493b81fa08ac02580bf016e363464d8dcb122a0f3448380450cc60c1c72282ed1275250e05f8dca9277) (ReplayFast.packedGroup 6 0x8c0c5818900be16043f2830b12fe01042fc405f804e00c6160810d030a137445e852e804f008c2fc818d0316063c0c4875d0de60b0401388710ede00c402f8185058e137c25c84c30ee21db403580dd0ec2018c3b5833d066a274c07a831b14bd03d61f58eaf14d903760c68023031606243ae80270582017c2fc8031058e061426f84c300d6063c37980ab09721dc43b982d905aa0b3426480dd0ec607fc0d0800302921d9c2be85ad0dd61844108800d037a1d7a06ec031031a062c0c4875d039e1d9c0a4800280d7062c0c6818f0de62724295405f8bf2008c0c5818d03121d7408980318316063400281e903c61d82013c18b031a008c0138761031e1bcc0c4875d010a1d8c0e885f8804f062c0c68023031e1bcc05381e88047009c09e8023054e09bc00180070465008e06e806b004e17e426782d905aa0b440c6818f001a050c07a81a100460a84157805f00621bf437c86ff0dee1c1c28b8199028206ec38286310af619aa018c05f0062008c1748027058202140bf89de80bf008c15080f5028603742fc818d031e06a402f403180460abc15082eb028603d40d080dd0bf206340c780310422017e0b98021000500c6013887101ba01ac2fc84cf05b20b54168818d031e00340a0805f0dfa1be437f87050dee1c1c28b81990af61452011c0f501ba01ac013818710e200c4011800280630b041788271049a00c20c3c02701ea0b040c3817f038209c436c41c1847607040fa89de81eb03d40e98027058205fc12b40f58286037403580270bf206340c7887101ea0bac15083fd02e6050402fc0af03d61e3c1d0833d062a078c02f40f5804e074c0a180dd00d60b042fc818d030e08ec00180070bce233424d820701ea086c0f187910f2e1e9410a87a0840f06340c781e30df1008e013806b01ba04fc0a081430bf206340c3818f000e179c4668495077626bc381879b0f9203d4011820683a7050c06e806b004e17e40c6818f05e20ba413a82710282074c4388967000e179c2738495015e27a20e9c13f0282074c04280870006063400385e70046233424a833d041e1e3410387c50f8e0bfc3e4420f8f3e1e4c3cc87a30f2a1e5c3cd83350a760bfc7114207831a1e340e787ab0f520bfc3d641d3831a063c37c81d30dfd00c60c284db09be179c057803082e71bec37c81cf0dfd050e03581e881bb009c160818704e6043412b80dd055608ec0e0820f13bd037601382c104e6043409e806b01ba095c0d081870286135416c82d5031e00340b987310006001c012852f0bfe1cb421f87410e7214ec2b881e5837a0a9436b41738bf201ac0f140dd81ba05cc29741e38a2e27dc0ec895a828b02144ef41438052043413982c1028603d44ef4143821a09cc16082eb02ca277c297808509da02ba069c33514e101ae013800500c304f4001405f831a1e7c3cc879d0f2e1e5419a830b14bd009e0c680270312063c37a806b00c21e0402f8777014e058c0b480050bf2061c1a581430f121df40e781e30ef21e0c19e80f5066a09bc4d98a450ef608a44f7406b8312063401385f906b2034c3bb851700d6051415082a70efa1dec0e78779040e3b2c30041458bf2009c0c4818d06b2034c3bb806b028617e40138189031a0d6406987770a2e063c37a81870efa073c3bc80f504de09c4103877a81a70aac0f2406b831206340c786f500421dd4011877f000e00040c3800d0a2e1e34069816d05420a9c3be81550ef6073c0cc8779133a051446f878b0f060e9c0358785135a1e1c18a830b13d501ae0c78189031a1bd417f83c70f0227cc238806a81a706340c4818f0dea008c3bf80070bce23340694359831e06240c680270dea17e4175821704261ddc3bc81cf0efa050c00380230bce1e34466877f01a712543c082ff0f09009e0698026828b0b6416a8531116e06fa07ac2bf10c901ae1d08358804f009c00f806b04e610fc4eb813680d70514013802b003e01ac0bb818901ea05f4155881306960ee44d740f582ee09cc2728499091e05b409b810b077603d40c48815101a20b440742158a2211fa0a2c273028a0a9c1194145804e00ac014806b02ee17e40c485210542085441188291042073c40c88df104a0c540a24521804e01ac139817d09ca04dc085881c842b0a840c482151002066401e8938842b145c0e789e70312200c3ff880711be0c544028145861625440ec89ea804f01ac0bb82730bf2063c0c48725004e1c640a2816d05560a8415782a70e2e1c7438d8215087e04dc765802507aa1c5448f819913fe0a0c4f14515837625742cd42158312063c38d872b099e0b44391853d0a2a0d2c393857b042a19cc2cc45158312063c38d80250a2e279c38a4215899e13242bd83ab08a905160c4818f0e4a061c0be88cd1386085424a849b0e421c9c394872307721cac2888514804f01ac0bb82730bf2063c0c4863902fa139409b810b0a421c7c013802f028918e615582a10e2e073c38e45218312063c392817d1386125439183bb137d051613989d70cbd01ae139817700d6051400285f9031e06242908ecb0286197c38e8601039e1c62290c27302ee01ac0a28169030e029c01580ab00c213dc11d82bf031217e440d852104e620bc31c843f0b6a04da417c2ff008225e20a2c005031e062438b8815005601842da8eaf00062034407814501aa))))) (q (q (q (ReplayFast.packedGroup 6 0x62c0bd817900ea01f407b80fb0e621e4c05780b1008e00340158851070a0c2c192866d01be39dc34f81590906030447f8856818b062c37486ef1cee18742e8815f02f60e1c0238075018903fe15682a30552213c15a82af0fde0a3417584b3096e216443085470b5e1ba43778e770c3a05ec0bc807500fa03dc07f80fb0e6221343c980af0356011c06081588193127426084b50976218442d88590afa151c2d5406980d203041ea409981ee0ab415182a9109e0ad40bc86171cee090c48184ed0702139c15787ef03160a34242806902be030402a8731074e0e941cd885d10a221542de84f10caa2164216842f10be1e4c173840b07ad007e14686171cee057c023824312060ab415480c90786030c06082e905d6026409b813b003e3b2a04cc4ed088a110c21c80b310be214442c80290b7620e4278826b10aa181446f8201109101ee42782b503120ba414682eb02f205ec07b8075026e04cc2ff805709da107c221885f10b221442dd80ff109a01ec3988029015e20e4023826b02be18342e986131d1a0b74278856f040221542a388490a46218203dc5bb00ea213c15a8189051a01ec1c888490cae39dc0af80990c0e09ac1088838857b0e2432b8e7702be011c02a80c5815e1cc2061c0c30f26031442b40c38192030c3cd413983120e1c03e84af027109f613e84451cfd042615e818481ab042406a41e783ce3b2a18ac4910c9e0e740c384010c890bf6150874e85cf111413e857285b315542d54063894e018a16bc18d0862174216ac1bd09120ed41cf833f08ed0b4625580ff00d10b362ac84370ae507ce1c981f285870b341618dcd03c22d22166cd4b165a077469142c383b607645b842bf872a3a52096c0fb02590a9e20183c0854b097c186818708021f42144c39b015509d66838cb904563392139c369030d09c6453819e84df00fc6924265808a34d212ec5831a8235641e68c5484af08c4587424b808a380a11dc41b1b7e0f2463842338a96370a10dcca70452381a10ac21504521fca10acc89045632ba107c383066a0d82103c32f0e9107fe0ec8b3e83d301146ba403189420e0c01841e589fa2cb20f1c0b103c6021c044880883c72044042884a8073080c01c412f883e13b40c683df025e030c062885b10ae214442e849f087a16f426c867110be184c75d8e8d0cde09b40af8753008e078c09683f1064904be20f84ed03ca04bc00681ff110607a42de80b10166011c34c84ab094e205c043887483ff003420f84ed031a127c0ff865909b2011c30980b301ae1c0439941ff824216f4442843d01e221e41d589bb017e054a097c41f031a07fc24f812f09b20b5c2ea412f8c263aec06b812f04ca213a0ffc41f10b609942ea41f3841a028a0f2c41f031a16ec13681e5025e39942c486d50ce2127c434875307de0e2a0f2c5bb0ad20f7c20f84ed001a078c02386990cb212ac253881703d221d404380b083c7063400680b303c607940f48481093e07cc2dd86571cee0874061885100221cc20f9c86d00221d020f4c86900221cf20f2c1e510d60e4c39a41e580220e3c39f41e390ce004439d411b896a0c6a088c11b023e10fc08841d582fe046a080c943024604020e9c14f05420a2a0e8c045038300f459d406b8a461f5a00dc01b00d506fe00d8356837b006c4d641bb80360d4a0d4c01b10f5068e00d845e82b7006c0ad40538036014a0ccc01b08c9065e00d828882bb006c0ae419180363aa20c3c01b05f9060e00d823a82ef34440b9c4fd1a4505260c18930828b05fc2ce811582360446139813a8143101c48f401b803603e40cb819102220284173401b803604520a1c22909c1044e1ef88c28223294c0228a1c8217092c2b740f58bda250a06ec137087210fc1de40ab843202ca035c43309260bf202fc4ad0b6e08347454031866a11f4013c6570d26115a011c02704e6017c160810d04ae009c02f810d058200c4139802300520512011c02700be0434139818f03160b5416c84d50046068416082590a8a01ac00180ab016e197a055c023004e017c0868273031e062c16a82d909aa068416082590a8a01ac00185f903521c340a481d50e1d01ae0068007004a007c2ff870b0e2607942b7405f8062009c011818b031e0624384893d0052017c00186d902160afc139825680bf062c0118189004e063c3848029127a017c2a281ad0006042c12d406386160d8a02fc0630dd606240c58023001a009c49e8581031e1c2401487dd09ae135416c82d5059a1324001805f021609cc33a82a5037a068473c834d0fd5018e011800d004e24f42c080030cde135c26a805f81f20c9a018c027004617e40c5818f03120034018805f0e12160401489c90fba1fa403187e50f1e237c10b87e10fbe01ac30886b70c6501ae16c82d5037a06fc0f981d91259018e0c4818b09ae135416c82d500c61fac31982c304e61af435f864d054a0c940de830b03421f9c088855f04b9018e26b82d905aa0b34264823d0d661afc74482a51cf213ec0de405f804e0b04086818509ba228c2974031804e017c01882c1021a130c0c240318316008c0c48027031e1c2401487dd01561604018800d00c6062c0c487dd09ae135416c82d5037a18d4326830f0649018e0d083fd03461f8202fc05f0063062c0c48023004e00c43f388bd02ed017e1ef831b004e) (q (ReplayFast.packedGroup 6 0xadc278864b0c260a1401e815e80570aa415682a3109e0abc3f7849d001e21440c582e9051a0e44015802d0f2610bc017880b098a130c25f886110aa21642db830b0fb100be26e849d09b60ad4017807d10aa064425d886110b216dc07d89da805f05ec30d89030b9e195416d80a2805b0a3415782ad05521fbc151884f001e2144016821d01820ba40158391093a062c01c880b00f600bc30d801f0b9e217c0f980a310ba082428588388073137424e84b9098a12fc297885b10c22164426857d0b6e0adc21086b105b100be1c884dd093a136c0c5807d00f6215448181910976218442c85b708421952016c391109e1fbc26e849d09b6062c3048613005a3a2401c880b00fa21540c884bb10c221642db842109b100ae42787ef09ba127400680110f2639fc09d80f7018208743048e89120600e440582b502f1003e14682a9055a0a8c15787ef005e00ac398800f00d201240af4069909e061c24e86091d12240c348802d0072202c15a807d02f221540ae8191096a2164430885b0afa16ac1f684548073127425c84c510b6218415b80fe805b182434889031d12184c42787ef093a062c0ac88590266202c25c84c50986216c43088550b6e0adc2be85ab070e11541f184d8801f0aa4156802b0e6200bc15787ef051a0b7c26e841f088210d4221813910be21643c9826d005a003c2e6804700aa0d74429402d843a18342c4812b013603dc0c2880a801f0aa415684430f26110442f826d0b7610d442c82af0fde04e420f818b0546213c1468075001e027404f821d0c1a174c73b858905ba195c04d82b3094e202c424808b10a9003e2218793001e20e409c81610c1e173c30f850d10b900ae15782ad05521fbc0c582a3109e0a34175802b0f2600b420f8441086a04e442f88590b7609b4034800d016602c402381610c1a174c2c4809b1016021442482b300720b7442e82010a1a20e2034c26d0ba900b615482ad00561e4c01782af0fde0a8c14682eb030e01a40f580b300ea0034016883904d2080c06080b50185080e3f785d5043a109430488591206056205ac02f07b901ce348845480d300bc15482ad00561e4c15787ef051a011c034800d005a20e413484d110ae036445e80bf07a901a6017818705520ab401582af05460ba414682eb016201a40398075030e1fbc001805d0662080c429840102b20f5430b8e77019101ce017818700d201d402382a9055a0abc3f782a3051a000403980b501860584304890302b2080e3ea833082b3127442784bf101604ce15a817a816b0c543ea864e80d3127415682a9055e0ba4078800900e6193c20683790ae6215418d885f00d212fc405402b85d20bac221802b1d0202cc2f2813a805f0abc15682a90fde0a8c174828d05d6139424b859f0926123442980c90c1a183c73b85890b9e00bc099802b1d0202cc09d80b50d3904ce3f788570f2604cc05980730002054a099c00d005a14cc41c402f8fde214c099885b10ae062c038873100aa0e3401780f10f262c6449a842b0cae11342278b1505f62c4a017c02f1d0204ec05a8152805f003401780a5041220e2099c0c1018604ec3e5800d005620e43988055071a082405240c982be087402a80c101861cc4015813a803f04b415682a9013201a442a82a3109e0ad415787ef03160a3430b861d1cee1bbc0af821d019204cc4288139030e125c249885310ae015400f8730827310ec22180c282670a3409682ad05520abc3f786171cee057c0238243013201a442a85bb03160bac21684d907220e243988853015e125c1ba835a825b0ab4154809900d22154151884f056a0abc3f785bb03160a3417584790996120c240885710b612d40de818710b210fc21d879310a203ec13681790c32240c2c48605025a003400880150e6220e405880891092080c281885c81330ab415182a9109e0ad415787ef0132121442983a1073e0e54398885d10aa01f40bd85510c3502661c082ad05460aa415787ef0b76062c174828d018a04cc30b89031cee195410e842d084610c4060885110b21e4c1ce80570132214a099c38109ce213c15a85bb031605ec0998e770cae10b4211885110b205741d2885500fa1cc2099c84f056a05ec146803b02bd03162dd818b051a215c214865709b239dc121821d018201ec0614069855a0a8c154884f056a0abc3f785bb03160a34175813310b2031403486091cee3a24481817b00ea01f439880b1001a04e442b84290b72195c3c983850056214209cc2ad05460aa442782b5037a006c42d84bd10c203fe2be85ac818b0aa4156813310b20abc3f7848301fe10cc42b406985520ab409988590546213c15a82af0fde16ec0c582e9051a0874060806910ae030c214805700f603dc00f81390e6101a615482ad02662164151884f056a0abc3f785bb05d20a3424981bd0866006c42d84bd10c20314218879300ae03dc2028068818b0ab415182a9109e15f415a82af0fde0a3417580c50b5904ce15682a30552213c15a82af0fde16ec0c582e9051a0bac21181330c2e240c73b815902be1954023838305ea214a0acc2eb051a0ba415482ad055e1fbc151884f056a04cc30c868f08460b7c241848110ae216c07f84dd087e10ec3c9885101f60c2c1fb85450a8e21842bf85b281ff0ab415482af0fde120442d847901fe061a099c4230b76) (ReplayFast.packedGroup 6 0x1e4c06a889c80530ab4154885300522184151884f055e1fbc00f885b090216f400784ed0702139c0c582e9051a15cc166855b10b2213415883370182035c1688e771016195c212879301aa0f041e94029855a0a8c154884f055e1fbc00f885b0902003c27684e705d20adc2be84a30052217c2b985450b561ba473b869301ae1154060802b87520f5a014c4a3055a0a8c154884f0afa0adc15787ef090216f4007838103160ba414682df0132202c01480c10b5a1bbc2e882d708461e4c02b88588053128c2be82b709020e040c580d7005e39dc2d586570a8a1524218884d0f26043412c401f801e13b427382af055a0aa43f782a3109e007c42f80290aea15fc43082b7005a214c242802b10b20ed41e9402f890a0e040c586e90dde39dc2e88097085a1cc41d28850805b0e041d083950e62215410684ad0ccd00ae21185bd001e0e0415782ad05521fbc0c582a30062213a014c00f09ce168200fc5bd001e139c2d082e9001e13b42b985450702139c15782ad05521fbc0c582a3109e15d42bf88610a0a0adc1e9885107520ed442c8421095216ac37586ef0d1e17441f984850616214c1ca8854801f0aa415682af0fde0a8c42782e9001e131c266848310ae007c43082b70052217c21e85730a8a13fc42e8e790dda038411e820b0a0e20e2014c2ad05460aa400f8861055e1fbc007848110b6120c42b81bd098e11e4096880b0972061c21d843f0f2609b442888590a8e213c15b87530dca1b2a00fc2ad05520abc3f7800f0902006e031885a801f0ab4154800f10a2007c42e838f005600b4017848d030e01243c980630052218442b801b087a216442f84a90a8e0bda014c2a9055a003c015802d003e00bc246818700921e4c20f802910a221741c782af0fde062c151884f051a0bac0318861056e01a421b85a110b215d4254883680d3218415b885110ba0e3c0c5885f04da194c293820d0e620224058800d0b71012620f82ad0552214442e838f055e1fbc0c582a3109e111421c885f10b2018c4308031856e12a42a38ea0805f00a415682a910b600bc15682a9001e214400f885d071e00ac01682af0fde0a8c42782e9051a0bac0c384970926214c42b82ff084e00c4430852310921d4435e85d30c9a035c19380c10186003409d402f855a0a8c15482af0fde216c014835f001e214400f885d071e00b40c5828d05d6139420f802f10ae012421c88590756127c2d086550aea01ca024c857083e213c3f7885b10a221741c7818b0f26030c09780d710b2183c73b843701c2195c42f841d0ea212942dc8731001a078a017c2ad0552003c428801f10ba0e3c01582af0fde0a8c14682eb00360122014c2ad0552003c428801f10ba0e3c015802d055e1fbc151884f051a0bac42a802f10b600a4249801b030e012642c843f025e1e4a017c0630a4900a642b8427071e062c25085d109b21af43098633083a035c0af88390e62030c02380290155007e01682ad0552003c42882af0fde062c151884f05d213fc42f842d003e218428f851d109221541c2802f00922164031885b0942031426c880b0c26035c06080c300af043c02b4063891a15fc2d04049870a0c2c25386710caa19bc33f832500c6003403a807f013500e670f82831b7500be15682a9001e214400f8861005613fc42f802d0926006c0c38859087e1e4c13682af055a0aa43f7818b0546213c146851f0a3a212442a82b309e2180c10085031071007e15682a909fe217c01582a3109e0adc01c8187003e006c21f88590f2612a42a38e7911221d3200fc2ad05520124429802b0072061c01782a3109e0adc007885109fe217c216802d055e1fbc0c582e905be007c42c84470952151c7508e79070a0e4437588550e623a342b7826304d6213441c80290512096402e89d6803f0ab415488570546213c15b82af0fde0ba414682df08721e4c06180690a92213403e880b0962007c2dc817b001a004403a809b882e1cc203ec11704b101a615b874d0d961b347448e770b5e035c0b0885510b6011c15f4049805600e40c3802f055a0aa427f885f001e214415787ef051a012425884ad0952202c42a8859003610e442b8793018603c417f8069109a152464a406990e2021c39880110b71012615682a9001e21441c4802b0072061c151884f056e13fc42f842d005a0abc3f7818b051a136432a86131d1239e42a38859003610e4061821c80630e240c5857d0062128c15e885509b201d430982430266057c4058055010e1cc201cc2ad05460aa442782b7001e214427f885f085a00b415787ef0316125c246885310b60e242be84a3106d00be15682a9001e214427f885f085a00ac15787ef03160a8c42785450072061c24b8493091a00ba01cc4ff09ca151415682a30552213c15b85a710be16842ba85610b5210e4375889f0f2500be429885710b60e2423d402d85520ab42de85bb10ba13fc42f402b85520ab4151884f055e1fbc26e849d09b6003c428818b051a00ac398802d10160ad401786f10072012426c838510aa064425a886101fe216a024c2a9055a0a8c15785b710c212dc0a8403989ba127415682a30552213c174842d0842217c42c8573096612f42a2885b10c215f42d5402f851a0bac309824302be04cc0238075015d00b60c584b9098a130c25f885b10c2215442c857d0b6e))) (q (ReplayFast.packedGroup 6 0x63c0038913002e269c1e380ab0bde17b42ec8683006602745104033922606340c788fd0031005e003806d139603e40c5818f031200cc00b8a050146288418c831b063a020c04589731d9605fc0ea88bd01b61c2414487dc811700ec769894081070d7c489818d031e06240d981af035a093412881f100be23a404589730032177c041408b8316063c0c4808b03ea06a438481710305028e0038913031a063c19080190bb219742778a36802f28dc003891300660f1400b89dc80df232400c4017831a063c0dc80170bb21974182831d06422752019c06d13960f7c0198a21082228f427d806d1396001c1ef8033144201bc502405f8736017a037c40f07fe0b8c12f88cf03f6061c0c1817101fa06340c5818f031202c437982370e1100ce0038913031a063c19080190bb61a1c01983ae800f001c019c3c5146d001e03689cb004601bc45f83df075e1a0c72d806d139601bc003813100662884182831d006e072404fc4fd140901be4d38033144202ac2fa81948067277403689cb004603e451b83c512460f7c1d789850d060c742f686210156269c0988007023200cc01b81b3039607b40ce8087044e03b43c7406d831a06240378913013e28841f5806d0205027e0378913016a01b62fb85ed0156269c03680a3013e289a05ac18d0312040c0378585122502ae1e380cc80df02ac0378a20815706340c7818907d60c840818019014b175c2fb406f80de1a1432e8365146d01be0c6818f03121764501801902060c7419083df13a901b607c8007008600fc4b98941014e058c0368ed100dd028e01187551409027e1a18a14813b0c8400c409b83f207dc0c14099808a300a04bc4f91bc502560008089880e01fe1e083bd06360b8425a84891312061a03ec4b5072a061a03dc4fd1b9901ce1108961128501c61a781dd0a3501a61df83bd08b20fec0c34063869e220202fc0890db9015e314819c80ab0d3c0f082668093053c084815280632494182402f85d60bc411a402d88e2007e00f83c0805700ac68484091c7900ae203840b19f100a613c80ee803f11c40df83be803716c429340138ca2179413e4011842602ba007c2ad05520abc174828d0fde062c007838109da004442b84830026006c39883a7074a0e6c1d0885d10a2215442985bd05fe007c06080c3026e04ec014800d0d3e037c193401f855a0aa4007801b0e62004442b83a710ba16f414682e9055e1fbc00984830702062c01582ad0552003c00d8731073621541d28851055e1fbc00888570906137c174828d05be12b425384a110c2216442d857f059a19e42d9885f109a151413187530d9a39dc10e401b851a0abc15482ad0546003c008801f0fde215c2418381043a183c070801b10ba083411e401b851a0abc15682a900220a8c007801f05d200b41cc8855095a128400d8860805b1fbc009885709060e040c5802d012a1fbc42b848307020e8c1cf885110a601c417f8055129a1a62016c85d0b7a00ae26c86130439007e04a828d05d21fbc0098857090613b41c0818b0182030c09b801f10ba0e8c1cc839f10a22154429807105fe00a402a894d0d4d007e06182e909da030409d800d026e03dc146801310ae120c1c0818b0b7a007c02a8853073a0e5442888550052195434f89030d1a037c03d880b021e21641858323078e0fd2014c4a7095e2164087880a803f083442b8483070202944b685e28027215c24184ed084e21441ce83a50746214c398885d019215443074011801e13b415782ad05521fbc0c582a3109e0ba4146801110ba0e8c1d3839f10a21cc4429801309a610b4210842f10be21643c985730aba142c2f0884d10720304158820904c213aa009c2af055a0aa43f7800f002221741cf8853090a0e6442a83a70e620e8c42884df0702062c146801f0182025c30786130b9e004c26c84f1095a128442c886110b615fc16a4013855e0ab415487ef001e004442e839f10a60e9c3988055074621441c085bb05b6217c052850b002620e200fc337001d004600784ed07020abc15682a90fde062c151884f05d216f400f885b090200a41d0839d072a1cc44288855094200ac42c84f108420c2c309867101ae19bc0608325001a004409d879280570ab4154801f10b6003c014839510aa12841ce885107421cc415787ef090216f41c0818b0056217c21685d10d7a1072015c2ad05460aa442782af0fde007c42d802b01ae03040078029072a215425083a10e6212042de84ed0702139c0c582e9051a15cc16683d70a8a21841db840b056e037402f8ea102521e4a015c2ad0552007c42d800f00520e5442a84a1073a214415787ef090216f4276838103160a8c42782e90c1239dc7448657085a217c2b982cd0a8a1d144304029855a0aa415787ef003e216c240800f07020a3416f88530052127c25084a510b22154405839b072e1cc44288055041a057c177860f00ea173c11b80a500221e4a014c2ad0552214c151884f055e1fbc00f885b090216f4007838103160ba4146802910be0264405802d00561cc402a802f02be3a4442c402b85d20aa415682a3109e0abc3f7800f070213b42de801f10b60264405802d0902139c0c583a50736214442a842d066a1954348802b08a500be2de818b00aa057c1778e7700ea195c14a84310f2500b6240818b0182035c73b86570862) (q (ReplayFast.packedGroup 6 0x32746508593193d02964a580a510fd05264a58229121105161e4822d0d1104fe1d986771295005e2318016825706e40ce40dd81ba2be40958bb6827b0f1c1384133853e060a089c3c507d1042e05f815a81e711cc39740d387d6041a061c541015f0ac4131810a815b0f1c4c0408780120f6a042c62300e7176443f405b808a171201bc27b11d5003e12381428003016c01b80010176010c0394001801e0002039c0f9009633b44868cee80d708a4493808e80b702ec02d80f9010e32d202dc00100b603e403580bb00e501ae04280b700d5021644486d9047e06cc0a14073801e331202dc00100b603e4007869480b7016c03983a901f202b405b806b07b20f2411880bb010a08e400786d1065e142455781b9107902b607c80bb010e33d204dc6db0acd021e007808480b7000404380f700b5021e07c804b001e33b201bc0f90002003c05d8ba6800303e400080bf1be1000607c8df50752021c042804b01f237b405d80b7063e01ac1ec80c3047208c400083af07be0fb418c8df70a0a0f7c2b08565058e069c22181aa8003021c05b806b046203e40428bf1063e012c6f680010d0617b431080cf12862764021803b02422b5c0d98def16aa00dc19681ba810f03e4698408581f2012c6f6821f130d01ce07c8963001e34c2035c0f900963234486813280b703e402580bb19d9003e05f80f9001e016c11f82451a2606c40258d3d035e142418b824900d63512007c05b0492091411f80f90096003c70c8d8300e638ca007c08500b60924122823f01f2012c0078e1b1b8638d4195803d008a2d9c0dd8e22801f03e4025822b010e36ec70e8d7d03b6138c14181c703620104022827f1c3e300470a809b08ea224c007858a810f03e40438d611b0e0cac01e8b39037601146bf4087845606bc0d9850906320f7c0ce822b01f218a43138e6d0c7e0ebc11183c912f609fc07c8045008200f41418975043e2bf45c889ab1819021602d8249048a08fc07c804b1c2e36047168073835e06c428385090ac6148c18b405b81f2016c0398e291c561b040ed8dbe80e7016c07c804b016e021403980871b8622bc64940878456218c320863b0be61884043876918e1021e11583c9108e250c56440739c62085456f8c91079201ca042c087010a38c470c8c9109e6248a043c8731b7603140898922810b076c36786c1192501864868dbc80b703e46a0805b156a02dc6a18c4f04ba08b4039405b81f2350c0258d3d12460f7c36480b7189d00a64868d3c803300a4079401788b2061a008c08503161d940c786fd03121dec00882eb05560abc3c987bf00b627243c780af0f7a1edc1d085130f6a05043dd833d01a50046042818b0eca063c37e81890ef6016c0a080110f4e006410b813d002d00660c4877b031e1bf40c58765010a016c00889c900320b1c4f0401983121dec0c786fd03161d94042805b00221e9c09f87b100321e4c10b8277015a139c1e5817c80230b141098011015a139c26f817d0796061202dc18b0eca063c37e81890ef6016c03040178f2604fc3d881cf000e005c1e04085831e1bf40c58765010a207c3c94085831e1bf40c4877b010a1e9c043813f0f62073c0118017063504fe0c4877b031604fc3b24019839e006204dc1f501be026a09dc2830b2603b209cc0bb0289038626f8148819b02dc070407d819a01f2029c0bd00a501f6245807c805b02fc0164007800e28ba011c023144104de57a803d171904ce6388045191d04c60228d60825f13e46c3412d89fa263206ec0dd03b2076c582412b83b207845f441298b761b7a08bcd47021b011469140c381860f241e68df081b7128408b4065821a37fc0328d328163036c0588257165103be13680ee823713f45b84119808a303a08bc20f08fa1a02087c6470c09043608682290456327a086c22f18a104260228df8820701046d740ff808a382207dc0f9180503be3a684311cea04aa076c7590445038e35c8e5c81c311741e883ba81bf094c1278182805300a41de40dd95ee07745e140db816208b41158b0881af33240228cc281ab22b475e89d8819b1374272899281972eec0dc8a928193349c69583c51a41031611d82331bc1030e6438c8b078a3202058cb3311ce2d7204fcb4b16f2076c597406f8bea1b1a036c00104aa159408e80e30ca1017e058805f043206b2018c34f03c21ad200cc017004628840038a2f017a0b8400c83bb023600c447481868063001c51780bd002e006422e83ba803300c418e8a1b0032244c0c6818f078601ba018c0231442005c18c4019804628844918017804628840038a2f0812272c1ef818d0312005c48981030bee17b405f806c802f008c5108007145e10244e5800d08020fe41ef818d0316063c0c481030bee175c00c831d0062005c4b981a906e60dac513803f128205bc05f845d02d604d42bc80870de5005e0118a210086005a018c023062e2882011c09f000e28bc0118913018606340c78a1b064200642ec865d0061027e00380bf145d01b62e589a700da2772011c023013d030e1ef8a1b000e28bc0c6818f03120c8427c8019147a176c20585fb0206272a04fc755013d02d60f385e901570a840be40a388e21c4204ec0bf08ce0a9a045c0bf0779001e0038a1a80db01b406540838096000a036c229142900ce1bb8272802f24345134007831a) (ReplayFast.packedGroup 6 0x1c01480fb008a028405a84fd01d208a448f802b02fa2b8c07981f0805713ec01540e9993203cc1f340b5823e03cc2ca40a181b20dc427e807f807a2db2006c4fd0019014612282290d9e088402888f080a7079c24a80b4801b00340748007001a01fc48f895908660f0c23983a9022a081c07980531d5e10044398337001615e40ba84fb014233741228100840f06e46dd8c73045218dc1a38dcc822b2b2c07984fb15a503a607d80d906e2263a03fc3a9041e36b2006c007075200a403f8dc8800f03ec014800d000e03a41038115042e0114769803d16c1085e6de8ed3032300fc5a3411581f600a40c88115008a3b4c10ac03f16990456022821509fa045210ac1b91da6015c0c9c03f169d04566e781150456064a0c8c1911baa3b4c0d3c03d16ed06460c884fd007a06e410a803d034e05f41158e3a842b3b4c106c05716f5069e67c8b6d02fe058c4e2814f04fe11240d38e3a8323064410b4207840e2b74769803f1509081e10380451da600fc541420795d613f457185eb0da20f7c18e853915d903a600380e9008a3b4c01f8b44822b00fc48d83c51da62d3a074c0291b5e031676988d6800f00340148007022a031471080451b7d031627e80fb005203a40dc8207041a023c31480450cc6377c06288f6841b00a407d8207008a31da103ce3709f608347274115800e00a428040e9959e01145754007801a001c10384fd01d203ec10a822f008a36ec11481b9001e050c0be8dc5047e33440bf8114845f323427d8c95041b0dec30586d0840f0034003898301d303ec0148add191e37bc10682290372003c0a1817d1c4a08fc677802788221672003c4fd000e0114003800d004e03a41198aa50372015c63d40e9846631ca013c007001a2b1c63781b9078e36cc1a38637046236d2003c00d005215d400380e9004e25ac0f1caa70372015c653402795c632645318a5f03720f1c013808e81d303ec0148df915b232140dc83c71c0a076c37180e8800f15d400341938c5204aa006c5cb09fa003407d8193046e00f41b88dca8327003401f8192836b2d7c590820716d1064e022822f021e08cc11a410f81b22d12006c0fb005213f4087800d01b22dda006c00d03c6064c0da80d916da2d6447d8b22836b036407b800d16da0cbc3a484fb0369043e2ba803d000f001c6de8daf1baa28ac0878c74847701145a44237808a03645a6423581b22d1a117c0d9161908560228ac880ff01fc6ea42118bd600ac68182931c9d01fe03f84070a51038e11580e2832337640c88acc83ab076c652419386e2326207dc1d50052064c108804501f508460c980f903aa2f82100c0431ba90756014819301f2010c0208dbc836b34245be85b515dd064e0ea8029040206d40228211042a306c0798192842b00f458080d9152e08540048ecb175605f41158c1e842b300c4b58b9483ab08540da8be1045e13f45f18be701e60752117c201045e03641198b8d00123b2c11a822b17d508d6547817d174508ce1e38229123618a43208910845f00fc57c4215836a00a45f2421189fa303a013c0270c5106d60208029036a06de0218dbc836b010c0da40a198ee31f40508c72836b00a410082110aea289c515810f1baa13f427d8dc901e6376a087c229078e009c3148641011e067c0db81b5021d08460148211040231d410e8214804f198c7368307060a0ebc01383b0843b08ac6ec42158012085210bc4fd1b91043e11082230482043a10acecb01b23354109c17d1599009e24f847d08420e240134211808200a401d80431695083627e8e148403080410685c6841f36c448f84070dc108360218200841701146d6420180522fd4014810283eb01046e441f3845205f20f8c4fb15dd078e5b080d915b9072e27c8e08832713ec61040299352042c01481cb121a064a0e5c0290082068e48684fd1b95019e01d8b4c805313f40e581f1060211d4449802906e6019c69e8d33068632da014c1cb0052072c0d181e303e60d0c0208ba083e7072c0d181e300822ee20f1cd1f068632c20d1c1cb03c607c40e581a31a45072e27e89a90395019e765806703cd072e0e581f3040224340df834302b907ce0f981cb060211d444981f101f2082c1b7804900ce000a0e5c1f10b6a0c041a281a3041a07d40d1820f037206fc0e583c51379083e0208a94841b16d46dd8acb1b5a06e447188bd18e5068e47481a283c701040f141f1935207c2105ccd3068636b20f8c4fd041624340f88b48841724344dc4209807a2d5a101c03b17bd080648681f5808230020f9c90d1b7507c60208afe83db161436141eb80762d220f1c90d1779077656381b901a9075627d8bec83a713ec6e241cf87962b9a0e5cdcf008230520dfcdad037b01045f9410f851e043a0ddc1f51195006e281801a8357116c470415f830e0ca40af41a991ee15b42a141a784560f1473741918372015a0c7c2290441057e0af8318831704740d9888c81eb03d43414057878a08ac2d18056831308a41e388c2830b0ba441d41138642044a0afc15f062d05f60dc824509d105ee1a082c905e905e601f8b0c82e301046ed416f808a366a0b0c1d302a9057e1fc81a882bb01045d4415989fa37b208fc4fd1bf10456208811e80d301a423183be8223045408f40b3817a044202ec48b09220eea010c2190742017401080b282a3)))) (q (q (ReplayFast.packedGroup 6 0x2b646f783eb06420292083c23f1d2618f450181b507d6041c75b8175089204e20daccef032231020d5caf11a16389c4528caa835313e465440698332121c0cc80691a5e05c669284511896222411f81fd10fa2acc09f8cb105e6268209fc3eb027d01a60cc8068801f05c412c87cd06fa0b04007406983fa21f403482f3008a22aa034c889047e265c0348e9309f2190c62c81951a8906660108002832308a432d819480430dd40fe8021128906366dd8e1f120e38620c5cdfb1c8a372c64d8181925239020bccb5b007a36c20b8c7fb012505be1f589cc8043024401081ac82db053c150802a8273055427b814e823b047423b84dd027102ae0bf85e90156053a088c4db09ca104c08840f7808a03da050c0bd0141009e1e4833a801f003c013416b891e11da09ac0bd000502ce05f80d908161cdc0bf85e501650476259847709ca104a053c0a7156d0096205825511de01b4012811c80db102c03687368263010401e8af681e709540c588ee8143102c1e0407587920d52034c4f91ab9005e00b83cf00d100ae15c828a8023004400684fb005603e4119804501e60282015c02b0021004e5c888bd15f9004603a893b00ea04c409a8919001603e47698333002200341ec890101f608e42d186290c820674110854d0aae22c44c28013002a1ee209ac3330022011455c4131826201d603a80fd01d2011407e800d028e010c45e8b8c81e73b4c63e407581fa036a013c5e901e5003e23b848f029900360058415008a002c03a8d6700160854005800d0666004456781b905963b4c63b8229001e050c0be8de3047e009c66b4075808a01d2087c8bd18ed01d60d0800b1ace010c07e8be6806b00d40288daf006a01441b885c480a300040228035007e043a01ac01100a200d409a8d3e806b004401a805102da05ac07c80d90082228c27d816f124610440b8828300ea08a42a94171800e32ac47d8d0a82df0dc4610416d8016388407c80d9034d01460088d25002200d4028816b114613ec0b7816d124609142088cd482df25c4654416d91e631d20b5c011006a01440b58e251146323c49183df082233bc12286c91c4505ae27d803480a3002c7108d4f01f203644518b77194613ec72789230822340c3fb8050826b03e406c80f7807a2cba03ac03d162500d601a8011062635fc07c80d9038100d603a80111b7a35946928011028e31d407c80d9006901d6008800b06263652008c04501ee01d400880f901b2228c0bc823301ff00fc59340f7801601d407c80d9042901d607b8011026a228c0b580ff0a8a0c2403a803f16d62c440da892308a208a412283df11820eca0b5c0d90b6a228c14d832f0f82036a07fc29b0016248c1978411008600fc60280ff16c504d600884fb06e2010c60540f7808a00440038d208023011407b80f9062603640088101166a316c1a481ec820303e42e54011801603e406c801081ff1f0406c40f7862604c2066c65b0d8d004601f8b3c8017004420485eb00150046005874b00210286022803f16a1025649d8b3b007a3592044c045032101d6595803f1a7d004607b801100ea03fc6db407589f605ac00880f703d2357a008c0f700160ea41848075002233740228210802301d4008800b0bd6028420083df0da20c741b8825f01ee0c341228095019a04047298aef1d2618f40448a03117a252c1f3410180160c3407b825f0da20c742f583df0802028403a8011048a0114066cddb1b8a37a407c86e70cba00fc5018b51020e11740ba8578812b001c6aa80451a5901d627d801181ee05ac008816f1ad9004607b816b01ae002c2f580a107be0dc412f86d106f603dc186816b04b601d41248095002201146ce8abd1d2618f4501894b03a222f46314011833206ac0008505026a170407d8239113600443d78897113222542dd84310199025607b80951ac903ee07d82290201039e05f891f08e625640a980e7092a143a0b5c0fd001503de10f800a81e709640c081548113011402ec03d16f900de01b8e7e806700ec0208b348017002c019890d00ba2f4c05f84fb01123082005c0bf01120174486817100ba002c4868041121d002e02e80f30016243431540f38082017407b890d007603cc5a5416780762d2a02ac22b0b2601520afcb35117a316a08fc22918c5045601e8b7e820308b468d40fb989208ac634405d80ba02fc044405d80ba010c355405d89f60172074c03f0086011457c40db808601145f040cd8706036a058c0b7138900460c68010803302e400c4095812a0172050c3f90141025675780950da20c746618d6d1ac235ac68888c50c82198c490405f8b2606a202ec045006619f2024c03b016100ce05f800b06260a9426d845d01d200ca005c409001500ce00181670091002e491840905c23ac402f82e308120c3405e88cf006607ec22e80cd00ba060c0b680fb0016000a07dc2fd02a503ce15280e9817e136c0b5845d009102d6239895900a703cc029402b808a074a006c0f91b7d001e00080fb0052001c48f8959086600344e8802b016a13f44ac891f086606ac05089d1008a03a2079cecb01ce079a074c91f1596373c11584fb02fa37442058cd2816b00a407d8007123e2564219800d13a200ac0d580a109fa082a015c1ab0142047c0d580a109fa2b8c71d822b00550286200815e805705f4015400d801a) (q (ReplayFast.packedGroup 6 0x1b6202cc00f017e01a436c81b3111208fc02c806d00e6029c769887309d1029e444823f0db206cc274822b032501ce02c806900da1b640d98889047e242c10e84e880db1b640d98889047e242c01e8e930c761884022806d1da6050c0ea819a80db027c0cd406983fa21f4007802b00b2021403686d90366242c0538ddd15aa371c03983211da601a463f40a7801e00ac02c808500da1b640d9890b014e3b4c0228af11c4e32ac1908068814f011408a406d92161f0c0364085804a04d2039c03f16a501b602e8d0a80d30214047405d80da3aba02cc00f017e07f443e802b00ba242c053805911a6017436c81b3068e01140348ab31da60c84440864900e61972053c02b05e6254a034c04501fd0176444823f1216003c6ab8d250506089431e85d9017e242c1798cb91a4a1b640d98d3f00ba2adc06c80f680bb0c8443f80f71da6314a015c00f017e0174015800f0016082c0fe887d00d21b640d9805d005605247698045012736d46d58ac701aa31ba034c9970057003c05f8093001e002c03486d90366222411f81fd005621f40a180b718e501a636c81b30056222411f8093028607f443e81491da601a2049c04500b900ae00780bf001e0174444823f03fa236443e81bb1d5e029c049802b02721f8c1af844904fe19ec02283391a520d1c690408d9346372202ec00f00160ea444486d9047e06cc485808d0162050c476808d12161b640d98889047e07f4007800b0286017427c8c9913a2034a02ec05d1bb5034e007800b193202de769813e80bb32a4769805c8163072c6fc408d9216003c00589a51a8d003e07e8001033202340078500811b003c0cc808d041602340228db31b6a36ac1a3852d09f2333c1798db6811b1b6469a8daf1bf238140ed8e071bde06cc472832103922b62007c0b70332003c0fe86d900361b640d98889047e07f446c80a7011a08640cb80b101a604340a1857681a7351c0a18c9881631b6405380b10392052205dc287032e037c0e240b7816e066400781fd0db2006c0fe80a7017621f436c81b3111208fc0a181fd11b2023410c8197029a00ac0b184f9008a31f205dc0a703fa1b6444481b3047e050c43e81fd11b21b640468219032e053401581630351029e0fe80a6816f02dc00786d903fa13e400d8d2c816f003c0cc800303fa06ec36c801b01ee07f446c81970fc6029e0bf87fa80fb0f0c482400f80fa03c428086d90366222411f800f00fa02dc05380f10176050c63b40bb816e01140a18ca2814f003c03e8d2701c2165a03ec0fd01e2003c07c807d014e36ec0228e14814f003c07c80a71b7a36ac6e380f9016e02ec6388cd107d6266c34588890c8608fc0c740a7801e03e436c81b3016e029c0228dee814f011471381b5191d01f60788117001e03c403e8889047e07f405b8171016e099407b8e930c7a280c4b783eb01a622ec082817518a6048c053808c81e3003c070c1fd0e220dd40a58092815736c40068dd480fb0444697404f808a334a010c4f91b89003e0278021001e01f445e817880fb0664010800f01c201f40fe88890db2236411f81b3015600240b1883b044e13a2055c107169a00fc6ea407d801e05fc05581fd0ad607ec46c802b00fa06ec0588133052d03860108199090d008607e802080b3259469f4021809e003c45e814f004201641048dac80b307f4015817500b2038417986d90366222411f80f102de034c22485f70e2218840cd8155168a01145ac415583b2050601f8dae81e3333c5568b1f064207644728cea81c321146d540599a3e00f45944037958e36d44548cce8043013c0078059029e22f4224800f01c20bcc0fe88890db200ac11f81b302ea05040108227044218ec3108037033a348c01e8b2c806f05bc2748154804307f446c883b004211dc2728489006e03c20aaccb1007a2c6a0a7c00f117a05260fe813f827e05fc0154059801e02ac0a48711029e045c44486d9047e06cc274822b00b1053e388800f015605240a7815503f205840ba80ab0376071c0c1816502a609fc44486d9047e06cc11284e90c7a08ac50180d304ea011466d415583f205840ba800f01560524444823f02aa089413f815302ca233c06f41558c7a280c06980f71961052600481630d520ae40a4414f815607f409f414985160a740c240e1896a038209fc1b10eae0b04015405996e600f46e7402b8126023414481ac801f03f40cc802b027e0664015800f1b92045c6398dad1ba611446dd822911f1003e0cc802b001e045c1798889047e011464c8a631bf233e4114818f0c8218ec2f986631cda188470a83c70312067c183830501a20f941c48059093e039209fcdcb008a38da007c04f001d04760228d46822301146ab402b809e00aa034c4f918f900ae0158069033207f444486d9047e06cc00782f3022231dc0a18db0822304441f5811d027e31bc63f845102de399c0ba827f012605540a6837d02d504fe1f5814908a2266c09f868b158e190c0c74149828636e208ecc75159a05246d74111999e050c61d402b83fa21f436c81b3111208fc0348199001e0bcc01580451946050c7014107808a069a015c6d9036622240fe88d9008a06ac0dd8106801f07f446c8889033200ac00740ab82fe05b42f4402b82fe0664088811d0bd202ac0a78169005506d6141806a820f08fc0838ce5190a) (ReplayFast.packedGroup 6 0x1044d04019803a008400c802d0da5006600a8019003a008402580d901ba008c4e88136804723543674021803a008403e801917be036401e8afa8043008c00e8019002a00840178c2b17ce228c5cb89291849008600c8023003a005401080f90eaa21f446780310b62251c05d80df0b1e161c157846d024a0532018c46f09f20114610402188ea00bc27c8c290eaa233c01080de805f228c07c819101b204da011c01d003200545f88023181a2f844518b911252301a011c02301b6300a011cbe1114611d45c88c070452138c13f84f90e86302a010c2870e85007600e801900420104021803b03de2d2a010c02d003b007400c8041007636ac0108b44803b005400c801d004601041004023861201040218dd71b7a02344a38cd507d60d446ec401d803200540178023003900be00c80151146010401d802f08d2064463d402f968e008e0028082804303e406c401d8082019a00cc019003a171c00c801d17ea00b400c801d17ea00545488bf717e200845ff8bf917f60f14454859300da2e940188b8f0bca2bea010cbf108ea13e45fe82e500f205ea00ec043003200740168102803b005400c802100e201bc00e8e0d1c16383c6d8806d0b26321c4b480631da62d6a00ec02f09f20c840438097006e008c1e284ef00da164c32e86610bb21a9429f80ef003a06cc47780411b6d00de0208036812f22a40114087808236e2038c103002a224c180835f068a01bc19083030cba19a418884f900e20fac2c640718082333c47a8db680df01046d5405d87be0b3a017c0411b65008e0208db480430104563401f845204f200cc0230042007c00a802f126e011401784f900de13e41158a8f17de2fb402e8be9007e2be45f0806d00be2e341e1800902c60062037c47312b22fb42d8805985ca124c2d2402f983e08ac0178c2317ca1a6c60e402f88e62f9460e84e304fe13e43a18c208047010c0208021017e007c00a802304562b3401d8b4b1b7a0c840378c750012058c765802f0a6e075c02c827080df08ac3fe88ac80db14d44564023803e3762010c015003e008c036804500462f9c00a802317d606840108a8e80db068454b8c1f183602946014023802a007c02080431bb237540d08dbd014a2b3200fc02d002a007c011806d034201bc038808718561a6c6124087878a029454f82831cba190c48e4071981a1a6c603406f807a2c1c03888bd0b8501b60118301068a01b4115806f13322a6419089550cca0c0a037c475007a2bf442088b480db11d401e8b0709f22104619402383422f9c5478beb004302945f0401f808202640108015003e01b40d080231bbe3794115806f0cca19842e486430d4a067c43181cd03ae08fc63b81f7010d01be56788ad021d008e18483c5014a008c56a8917123a08ac2e48643033e067472e8863040a0a3c14082610c2901b66df80150042026400f8dc71b8201bc036401f812e007c0d08067014b0c8411580a5078a22a408985390cca19841f086430d4a39740618862813301046f0809915a200546e180f9064213e46f580b1120a22f42a540b18cba198433485d90d0e221c1ef83eb01e6336a010c01501620104010409780762d1a010c475016e210404b8469004102de23a817b05ca00ec5a38b4d1506044c5a840b1802a010423a809909f221046f5407197d630b44838c34803f00ec5414017802e007a031c063105601c2052c3c51209026601d8b4e810b00ec5a84015802a270400a8075921a1462034c043108501661e18018802b01a40df806900b2005460c8be300ea24a46094075972600f445e8afe80e701146e5401580d2005402181f480df08a40668074802b01640348073014a02140f780990456063423880bf1daa08ac00a827f0506054c6e68c7302ae0f340e6806f01a100561158015079a32742718c72814b01cc05280a780020362052c05900d201cc04280990456063407c806900b23b4c052402f85e200bc41d40a5845606340c5823907b20f1400a827f050637346398593028a22cc22482d302a500561158e5d01da19040a885930be6198c035886f019e005457240998082373a042c0411ba501ce02081eb00d301cc0348085121a01145fa4085808201a60398bdf00d201ce005808500e600344868c1a80e701cc042890d012602640a380451265024e02288c6810b0104039c073121a02145f088a117d50216005800d183501ce48680730086002c0558167028e31d400489b080e724340db406d917a31c202cc06d00b206f4039804500b101ce0368059121a1712036c06d00e6016408c806d00e62ef40008c1502b630442348c0080db0164039890d0c5e011403640738082016602c80731b5901f607c8bf080e701645ef8069921a1ab202cc00100b22edc235895e80b30164039807d00d22f8a03ec00b015601f40a381b717c101f65c6804318e901ce02c890d1b7631cc1148dcf079a196c33282ed060d01b60058c1f1806228460d405980b201b445e8af9008624345a5406d80b23b4c5a440698086372202cc9b5121a00ec01f8be48037003c05f801b00b201a436c81b300da2d1406c8ed3012501b600d890b028101a600d8d1e80b30114007802b0036242c6f780c5010a242c67286d90366222411f8c85007a2d6406c8ad90642029443f83df0bb20ef432e807c803700ac02c81fd0036))) (q (q (ReplayFast.packedGroup 6 0x2c0258029048a013c05280bf0172037c00582451b9e002c431812d0c76005c03a86a11b7607346e640df8016373c16186c0817f00740258029009e02940058041017e00f40518afe817f002c02388bd00ca0914005817d0d76076c03140a58146008a027c4fd0053012c014804f014a00f459240a5820e013c01e8b3f0d36007a027cd11166a041c6b4801f00aa3582014c0a7117a029402780bf018a008c00f804109f200a205fc0a300950296025810b000a2ae445e8ab1154624a4560404f8016358c074804b814a0204052804f003a002c02580bf117a029c0228ae303e6326205fc00b009e0474052404b814a013c02540a5809e002c6b18dc9010a002c691801d1b9e08ac081404f89fa025405284fd009e029c55c404f809e03ca052c04501e5013e027804501fd013e27e801f09f2011449d88bd0053316c06f8d60803b007400d80bf003b002c67f800b009e33e4669801d014a242c0ae401d8016013c67c8cd3075200a400e8d010d3633f205fc4fd009e02fa083c10b0009013e022804f00360dfa027c00b009d041602d8d70820705f40538aca8203002c06a40ff801605da04fc09f03b207846eb40fd80160372078c1cf19fd03be0058bf28003000407740638002018a070c001111503662e484f4800b001407e8008800b00140808b42800b03640028da481b311c408180e0800b36240788d9301fe001406c40ff9a3a362456280f11b2613e407f8da881b3000476588bd01b2333463688a5158903fe0788d9301fa00246bd854501fe369400f80df002e31b207fc0f11b260c846bd801f09de08ac07f866480d3002c034405980b201fa081c0411add000e0008002820300f46b740f181e200040058da51da636243e98c6c81ff25546b740f18d2e03c207ec0451add013602688d081f302f408e40d581aa36b207ace030452328a079c4fd001103c6486800881db03b400440ef807a036459c40ed808a358402180c5007e1f4c0af40eb801600346bb40db81b6007a074c04101462f42043c0871a3d036e04680da81c31c4406240dd808a358a025c00b0095035602d8d72819f13f43fa40cd80161aba00fc01f1a3502fe0168008803f35ac00f8d91121a02060228008803f35e405f8da11ad6361400f8c6901f625540ca401f9b4e02fc6d08d851af2007c665808102022b0a040cd8501f235ac066803d0101007e6b581db019e2b0c190801f007a31a42f28b40819f35ac2da803d168102fe0168009008a35aa010c0bf08e60082066c3a91b0a240415d40c1904e076c0ff40099afe345c00480c11aca00f445e8b3a8183035463140099b1636646ba800901ba3652004c0090182033459d40c19daa0302066c1d91ac900266ba8d990456067c31286a3018236646cb80cf07860f14004851b0b260332067cd97033e13e46cd86270d4a18a473680c11b3209c47608543061e223c2c885931b3a0b9422483ad1daa3652060cc631aea36641e682310182199433085f50b92190c35284f9019e03440ce819f044608842a08299040a0ac409440c19b320f341828d97061e0d446ca80c11ac9037e1e6822b115a199433085f50c861a944a180cf015f088c1108541024e02ba06ec0f901ba2af406c809481bb08ac1e289050cca25546b240d5801636543e980b6818335fc060800b1b160ea46ba80d5108e24a431480cd0be6198c1e180cf120a0c141838121157a0c7444782f901b7010406240d7808e0252004c88f00120f0c1e28d95001602fc6c584f91b361cdc1de83fb01b2058c2df40d5823e35d205bc0b70189034e46d8da2819b36544ac8d9c818b21dc5e787ed018a2f545e680c9078a008c48e822b12aa2f2a064c0c9182a243449f40c9802a1fe2062c697005a2f4a061c007004502f6485801481770f1c3fb40b98156358a05bc0410d2e359200cc01917d902c669e80071c3d02ae69180071ba50296663890d01ad02067698b4080df04bc6be405b810e243402d8087007a0294486804516b201bc0408ed30fa63212052c90d0016092a04cc34f01d5021e0ac84fd010e02646ff808d0379026604384fd005a37ea04bcba907962a52049c0451c75018e0318ae4811b0f143ad408789fa0422042c03f0475020e11680f9079a0c1c46e8665089217d441f408181f237ba03fc4fb09fa387203ec3c901ea255a03cc4510acd01d64868c72802f0d9c05c801680e31b146d6406f921a37ba034c90d1c41016627d890d1c4900de01b805880cf04b402284fd1329018e06c8b7080bb0104609405981d2059c5f240519322012e022807e8093002c0554025817a009201bc041012500c60078d188037006c00a402b80560052017c33300a1003e0078014804700540118bb500ea0202011c02308c224340344023802a01044cf401d9976002c65b40198082021200ac019002a2ee40208d1e802b006400e892f004600bc016801d00322edc0118a8d178203e40988ed31712006400a8321078e10645d080f9130213e43d985dd178e0d7c018402f803a00645db80f901b204c2011c01d00322eea00ec01900d200b400c8069002a0064011892b005e007402080f9196203244a3898110662acc2ee835f064200c602e80f2805f03e41f5802f0eaa0364451823f04ba0124461402f80822acc4548d2a804700640208d20804316c402c83be803b) (ReplayFast.packedGroup 6 0x1d2418e80210019005e00f8019121a00d400a84fb002e32a457782290035005e00b801f0032243401a80150e920c740f1801f0032008611483c70fb6153c320801c802f007c4868035004200941148017008233541148212804b00545ca804118e9008600c890d006a007c00a87d30bd61b445538c4107be0c740be85390435007e00c890d006a13ec00a8ab70046314c6aa85eb0526077c1ef8cb90bfa09144a5401d834a063a00dc29102550066486800309f600546a78e4f006a328c07a8aeb037205f42748d03047e1d2407083d9047202ec3e5883c8017002c006806880170014005890d00b20054647803515ba34fc11481b902fa13a4677823f01c2388c0908076802f008c5d5817d152d004e00a8b8702fa2a2a005c00512ca002c01780150022001c5708c97045205f40218cf705263032005c02f002a2594008804508a2002c6688013045231c2009c02f02fa2b22005c293007e010c00980c90196026a002c017000a002c0764017800a002c075800880172434002c003000200546308d8d1afa001406e800906020d14041801e800b00040028d150002358c141801518c208a406381db1b1d000627e80190016358400184fd002a00640058c5b1ace000400f400b803213f4040801909fa13e41848015003a31ac00586af0036005a00ec003003213f400a801f0042359c62d8d610003000400e822d00fa0f2427c84fd032a22b42fa86430cc2009c35280ae8043000c27e8019003e007400a890101f60094002802104fe11d43a140218006006427e8015003a008411184e30c86344c01880ad1891009600e813b0043000c00c84fd002a319c6cf801b1b05007600c84fd002a3174001801909fa35dc00c84fd003a006400d801912ed00760828d60800313f400c80011572007406280a70065007600184fd002a316c6b380a7012a0dd43d98d608003000c00c84fd000200545518abf1576006e27e8045008200243e780c48003006400184fd002a011401e804100120314053800116161f3c59e40198006003a00ac003001e008401e8021003a005445e80f6802b006c00e80190042005445e803500b601140128a8703720832012c003001a2dda010c015121a006400d8015006a0084012803f159900961378047007e00dc368831d013e02646eb4021804222f45a240218032005401a8049003622f45418b270372015c5a7401d921a005200dc01500360184486803d117a2d8200dc8bd0111005600c801b002a13f46a684fd1a7a008c45e8b2d007e02346a34015803213f400e80151b76076445e8b5e802b006427e801d002a271c6e740158036006427e80d5002a008404688bd00a100861158be30386255427a4015808200ec00a401d803213f400e8ded000e386c1158039018d007600c84fd01aa008400c801b003a011427e803d117a2db2010c01909fa006c00e80410686008401e88b90c5225f445e8b728043025c04680f0803b13f400e8dc9117a021200ec0cf045603640cf401b8032000c27e801b117a2dba00dc003007a372a00cc0190036000c01e8d668037006400d8019008e00ec04a80c5011a007a00dc03d1ac1006600c88bd166900660408003003222f459e4019917a036c59c401780fe01ba00ac8bd1691002e0698003803a13f40108019003a030c00d800b000603bc5f18c190d360322001c0150202002c0208dbb0082002c00d803b1692005c63982291b9e000c01287370786028400a800b0172008402f84711b91005e00180250e6e0f0c00a800b0172008400d8dcf0456017c00b8dc8804b002c096801c80430064005802100ba3732010c4fd003b00b400a8019016d006e0118019801600640108173003213f400580211b76002c010801b16920064055801d1b9e01546d64021803a006400d800b00b60094003803d00422dd434d8b72804b006400d800b007a0792010c4fd0031007600c800b00f600f400c801b0016046a00cc01b0032006c00a801d00422c9406080e3003d008600d803d0041007600d802100060054141801c80430054005804b1ac5006600a8b370032040200dc0210146006c00580668043028c00d80150012011400a80cc8037028c05380b3117a000c010801b00b600540058101010e36d463781dd1b55006e00a801f000a005400480a7008e03f400d815f1a2235a455c806d1ac1006e0408015802a006c04540158056027401483fb004a11740c3801503fa0db40548090804b253c00dc3c3005600b40128029004222f4001800b003601946f68dff1bfa37e402f8e008053006c005802b004a000c5ab803d0051012e00c8b348053002c01280031b59006601e8019003613f423880d68033253c01f84f9008e00a402980a1003100a600182030e2236ba012c0250269007605a8004800700a400d80030052002c07c8d228007012c01e8029017a012c0018229008a002c5b688bd1931000e025803d0016012c001801d1c92241c723401d8016042c0494003809600a400e804f047e06bc0d98075014e22f4001819d0c52189c2f9863f1cba09fc14180e700162ba401c8915194101d6005819d0c4e18fc72e827f0506000c0738b74809f00a400a883509d1012e005804b1322002c0148015003a029c45e8dbb159631cc114804f128617c43138835011d013e00583cd1b9d012e05e8029803a)) (q (ReplayFast.packedGroup 4 0x3c00080051b550006001800d001e000400580050c5a01c2006c003001e00146d84009808a002448680010017000c00780d50006001e0078005800a0034000800b002a004c0038ca100220a0c639401180060034000800b002a004c0088c99193e326c72e864112fa3232009c017003200340088005000e000400580131c7e02b40584013802e1b1c0098e6d0be6002c00d801d0002373a00ec00d0002002c0028283125200f403581b900c5005e00680050b92005a009c00d000a18a43208012803700640068229000a13ec1e48567004e03442a0854308961d342bd86cd01c639dc02640198006002c0008005002238dc00680071c8a06040d14011800600040058073000200540058577001a001400886830d16188400bc6430027007404740118002002c008845101ca01e470d4011800a002c00080450155003600580011a7a000c0008015001631440118d49001a1f3c6a3400d80020434005c005002a002c00b80110c92008c00b87d300190046002800b002e003411980050016005c0068011008a00542a54011800a002c0088017001a00bc3a380190086004a00cc0050016005c02180150b85004600b8011000e00540068749063a0064149801b060a198402186871d562e7a00dc01700220054006829300861fc200cc0170022) (ReplayFast.packedGroup 1 0x8003000a003c004400580060004003805a8003000c0078001002a001463740018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25368 : (runProg 6 (evenMask 217) (s25368,get4 s25368 0) p25368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h77 h85 h89 h114 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u118 := (R u116 (R u114 (R u113 Z2549 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2550 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2551 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2552 113) 114) 116)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s25368 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5197,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1206 32),(R Z6398 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2226,(R Z7128 u98 98),Z2226,Z2226⟩,⟨Z3434,(R Z7704 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u5 Z314 5),Z5498,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1479,Z6712,Z1479,Z1479⟩,⟨(R u48 Z2352 48),(R (R Z7238 u89 89) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3684⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5872,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6893,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 (R u114 Z2666 114) 116),Z7369,(R u116 (R u114 Z2666 114) 116),(R u116 (R u114 Z2666 114) 116)⟩,Z4741⟩,⟨⟨(R u77 Z764 77),Z6134,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z2030,(R Z7017 u118 118),Z2030,Z2030⟩,⟨Z3141,(R Z7590 u98 98),Z3141,Z3141⟩,Z4928⟩⟩,⟨⟨⟨Z179,Z5236,Z179,Z179⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6457 u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2247 48),Z7150,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3488,(R Z7741 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z377,Z5614,Z377,Z377⟩,⟨(R u96 Z1548 96),(R Z6750 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2403 48),Z7264,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3759⟩,⟨⟨Z565,Z5998,Z565,Z565⟩,⟨Z1822,(R Z6922 u98 98),Z1822,Z1822⟩,⟨(R u119 Z2823 119),(R (R (R Z7502 u82 82) u85 85) u98 98),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4775⟩,⟨⟨Z936,(R Z6180 u82 82),Z936,Z936⟩,⟨(R u112 Z2071 112),(R Z7054 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7615 u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩,Z4962⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5375,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1371,(R Z6492 u85 85),Z1371,Z1371⟩,⟨(R u112 Z2285 112),Z7180,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3560,(R Z7777 u118 118),Z3560,Z3560⟩⟩,⟨⟨Z459,Z5697,Z459,Z459⟩,⟨(R u96 Z1604 96),(R Z6813 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R Z7318 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3842⟩,⟨⟨(R u77 Z648 77),(R Z6053 u85 85),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6968 u122 122),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7524 u82 82) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4810⟩,⟨⟨Z1021,(R Z6222 u122 122),Z1021,Z1021⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7088 u82 82),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7647 u85 85) u98 98) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4992⟩⟩,⟨⟨⟨Z288,Z5442,Z288,Z288⟩,⟨(R u32 Z1418 32),Z6570,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u77 Z2330 77),Z7218,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3637⟩,⟨⟨Z499,Z5813,Z499,Z499⟩,⟨(R u96 Z1644 96),(R Z6847 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R (R Z7343 u89 89) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3875⟩,⟨⟨Z697,Z6094,Z697,Z697⟩,⟨(R Z2001 u55 55),(R Z6993 u98 98),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7568 u85 85) u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4906⟩,⟨⟨Z1114,(R (R Z6356 u82 82) u85 85),Z1114,Z1114⟩,⟨Z2191,(R (R Z7108 u85 85) u98 98),Z2191,Z2191⟩,⟨Z3392,(R (R Z7670 u85 85) u122 122),Z3392,Z3392⟩,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5208,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1218 32),(R Z6404 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2230,(R (R Z7134 u98 98) u122 122),Z2230,Z2230⟩,⟨Z3451,(R Z7710 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z336,Z5506,Z336,Z336⟩,⟨(R u77 Z1508 77),(R Z6726 u118 118),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2375 112),(R (R Z7243 u89 89) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3704⟩,⟨⟨Z539,Z5960,Z539,Z539⟩,⟨Z1765,(R Z6903 u82 82),Z1765,Z1765⟩,⟨(R u116 (R u114 Z2670 114) 116),Z7375,(R u116 (R u114 Z2670 114) 116),(R u116 (R u114 Z2670 114) 116)⟩,Z4751⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6144,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2041 48),(R Z7039 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3154 u121 121),(R Z7596 u98 98),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4932⟩⟩,⟨⟨⟨Z184,Z5241,Z184,Z184⟩,⟨Z1315,(R Z6462 u85 85),Z1315,Z1315⟩,⟨(R u48 Z2254 48),Z7156,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3495,(R (R Z7749 u98 98) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z383,Z5625,Z383,Z383⟩,⟨(R u96 Z1558 96),Z6757,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2407 48),Z7270,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3763⟩,⟨⟨Z581,(R Z6020 u122 122),Z581,Z581⟩,⟨(R u116 Z1850 116),(R (R Z6948 u82 82) u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R (R Z7507 u82 82) u85 85) u118 118),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z4780⟩,⟨⟨Z967,(R Z6186 u85 85),Z967,Z967⟩,⟨Z2083,Z7059,Z2083,Z2083⟩,⟨(R Z3233 u55 55),Z7632,(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z4969⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5418,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1376,(R (R Z6524 u89 89) u122 122),Z1376,Z1376⟩,⟨Z2295,(R Z7202 u82 82),Z2295,Z2295⟩,⟨Z3595,(R Z7795 u122 122),Z3595,Z3595⟩⟩,⟨⟨Z478,Z5720,Z478,Z478⟩,⟨(R u32 Z1627 32),(R (R Z6819 u85 85) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2460 48),Z7324,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3854⟩,⟨⟨(R u77 Z656 77),(R Z6061 u98 98),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1931,(R Z6973 u85 85),Z1931,Z1931⟩,⟨Z3006,(R Z7532 u82 82),Z3006,Z3006⟩,Z4839⟩,⟨⟨(R u116 Z1025 116),(R Z6240 u82 82),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2146,(R Z7094 u82 82),Z2146,Z2146⟩,⟨Z3328,(R Z7652 u85 85),Z3328,Z3328⟩,Z5005⟩⟩,⟨⟨⟨Z292,Z5468,Z292,Z292⟩,⟨(R u32 Z1430 32),(R Z6592 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2335,(R Z7224 u122 122),Z2335,Z2335⟩,Z3644⟩,⟨⟨Z504,Z5841,Z504,Z504⟩,⟨(R u96 Z1648 96),Z6855,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R (R Z7348 u89 89) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3882⟩,⟨⟨(R u77 Z705 77),Z6104,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u119 Z2009 119),(R Z6999 u98 98),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3052,(R (R Z7573 u85 85) u118 118),Z3052,Z3052⟩,Z4911⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z6364 u82 82) u98 98),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2203,(R (R Z7113 u85 85) u118 118),Z2203,Z2203⟩,⟨Z3397,(R (R Z7680 u85 85) u118 118),Z3397,Z3397⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨Z159,Z5214,Z159,Z159⟩,⟨(R u96 Z1232 96),(R Z6429 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2235,Z7138,Z2235,Z2235⟩,⟨Z3456,(R (R (R Z7724 u89 89) u118 118) u122 122),Z3456,Z3456⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5586,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),(R Z6737 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),(R (R Z7252 u98 98) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3733⟩,⟨⟨Z548,(R Z5974 u82 82),Z548,Z548⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6907 u98 98),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2748,(R (R Z7489 u82 82) u85 85),Z2748,Z2748⟩,Z4758⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6158 u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2048 48),(R Z7043 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3158,(R Z7602 u122 122),Z3158,Z3158⟩,Z4952⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5261,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1327,(R Z6466 u85 85),Z1327,Z1327⟩,⟨(R u48 Z2261 48),(R Z7166 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3509,(R (R (R Z7760 u98 98) u118 118) u122 122),Z3509,Z3509⟩⟩,⟨⟨Z404,Z5635,Z404,Z404⟩,⟨(R u32 Z1573 32),(R Z6793 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2411 48),(R (R Z7308 u82 82) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3823⟩,⟨⟨Z593,Z6032,Z593,Z593⟩,⟨(R Z1866 u98 98),(R Z6952 u82 82),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z4800⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6194 u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7065 u122 122),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z3248 119),(R (R Z7636 u85 85) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z4980⟩⟩,⟨⟨⟨(R u5 Z257 5),Z5433,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1403,(R Z6536 u98 98),Z1403,Z1403⟩,⟨Z2312,(R Z7206 u82 82),Z2312,Z2312⟩,⟨Z3616,(R (R Z7809 u118 118) u122 122),Z3616,Z3616⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5752,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1634 32),(R (R Z6826 u85 85) u122 122),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2465 48),(R (R Z7333 u85 85) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3861⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z6065,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1948,(R Z6980 u85 85),Z1948,Z1948⟩,⟨(R u51 Z3016 51),(R (R Z7541 u82 82) u118 118),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4862⟩,⟨⟨(R u5 Z1045 5),(R Z6254 u98 98),(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z2169,Z7098,Z2169,Z2169⟩,⟨Z3337,(R Z7658 u85 85),Z3337,Z3337⟩,Z5019⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5479,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1444 96),(R Z6609 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u77 Z2339 77),(R (R Z7228 u85 85) u98 98),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3656⟩,⟨⟨Z508,Z5852,Z508,Z508⟩,⟨(R u96 Z1652 96),Z6862,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R Z7355 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3886⟩,⟨⟨Z716,Z6118,Z716,Z716⟩,⟨(R u119 Z2015 119),(R Z7004 u118 118),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3078 u52 52),(R (R Z7578 u89 89) u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4916⟩,⟨⟨Z1148,(R Z6370 u82 82),Z1148,Z1148⟩,⟨Z2209,(R (R Z7118 u89 89) u98 98),Z2209,Z2209⟩,⟨Z3417,(R (R Z7690 u89 89) u98 98),Z3417,Z3417⟩,Z5105⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5222,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),(R (R Z6452 u85 85) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2239,Z7144,Z2239,Z2239⟩,⟨Z3463,(R (R Z7736 u98 98) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z356,Z5593,Z356,Z356⟩,⟨(R u32 Z1533 32),Z6741,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2389 112),Z7257,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3739⟩,⟨⟨(R Z559 u67 67),(R Z5984 u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6916,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7494 u82 82),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4770⟩,⟨⟨Z894,Z6170,Z894,Z894⟩,⟨(R u112 Z2064 112),(R Z7048 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3181,(R Z7609 u122 122),Z3181,Z3181⟩,Z4958⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5314,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R Z6482 u85 85) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2275 112),(R Z7174 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3534,(R Z7771 u118 118),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z441 65),Z5652,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1599 96),(R Z6806 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R Z7312 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3829⟩,⟨⟨Z616,(R Z6045 u82 82),Z616,Z616⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6961 u98 98),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2959,(R (R (R Z7517 u82 82) u89 89) u118 118),Z2959,Z2959⟩,Z4806⟩,⟨⟨Z992,Z6206,Z992,Z992⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7084 u82 82) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7642 u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4984⟩⟩,⟨⟨⟨Z267,Z5437,Z267,Z267⟩,⟨(R Z1409 u89 89),(R (R Z6552 u98 98) u118 118),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2326,(R Z7213 u82 82),Z2326,Z2326⟩,Z3620⟩,⟨⟨Z495,Z5785,Z495,Z495⟩,⟨(R u32 Z1639 32),(R Z6831 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2471 48),(R (R Z7338 u85 85) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3866⟩,⟨⟨(R Z692 u13 13),Z6076,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R Z1972 u98 98),(R Z6984 u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3031,(R (R Z7549 u82 82) u122 122),Z3031,Z3031⟩,Z4900⟩,⟨⟨Z1101,(R Z6284 u122 122),Z1101,Z1101⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7104 u122 122),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3352,(R (R Z7664 u85 85) u122 122),Z3352,Z3352⟩,Z5053⟩⟩,⟨⟨⟨(R u5 Z303 5),Z5490,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u96 Z1451 96),(R Z6642 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2348,(R (R Z7233 u85 85) u118 118),Z2348,Z2348⟩,Z3666⟩,⟨⟨Z518,Z5865,Z518,Z518⟩,⟨(R u96 Z1656 96),(R Z6889 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7362,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z4736⟩,⟨⟨(R Z747 u13 13),(R Z6129 u98 98),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z2021,(R Z7011 u118 118),Z2021,Z2021⟩,⟨Z3109,(R (R Z7585 u89 89) u122 122),Z3109,Z3109⟩,Z4923⟩,⟨⟨Z1191,(R (R Z6384 u82 82) u118 118),Z1191,Z1191⟩,⟨Z2217,(R (R Z7123 u89 89) u118 118),Z2217,Z2217⟩,⟨Z3424,(R Z7697 u89 89),Z3424,Z3424⟩,Z5148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5198,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u32 Z1210 32),(R Z6400 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2227,(R Z7129 u98 98),Z2227,Z2227⟩,⟨Z3436,(R Z7705 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R Z325 u3 3),Z5499,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1484,(R Z6719 u85 85),Z1484,Z1484⟩,⟨(R u48 Z2361 48),(R Z7239 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3697⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z5934 u118 118),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6894,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R u114 Z2667 114) 116),Z7370,(R u116 (R u114 Z2667 114) 116),(R u116 (R u114 Z2667 114) 116)⟩,Z4744⟩,⟨⟨(R u77 Z765 77),Z6138,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u48 Z2032 48),(R Z7019 u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3147,(R (R Z7592 u98 98) u118 118),Z3147,Z3147⟩,Z4929⟩⟩,⟨⟨⟨Z180,Z5237,Z180,Z180⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6458 u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2248 48),Z7151,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3489,(R (R Z7745 u98 98) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z378,Z5615,Z378,Z378⟩,⟨(R u96 Z1549 96),Z6751,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),Z7265,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3760⟩,⟨⟨Z567,Z6002,Z567,Z567⟩,⟨Z1840,Z6924,Z1840,Z1840⟩,⟨(R u119 Z2833 119),(R (R Z7503 u82 82) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4777⟩,⟨⟨(R u51 Z943 51),Z6182,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u112 Z2073 112),(R Z7056 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3208 u118 118),Z7616,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4963⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5386,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1373,(R (R Z6494 u89 89) u98 98),Z1373,Z1373⟩,⟨(R u112 Z2286 112),Z7181,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3561,(R Z7779 u122 122),Z3561,Z3561⟩⟩,⟨⟨Z471,Z5704,Z471,Z471⟩,⟨(R u96 Z1605 96),(R Z6815 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),(R Z7320 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3847⟩,⟨⟨(R u77 Z650 77),(R Z6054 u85 85),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6970,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7528 u82 82) u98 98) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4816⟩,⟨⟨(R u116 Z1022 116),(R Z6224 u122 122),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2136,(R (R Z7090 u82 82) u118 118),Z2136,Z2136⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7649 u85 85) u98 98) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5001⟩⟩,⟨⟨⟨Z289,Z5453,Z289,Z289⟩,⟨(R u32 Z1420 32),Z6571,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2332,Z7219,Z2332,Z2332⟩,Z3639⟩,⟨⟨Z500,Z5815,Z500,Z500⟩,⟨(R u96 Z1645 96),Z6848,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z7344 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3878⟩,⟨⟨(R u77 Z702 77),Z6096,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R Z2002 u55 55),(R Z6994 u98 98),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7569 u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4907⟩,⟨⟨Z1121,(R (R Z6357 u82 82) u89 89),Z1121,Z1121⟩,⟨Z2192,(R Z7109 u85 85),Z2192,Z2192⟩,⟨Z3393,(R Z7671 u85 85),Z3393,Z3393⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u82 82) u98 98),Z5209,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u32 Z1219 32),(R Z6410 u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2231,(R Z7135 u98 98),Z2231,Z2231⟩,⟨Z3452,(R (R Z7713 u89 89) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z346,Z5507,Z346,Z346⟩,⟨(R (R Z1514 u85 85) u89 89),Z6731,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7245 u89 89) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3706⟩,⟨⟨Z541,Z5962,Z541,Z541⟩,⟨Z1770,Z6904,Z1770,Z1770⟩,⟨(R u116 Z2672 116),Z7376,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4752⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6149 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2044 48),Z7040,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3155 u117 117),Z7597,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4933⟩⟩,⟨⟨⟨Z185,Z5248,Z185,Z185⟩,⟨Z1316,(R Z6463 u85 85),Z1316,Z1316⟩,⟨(R u48 Z2255 48),Z7157,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3496,(R (R Z7751 u98 98) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z391,Z5627,Z391,Z391⟩,⟨(R u96 Z1559 96),(R Z6767 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2408 48),Z7271,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3764⟩,⟨⟨Z588,Z6024,Z588,Z588⟩,⟨(R u116 Z1852 116),(R (R Z6949 u82 82) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R (R Z7509 u82 82) u85 85) u122 122),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4782⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6188 u85 85),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2084,Z7060,Z2084,Z2084⟩,⟨Z3234,(R (R (R Z7633 u85 85) u89 89) u98 98),Z3234,Z3234⟩,Z4970⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5423,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨Z1385,(R Z6528 u89 89),Z1385,Z1385⟩,⟨Z2301,(R (R Z7203 u82 82) u85 85),Z2301,Z2301⟩,⟨Z3596,(R Z7798 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5723,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6820 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R Z7329 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3858⟩,⟨⟨(R u77 Z657 77),(R Z6062 u98 98),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1934,(R Z6974 u85 85),Z1934,Z1934⟩,⟨(R u51 Z3007 51),(R (R Z7534 u82 82) u118 118),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4848⟩,⟨⟨(R u116 Z1034 116),(R Z6245 u85 85),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2155,(R Z7095 u85 85),Z2155,Z2155⟩,⟨Z3331,(R Z7653 u85 85),Z3331,Z3331⟩,Z5012⟩⟩,⟨⟨⟨Z293,Z5469,Z293,Z293⟩,⟨(R u32 Z1431 32),Z6596,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u77 Z2336 77),Z7225,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3647⟩,⟨⟨Z505,Z5845,Z505,Z505⟩,⟨(R u96 Z1649 96),Z6856,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R (R Z7350 u89 89) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3883⟩,⟨⟨(R u77 Z706 77),Z6106,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z2010,(R Z7000 u98 98),Z2010,Z2010⟩,⟨Z3056,(R (R Z7575 u85 85) u122 122),Z3056,Z3056⟩,Z4912⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6365 u82 82),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2204,(R (R Z7115 u85 85) u122 122),Z2204,Z2204⟩,⟨Z3399,(R (R Z7685 u85 85) u122 122),Z3399,Z3399⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨Z160,Z5215,Z160,Z160⟩,⟨(R u96 Z1235 96),(R Z6440 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,(R Z7140 u118 118),Z2236,Z2236⟩,⟨Z3458,(R (R Z7726 u89 89) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5588,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R Z6738 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),(R (R Z7254 u98 98) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3735⟩,⟨⟨Z550,(R Z5981 u85 85),Z550,Z550⟩,⟨Z1796,Z6909,Z1796,Z1796⟩,⟨Z2749,(R (R Z7491 u82 82) u98 98),Z2749,Z2749⟩,Z4765⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6160 u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2050 48),Z7044,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3163,Z7604,Z3163,Z3163⟩,Z4953⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5271,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z6468 u85 85),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2269 112),(R Z7170 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3510,(R (R Z7761 u98 98) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z405,Z5636,Z405,Z405⟩,⟨(R u32 Z1574 32),(R (R Z6794 u82 82) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2428 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3826⟩,⟨⟨Z612,Z6034,Z612,Z612⟩,⟨Z1871,(R (R Z6956 u82 82) u122 122),Z1871,Z1871⟩,⟨(R Z2866 u52 52),(R (R Z7513 u82 82) u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4802⟩,⟨⟨Z989,Z6201,Z989,Z989⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7066,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3260,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3260,Z3260⟩,Z4981⟩⟩,⟨⟨⟨Z261,Z5434,Z261,Z261⟩,⟨Z1404,(R Z6538 u98 98),Z1404,Z1404⟩,⟨(R Z2317 u13 13),(R Z7207 u82 82),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3617,Z7817,Z3617,Z3617⟩⟩,⟨⟨Z486,Z5757,Z486,Z486⟩,⟨(R u32 Z1636 32),(R Z6827 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),(R Z7334 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3862⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z6066,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1954,(R Z6981 u85 85),Z1954,Z1954⟩,⟨(R u51 Z3017 51),(R (R Z7543 u82 82) u122 122),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4867⟩,⟨⟨(R u5 Z1050 5),Z6261,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R (R Z2183 u98 98) u122 122),Z7099,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3339,(R Z7659 u85 85),Z3339,Z3339⟩,Z5025⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5480,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1445 96),(R Z6633 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u77 Z2340 77),(R Z7229 u85 85),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3658⟩,⟨⟨Z510,Z5859,Z510,Z510⟩,⟨(R u96 Z1653 96),(R Z6866 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R Z7357 u98 98) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4733⟩,⟨⟨Z723,(R Z6121 u85 85),Z723,Z723⟩,⟨Z2016,(R Z7006 u122 122),Z2016,Z2016⟩,⟨(R Z3101 u122 122),(R Z7579 u89 89),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4920⟩,⟨⟨Z1160,(R Z6373 u82 82),Z1160,Z1160⟩,⟨Z2210,(R Z7119 u89 89),Z2210,Z2210⟩,⟨Z3418,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3418,Z3418⟩,Z5117⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5225,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),(R (R Z6453 u85 85) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2240,Z7145,Z2240,Z2240⟩,⟨Z3464,(R (R Z7738 u98 98) u122 122),Z3464,Z3464⟩⟩,⟨⟨Z359,Z5595,Z359,Z359⟩,⟨(R u32 Z1535 32),(R Z6743 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2390 112),Z7258,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3741⟩,⟨⟨(R Z560 u67 67),(R Z5986 u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6918 u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7498 u82 82) u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4771⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6172,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2065 112),(R Z7050 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3182,Z7610,Z3182,Z3182⟩,Z4959⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5342,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R Z6484 u85 85) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2279 112),(R Z7176 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3553,(R Z7773 u122 122),Z3553,Z3553⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5671,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1600 96),(R Z6808 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R Z7313 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3830⟩,⟨⟨Z617,(R Z6046 u82 82),Z617,Z617⟩,⟨Z1899,Z6963,Z1899,Z1899⟩,⟨Z2962,(R (R Z7520 u82 82) u89 89),Z2962,Z2962⟩,Z4807⟩,⟨⟨Z1010,Z6207,Z1010,Z1010⟩,⟨(R Z2131 u97 97),(R (R Z7085 u82 82) u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7643 u85 85) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4986⟩⟩,⟨⟨⟨Z284,Z5438,Z284,Z284⟩,⟨(R Z1410 u89 89),(R (R Z6557 u98 98) u122 122),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2327,(R Z7215 u85 85),Z2327,Z2327⟩,Z3632⟩,⟨⟨Z496,Z5788,Z496,Z496⟩,⟨(R u32 Z1640 32),(R Z6832 u89 89),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),(R (R Z7340 u85 85) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3868⟩,⟨⟨(R Z693 u13 13),(R Z6081 u118 118),(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R Z1974 u118 118),(R Z6985 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3032,(R Z7551 u82 82),Z3032,Z3032⟩,Z4903⟩,⟨⟨Z1102,Z6288,Z1102,Z1102⟩,⟨(R (R Z2187 u98 98) u122 122),Z7105,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3355,(R Z7665 u85 85),Z3355,Z3355⟩,Z5056⟩⟩,⟨⟨⟨Z308,Z5494,Z308,Z308⟩,⟨(R u96 Z1456 96),(R (R Z6680 u118 118) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),(R (R Z7235 u85 85) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3670⟩,⟨⟨Z519,Z5868,Z519,Z519⟩,⟨(R u96 Z1657 96),(R Z6890 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7363,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z4737⟩,⟨⟨(R Z748 u13 13),(R Z6130 u98 98),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u119 Z2022 119),(R Z7013 u122 122),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3115,(R Z7587 u89 89),Z3115,Z3115⟩,Z4924⟩,⟨⟨(R u119 Z1192 119),(R (R Z6392 u82 82) u122 122),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2218,(R (R Z7125 u89 89) u122 122),Z2218,Z2218⟩,⟨Z3427,(R Z7698 u89 89),Z3427,Z3427⟩,Z5189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5200,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1212 32),(R Z6401 u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2228,(R Z7130 u98 98),Z2228,Z2228⟩,⟨Z3437,(R (R Z7707 u89 89) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z334,Z5503,Z334,Z334⟩,⟨(R Z1490 u13 13),(R Z6721 u98 98),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2363 48),(R Z7240 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3699⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5954,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6896 u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R u114 Z2668 114) 116),(R Z7372 u118 118),(R u116 (R u114 Z2668 114) 116),(R u116 (R u114 Z2668 114) 116)⟩,Z4746⟩,⟨⟨Z775,Z6140,Z775,Z775⟩,⟨(R u48 Z2035 48),(R (R Z7028 u118 118) u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7594 u98 98) u122 122),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4930⟩⟩,⟨⟨⟨Z181,Z5239,Z181,Z181⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6460 u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R Z7153 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3491,(R Z7746 u98 98),Z3491,Z3491⟩⟩,⟨⟨Z379,Z5618,Z379,Z379⟩,⟨(R u96 Z1556 96),(R Z6752 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R Z7267 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3761⟩,⟨⟨Z568,Z6004,Z568,Z568⟩,⟨(R Z1843 u52 52),(R Z6946 u82 82),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7504 u82 82) u85 85),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z4778⟩,⟨⟨(R u51 Z945 51),Z6184,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u112 Z2074 112),(R Z7057 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3210 u118 118) u122 122),Z7617,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩,Z4964⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5388,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1374,(R Z6501 u89 89),Z1374,Z1374⟩,⟨(R u112 Z2287 112),(R Z7183 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3579,Z7781,Z3579,Z3579⟩⟩,⟨⟨Z472,Z5706,Z472,Z472⟩,⟨(R u96 Z1606 96),Z6817,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R Z7322 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3848⟩,⟨⟨(R u77 Z651 77),(R Z6056 u85 85),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1924,(R (R Z6971 u85 85) u89 89),Z1924,Z1924⟩,⟨Z2999,(R (R Z7529 u82 82) u98 98),Z2999,Z2999⟩,Z4828⟩,⟨⟨Z1023,Z6228,Z1023,Z1023⟩,⟨Z2144,(R (R Z7092 u82 82) u122 122),Z2144,Z2144⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7650 u85 85) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5002⟩⟩,⟨⟨⟨Z290,Z5454,Z290,Z290⟩,⟨(R u32 Z1425 32),Z6572,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2333,Z7220,Z2333,Z2333⟩,Z3641⟩,⟨⟨Z501,Z5816,Z501,Z501⟩,⟨(R u96 Z1646 96),(R Z6851 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R Z7345 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3880⟩,⟨⟨(R u77 Z703 77),Z6100,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z2004,(R (R Z6996 u98 98) u118 118),Z2004,Z2004⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7570 u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4908⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6361 u82 82) u98 98),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2193,(R Z7110 u85 85),Z2193,Z2193⟩,⟨Z3394,(R Z7672 u85 85),Z3394,Z3394⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨Z141,Z5212,Z141,Z141⟩,⟨(R u32 Z1221 32),Z6418,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2232,(R Z7136 u98 98),Z2232,Z2232⟩,⟨Z3454,(R (R Z7715 u89 89) u122 122),Z3454,Z3454⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5508,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1519,(R Z6734 u82 82),Z1519,Z1519⟩,⟨(R u112 Z2377 112),(R Z7248 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3716⟩,⟨⟨Z544,Z5964,Z544,Z544⟩,⟨(R u51 Z1771 51),(R Z6905 u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z2673 116),(R Z7378 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4754⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6150 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2045 48),(R Z7041 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7598,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z4935⟩⟩,⟨⟨⟨Z186,Z5258,Z186,Z186⟩,⟨Z1317,(R Z6464 u85 85),Z1317,Z1317⟩,⟨(R u48 Z2259 48),(R (R Z7164 u118 118) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3498,(R Z7752 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z400,Z5632,Z400,Z400⟩,⟨(R u96 Z1560 96),(R Z6768 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2409 48),(R Z7275 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3813⟩,⟨⟨Z590,Z6029,Z590,Z590⟩,⟨Z1853,(R Z6950 u82 82),Z1853,Z1853⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R Z7510 u82 82) u85 85),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z4784⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6192 u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7061,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3235 u55 55),(R (R Z7634 u85 85) u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4972⟩⟩,⟨⟨⟨(R u5 Z255 5),Z5431,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨Z1394,(R Z6533 u98 98),Z1394,Z1394⟩,⟨Z2307,(R (R Z7204 u82 82) u89 89),Z2307,Z2307⟩,⟨Z3613,(R Z7800 u122 122),Z3613,Z3613⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5736,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1630 32),(R Z6821 u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2462 48),Z7331,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3859⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z6063 u98 98),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1941,(R Z6975 u85 85),Z1941,Z1941⟩,⟨(R u51 Z3008 51),(R (R Z7536 u82 82) u122 122),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4859⟩,⟨⟨(R Z1036 u82 82),(R Z6250 u89 89),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2156,(R Z7096 u89 89),Z2156,Z2156⟩,⟨Z3333,(R (R Z7655 u85 85) u118 118),Z3333,Z3333⟩,Z5014⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5470,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1432 32),Z6601,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u77 Z2337 77),Z7226,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3653⟩,⟨⟨Z506,Z5848,Z506,Z506⟩,⟨(R u96 Z1650 96),(R Z6860 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z7353 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3884⟩,⟨⟨(R u77 Z707 77),(R Z6114 u82 82),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u119 Z2013 119),Z7001,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3075,(R Z7576 u85 85),Z3075,Z3075⟩,Z4913⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6368 u82 82),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2205,(R Z7116 u85 85),Z2205,Z2205⟩,⟨Z3412,(R (R Z7688 u89 89) u98 98),Z3412,Z3412⟩,Z5078⟩⟩⟩,⟨⟨⟨⟨Z161,Z5216,Z161,Z161⟩,⟨(R u96 Z1236 96),(R (R Z6449 u85 85) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2237,(R Z7142 u122 122),Z2237,Z2237⟩,⟨Z3460,(R Z7733 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z353,Z5589,Z353,Z353⟩,⟨(R u32 Z1531 32),Z6739,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2387 112),(R Z7255 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3737⟩,⟨⟨Z551,(R Z5982 u85 85),Z551,Z551⟩,⟨(R (R Z1812 u97 97) u115 115),Z6910,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2750,(R Z7492 u82 82),Z2750,Z2750⟩,Z4768⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6162,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2058 112),Z7045,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3175,Z7605,Z3175,Z3175⟩,Z4956⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5309,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R Z6476 u85 85) u118 118),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2273 112),(R Z7171 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3514,(R (R Z7766 u98 98) u122 122),Z3514,Z3514⟩⟩,⟨⟨(R u65 Z434 65),Z5641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1575 32),(R (R Z6796 u82 82) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),(R (R Z7310 u82 82) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3827⟩,⟨⟨Z613,Z6035,Z613,Z613⟩,⟨Z1873,(R Z6959 u85 85),Z1873,Z1873⟩,⟨(R u119 (R u116 Z2872 116) 119),(R (R Z7514 u82 82) u89 89),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z4803⟩,⟨⟨Z990,Z6202,Z990,Z990⟩,⟨Z2110,(R Z7082 u82 82),Z2110,Z2110⟩,⟨Z3264,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3264,Z3264⟩,Z4982⟩⟩,⟨⟨⟨Z262,Z5435,Z262,Z262⟩,⟨Z1406,(R Z6541 u98 98),Z1406,Z1406⟩,⟨(R Z2318 u13 13),(R Z7208 u82 82),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3618,(R (R Z7824 u118 118) u122 122),Z3618,Z3618⟩⟩,⟨⟨Z489,Z5759,Z489,Z489⟩,⟨(R u32 Z1637 32),(R Z6828 u85 85),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2467 48),(R Z7335 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3863⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z6070,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1959,(R (R Z6982 u89 89) u98 98),Z1959,Z1959⟩,⟨Z3018,(R Z7544 u82 82),Z3018,Z3018⟩,Z4872⟩,⟨⟨(R u5 Z1056 5),Z6266,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R Z2184 u98 98),Z7100,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3341,(R Z7660 u85 85),Z3341,Z3341⟩,Z5027⟩⟩,⟨⟨⟨Z300,Z5483,Z300,Z300⟩,⟨(R u96 Z1446 96),(R Z6636 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u77 Z2341 77),(R Z7230 u85 85),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3660⟩,⟨⟨Z511,Z5860,Z511,Z511⟩,⟨(R u96 Z1654 96),Z6884,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R Z7359 u98 98) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4734⟩,⟨⟨Z724,(R Z6122 u85 85),Z724,Z724⟩,⟨(R u119 Z2019 119),Z7008,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3105,(R Z7580 u89 89),Z3105,Z3105⟩,Z4921⟩,⟨⟨Z1180,(R Z6374 u82 82),Z1180,Z1180⟩,⟨Z2211,(R Z7120 u89 89),Z2211,Z2211⟩,⟨Z3420,(R (R (R Z7694 u89 89) u98 98) u122 122),Z3420,Z3420⟩,Z5128⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5226,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,(R (R Z6454 u85 85) u98 98),Z1255,Z1255⟩,⟨Z2241,(R Z7147 u118 118),Z2241,Z2241⟩,⟨Z3465,(R Z7739 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z365,Z5597,Z365,Z365⟩,⟨(R u96 Z1546 96),(R Z6745 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2401,(R Z7260 u118 118),Z2401,Z2401⟩,Z3756⟩,⟨⟨(R Z562 u67 67),(R Z5990 u98 98),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1818,(R Z6920 u85 85),Z1818,Z1818⟩,⟨(R u119 Z2821 119),(R Z7500 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4773⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6177 u82 82),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2067 112),Z7051,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3184,Z7611,Z3184,Z3184⟩,Z4960⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5345,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R Z1359 u82 82) u122 122),(R Z6485 u85 85),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u112 Z2280 112),(R Z7177 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3555,Z7774,Z3555,Z3555⟩⟩,⟨⟨(R u65 Z447 65),Z5679,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1601 96),Z6810,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),(R (R Z7315 u82 82) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3831⟩,⟨⟨(R u77 Z645 77),(R Z6048 u82 82),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6964,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2965,(R (R Z7522 u82 82) u98 98),Z2965,Z2965⟩,Z4808⟩,⟨⟨(R Z1014 u52 52),(R Z6216 u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7086 u82 82),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7644 u85 85) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4987⟩⟩,⟨⟨⟨Z286,Z5439,Z286,Z286⟩,⟨Z1411,(R (R Z6560 u98 98) u122 122),Z1411,Z1411⟩,⟨(R u77 Z2328 77),(R Z7216 u89 89),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3633⟩,⟨⟨Z497,Z5800,Z497,Z497⟩,⟨(R u32 Z1642 32),(R Z6840 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7341 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3873⟩,⟨⟨(R Z694 u13 13),(R Z6084 u118 118),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6989 u89 89) u122 122),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z3035,(R Z7566 u82 82),Z3035,Z3035⟩,Z4904⟩,⟨⟨Z1105,(R (R Z6353 u82 82) u85 85),Z1105,Z1105⟩,⟨(R (R Z2188 u98 98) u122 122),Z7106,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z3359,(R Z7666 u85 85),Z3359,Z3359⟩,Z5057⟩⟩,⟨⟨⟨Z309,Z5495,Z309,Z309⟩,⟨(R u96 Z1458 96),(R Z6684 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),(R Z7236 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3675⟩,⟨⟨Z522,Z5870,Z522,Z522⟩,⟨(R u96 Z1658 96),(R Z6891 u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7365 u118 118),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z4738⟩,⟨⟨Z749,(R Z6132 u98 98),Z749,Z749⟩,⟨(R u119 Z2023 119),Z7014,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3121,(R Z7588 u98 98),Z3121,Z3121⟩,Z4926⟩,⟨⟨(R u119 Z1193 119),(R Z6396 u82 82),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2223,(R Z7126 u89 89),Z2223,Z2223⟩,⟨Z3430,(R (R Z7700 u89 89) u118 118),Z3430,Z3430⟩,Z5192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z5202,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1216 32),(R Z6402 u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2229,(R (R Z7132 u98 98) u118 118),Z2229,Z2229⟩,⟨Z3439,(R (R Z7709 u89 89) u122 122),Z3439,Z3439⟩⟩,⟨⟨Z335,Z5505,Z335,Z335⟩,⟨(R u77 Z1502 77),Z6723,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2364 48),(R Z7241 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3703⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5958,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6898 u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R u114 Z2669 114) 116),(R Z7374 u122 122),(R u116 (R u114 Z2669 114) 116),(R u116 (R u114 Z2669 114) 116)⟩,Z4749⟩,⟨⟨Z777,Z6142,Z777,Z777⟩,⟨(R u48 Z2039 48),Z7037,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7595 u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z4931⟩⟩,⟨⟨⟨Z182,Z5240,Z182,Z182⟩,⟨Z1307,(R Z6461 u85 85),Z1307,Z1307⟩,⟨(R u48 Z2253 48),(R Z7155 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3493,(R Z7747 u98 98),Z3493,Z3493⟩⟩,⟨⟨Z380,Z5624,Z380,Z380⟩,⟨(R u96 Z1557 96),Z6756,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2406 48),(R Z7269 u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3762⟩,⟨⟨Z580,(R Z6012 u118 118),Z580,Z580⟩,⟨(R Z1844 u52 52),(R (R Z6947 u82 82) u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7505 u82 82) u85 85),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z4779⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6185 u85 85),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u112 Z2076 112),(R Z7058 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3211,(R (R Z7624 u118 118) u122 122),Z3211,Z3211⟩,Z4966⟩⟩,⟨⟨⟨Z247,Z5417,Z247,Z247⟩,⟨Z1375,(R Z6506 u89 89),Z1375,Z1375⟩,⟨Z2292,(R Z7185 u122 122),Z2292,Z2292⟩,⟨Z3589,(R (R Z7788 u118 118) u122 122),Z3589,Z3589⟩⟩,⟨⟨Z475,Z5707,Z475,Z475⟩,⟨(R u96 Z1608 96),(R (R Z6818 u85 85) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),Z7323,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3849⟩,⟨⟨(R u77 Z654 77),(R Z6058 u89 89),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1930,(R (R Z6972 u85 85) u98 98),Z1930,Z1930⟩,⟨Z3005,(R Z7531 u82 82),Z3005,Z3005⟩,Z4831⟩,⟨⟨(R u116 Z1024 116),(R Z6238 u82 82),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2145,(R Z7093 u82 82),Z2145,Z2145⟩,⟨Z3326,(R (R Z7651 u85 85) u98 98),Z3326,Z3326⟩,Z5003⟩⟩,⟨⟨⟨Z291,Z5467,Z291,Z291⟩,⟨(R u32 Z1426 32),(R Z6584 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u77 Z2334 77),(R Z7222 u118 118),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3642⟩,⟨⟨Z503,Z5837,Z503,Z503⟩,⟨(R u96 Z1647 96),(R Z6853 u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R Z7346 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3881⟩,⟨⟨(R u77 Z704 77),Z6102,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u119 Z2006 119),(R (R Z6998 u98 98) u122 122),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z3050 u115 115),(R Z7571 u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4910⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6362 u82 82) u98 98),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2200,(R Z7111 u85 85),Z2200,Z2200⟩,⟨Z3395,(R (R (R Z7679 u85 85) u118 118) u122 122),Z3395,Z3395⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨Z158,Z5213,Z158,Z158⟩,⟨(R u96 Z1229 96),Z6420,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2233,Z7137,Z2233,Z2233⟩,⟨Z3455,(R Z7717 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5511,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),(R Z6736 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),(R Z7249 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3719⟩,⟨⟨Z545,Z5968,Z545,Z545⟩,⟨(R u51 Z1773 51),(R Z6906 u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7380 u122 122),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z4757⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6151 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2047 48),(R Z7042 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7600 u118 118),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z4942⟩⟩,⟨⟨⟨Z187,Z5259,Z187,Z187⟩,⟨Z1322,(R Z6465 u85 85),Z1322,Z1322⟩,⟨(R u48 Z2260 48),(R Z7165 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3505,(R Z7753 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z403,Z5634,Z403,Z403⟩,⟨(R u96 Z1561 96),(R Z6769 u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2410 48),(R (R Z7284 u118 118) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3816⟩,⟨⟨Z591,Z6030,Z591,Z591⟩,⟨(R u116 Z1854 116),(R Z6951 u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2864 u55 55),(R (R Z7511 u82 82) u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4789⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6193 u98 98),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7063 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3236 u55 55),(R (R Z7635 u85 85) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4979⟩⟩,⟨⟨⟨(R u5 Z256 5),Z5432,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z1395,(R Z6534 u98 98),Z1395,Z1395⟩,⟨Z2309,(R (R Z7205 u82 82) u98 98),Z2309,Z2309⟩,⟨Z3614,Z7801,Z3614,Z3614⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5749,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1632 32),(R Z6822 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2464 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3860⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R Z6064 u98 98),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1943,(R (R Z6979 u85 85) u122 122),Z1943,Z1943⟩,⟨Z3009,(R Z7539 u82 82),Z3009,Z3009⟩,Z4861⟩,⟨⟨Z1044,(R Z6253 u98 98),Z1044,Z1044⟩,⟨Z2166,(R Z7097 u98 98),Z2166,Z2166⟩,⟨Z3335,(R (R Z7657 u85 85) u122 122),Z3335,Z3335⟩,Z5015⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5475,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1440 96),Z6602,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,(R (R Z7227 u85 85) u89 89),Z2338,Z2338⟩,Z3654⟩,⟨⟨Z507,Z5849,Z507,Z507⟩,⟨(R u96 Z1651 96),Z6861,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R Z7354 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3885⟩,⟨⟨Z715,(R Z6116 u82 82),Z715,Z715⟩,⟨Z2014,Z7002,Z2014,Z2014⟩,⟨(R Z3077 u52 52),(R Z7577 u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4915⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6369 u82 82),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2206,(R Z7117 u85 85),Z2206,Z2206⟩,⟨Z3413,(R (R Z7689 u89 89) u98 98),Z3413,Z3413⟩,Z5089⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5217,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2238,Z7143,Z2238,Z2238⟩,⟨Z3462,(R Z7734 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z354,Z5590,Z354,Z354⟩,⟨(R u32 Z1532 32),Z6740,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),(R Z7256 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3738⟩,⟨⟨Z557,(R Z5983 u85 85),Z557,Z557⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6914 u122 122),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2754,(R Z7493 u82 82),Z2754,Z2754⟩,Z4769⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6164,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2061 112),Z7046,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3176,(R Z7607 u118 118),Z3176,Z3176⟩,Z4957⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5312,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1356 u89 89) u122 122),(R (R Z6481 u85 85) u122 122),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2274 112),Z7172,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3515,Z7769,Z3515,Z3515⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z5649,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u32 Z1576 32),(R Z6798 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),(R Z7311 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3828⟩,⟨⟨Z614,Z6038,Z614,Z614⟩,⟨(R u5 Z1880 5),(R Z6960 u89 89),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2958,(R (R Z7515 u82 82) u89 89),Z2958,Z2958⟩,Z4804⟩,⟨⟨Z991,Z6205,Z991,Z991⟩,⟨Z2113,(R (R Z7083 u82 82) u85 85),Z2113,Z2113⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7641 u85 85) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4983⟩⟩,⟨⟨⟨Z263,Z5436,Z263,Z263⟩,⟨(R Z1407 u89 89),(R Z6542 u98 98),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2319 u13 13),(R (R Z7212 u82 82) u122 122),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3619⟩,⟨⟨Z492,Z5777,Z492,Z492⟩,⟨(R u32 Z1638 32),(R (R Z6829 u89 89) u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2469 48),(R Z7336 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3864⟩,⟨⟨Z671,Z6074,Z671,Z671⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6983 u89 89),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u51 Z3019 51),(R Z7545 u82 82),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4874⟩,⟨⟨Z1095,(R Z6276 u118 118),Z1095,Z1095⟩,⟨(R Z2185 u122 122),(R Z7102 u118 118),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3351,(R (R Z7662 u85 85) u118 118),Z3351,Z3351⟩,Z5045⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5488,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1450 96),(R Z6641 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2342,(R Z7231 u85 85),Z2342,Z2342⟩,Z3665⟩,⟨⟨Z512,Z5862,Z512,Z512⟩,⟨(R u96 Z1655 96),(R Z6887 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z7361 u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4735⟩,⟨⟨Z742,(R Z6126 u89 89),Z742,Z742⟩,⟨(R u119 Z2020 119),Z7009,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3108,(R Z7581 u89 89),Z3108,Z3108⟩,Z4922⟩,⟨⟨(R u119 Z1181 119),(R (R Z6381 u82 82) u118 118),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2214,(R Z7121 u89 89),Z2214,Z2214⟩,⟨Z3422,(R (R Z7695 u89 89) u98 98),Z3422,Z3422⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨Z178,Z5228,Z178,Z178⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6456 u85 85) u98 98),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2242,(R Z7149 u122 122),Z2242,Z2242⟩,⟨Z3467,(R Z7740 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z366,Z5610,Z366,Z366⟩,⟨(R u96 Z1547 96),Z6747,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2402 48),(R Z7262 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3758⟩,⟨⟨(R Z564 u67 67),(R Z5992 u98 98),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1819,(R Z6921 u89 89),Z1819,Z1819⟩,⟨(R u119 Z2822 119),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4774⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6178 u82 82),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2070 112),Z7052,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3194,(R Z7613 u118 118),Z3194,Z3194⟩,Z4961⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5362,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1360,(R Z6488 u85 85),Z1360,Z1360⟩,⟨(R u112 Z2281 112),Z7179,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3559,Z7775,Z3559,Z3559⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5692,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1603 96),Z6811,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R (R Z7317 u82 82) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3832⟩,⟨⟨(R u77 Z647 77),Z6050,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6966 u118 118),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7523 u82 82) u98 98),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4809⟩,⟨⟨(R Z1015 u52 52),(R Z6221 u122 122),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7087 u82 82),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7645 u85 85) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4989⟩⟩,⟨⟨⟨Z287,Z5440,Z287,Z287⟩,⟨(R Z1412 u89 89),Z6569,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2329,(R Z7217 u98 98),Z2329,Z2329⟩,Z3635⟩,⟨⟨Z498,Z5809,Z498,Z498⟩,⟨(R u96 Z1643 96),(R (R Z6843 u98 98) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7342 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3874⟩,⟨⟨(R Z695 u13 13),(R Z6092 u122 122),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1977,(R Z6992 u98 98),Z1977,Z1977⟩,⟨Z3044,(R (R Z7567 u85 85) u89 89),Z3044,Z3044⟩,Z4905⟩,⟨⟨Z1113,(R (R Z6354 u82 82) u85 85),Z1113,Z1113⟩,⟨Z2189,(R (R Z7107 u85 85) u89 89),Z2189,Z2189⟩,⟨Z3382,(R (R Z7668 u85 85) u118 118),Z3382,Z3382⟩,Z5058⟩⟩,⟨⟨⟨Z310,Z5497,Z310,Z310⟩,⟨Z1466,(R Z6688 u118 118),Z1466,Z1466⟩,⟨(R u48 Z2351 48),(R Z7237 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3680⟩,⟨⟨Z531,Z5871,Z531,Z531⟩,⟨Z1723,Z6892,Z1723,Z1723⟩,⟨(R u116 (R u114 Z2665 114) 116),(R Z7367 u122 122),(R u116 (R u114 Z2665 114) 116),(R u116 (R u114 Z2665 114) 116)⟩,Z4740⟩,⟨⟨(R u77 Z761 77),Z6133,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z2025,Z7015,Z2025,Z2025⟩,⟨Z3134,(R Z7589 u98 98),Z3134,Z3134⟩,Z4927⟩,⟨⟨(R Z1195 u85 85),(R Z6397 u82 82),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2224,(R Z7127 u89 89),Z2224,Z2224⟩,⟨Z3433,(R (R Z7702 u89 89) u122 122),Z3433,Z3433⟩,Z5194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25368 ok25368)
