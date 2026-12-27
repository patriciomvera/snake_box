import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s21140 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043618169236979400728) (lf 2113540) (lf 2113540)) (node (lf 7583703081) (lf 344097) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716114) (lf 137452510462026) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1056889)) (node (node (lf 113810124972175) (lf 8043555122140730982430) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 111059801817096) (lf 8120639541) (lf 8120639541)) (lf 6241869909) (lf 3326251)) (node (node (lf 119859250970779) (lf 9371900852629469298742) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325087) (lf 9224443971639603740686) (lf 12819325087) (lf 12819325087)) (lf 16174882985) (lf 3342703)) (node (node (lf 100617059377319) (lf 1157507577135939598) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688525) (lf 9224263834251578359834) (lf 51132458688525) (lf 51132458688525)) (lf 139104933028021) (lf 6198817661073102192664))) (node (node (node (lf 1630375) (lf 7896161310237346398232) (lf 1630375) (lf 1630375)) (node (lf 102266796671155) (lf 1157562555134066738) (lf 102266796671155) (lf 102266796671155)) (lf 14430134471) (lf 3350935)) (node (node (lf 7674638256168252850312) (lf 9150566932148176764958) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638576115755) (lf 675616912738271244) (lf 34638576115755) (lf 34638576115755)) (lf 16980353229) (lf 3506497)) (node (node (lf 8117414157133615939724) (lf 9372026963314640552008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564849) (lf 344084) (lf 1564849) (lf 1564849)) (lf 16174915757) (lf 3244411)) (node (node (lf 97318121808009) (lf 17247322132) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532717255) (lf 134151425392676) (lf 131405532717255) (lf 131405532717255)) (lf 139654621479094) (lf 6420223625954293252120))) (node (node (node (lf 110512261243017) (lf 9371657643955939688476) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915996995749) (lf 17249026170) (lf 103915996995749) (lf 103915996995749)) (lf 16711885013) (lf 3440913)) (node (node (lf 1252047979033067543) (lf 9371765739143089799212) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124085) (lf 891790796242714638) (lf 4094124085) (lf 4094124085)) (lf 14967070879) (lf 3490125)) (node (node (lf 8191075032088930599054) (lf 1319041) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468220762757857351) (lf 6125057705276382412822) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 131407411798191) (lf 6862891436130552741904)) (node (node (lf 90671650296583557193433100) (lf 1157555956185153558) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416017) (lf 8781559997477323096102) (lf 5436416017) (lf 5436416017)) (lf 1702429936633724986) (lf 7379472332187444281368))) (node (node (node (lf 112160656195725) (lf 8043699236229295472668) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416639155) (lf 9126969352) (lf 12416639155) (lf 12416639155)) (lf 104576584825608357357961290) (lf 3440925)) (node (node (lf 32437673631771) (lf 9150566940944269787182) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 801718802353307662) (lf 16980091061) (lf 16980091061)) (lf 1810649) (lf 3408225)) (node (node (lf 2751766533) (lf 141296639574028) (lf 2751766533) (lf 2751766533)) (node (lf 13490512009) (lf 8781559988681230073878) (lf 13490512009) (lf 13490512009)) (lf 16443662515) (lf 9371765723749927010320)) (node (node (lf 34637770743823) (lf 1098968476816801825) (lf 34637770743823) (lf 34637770743823)) (node (lf 1089990970954121427) (lf 1126010965704917034) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16980599029) (lf 7379508360984463310872)))) (node (node (node (node (lf 1409392645) (lf 8043681219631762702360) (lf 1409392645) (lf 1409392645)) (node (lf 16174686383) (lf 108862456250410) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 134156391448686) (lf 1761367) (lf 1761367)) (lf 2105593)) (node (node (lf 1187857) (lf 8043564129339985739806) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 137448081276936) (lf 12416639157) (lf 12416639157)) (lf 6241820749) (lf 3195187)) (node (node (lf 51129237069845) (lf 9372080996614564446262) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325175) (lf 1125982378402168852) (lf 17114325175) (lf 17114325175)) (lf 16107765928) (lf 3457393)) (node (node (lf 100067236446375) (lf 141296773971982) (lf 100067236446375) (lf 100067236446375)) (node (lf 13758980237) (lf 7453232293481722200100) (lf 13758980237) (lf 13758980237)) (lf 1135043461982863540) (lf 6715326495137909162008))) (node (node (node (lf 22541129293829) (lf 9372026936926361485336) (lf 22541129293829) (lf 22541129293829)) (node (lf 1482805) (lf 13557309514) (lf 1482805) (lf 1482805)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 46731190542357) (lf 9372080983420424912926) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949019) (lf 90169349013516) (lf 67623924949019) (lf 67623924949019)) (lf 6376087639) (lf 3227975)) (node (node (lf 34636696870935) (lf 9372026965513663807564) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 13288128532) (lf 1548465) (lf 1548465)) (lf 131957100478636) (lf 3391869)) (node (node (lf 11342749833) (lf 141300800765972) (lf 11342749833) (lf 11342749833)) (node (lf 131405532684431) (lf 9002920925262728740900) (lf 131405532684431) (lf 131405532684431)) (lf 13872528070710125068344) (lf 7379454317788934766616))) (node (node (node (lf 42333143965709) (lf 8043555121041219354652) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460773) (lf 1071965573770756166) (lf 134702859460773) (lf 134702859460773)) (lf 16711884953) (lf 3277077)) (node (node (lf 963870386419859607) (lf 7600878309163263246382) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094074925) (lf 6125012664882062114830) (lf 4094074925) (lf 4094074925)) (lf 17114587343) (lf 3277139)) (node (node (lf 1318945) (lf 1157503178686709768) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 10066673686) (lf 118211393167559) (lf 118211393167559)) (lf 1080995317913600174) (lf 9150287701274697891856)) (node (node (lf 11879686309) (lf 10805788698) (lf 11879686309) (lf 11879686309)) (node (lf 14027448465) (lf 11945787434) (lf 14027448465) (lf 14027448465)) (lf 138005018534075) (lf 6715398552731947221016))) (node (node (node (lf 1171471) (lf 9150566931048665137180) (lf 1171471) (lf 1171471)) (node (lf 12819292339) (lf 1071931485487005704) (lf 12819292339) (lf 12819292339)) (lf 122610245066907) (lf 3522847)) (node (node (lf 1270046982769180699) (lf 9372062977818008420398) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564735) (lf 1098956382188945422) (lf 1564735) (lf 1564735)) (lf 1777873) (lf 3514795)) (node (node (lf 10773132750418941878276) (lf 88520081621004) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 50033081294923) (lf 747682203357724698) (lf 50033081294923) (lf 50033081294923)) (lf 16846315731) (lf 8043708236831480463376)) (node (node (lf 131404458746023) (lf 1157562554194542628) (lf 131404458746023) (lf 131404458746023)) (node (lf 133055538446547) (lf 115460666966066) (lf 133055538446547) (lf 133055538446547)) (lf 2089087) (lf 7379517368183718068248)))) (node (node (node (node (lf 1237129) (lf 9371846792941266337816) (lf 1237129) (lf 1237129)) (node (lf 16174686353) (lf 141303216980010) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470487) (lf 9224281872839343685702) (lf 52232641470487) (lf 52232641470487)) (lf 3219847)) (node (node (lf 44531361882121) (lf 8855274911780210950174) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 5534662810227242549260) (lf 12416622745) (lf 12416622745)) (lf 8389369885) (lf 3391797)) (node (node (lf 85835946946058649289785356) (lf 8043735281518988918842) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9371806279240076607646) (lf 891802890870751252) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2056427) (lf 3375481)) (node (node (lf 31338833174537) (lf 1157536164438687758) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 801730896981213220) (lf 1695823) (lf 1695823)) (lf 17114800371) (lf 7600770210677578252312))) (node (node (node (lf 40134926082057) (lf 6420178592157042720796) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 15973228654) (lf 29140480991253) (lf 29140480991253)) (lf 8120901719) (lf 3211529)) (node (node (lf 10182981059645284720644) (lf 8043618178033072422952) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015911276699) (lf 108861046964236) (lf 105015911276699) (lf 105015911276699)) (lf 6376054863) (lf 3539273)) (node (node (lf 34636696838159) (lf 9372081009808703979598) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 16375513108) (lf 1515681) (lf 1515681)) (lf 69826572574799) (lf 3506557)) (node (node (lf 1342104577880981547) (lf 1157516373765963798) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8781650092566125265038) (lf 7305712385186817523750) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2039993) (lf 7895963151853741735960))) (node (node (node (lf 9887652997286160605188) (lf 8043591149838238384156) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1098981675520925860) (lf 1157559260625666158) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 67626206978075) (lf 3408153)) (node (node (lf 84628054252200188107210760) (lf 9371846805035894243374) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 6125057700878335901710) (lf 8389107757) (lf 8389107757)) (lf 778321) (lf 3424597)) (node (node (lf 270353) (lf 10805641224) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 111060741341206) (lf 117661570236615) (lf 117661570236615)) (lf 13577380161132323012656) (lf 8043492064049366286352)) (node (node (lf 12684992653) (lf 1157562553523453978) (lf 12684992653) (lf 12684992653)) (node (lf 16174948497) (lf 14093533226) (lf 16174948497) (lf 16174948497)) (lf 9372081034554964132026) (lf 7600842268271616311320))) (node (node (node (lf 43433863667727) (lf 9372080982320913285148) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292311) (lf 90169080578056) (lf 12819292311) (lf 12819292311)) (lf 138003407790235) (lf 3260711)) (node (node (lf 102815008792731) (lf 9371864822732938641460) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 8781451897892126474254) (lf 4228309039) (lf 4228309039)) (lf 1712289) (lf 3424613)) (node (node (lf 12080971941) (lf 17248124940) (lf 12080971941) (lf 12080971941)) (node (lf 120410416455883) (lf 10335109146) (lf 120410416455883) (lf 120410416455883)) (lf 8389599349) (lf 6198808653873847435288)) (node (node (lf 1071961176731410574) (lf 11141390374) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995624981) (lf 111063962566726) (lf 51132995624981) (lf 51132995624981)) (lf 17114816751) (lf 7896026202248525037592)))) (node (node (node (node (lf 1368207) (lf 8043708241229526974488) (lf 1368207) (lf 1368207)) (node (lf 168229171789875) (lf 11946434610) (lf 168229171789875) (lf 168229171789875)) (lf 12617996333166656798742) (lf 3285391)) (node (node (lf 79724190736521) (lf 7600977379558972555294) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622809) (lf 747674506507747340) (lf 16711622809) (lf 16711622809)) (lf 14832853149) (lf 3375425)) (node (node (lf 85837127663781805736230924) (lf 9371927876426256826426) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 91262283989012) (lf 466993) (lf 466993)) (lf 16846250187) (lf 3473785)) (node (node (lf 11342766245) (lf 90170758299668) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 108862657576996) (lf 43435743043599) (lf 43435743043599)) (lf 17114521783) (lf 8855148807692109463576))) (node (node (node (lf 11342585993) (lf 8043492070646436053020) (lf 11342585993) (lf 11342585993)) (node (lf 93091568025198314593337364) (lf 16375619700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14564384969) (lf 3244303)) (node (node (lf 47830836387863) (lf 9298059825442386935848) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261234) (lf 134149814779916) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8523603999) (lf 3293515)) (node (node (lf 87421577519247) (lf 9372026973210245202010) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105505) (lf 1126010965704917012) (lf 2105505) (lf 2105505)) (lf 1648379043718479918) (lf 5756068777307456864272)) (node (node (lf 1417261) (lf 10805755926) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 115459861659686) (lf 5436448841) (lf 5436448841)) (lf 68727731871803) (lf 9297915701458217795608))) (node (node (node (lf 112710479126669) (lf 8855274910680699322396) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772698647) (lf 78074452492296) (lf 31339772698647) (lf 31339772698647)) (lf 67626072694859) (lf 3277083)) (node (node (lf 972878685320454294) (lf 9298086850338686091310) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107357) (lf 747675606287958030) (lf 12685107357) (lf 12685107357)) (lf 1827037) (lf 3359067)) (node (node (lf 1319057) (lf 1157559253780561928) (lf 1319057) (lf 1319057)) (node (lf 1477229061658452038) (lf 137449020801046) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 1974449) (lf 7527055287578597376016)) (node (node (lf 26941189349391) (lf 11007172644) (lf 26941189349391) (lf 26941189349391)) (node (lf 185823505580115) (lf 909835981346619434) (lf 185823505580115) (lf 185823505580115)) (lf 14020102025499227619420) (lf 9150368770466037219352))) (node (node (node (lf 1216014783430770703) (lf 6862945487022662680606) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825655861) (lf 9127149576) (lf 3825655861) (lf 3825655861)) (lf 9224371956933029609626) (lf 3195179)) (node (node (lf 102265185861787) (lf 9371783759039157452854) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341871) (lf 130851414065166) (lf 8523341871) (lf 8523341871)) (lf 958501) (lf 3211631)) (node (node (lf 1324087980348211239) (lf 1157559254048997388) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128657491853515) (lf 115459056353306) (lf 128657491853515) (lf 128657491853515)) (lf 8389566517) (lf 7379400274593406222360)) (node (node (lf 7583703087) (lf 1071947981584711718) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262509879316) (lf 137452242026566) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445881521099197104318) (lf 9371765728147973521432))))) (node (node (node (node (node (lf 872488965) (lf 7600959361861928157208) (lf 872488965) (lf 872488965)) (node (lf 7583703057) (lf 1318954) (lf 7583703057) (lf 7583703057)) (node (lf 120960776315090) (lf 130855977467986) (lf 120960776315090) (lf 120960776315090)) (lf 1056881)) (node (node (lf 13892837519) (lf 6715398556030482104350) (lf 13892837519) (lf 13892837519)) (node (lf 3825541145) (lf 115457848393736) (lf 3825541145) (lf 3825541145)) (lf 6241869901) (lf 3391789)) (node (node (lf 1286173) (lf 9371927874227233570870) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9224470993237368012814) (lf 17114325179) (lf 17114325179)) (lf 16711753897) (lf 3375473)) (node (node (lf 11745435815) (lf 747686058359308302) (lf 11745435815) (lf 11745435815)) (node (lf 12249052440094493458444) (lf 747687700915863588) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 136905641074869) (lf 6346391613663047041048))) (node (node (node (lf 891803995751956616) (lf 8043744270026546003992) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 133053122248883) (lf 13288128545) (lf 133053122248883) (lf 133053122248883)) (lf 14430134423) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 9298140884738121613342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450027) (lf 82472767504396) (lf 67624193450027) (lf 67624193450027)) (lf 14832738461) (lf 3522881)) (node (node (lf 990895282853224588) (lf 9372081006510169096264) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 111055640805396) (lf 1564833) (lf 1564833)) (lf 16980222125) (lf 3277179)) (node (node (lf 11879653541) (lf 1318932) (lf 11879653541) (lf 11879653541)) (node (lf 113813078204559) (lf 137449960325156) (lf 113813078204559) (lf 113813078204559)) (lf 139654218825910) (lf 6641584554839210524696))) (node (node (node (lf 900812294652559497) (lf 7379454319987958022172) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702859460787) (lf 909835987185123398) (lf 134702859460787) (lf 134702859460787)) (lf 14564368537) (lf 3490065)) (node (node (lf 12282224791) (lf 8043618180232095678508) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 6124994650483552600078) (lf 4094124077) (lf 4094124077)) (lf 14967038159) (lf 3162451)) (node (node (lf 8191210140627843104918) (lf 725156514947497992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179225630408775) (lf 90170020102166) (lf 179225630408775) (lf 179225630408775)) (lf 140203773255855) (lf 7600761199080276983824)) (node (node (lf 11068316686594672508940) (lf 1157559254720086038) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7583965201) (lf 9224317884044176670758) (lf 7583965201) (lf 7583965201)) (lf 140204578791643) (lf 7527046284777389129752))) (node (node (node (lf 112161729937549) (lf 9371864809538799108124) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416639143) (lf 891787497707831304) (lf 12416639143) (lf 12416639143)) (lf 104576584825608357357961242) (lf 3473693)) (node (node (lf 50029859676187) (lf 9150666020136072118318) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9529802766) (lf 12684992669) (lf 12684992669)) (lf 1810641) (lf 3440993)) (node (node (lf 3557138469) (lf 1157507577001721868) (lf 3557138469) (lf 3557138469)) (node (lf 14027399305) (lf 9224281846451064619030) (lf 14027399305) (lf 14027399305)) (lf 2056435) (lf 8043618164838932889616)) (node (node (lf 61026049810447) (lf 1098968477689872420) (lf 61026049810447) (lf 61026049810447)) (node (lf 119861130461395) (lf 1126034055449444394) (lf 119861130461395) (lf 119861130461395)) (lf 16980598973) (lf 7600869289869380583448)))) (node (node (node (node (lf 2483134469) (lf 8855337958876459368472) (lf 2483134469) (lf 2483134469)) (node (lf 11879686313) (lf 111061479538730) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587207) (lf 137454926381166) (lf 48934106587207) (lf 48934106587207)) (lf 2105585)) (node (node (lf 9346855575561) (lf 9371729702649489375262) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 7453376393276635529224) (lf 12416639145) (lf 12416639145)) (lf 8389369941) (lf 3227955)) (node (node (lf 51129237069837) (lf 8043681238323460374586) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 10334978068) (lf 12819226783) (lf 12819226783)) (lf 16644636840) (lf 3482023)) (node (node (lf 1384489) (lf 10805690382) (lf 1384489) (lf 1384489)) (node (lf 14027432077) (lf 7748380198661611896868) (lf 14027432077) (lf 14027432077)) (lf 1117027414004367540) (lf 6862900447727854010392))) (node (node (node (lf 40133315338245) (lf 9372062965723380514840) (lf 40133315338245) (lf 40133315338245)) (node (lf 31339638579221) (lf 14094180434) (lf 31339638579221) (lf 31339638579221)) (lf 1777753) (lf 3547567)) (node (node (lf 46732801155093) (lf 7379508369780556333096) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924883483) (lf 91268860657676) (lf 67623924883483) (lf 67623924883483)) (lf 6376087631) (lf 3293511)) (node (node (lf 52228882915351) (lf 9372062994310682837068) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 13556596756) (lf 1548449) (lf 1548449)) (lf 138554170245292) (lf 3416479)) (node (node (lf 6789194545579406164104) (lf 115459526115348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125297862) (lf 11140415526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2040053) (lf 7527028270378879615000))) (node (node (node (lf 42334217707533) (lf 9297933718055750565916) (lf 42334217707533) (lf 42334217707533)) (node (lf 846777897163571364) (lf 1157555959406379078) (lf 846777897163571364) (lf 846777897163571364)) (lf 1794139) (lf 3211543)) (node (node (lf 1253401) (lf 8855256906177794457646) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 693632410759413774) (lf 4094074909) (lf 4094074909)) (lf 14966972575) (lf 3293523)) (node (node (lf 270367) (lf 88519813005320) (lf 270367) (lf 270367)) (node (lf 13893181639) (lf 909809593067323414) (lf 13893181639) (lf 13893181639)) (lf 1144046262788145326) (lf 6346391609265000529936)) (node (node (lf 103915460010125) (lf 10335821850) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 891810587452260394) (lf 14027432137) (lf 14027432137)) (lf 138004481663163) (lf 6862972505321892069400))) (node (node (node (lf 25840603766799) (lf 9298140883638609985564) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388647) (lf 1125974681820758024) (lf 12282388647) (lf 12282388647)) (lf 138003407855819) (lf 3309861)) (node (node (lf 1270064574955225115) (lf 9372080992216517935150) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341815) (lf 1125977980355821582) (lf 4228341815) (lf 4228341815)) (lf 2105561) (lf 3539297)) (node (node (lf 99517413531813) (lf 9395511308) (lf 99517413531813) (lf 99517413531813)) (node (lf 181424653697099) (lf 91269800181786) (lf 181424653697099) (lf 181424653697099)) (lf 16846315699) (lf 9372026932528314974224)) (node (node (lf 131404458745999) (lf 91270269976614) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 130853829984306) (lf 1744981) (lf 1744981)) (lf 14093889002893577273406) (lf 7527091320773662916632)))) (node (node (node (node (lf 1368201) (lf 7600977376260437671960) (lf 1368201) (lf 1368201)) (node (lf 1466419) (lf 141303619682346) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 9224317901636362715206) (lf 47834326425623) (lf 47834326425623)) (lf 3227907)) (node (node (lf 82209907429036952849072140) (lf 9150422816960100646942) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 78074720927756) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 3424565)) (node (node (lf 85837127537679366701088780) (lf 8855419042361449857082) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 499769) (lf 909817289648668692) (lf 499769) (lf 499769)) (lf 1925323) (lf 3408249)) (node (node (lf 10920724719606218129416) (lf 1071945231530573838) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535523139655) (lf 11006197796) (lf 44535523139655) (lf 44535523139655)) (lf 17114800311) (lf 7822131139562495524888))) (node (node (node (lf 9740061028098951421956) (lf 6862900449926877265948) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 64324987412517) (lf 17248927854) (lf 64324987412517) (lf 64324987412517)) (lf 8120901717) (lf 3178765)) (node (node (lf 10182981059645553156100) (lf 7822320299542938452008) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001528610995) (lf 111060070252556) (lf 138001528610995) (lf 138001528610995)) (lf 8523604055) (lf 3195211)) (node (node (lf 52228882882575) (lf 9372026969911710318676) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 16778215444) (lf 2105529) (lf 2105529)) (lf 69826572574767) (lf 3359103)) (node (node (lf 163830319906859) (lf 88520752709654) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465229) (lf 8781451911086266007590) (lf 5436465229) (lf 5436465229)) (lf 2056315) (lf 8043537104443686584344))) (node (node (node (lf 9887797112474236461060) (lf 9371765730346996776988) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1499191) (lf 1157562559563251828) (lf 1499191) (lf 1499191)) (lf 67626341195859) (lf 3490073)) (node (node (lf 84628054252200188107194376) (lf 9371864819434403758126) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 90169483231246) (lf 8389107741) (lf 8389107741)) (lf 761937) (lf 3359063)) (node (node (lf 1319071) (lf 17248092168) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 115458787917846) (lf 1646665) (lf 1646665)) (lf 1657395039200477232) (lf 6420241635954756255760)) (node (node (lf 846773498580074636) (lf 90170758348836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 15972810794) (lf 1728595) (lf 1728595)) (lf 9298289549712696230074) (lf 7822203197156533583896))) (node (node (node (lf 1215997190170869775) (lf 6420223629252828135454) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12282290327) (lf 7305649318299359805448) (lf 12282290327) (lf 12282290327)) (lf 9224371956933029675210) (lf 3309863)) (node (node (lf 120407194837147) (lf 9372026952319524274228) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 108861181181966) (lf 4228309023) (lf 4228309023)) (lf 9445732885817342951584) (lf 3457381)) (node (node (lf 12081004709) (lf 891801246301208588) (lf 12081004709) (lf 12081004709)) (node (lf 129207314784459) (lf 97866870046746) (lf 129207314784459) (lf 129207314784459)) (lf 68727597867093) (lf 6346382606463792283672)) (node (node (lf 8781505959783715618958) (lf 17248337958) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135158293) (lf 115462009143366) (lf 64327135158293) (lf 64327135158293)) (lf 17114816703) (lf 8043600154838469885976)))) (node (node (node (node (lf 1630351) (lf 9150512885654113337368) (lf 1630351) (lf 1630351)) (node (lf 168229171806259) (lf 17248436274) (lf 168229171806259) (lf 168229171806259)) (lf 14564384979) (lf 3293443)) (node (node (lf 97316511015053) (lf 8043699237328807100446) (lf 97316511015053) (lf 97316511015053)) (node (lf 1531963) (lf 801717702841499660) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3408193)) (node (node (lf 103914386186381) (lf 9372026955618059157562) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 801731996492808212) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15772262573) (lf 3506553)) (node (node (lf 11879653543) (lf 90168610816020) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556239) (lf 111061680865316) (lf 61028197556239) (lf 61028197556239)) (lf 139654621708502) (lf 9150296712871999160344))) (node (node (node (lf 13490069641) (lf 8855148809891132719132) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593222676) (lf 17248977012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16711885015) (lf 3293455)) (node (node (lf 47832447049751) (lf 9372080988917983051816) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029082) (lf 137448349712396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14967070935) (lf 3342667)) (node (node (lf 105014032031887) (lf 9372063014101892137072) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445588753034933305504) (lf 1126015363751493652) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1648386740299874350) (lf 7526956208386795044880)) (node (node (lf 26941055131661) (lf 10067386390) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 130853024677926) (lf 7583965261) (lf 7583965261)) (lf 69827243499579) (lf 9371702677753190219800))) (node (node (node (lf 112711552868493) (lf 9150422815860589019164) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 7305550239107557474312) (lf 34638307680295) (lf 34638307680295)) (lf 50033349713947) (lf 3293467)) (node (node (lf 7969822190145161576584) (lf 9371873826633658515502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 91268994875406) (lf 16980091067) (lf 16980091067)) (lf 1827033) (lf 3473755)) (node (node (lf 1351717) (lf 1125988426656464904) (lf 1351717) (lf 1351717)) (node (lf 1477229061658451976) (lf 7453376400973216923670) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 2007283) (lf 7600842263873569800208)) (node (node (lf 34637770743847) (lf 11006910500) (lf 34637770743847) (lf 34637770743847)) (node (lf 185823505596499) (lf 1071965570347876394) (lf 185823505596499) (lf 185823505596499)) (lf 14020102025499227619388) (lf 9297942723055982067736))) (node (node (node (lf 10671497359) (lf 7379454321087469649950) (lf 10671497359) (lf 10671497359)) (node (lf 8120639543) (lf 1071931485487185928) (lf 8120639543) (lf 8120639543)) (lf 9224362949183415074970) (lf 3244331)) (node (node (lf 119857371906203) (lf 9371846809433940754486) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341855) (lf 134149948997646) (lf 8523341855) (lf 8523341855)) (lf 23891705892) (lf 3244399)) (node (node (lf 161631296618535) (lf 1125988426924900364) (lf 161631296618535) (lf 161631296618535)) (node (lf 128657491869899) (lf 130852219371546) (lf 128657491869899) (lf 128657491869899)) (lf 68727329169461) (lf 7526974227183351070744)) (node (node (lf 3288702993) (lf 1157555957258895398) (lf 3288702993) (lf 3288702993)) (node (lf 12544308438262711230484) (lf 115462277578826) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2105473) (lf 7379535382582227583000))))) (node (node (node (node (node (lf 1409359877) (lf 7822320290746845429784) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 1056810) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716114) (lf 134154512400466) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2105599)) (node (node (lf 113811198828687) (lf 7379481342685233922078) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639529) (lf 130851011411976) (lf 8120639529) (lf 8120639529)) (lf 8389369947) (lf 3457325)) (node (node (lf 15944730714125) (lf 9372026953419035902006) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 738672804676943892) (lf 12819292335) (lf 12819292335)) (lf 16644964552) (lf 3408241)) (node (node (lf 12282306727) (lf 1157516373229092878) (lf 12282306727) (lf 12282306727)) (node (lf 12249052440094493458444) (lf 91270471270436) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104664330421) (lf 6420178589958019465240))) (node (node (node (lf 1122313) (lf 9150548914451132366872) (lf 1122313) (lf 1122313)) (node (lf 133053390684339) (lf 13288874054) (lf 133053390684339) (lf 133053390684339)) (lf 14967038103) (lf 3449251)) (node (node (lf 15944596496389) (lf 9371927861033094037534) (lf 15944596496389) (lf 15944596496389)) (node (lf 32439015923739) (lf 8781325796003048243212) (lf 32439015923739) (lf 32439015923739)) (lf 16980353181) (lf 3547567)) (node (node (lf 1302559) (lf 9371873843126332932172) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 134148203560980) (lf 2105535) (lf 2105535)) (lf 138554573144268) (lf 3309947)) (node (node (lf 101716168319113) (lf 2105364) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532717199) (lf 7453376408669798318116) (lf 131405532717199) (lf 131405532717199)) (lf 13872528070710125068344) (lf 6715371531134182948888))) (node (node (node (lf 1155085) (lf 6641602571436743295004) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 1157536168196784198) (lf 134702322573477) (lf 134702322573477)) (lf 16711885001) (lf 3522833)) (node (node (lf 118209782210711) (lf 9298140892434703007788) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 82472901722126) (lf 4094124061) (lf 4094124061)) (lf 17114587351) (lf 3195219)) (node (node (lf 8191210140627843104910) (lf 1157502079175065608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167279687) (lf 91269531746326) (lf 179226167279687) (lf 179226167279687)) (lf 1144046262788374734) (lf 7895909104260166680592)) (node (node (lf 11068316686594672459788) (lf 1157562553255018518) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448521) (lf 9003083055948826001446) (lf 14027448521) (lf 14027448521)) (lf 140204578791611) (lf 7600833261072361553944))) (node (node (node (lf 112161730035853) (lf 8043735265026314502172) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015642841255) (lf 909801896485748744) (lf 105015642841255) (lf 105015642841255)) (lf 104576584816600607743361050) (lf 3490077)) (node (node (lf 50031738724379) (lf 9298239972726016966702) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 891790796242894862) (lf 16980091053) (lf 16980091053)) (lf 2105565) (lf 3473761)) (node (node (lf 3020201989) (lf 1157509776025010188) (lf 3020201989) (lf 3020201989)) (node (lf 972891882211819656) (lf 9224470997635414523926) (lf 972891882211819656) (lf 972891882211819656)) (lf 1990867) (lf 7600977371862391160848)) (node (node (lf 61026049777679) (lf 1157559255659610148) (lf 61026049777679) (lf 61026049777679)) (node (lf 133055269994707) (lf 108863597101106) (lf 133055269994707) (lf 133055269994707)) (lf 16980549821) (lf 7896017195049270280216)))) (node (node (node (node (lf 2483200005) (lf 9150485864056349065240) (lf 2483200005) (lf 2483200005)) (node (lf 11879653521) (lf 115457378631722) (lf 11879653521) (lf 11879653521)) (node (lf 48934106587159) (lf 137455329034356) (lf 48934106587159) (lf 48934106587159)) (lf 3162371)) (node (node (lf 26939175854089) (lf 7527109338470707314718) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 8781541966586139164680) (lf 12416639129) (lf 12416639129)) (lf 6241820701) (lf 3277107)) (node (node (lf 51131384569883) (lf 8043699252721969889338) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325167) (lf 90162772344852) (lf 17114325167) (lf 17114325167)) (lf 136355549610152) (lf 3506545)) (node (node (lf 22542605918217) (lf 891801246435426318) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 8781397866791225835556) (lf 14832738445) (lf 14832738445)) (lf 1135041812513849524) (lf 7379409281792660979736))) (node (node (node (lf 22541666230281) (lf 9372080980121890029592) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834773) (lf 14093918290) (lf 33538661834773) (lf 33538661834773)) (lf 5973401685) (lf 3383707)) (node (node (lf 10182836931263069331460) (lf 7379517376979811090472) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124558541550665754) (lf 9395585036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523604059) (lf 3342663)) (node (node (lf 52228882915343) (lf 9372081008709192351820) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 14093533204) (lf 2105533) (lf 2105533)) (lf 138554572898476) (lf 3441021)) (node (node (lf 32438747504683) (lf 141301337702420) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 1125991174495354918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114393) (lf 7600815246673852039192))) (node (node (node (lf 24740957888517) (lf 7527055294175667142684) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002857885867424759972) (lf 1071967772794011722) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 51133398278219) (lf 3227927)) (node (node (lf 13745439023113) (lf 7600959373956556062766) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 84671925010446) (lf 8389107765) (lf 8389107765)) (lf 17114587295) (lf 3342675)) (node (node (lf 270365) (lf 141296371138568) (lf 270365) (lf 270365)) (node (lf 14430052551) (lf 97866601611286) (lf 14430052551) (lf 14430052551)) (lf 1144045712696787118) (lf 6862900443329807499280)) (node (node (lf 12684992677) (lf 891801247240732698) (lf 12684992677) (lf 12684992677)) (node (lf 14027432081) (lf 13288128554) (lf 14027432081) (lf 14027432081)) (lf 9372081034555501134042) (lf 7379481339386699038744))) (node (node (node (lf 43432789811215) (lf 9371927859933582409756) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282388631) (lf 82472499068936) (lf 12282388631) (lf 12282388631)) (lf 120410684874907) (lf 3211559)) (node (node (lf 1270064576834273307) (lf 9371765743541136310324) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341791) (lf 97866064740366) (lf 4228341791) (lf 4228341791)) (lf 1777825) (lf 3375461)) (node (node (lf 98967590600869) (lf 10805673996) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459003467) (lf 8781397861293667696666) (lf 181425459003467) (lf 181425459003467)) (lf 16309182643) (lf 9372080975723843518480)) (node (node (lf 855780697969049742) (lf 141298384584742) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327403610195) (lf 134152364916786) (lf 64327403610195) (lf 64327403610195)) (lf 115457138711704186097745982) (lf 7600878297068635340824)))) (node (node (node (node (lf 1630345) (lf 7822347312344609701912) (lf 1630345) (lf 1630345)) (node (lf 32439284441139) (lf 11945787425) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232641372183) (lf 9224444002425929318470) (lf 52232641372183) (lf 52232641372183)) (lf 3252619)) (node (node (lf 82209907429036952849072136) (lf 9297996769550045495326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 7305550241306580729868) (lf 12416524441) (lf 12416524441)) (lf 14832853197) (lf 3359035)) (node (node (lf 85837127663781805736280084) (lf 9150566947541339553850) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499761) (lf 1098968476816801812) (lf 499761) (lf 499761)) (lf 16846282987) (lf 3424633)) (node (node (lf 97318121824421) (lf 1157555955648282638) (lf 97318121824421) (lf 97318121824421)) (node (lf 52232104534087) (lf 1071946878649974820) (lf 52232104534087) (lf 52232104534087)) (lf 16711868599) (lf 7895918115857467949080))) (node (node (node (lf 9740205152083120300036) (lf 7526983236581629083676) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987412501) (lf 16375513121) (lf 64324987412501) (lf 64324987412501)) (lf 8120901657) (lf 3244301)) (node (node (lf 1237015) (lf 7896107275837910876200) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 115458116829196) (lf 138001260109979) (lf 138001260109979)) (lf 8523604047) (lf 3244363)) (node (node (lf 86441664369572614550798358) (lf 9372081013107238862932) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 1126008766681628692) (lf 1450145) (lf 1450145)) (lf 62129856700463) (lf 3383707)) (node (node (lf 163831125213227) (lf 141297310842902) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436465225) (lf 108862791794726) (lf 5436465225) (lf 5436465225)) (lf 69827377979483) (lf 8855193843688383250456))) (node (node (node (lf 9887797121270329483268) (lf 7527109337371195686940) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772796967) (lf 6567671468958578475016) (lf 31339772796967) (lf 31339772796967)) (lf 67626341195851) (lf 3195163)) (node (node (lf 828750302635278472) (lf 8043708253324154880046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107381) (lf 7305649321597894688782) (lf 12685107381) (lf 12685107381)) (lf 1056861) (lf 3424599)) (node (node (lf 1319069) (lf 945830694041690120) (lf 1319069) (lf 1319069)) (node (lf 44535120453641) (lf 130851950936086) (lf 44535120453641) (lf 44535120453641)) (lf 1974511) (lf 7600833256674315042832)) (node (node (lf 1433647) (lf 141298250367012) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 16375513130) (lf 50033618231379) (lf 50033618231379)) (lf 9372076526007534436538) (lf 7895990173451506008088))) (node (node (node (lf 1216014782356914191) (lf 6641584558137745408030) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 7010591510958326464662) (lf 91268592222216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8191345281055680184474) (lf 3326247)) (node (node (lf 120409073885339) (lf 9372080995515052818484) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 111060204470286) (lf 8523341879) (lf 8523341879)) (lf 1990891) (lf 3506533)) (node (node (lf 1368103) (lf 909815644810723340) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 108861986488346) (lf 129207314800843) (lf 129207314800843)) (lf 68727597867061) (lf 6420169582758764707864)) (node (node (lf 3288719405) (lf 909818394999078950) (lf 3288719405) (lf 3288719405)) (node (lf 12544200349672429731860) (lf 130855172161606) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 17114718399) (lf 9150404799263056248856)))) (node (node (node (node (lf 1368215) (lf 9298086838244058185752) (lf 1368215) (lf 1368215)) (node (lf 102816619602099) (lf 1071954578654478386) (lf 102816619602099) (lf 102816619602099)) (lf 14967038163) (lf 3318163)) (node (node (lf 97316510998665) (lf 8043708244528061857822) (lf 97316510998665) (lf 97316510998665)) (node (lf 33539064422427) (lf 9395404812) (lf 33539064422427) (lf 33539064422427)) (lf 16980353237) (lf 3440961)) (node (node (lf 121506572230797) (lf 8855365006862502707272) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564861) (lf 11140382740) (lf 1564861) (lf 1564861)) (lf 16980517069) (lf 3187075)) (node (node (lf 12416524455) (lf 141298250317844) (lf 12416524455) (lf 12416524455)) (node (lf 61028197523471) (lf 115459727441956) (lf 61028197523471) (lf 61028197523471)) (lf 139654621708470) (lf 9297870665461944008728))) (node (node (node (lf 13490135177) (lf 9150296715071022415900) (lf 13490135177) (lf 13490135177)) (node (lf 101716973740197) (lf 16778535034) (lf 101716973740197) (lf 101716973740197)) (lf 14564384921) (lf 3326223)) (node (node (lf 1252030385236410391) (lf 7527055302971760164908) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126004373065261210) (lf 9224263826554996965388) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14967070927) (lf 3391821)) (node (node (lf 122608365592731) (lf 9372081028500401651824) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630279) (lf 1126034055449444372) (lf 1630279) (lf 1630279)) (lf 140203907735787) (lf 5829873768000938803216)) (node (node (lf 24741897609229) (lf 1157540563022135318) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448785) (lf 134151559610406) (lf 5436448785) (lf 5436448785)) (lf 1702429936701104186) (lf 6420241640352802766872))) (node (node (node (lf 112711552966797) (lf 9297996768450533867548) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 74769609424904) (lf 30239992635415) (lf 30239992635415)) (lf 67626072694811) (lf 3375389)) (node (node (lf 972878685320454280) (lf 9371900848231422787630) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 8781397854696597929998) (lf 12685058221) (lf 12685058221)) (lf 2105567) (lf 3318163)) (node (node (lf 3020234789) (lf 725157614727577612) (lf 3020234789) (lf 3020234789)) (node (lf 14027399367) (lf 9002902903167637831702) (lf 14027399367) (lf 14027399367)) (lf 16846332147) (lf 8043564121643404345360)) (node (node (lf 25841409253391) (lf 17248321572) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 1126008766681628714) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672658288700) (lf 9371729699350954491928))) (node (node (node (lf 11745239183) (lf 6862963501421172195358) (lf 11745239183) (lf 11745239183)) (node (lf 3825639465) (lf 97865662087176) (lf 3825639465) (lf 3825639465)) (lf 9224371956382669815962) (lf 3260715)) (node (node (lf 981886983952629915) (lf 9371864823832450269238) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 137448483930126) (lf 12819325111) (lf 12819325111)) (lf 16712081609) (lf 3285391)) (node (node (lf 161631833489447) (lf 88520215658510) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 134150754304026) (lf 1679437) (lf 1679437)) (lf 7852433461) (lf 7600761203478323494936)) (node (node (lf 7583703085) (lf 1157559255793827878) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771155) (lf 130855440597066) (lf 134704738771155) (lf 134704738771155)) (lf 1056895) (lf 7600896311467144855576))))) (node (node (node (node (node (lf 2483101701) (lf 7896107267041817853976) (lf 2483101701) (lf 2483101701)) (node (lf 11879702697) (lf 2105386) (lf 11879702697) (lf 11879702697)) (node (lf 134155184308437) (lf 137453047332946) (lf 134155184308437) (lf 134155184308437)) (lf 2105597)) (node (node (lf 927837191354318991) (lf 7600842271570151194654) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 134149546344456) (lf 8120639513) (lf 8120639513)) (lf 6241869853) (lf 3506477)) (node (node (lf 33537051025429) (lf 9372062982216054931510) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292319) (lf 10066509844) (lf 12819292319) (lf 12819292319)) (lf 16644964520) (lf 3441009)) (node (node (lf 12282355879) (lf 88520215838734) (lf 12282355879) (lf 12282355879)) (node (lf 1495245659191222284) (lf 7305658340891777351716) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 1135043461982863572) (lf 6641539518842936737816))) (node (node (node (lf 13745036271621) (lf 9371909843336049639448) (lf 13745036271621) (lf 13745036271621)) (node (lf 133053390700723) (lf 17248600134) (lf 133053390700723) (lf 133053390700723)) (lf 14430036119) (lf 3482023)) (node (node (lf 29139004497941) (lf 9372026940224896368670) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 84671790792716) (lf 67623924949035) (lf 67623924949035)) (lf 1826911) (lf 3211591)) (node (node (lf 17044242358287) (lf 9371927886321861476428) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 11945787412) (lf 1548473) (lf 1548473)) (lf 138554573144236) (lf 3342715)) (node (node (lf 12416524453) (lf 111061479538708) (lf 12416524453) (lf 12416524453)) (node (lf 131406606491847) (lf 7748524313849688014884) (lf 131406606491847) (lf 131406606491847)) (lf 1693423836756377656) (lf 6862945483724127797272))) (node (node (node (lf 24740957921293) (lf 6862963500321660567580) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 945864784204152902) (lf 134702591025317) (lf 134702591025317)) (lf 14564270233) (lf 3178773)) (node (node (lf 14429905047) (lf 9372080991117006307372) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 9224047654872394416142) (lf 8389107771) (lf 8389107771)) (lf 14967038111) (lf 3227987)) (node (node (lf 8191210140627843072142) (lf 725157614459142152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167328839) (lf 9224119716864478986262) (lf 179226167328839) (lf 179226167328839)) (lf 1144046262788374702) (lf 8043483056850111528976)) (node (node (lf 97318390243469) (lf 10335035418) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948559) (lf 9224443984833743274022) (lf 16174948559) (lf 16174948559)) (lf 140204578660539) (lf 6641611576436974796824))) (node (node (node (lf 918828892453732493) (lf 8855419025868775440412) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642841239) (lf 945830694041583624) (lf 105015642841239) (lf 105015642841239)) (lf 121510733439131) (lf 3359007)) (node (node (lf 50031738740763) (lf 9372026949020989390894) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 945833992576647182) (lf 16980091037) (lf 16980091037)) (lf 1810593) (lf 3490145)) (node (node (lf 3557072901) (lf 747686058225090572) (lf 3557072901) (lf 3557072901)) (node (lf 1663051) (lf 90170288537626) (lf 1663051) (lf 1663051)) (lf 1990835) (lf 9371864802941729341456)) (node (node (lf 131403519221927) (lf 1125990077601628196) (lf 131403519221927) (lf 131403519221927)) (node (lf 133055538430163) (lf 111062620389426) (lf 133055538430163) (lf 133055538430163)) (lf 9445872513900345000124) (lf 6863008534118911098904)))) (node (node (node (node (lf 1171593) (lf 9298059816646293913624) (lf 1171593) (lf 1171593)) (node (lf 16174686377) (lf 130852689133610) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 8781560015069509140550) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 44531361898505) (lf 8043618172535514284062) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 9224263824355973709832) (lf 12416622761) (lf 12416622761)) (lf 8389369933) (lf 3309875)) (node (node (lf 51129237020685) (lf 9371864826031473524794) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325151) (lf 11006148628) (lf 17114325151) (lf 17114325151)) (lf 1958123) (lf 3252619)) (node (node (lf 26940786663433) (lf 909815644944941070) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769868) (lf 9224119724561060380708) (lf 990906280989769868) (lf 990906280989769868)) (lf 1135043461982617780) (lf 7526983234382605828120))) (node (node (node (lf 40133852274697) (lf 6346391615862070296604) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 15972810785) (lf 64325524299827) (lf 64325524299827)) (lf 5973401673) (lf 3178761)) (node (node (lf 10182981046451145187332) (lf 9371765736944066543656) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399648923) (lf 97865930522636) (lf 103916399648923) (lf 103916399648923)) (lf 6376087583) (lf 3457353)) (node (node (lf 52231030431771) (lf 9372026966613175435342) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 15972810772) (lf 1515697) (lf 1515697)) (lf 1957999) (lf 3473789)) (node (node (lf 1342104577880981547) (lf 141303619682324) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8781650092566125297806) (lf 97867675353126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2040025) (lf 7822176175558769311768))) (node (node (node (lf 42334217805837) (lf 7600842270470639566876) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925874) (lf 1157555959674814538) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 67626206978123) (lf 3277079)) (node (node (lf 84628054252200188107210772) (lf 8855337970971087274030) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 9224065669270903930894) (lf 4094009373) (lf 4094009373)) (lf 778329) (lf 3391829)) (node (node (lf 270361) (lf 88519813185544) (lf 270361) (lf 270361)) (node (lf 14430101703) (lf 108861718052886) (lf 14430101703) (lf 14430101703)) (lf 1974385) (lf 7526983229984559317008)) (node (node (lf 11611185293) (lf 1125988427864424474) (lf 11611185293) (lf 11611185293)) (node (lf 16174948553) (lf 13556596778) (lf 16174948553) (lf 16174948553)) (lf 9372081034555501134010) (lf 7527055291976643887128))) (node (node (node (lf 43433863553039) (lf 9372026939125384740892) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292327) (lf 84671522357256) (lf 12819292327) (lf 12819292327)) (lf 138003407855771) (lf 3227943)) (node (node (lf 1270064576834289691) (lf 8043618184630142189620) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341883) (lf 7305712371992677990414) (lf 8523341883) (lf 8523341883)) (lf 2105553) (lf 3391845)) (node (node (lf 11544101029) (lf 9396297740) (lf 11544101029) (lf 11544101029)) (node (lf 181425459019851) (lf 9224119719063502241818) (lf 181425459019851) (lf 181425459019851)) (lf 2007157) (lf 5829873772398985314328)) (node (node (lf 1071961176731410598) (lf 11140382753) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 48933972369429) (lf 137450899849266) (lf 48933972369429) (lf 48933972369429)) (lf 14093889002892771967038) (lf 7822239225953552613400)))) (node (node (node (node (lf 1237135) (lf 7896134288639582126104) (lf 1237135) (lf 1237135)) (node (lf 168228903354419) (lf 11946696754) (lf 168228903354419) (lf 168228903354419)) (node (lf 12617996333166656897046) (lf 9224471024023693590598) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3260675)) (node (node (lf 82209907429036952849055752) (lf 9371783745845017919518) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 738667307118788620) (lf 16711622825) (lf 16711622825)) (lf 16980353243) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 9298140900131284402234) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056829) (lf 1125990074983677972) (lf 1056829) (lf 1056829)) (lf 16040943819) (lf 3449251)) (node (node (lf 101716168335525) (lf 141297579147284) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197556295) (lf 97867541135396) (lf 61028197556295) (lf 61028197556295)) (lf 16309215415) (lf 8043492068447412797464))) (node (node (node (lf 9740205152083657170948) (lf 7600770212876601507868) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 93089501971846011145191444) (lf 16375881844) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14564384981) (lf 3211535)) (node (node (lf 30238650343447) (lf 9150485872852442087464) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295844221082) (lf 130851279847436) (lf 855787295844221082) (lf 855787295844221082)) (lf 6375989279) (lf 3260747)) (node (node (lf 86441664369572614550798350) (lf 9372026971011221946454) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 1098989367538040852) (lf 2105521) (lf 2105521)) (lf 69826438094895) (lf 3539327)) (node (node (lf 163831125229611) (lf 10066599958) (lf 163831125229611) (lf 163831125229611)) (node (lf 7583965263) (lf 111061815083046) (lf 7583965263) (lf 7583965263)) (lf 69827377979451) (lf 9150341748868272947224))) (node (node (node (lf 95118293082253) (lf 8043618171436002656284) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796951) (lf 76974940848136) (lf 31339772796951) (lf 31339772796951)) (lf 67626341195803) (lf 3244315)) (node (node (lf 972865490711134344) (lf 9150512897748741242926) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107373) (lf 7748371179367729233934) (lf 12685107373) (lf 12685107373)) (lf 106390194915959185433296928) (lf 3490135)) (node (node (lf 1319065) (lf 945830697196208136) (lf 1319065) (lf 1319065)) (node (lf 48933166964745) (lf 134150485868566) (lf 48933166964745) (lf 48933166964745)) (lf 1974481) (lf 6715398548333900709904)) (node (node (lf 26941189349415) (lf 11006148641) (lf 26941189349415) (lf 26941189349415)) (node (lf 185823237144659) (lf 16778215466) (lf 185823237144659) (lf 185823237144659)) (lf 2072701) (lf 8043564126041450856472))) (node (node (node (lf 1216014783430656015) (lf 6715371534432717832222) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1515577) (lf 8781397851398063046664) (lf 1515577) (lf 1515577)) (lf 9224371956933029675162) (lf 3457321)) (node (node (lf 120409073901723) (lf 8043618185729653817398) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 115458251046926) (lf 4228243487) (lf 4228243487)) (lf 1982698) (lf 3539301)) (node (node (lf 30239724216359) (lf 1071945231396356108) (lf 30239724216359) (lf 30239724216359)) (node (lf 128656686547147) (lf 111061009776666) (lf 128656686547147) (lf 128656686547147)) (lf 66528305913909) (lf 6862891440528599253016)) (node (node (lf 3288719377) (lf 1157540564095877158) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 134153707094086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114587327) (lf 9297978751853001097240)))) (node (node (node (node (lf 1630359) (lf 9371873814539030609944) (lf 1630359) (lf 1630359)) (node (lf 133602945179827) (lf 1157559256599134258) (lf 133602945179827) (lf 133602945179827)) (lf 122609976631447) (lf 3326211)) (node (node (lf 7674638256168252850316) (lf 8855419026968287068190) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 6124994649384040972300) (lf 67624059232283) (lf 67624059232283)) (lf 14832803997) (lf 3473729)) (node (node (lf 990895282853224602) (lf 9371873840927309676616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 1071947978161569812) (lf 1564857) (lf 1564857)) (lf 16980517037) (lf 3219847)) (node (node (lf 11342766217) (lf 10804871188) (lf 11342766217) (lf 11342766217)) (node (lf 131405666967751) (lf 130852890460196) (lf 131405666967751) (lf 131405666967751)) (lf 136355683942582) (lf 9371657641756916432920))) (node (node (node (lf 13490266249) (lf 9297870667660967264284) (lf 13490266249) (lf 13490266249)) (node (lf 134702591025331) (lf 16778272890) (lf 134702591025331) (lf 134702591025331)) (lf 14564368585) (lf 3375377)) (node (node (lf 1252047977422454807) (lf 7822230229749414133804) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548349) (lf 9529622542) (lf 1548349) (lf 1548349)) (lf 17114587355) (lf 3457357)) (node (node (lf 7010483411371519295630) (lf 9372081032898448162936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 47834058006599) (lf 84672461881366) (lf 47834058006599) (lf 47834058006599)) (lf 140203907735727) (lf 6420169578360718196752)) (node (node (lf 33538124898317) (lf 1071945232067444758) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965257) (lf 137450094542886) (lf 7583965257) (lf 7583965257)) (lf 1702428837122097210) (lf 6641602569237720039448))) (node (node (node (lf 94568470151309) (lf 9371783744745506291740) (lf 94568470151309) (lf 94568470151309)) (node (lf 34638307581975) (lf 801715503818244104) (lf 34638307581975) (lf 34638307581975)) (lf 67626072629275) (lf 3391773)) (node (node (lf 1269787) (lf 8855419035764380090414) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9002758783581515202574) (lf 12685058205) (lf 12685058205)) (lf 1826977) (lf 3375457)) (node (node (lf 3557105701) (lf 88520081440780) (lf 3557105701) (lf 3557105701)) (node (lf 14564270279) (lf 9224263832052555104278) (lf 14564270279) (lf 14564270279)) (lf 16443662547) (lf 9371729694952907980816)) (node (node (lf 61026049810471) (lf 909817293339967524) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 1071967769371164714) (lf 133605361377491) (lf 133605361377491)) (lf 14020102025498824769596) (lf 6715425574329711493144))) (node (node (node (lf 13892722831) (lf 7527046288075924013086) (lf 13892722831) (lf 13892722831)) (node (lf 3825639449) (lf 108860778528776) (lf 3825639449) (lf 3825639449)) (lf 1810525) (lf 3309867)) (node (node (lf 119859250954395) (lf 9371873831031705026614) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325103) (lf 9224263827654508593166) (lf 12819325103) (lf 12819325103)) (lf 16712081577) (lf 3309935)) (node (node (lf 161631833538599) (lf 141296773791758) (lf 161631833538599) (lf 161631833538599)) (node (lf 44535388921869) (lf 137449289236506) (lf 44535388921869) (lf 44535388921869)) (lf 139104933028053) (lf 8043483061248158040088)) (node (node (lf 3288670225) (lf 1157562554328760358) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206611) (lf 134153975529546) (lf 134705007206611) (lf 134705007206611)) (lf 1056893) (lf 7896044216647034552344))))))
set_option maxRecDepth 524288 in
private def p21140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37c15e899f0f1606541558b18933f16cc06f899f057a0aac3c541af82f2049c06f80b50056009c0148069000a000c0038025035e32a418f8ba519561e0454b8197153132ae19880b5171132a60d78179024e02d40138029000a000c003802510ee304c3c08ca7952e066454c4ca58be61672651c5110a55035605a80d49937140c3cd4c9382e62a5a61cc0b518251866165861893d3066458e49e793ce27a419d4bc382ae18dc275833a974f158c27b4b89852a2ce243bc0df00d2054c09f80df171203945d3424d82d60b741264875858a09dc1488295051a21d443b8619842a0bac3388236835f06bc30c4b1b85ba082c19d41af835e040c044805e93d7304c06f8ba513d62f0c58d4c1382ae03524f5cba513d60cac06a878b05aa05ca5e1c1990f012e9e191806902820c2c26d84c1099618dc3eb806f10312e960a9813e9717144427b4b89864601a40a083010616136c2658637135b1ff403787ca835f06bc0bc812701be02d40158027005201a40028025039626b418f8331056e04fc4ea8b1b032e1e0459cc87b088f111c06b49d590f20a543c549ad838e072c09380df016a009c0148069004a2ce40b589ad13aa03543c08141060213043d380e50f652ce60b8817916712c6e58d82a516312e0e332831b0c521a8259cc199161b001458e49eb856e27ac09f80d50f1527ae0a981570f1522e63dc89df117127564d6813f06761e042758636935b054c0ab8780935727ac4f6833a910b00145954873910a277c3c24619800a001c58741af8ace06ba207c6fd0cf906be20781790206049c0138069135a26ac59c80df016a009c0148089000e06bc12980bd0c96184432a86790d6603bc14d8225161a0a240dc82dd03662e0c4e989d504ca04fc439833a835f0224113829b01de196430c867d0d6e2c3414d8005000e06e40d74b3980de326a586c06706fa0db2439c205041621ca4d6c9ab020602240038ba500c126ae20781790206049c03480df016a00ac013802901120014012805f0396071c4d68253017a192c308865501de0a6c1128289134a2c744d18b88881f00145c5845b16722e2c22d840f00de03942258103024e037c03489aa93430df41b5499f933e268419d49ab81120014003805f00c206e41be89ab161a0dac61c81b493570224030837d00be02d40138029000a00944d58253017a324c32549ab844e088c65089aa971700145c5856b16652e2e0818089000e01845c58ba587122e6a5c5c1030112017c0dc80e5024e037c05a802b004e00a40348005004a26b412980bd0c96184433c81b516412e26132833a935b089c1118ca102d608f443d8781134626b259dc51518c52ce62b5856d167506be0d78b0c93bf055c4d6c44701b526ae11e89ab02d60f9c1f48781086e18de0ab80da881f121c07281790206049c013808f02a20224002800700be06e464881af0cf2184431b864b00f202fc05e8253081d26a61cc8bf2881f10242558391089626a4207845b073226b42b5856d1786008460949ad87d2089c11189ab171600845d349ab85ae071c11e8b3b135626b465149a986f61464599440f881e159c11389a90445103e5c489df0042103c5d249a985ae071c11e8b391352269c651c2b3067532860a98301027d327e35a86c6993b32643544c6f882631bc1a24c9b86de3214359829b0c22089c3258253017932261698c8899331c3c31c4c9780062ab20bcc17919211046208840d09ad32561a186a719271844359836a992300145904c8f8be2168a646c5150a8917be2fe84b50bdd322e2fe85ee991317fc248831b02321a6c395865e990f0c6c384870b0d3d321607786590c321adc1b74c838e561c12390c6c708c31c3c390440f8826103c23084d70db21cd436f4c818ace13da369c7350da530ae2b3822689ab30e41b6417982f200a412fc1dd185606ca0bcc08d02a200140018007059e05e408c82598cc6189c34281c482f3049c013802903ba05e412c825f059e001c0018151011a1354349c31b0d36188c34181c48ce31a4434986230c4a1a6c330831b09aa04620bcc179017a19c4327c6fd0c9d26260ef81e513111aae36e86aa98ff07740db46818012317c0008c410cad188631086808c3b19fc30dc0010c3a186a63ec36f187206da63dc6210ce931e633a834718ef18843564c758e3e18da336c66d02fd31ce30586090a0a141c1a9818b068605ec35586dd0ce531c61a38c6f87b631b6353871f0d891ad638786b498d7158c2e64c699476319e27c89dc98cb10144804c638ad613da630c1d30a4d191e38e864698bf04140764c5d8aea15cc62bc21918ae0f62365c6dd0d95316e0ef81b298b30f6c10d8c578d961b743474c5583ca05fa629c51118a315a427b4c4f820a0024059466d8cda1844344821a989b13ac27284069897085c34486110cda05f2119c2330431312611a82188c671c743194c478dfa1a32622c36d1887000435a8c418e1e184a61fc03b014130f63048607048a162261dc6b906dd30e633f86b98dba1ae261bc397186b0dbc619c347184e1aca618c6090c0a10842cd4c2f831605ea616c60b0c121412615c6790c2219b40bd4c298cfe06da613c71f0d4d3096387867a9847077c60e817f184319e460fc71f0cd927061cb8346936b27040ef89b4983b077c0db4c1b83be05fa60cc39706dd) (ReplayFast.packedGroup 6 0x9643d187bb0f5a1e9c2fe806f046e1e843d281870c2209d212cc25902a211fc103877d135a08dc43a86110c97061413a46118ace089223fc33b02362a720e0c0b500d2054c0a384cd098e130426e84d9094e0f5409f80270052023c0a88005000611fc0e087710f761ecc3d885fd090e0c5c08987af0cba197c31686230db21b8426b84110862118c3db85b30b7616d42c187a70f720b542f341c1816a01a40a98147099a0f540158027038209662fe882b0a0620420e0cb89000e000c002808d004e02d409f83d508fe02240348153028e137458d805f099a132c253812502a2070412980bd0c9618443448663040e19c434382cf04b20442331c33b045200140018007152e090410b8a9a83832c6c0a88b83040e21dc338868710ea0b3c088865d0cbe198c31686230c4e1ccc34d86850f8a07025c1c0891636017c034833b057e2a5c1208a9b1872054443b867110ea044417a825717052e260038003000a0234013802b016a04fc1ea847f171201a40a98147099a130425381510a061de440488110ff6121c17785bb022617ac54c865c971301a40a98147099a132c26384dd094e054416a833b0416081c32b88770ce2140c34382cf0222197432f86630c5a188c31387330d361a140e087c510ea087415c85630b351f1617a8c8b0636078c13d87d88d0f1ef403787c488ff02d40348153028e133426384c1094e0f5409f80270052023c0a880050006001c5c4882b0d0e1e8c3b887b70f661ec4165847e905717f4300882a99270a9c10d447f890e0444218847e8dd718ac3754687800e000c002808900d202d45d28153028e137434384c101fd30e60cc81ec971302d40348153028e133426384c109ba1364253815117121e8c3b887bb0f661ec416581110bfa121c32e865f062e18b431187af0db21b8420884630b6616ec2da87a70f720b6c2bfc57f0bcd2e260348153028e130426e8ba501121a1c07f49dd8bfa1b3e3f487e1046e1fea343c1530caa082c16b833a8cab017c64943d582a602d4034802507aa0c7c0a384db01ad14062d384a58c4a1c52251c11308ff135c32f872b0dc10f560a980d4862f12041ea41799706044209fc0b50056009c014808d011e05440348005000e037c0938179027e0c7c1938331174a0c5c3b78781051e0a2c14b87870f121e6c300823701d21954308864b017e047c1fcc47f0932127c3cb879307ab12a41ea423785d608da1fac18303d90c5e19880b5004a2e220d7c601047606bc348413f82f2049c06f80270052023404780050006001c0128c39027e1dbc3c0815513ba0c7418b811f093e128c25287930f1e1e74587816b0f060b4434343838a02151a090c15509460174090431793ba0c740938027004a000c0028151011e023406f8179187204fc3b781550f0e047c23f8499093e128c25287970f261e3c3ce83170bfe15ec65985b90bba1cb439786250c4e1b4435f83f908b60e0a1eac42d07aa135c1fa86e10e561b3a659c2e90f1603a417e83030caa1e243cf861104f217f4325831b017e1a8421684b30dcf18a437384d699630bfc658878a862f12244ee82e9027e00940018151011e009c015812702f230e405a831705821e2c074830305fe19543cf88730c2201bc32580bf085a12cc26b86df0dc218b431187330d7a17ac1c18c8588be3212658c2e9060a0c343c4879f13d717f411b49dd824e009c01280070006023c046802901be05e461c813f0ede05543c089eb05be047c25184a513ba1e3c3ce87830d830b44360468789121a1a657c19b19570d2c01149dd85be082c0b589dc93d700940038003000a0544047808d0052009c06f812702f230e409f87810ede1e1c4f58cab05c70b8c656c173161d32ae0aa811f0676128c252820b0f1e1e743c182cd0d83123c343c1c5070e1a1c37486c0994f0c6c6458c898d322a6639a873293d7001400385fb0c0a181c304879f0f3a1e6c1668575050208ec34886230d360c6c17782f501d202f432a89e98e3e192a4cfc5fb0c0a181c304879f0f3a1e6c17c899b859a0a04330c5750cc104fe012802701be05e461c80b500d2054c09f814106160c7426c84cb023e19c232bc7cd00de200a11bc2c104f2085418d8657046d21e6395869090ef1f74037881e90eb1f2403787ec8efb1f1c03787e28ce31dd4037877c8cc308ec18d86578d221cac34d43138c020fec36781af8c461c4c2d24179824e037c05a8027005202340a88069000a000c00381af0b6605e413b831f064e2e941898781051e0a2c3c387890c320af44ea4313864e0c7c14a8875057a21e20bcc179024e02d40138029000a000c003802510ee30e43c08313194d0c8638786568627009401380b510ee049c0158007000600140a88029035e30e43c6878102f202344cf82e9063a0c8433086710356266c128824b0a0615bc132879b0f1209ec1898c890f2616143ce4671824e02d443b8c3913d21e02330c007000600140a8808d004e00a43c0802b0f1a0c9418e82e90b661e1c16585030f360a04644867104761e742b785770bce12743c94313886612341fd86cf0da2188c31287130cc216a41898118933f00940138877005201a40028007133e27ac58749dd93ba276419d49eb8f0205ac54c824113d532a61548bc8933f009c0148781000a001c58781730416072c4cf4a998b66)) (q (ReplayFast.packedGroup 6 0x1e7405f82cd0aea10c40d74449840e06040f6421f850218040aa82370f160b6419d86050c0e182c3cf879d0f320bd41668531043e17ba0bcc787016a0544034825910e605e42158439088a10fc3ca879b0f2618041408577062e0c4c3cb848909961e3a0bcc787133e0f140aa813f0f2a0fe4281879b0c0205e21fcc13f0f2a140c3cd860107f20be61e2815509e613242d0412182421e3a0bcc17907f213ca0bcc2810c02129c25e84c90f2e1e7c17c817905321e2c1c1c2c10b760e0a14cc15505b20bf419d417985f20a04300820b041e1e0c3cc82c90a66329a09fc3c506920d9206ac15501a90446078813f0056009c014808d02a20014001811104ee05e424687a910f6210c1488299026222ac22488b6891b09dc1478295052e1f843c68779091a20320bcc111065e0c7c13b80f1027e02d40138029011a054403480050006009425185ed0f021dc4035813100da1e843d684fd02f20b2c3d1828905261e940f880bb0a861ec421c84c3055913f630086030f6e13f43da45ed8662111e05a84468947044413b80f1027e009c04680050006001c147828b052a0a5c2518069065e0c7c0f68197161d128e0a8813d094601ac178876f0f0e11243cd44a38f0a1dd43e387d9091b04c4224c2cb0c0205e2089c06f00da1e12088c0f1027e02d401580270052023c0a880050006009408881130f5221ec4218637026610ac2218449116622dc24686010945044e08880f1027e02d4013802901120014001802513be1e04035806d0f42044c54e457f85fe0cea089c005004a02d44ef87810f5a2c2c1e2806102260c8c19282ff060a03f43d284bd092a02ec27984390f610f1e2ae84f68227017c10285ed01f10446078802b004e01a408983c702221e34035857f0f991a560f681810d9d15fe10380f9063b0bfc1fa4111878e03c40448005000604442bf831d15391a1e3538344863b0c7402f816b04960ac407c4671897a13ca12cc259087515fe0888089000a000c003857f041619c22bfc57f0ce3017c54e457f82d60b742bf4663897613ca32bc96d12e20cea32ac49b071d192e25e83c5064a0c8c24a837109e60d7c1d645ed800a192a12cc06f00da21ca088c113078e03c409f8027011a001400185ed02220bfc07c4111811201a407d80f9060604441e2834b097a09641d64111822217f443b45ed878e03c40028003000e17b2325c2d7134a268c19d45ed811203e432a82d7041615fc0e7896112be0cea2bfc99d13320cea265c3cb069612f41b883ac88ff0c3417f83050c9510ee3c8806b0fa1104634d831a87ab02ec3f6411185d20544338877d0596044432f86230d360c6c1408662878f04fc0e0c005161505060ee817a827b1e2403587c8822702d40128c1281e304fc05a802700520234047815100d20014001800702a60f5409e8277063e2e940a384a70982131c26584cd022603c40a087bb0f661e9c2fe82ef0b76070414487a305820e0e2f5821f99120c6a0e0c7bb0bfa1e9411b87a3052616820a0c32f063e01a4147828b052e20ac1fa81510efa21d411b89ac822702d40348153063e051c26684c7098213642538333064e05440a087710f761ecc3d885fd090e0c5c08987af0cba197c31686230db21b8426b84110862118c3db85b30b6a15fc3dc4141816a01a40a9831f028e1334263828b052e168209ec3d5016a00ac013802900d200940e08307061604f43d487a100de1eb41a58189004504f610f81c1061e0c2c1838301064a0ba41ea8153016a00ac013808d011e054403480050006001c09e84cb028203cc1c188110ff61f343f4864b101217f42dd84ad08fe0f1c279842b0876203413d8c2b0bd61ccc31686990e220c6c2d282c30ade09343e0443b888210ec4028317100d0f1e25685fd078e202c29985ed0c331ccc31687030aa111fe08e8a9c87070f141a583ad0762145c1c1413d843e070418e815308fe136409e811e88ff009c1ea81c106160c1c187802b0cae02d430c8503055b16842ce8565069a10a210fc1c1061e0c2c1838301064a0ba41ea8153027e00ac0138029011a05440028003043e1ea43b887bb0f4e1e943d085fd058a01bc08887ad0cba197c26583c50c5a188c34a869b063609ec12b87b7055a11142dd85b709e61ecc24b87b8843f0704187830706020c9418e82e907aa054c09f80b50056009c046815100d20014001821f0f8a1a1c265847f02811a1e187830b060e0c0417486868f8b1de440887fb0fd217f416281110cba197c31686230d2a1a6c18d827b04ae203415685b30b7616dc404880f0b02125c2f3447f88fe186621c861888ff0f140448005000611fa343c15110ea195c43b89ad0ce217f416281110cbe188c34d831b04f6198e281881b00de1f6210fc1c1061e0c2c1838301064a0f540a980b50056009c0468151011201a40028003000e087c32584cb078a18440a0843908ff11fc279464b93ba204230cc4450b4109661b882588c23140c2d0447f81fe125412cc0611539087e0a88875135a19c43be82790c3107061ea8153016a00ac0138029011a01a40028003000e2e940a384dd0982131c26584cd038203c412c82df0676087c3dd87b30f5a1e9c2dd806f0f4208243da8531165e3234599421f85be0cec05a82070cae11fc281864b043e166a23fc2df1856068c125425982a2) (ReplayFast.packedGroup 6 0x2427784eb066e0ccc13b87f9014e02a447689010002093c20286130ada1854113867b053606d40dc804702de1d8401c80a284ef13ac19c833301b2004406e425989ca0ce41968122846f048c42941af942625e43028337065a27940e981bd118106162b582b5044d05e62b08c3c827f182c303850f0a4904f61ed813180021b2437e861682430ad407c4113984a1b1a088c71d0c5d03c633a8c770689035e12e866c81ab0cdc192801d002e07b205fc45907b1023e17882790635023604682c70586212a046c84705a22172014c3cb06c9009e015802700520234047815100d20014003802501e2044405f82770666035406b87810f5201ac03687a10f5a13f408987af04f610ac21c84450f621edc05d83170f4a1ecc14487a30aee0c4c24484cb0f55044e1e2833302aa02d424f843f09e6130c17140d781aa02d40a880690516035c089806d02421fa412c8802824302d4090813d052e0a2c197831f026207c209ec439053104c62a185a082430a5c145828f065e1f8c3f6881b0c0208dc18e87fc822701a414b828b051e0cbc0a887870f121e6c3008237063a275206bc28b01aa044c09e843b01ae01ac05d87cd0faa10e409f40d781aa044c21d828b027a0a5c1478333064e09dc0a8878d0f0e1e6c300823713aa035c3c984330aee06bc1648783026210e43ca831706261e5c24480f5024104c61e2813f02f21e5418b879681af044c21d828b052e0ccc24f843f027e0be206ac155016a0a54146813101aa22b405d88b5087a035a098c29502aa02d459c40d582aa111a05fc11101e200ac0138029011a023c0a88069000a000c0038025017e03543c087a900d604c403687a10f5a06141408961133a0b9e0e7816e850302d427e828104f610e4171c7b101761e940c38caa85030b7c1e28155093e10fc27984c30f6202ec3d28305067608140b78b0e830b02d43d181850bf6181c30488b913361eda0c2c7a30f520f140aa80b509fa06143d7827b0856136c21c84450f621edc05d8317050215dc3d287b306260c1424584890f721eac173837106760ebc2a081e709ee159c13a427b8f5e0f140bc813f0f660c5c3d841858f5210fc3d483c502aa127c27984c30f6202ec3d2830505c60cec1028cac817f04440aa80f1016a00ac013808d02a201a40028007004a035405f878d00d604c403687cd1006081c0c282df134a0cec18287e904b302ec403834f0306008a10fc155023d061610381550fc211fc0c2833b0bf6181c304880f133620320c2c47f040e0b64173880f0bfe1a5205fc025000a023c0468027005603c408880d502aa02d405f82df043e09ec2758439088a0614103833b061a0c142d0418580d602d4034818504b109ee03681330262054403482e9134a09ea15fc6090bd909ee10382df02aa02d419d830d05fe0c14281882b07060a6440f87fd0fda206c13d8449102a10cc15f8819093212ec27983cb1026122426b85010dc50e0e16f8155040e0cec18682ff060a140c4158383078a05e41ea83f9104a209c3ff8821104610cc15f43f981761fbc18b87f287ab0b7c0aa849f0202047a174c06b016a01a412c813f030b1f5405d81850279087e16f815502a201a410f820708620ba42758439088a0f52174c43105d21e4414c85030bda081c16f815507ab0cec18685a085d310c43c482e90bf61814305879f0f3212d417a85310c32322a174c431040e0b7c0aa833b05d20c3417f879f0f1612d41fc85030f3611243c9843307aa0afc3cb84990cc50afe2fe84810b76135c15f85ea88930b7c0aa849f023e0ab425d810087f30b7c0aa820706760c34218861087ab12d42fe83cb079e1e3c3cc84890a62135c64582bf95321b7a10fc15100d2096410f84db09d610e422283d5030a0afc2d043d585be0554657833a857f0f141a585f50761087e10f818586960614011421f827e140c2f683f882f3055425340bf804a001c002808f011a009c01580f1022203540a88069017e04c4099806d043e05e421584eb0872111421f8449070610c4103815507aa1fc4412882104f218042bb8237035e1ffc15f857e87ab081c0aa80bb0fea1fbc3008281094615dc18b833b06261fcc244864b0fd50e0e40b843107a905e610380b5091a0e0c1e28503053210c40aa81790fe2209430082370ffe0b6417f85ed067505e605d87f5094605e42f6c6050b4105e60aa833b061a0bfc3fc87e702f21fcc253c4990ce1128e1408601057e0b9c18d87f70d3615d4311869104750e0e103815508621fb413c84a30a06206c30082370ffa0b6419d860707062072251c30d05fe207c4f587fc891b02d43f1829908931f9405d87df08630c142244299878a130c1a48429076215942a084f6843f01ac05a815100d209643e3821f085610e4222843f0faa1f643e98601050215dc18b83130fae122426587ce843f0f1403581330262054428187d90c020a0409f87d5017604f414c821f0c0e1f6c1c1c2cd0cc1087e0aa821f09e50a6624c849f0fae0c5c3e9421f88620a0430084bd09921f5c3ee81790f960a6410587bd05920c6c280869c82f30a043008382817f00940038005011e0234013802b01e2044406a815100d21e1c0bc81d5040e32c42248789193604440aa80f1004e02340a88005000e18041408237043e1e2c03c82d90c720cec30a86070c9a))) (q (q (ReplayFast.packedGroup 6 0x16c05a86070c0a182c49e82d30922053419b8333065a0c9431f865d012a045401280cd178620a2048c44b0082040c07f804101be016c05a807b0c16181430384eb09ca0ce419b8333065a02dc16480d9012220a405489330a26101c0bc8c6085930cb419282b88123016c05a807b0c1618142758339066603644b08091105102de22586070c0a0c72020c05b016a01ec30586070c0a137419c83250286229c18a893901c612bc4b282f1105202dc0208091014e23cc16489d1063b146463542c98c0e1814305893d065a0c942d985b91236087415d40918c0a1824305893b050e10d4303893d05a612440a6807b0bf613bc19c8337022a197c31186510dc2034c26b802501220b2218ac05b016a181430584eb06720ccc193834f0c0a182c19284dd00b602d419c8143114e181c27280b9016e24dc0208315070624cc1ee84770a32165c2e74315863a0c521c1c0a9132d0bc602d80b505e10d3e302860b064a137402d80b50672050c45380e112360c742758333062a0c9e06c8828862b1814305832509ba016c05a833902860c54453431d865a0c9428c82bc862b02e405b89370082165c27b405b80b6188c18e856f0c16181418a831f989a24ca18ec60b0c0a016c31187290c0e24f416984910bf6177a18ac6050c161ca4303893d05a61244304893b0bf615cc2ef405b8c0a182c0a68609127617ec27584e50ca21c4c13b8829086a0a1c06780a900b624ca189c70b0ced0bde1d4811f8a1e151208cc50f0a8d01ee302860b062600ec00b801900fa01fc473854b00f626d44d8407b8c0a182c1898277105200ec03d88a700fe24bc25b807d11ce0bdc00c801700d2182449d8287086a053c0228607127a17ec272833906660cb419280b70082169c13a87110e2618b431186670cbe04dc06f811f10de124407081191236029c10e88f28077182430584ef06720cdc050803b00721432189c60b0c120c54189803f0a090c4e61686050c1609dc414876b06260c6627584ef06c90c5e19b832507e90c4e30586050c12137419c8325003e006c0a388a70626141449b834b017224bc0368980862b182c30485068627182c30284ef06720cdc1a78015069a24bc05089210ed600bc036894885f3078c4fd42f186720ccc27580d885d31ba432942e3940e28cc0ef89f282330b4c08c42d18e6a199a164c0a30ed50a6626b85a9094a1b8a14bc8eb0a6a24c20cfc60b0c12067c28341fd8c12181c27584e50b12163c2af8402838b07f416881c50aa6320c341428d86361a7431282818e2a16a209fc60b0c1206642834057827e015c303860b0a5a1824140816b0a0d04fe02b86070c0a1824495892d11e20a342ba8281027e05c40cc8a511426181419b832503de27f40ef88d28503181c30582810a590a3630586090c0e162427a8524822f197c395865080af1824302892b0c0e24b402b8575051a23c202bc6070c1614b40228605125217ec27784dd066e0c94292813f0a22144c08b886300ae1d9c0a882030786154c38686290c86024c03481f1075e234c0378924822f1814303892d0bf6139426e832d064a053424882d30bbe1cc43148665022e037c15e8479121e039449342958c4e1c22146c6070c1614b40e78333065a15bc1284281866e0cb40e9427b8e161aba126c5010e0d06be305860902d6143202dc5a90ade101a020c6050c12241c27584e500b6010421984031201017610183c30aa5010602d860b0c0e06bc29285270c0a139419c832d049a0104429805d024501063028609120e182c4828607121217ec27583390666124416985df046e1ca418c8285050e188c45787f90e0a03742a98041077e23ea126c6050c12241c303890909d613942b7857318c908de16984910b52177c38982018e561ca202dc60b0c0e06bc29285270c0a18244838905121217ec2728339065a09344578285040209ec14085a90e261c5431186250e521c1c2a984d30786177c3b082d300b608da140c6050c12241c21a82770ff109ee30386050c12241c2b88908849b182c30381af0a4e1814304890712120ccc196832504f213dc2b68569049a23b42ba828d052909e62af84f6835f09e419681af0666182427a86070a2209ec2c4824b0b0e182c27584e50a0e141420180450ade0cb41928227057a00fc06f86050c12241c30389090bf613bc2758339066603741b287f9029e0a1c21a85a90e261c5431186250cbe1ca4383828101ea214c24882d3022d0a06302860b120a181c48485fb12060fa424283490bbe23fc18a83b70aa509e613c81af8c0a18244838607121215c40d7815b0c0a182c4828607121217ec02281cf118207f416881c50d061a1431186270e0a1cbc2ef84d30aa506be140851309ea1814304860b120a181c48485fb09de139419c832d0246214c24882d30bbe1ca43118705035e161c32a852d11fa05ac1dd88af0402154a140c4f50c0a18244838607121223b42c48575050206ba14ac2b911f10a365298a13054e287a140c4f5008a181430489070c16241430389090bf613ac272827b02b6073c46081fd05a2071434284070c4e240439785730916177a13dc6050c12241c303890906660cb412888ed0aea27944d782310446287a13cc6070c1613bc2728337065a074c293852d0a260e3a0d7c9af0c0a0cb427283390246214c0d789791426) (ReplayFast.packedGroup 6 0xc561cd839d14890bc61cc8a4e81b3182c30280d8859309dc35442ad88b20a5e621836e850b117c1b74281944209744e242778e1e1bec29d4259872207ca126c17f0473186c3394211800206dc612861283f3104c0f941f78d560d1a0fac5c10e420f6a0f9c347035f0004353871f0c1d05e638f868682871c7c37c413398f205fa091c409068d045e129817e822b230c2db88c4821f13540da40418a6e14d402040f18eb21d94038874e81b7036c3a880710eb9036e036806f11110366466891f0a66247206ac12700f20004620863881a314e41b586b90dfd029e61081b0813f0f4410880a0811f0f2c24a84f280fb055409140598ace0fa201fc563171500f6287854c80770b342ff81f5011e029c2ff848b0af6177a014c09f0076003c3038605005213ac2728407126a0ce419980dd105a00f443880a9134900f601486050c0e13ac2728407126a182449f80d10aee23d401e803b008a13bc00d8365124606bc03e88c70eda016401f40d18c0a181c19c833309d603744168029007625644d780cd002e270a04fc6070c0a096443880290c0e181427584e5080e24d44d280a904ee20b204bc0f102f900f601486070c0a0ce427584e506660cb412880dd007a101c47a882d135e02ac49a40958aca30c203ec6050c0e0ce419984eb01ba20b4304893f008210d41e1820302a200bc04b835b0c8a1a94358403f8c0e182c0dc852c807b00a430386050c1224fc27584e506660cb4128840711ea15dc49a403b985a00ec1a583190076027c29780410c0a181c03e876d0786080c304893f0bf600fc01e88bb105a0a1421a824d0aa100ee302860700fa1db4498803b012a035430386051262182c475854b00de265204ac6070c0a24c404a803b00fa1db4305833909d61374199832501b6051c41688a900da25244ca802d0a960c5c45d4095807601041db86050c0e01f43b6820302a217ec19c84dd064a00940088147115201b42a880950e1a028e374864280fb0ce42778337187d00ee30386050082182427584dd066e0c94297853511d607cc0c3801d055900a630386050c1224fc02085fb0ade09dc416814f050e10d42d487150e2e19043838029008a01f401d876d04060f0c2a880970a5e00bc01689231176027c4988317021d027e27784dd06960ec203ec029008a181c3028609127e15bc13b882d050e17ec21a85a90e2a1c5c3838641029e010403480930eda01f403f88eb126207e41db85350aa1024e10183c3012500a630386050c1224fc2b78277105a0a1c2fd84350b521c5438b8641029e010419c84eb09ca0cb40918871013e1db410183c301460344034801b01260254024802f125a00a449140d180821814303809f0eda080c2fd8609127e15bc13b882d050e10d42d487150e2e1c1c1e185510a5e13bc26e8337064a034406c801f003a0ec40f98296821f14d447540d981b2022c4bf80cd130103664b080cd12c503463028607013e1db4051804107860cb42728339024621c4304893f0ade09dc41682870bf610d42d4871b0dd2194c38a87170dc6053c26e8325129225144a680d1021e02d426b8147026622a2051c041040617ec30386050c1224fc2b78277105a0a1c21a85a90e2a1c5c38383c30aa214bc320814f067213bc26e8337064a009400a80130022003c04a8147076207cc454893100e223aa04fc33909de0cdc051800f013d034e2ad84f6816f158427b40a784021a6a03dc07b10da217c073884080f701ec44b80e31231021631586688103321c2a9407b81ca0384452405b855606d2020c60b0c0a139419c832d00f60104091886e80af14442e8404180f6181430584ef06720cdc199832d064a016c05a808101462f0c3b588290082015c0248945019a2582020c6050c12182c49d84ef00f60104303893d010a15cc32a8932810b1814304860b12760cdc192832d0666016c05a8081178620a414384350c0e24f42fd82368103181c302860b127a182449d85fb05e220a421a8287010215bc11b40818c0a182c012831f0082016c05a86070c0a182c49e82d30922182449d85fb09d6139426e833906660c942b984330102037c0a188a701c624e423c84750b660f4c2ee872d0c4a1b441fb80a9064d020630286090c1624ec303893d00b602d4169849109d60ce419980a68083016c05a86070c0a182c49e82d30922182449d84eb06720ccc02080df010a00940408933014f0c9c219814d050e02a4069811702290206020860b0c0a020449c846d09d6139420140918a2613da042c9530c16181402080df0c1224ec19b8325065a0ccc02d80b5178620a414384350c0e24f41698491029a17ec06681150cbe188c38985a68103010402d80b50c0e1814305893d05a6040c304893b0bf613ac26e8339066e0ccc19683250896024426784d1095612bc254892f114e24dc0a38069010202141d1876b11ce10a40fb856501fe0f9c05b821301b22f0c41482870b4e1674389821d0c4623cc3488575014e08e206cc05b016a053430286090c1624ec2fd84eb09ca0ce41998025012a03642038641105215bc3128287050102de3058605012212a449b805b016a13ac26e84ab125e0c9419c84af114e051c1d1842907a6181c49e84910082037c1b384d100d202043b5808511ce07dc05b862d0db211942d9844b020603fc19682b8816f)) (q (ReplayFast.packedGroup 6 0xeee22c83ba85b311ac30a421f87360dba07ac2d901ea087a105c28b0415031618380c5098f131c0a3420b84160b5c19d44f5882631c2279c2b901f112862b683e485c3149c29482e109420fe2277c46b06f113ae12e82f889cb14641bc44dd8a2a0f1a24ac4230aca0f92213c55508020c342a244018aaa15221d4c49509360f9a1b9c5550a5100a6014863886e300a4301408f8052023a1b0c02909e50cee014833a869b112c1c8837a86930df41c8837683fb07f4451433781c621720d8c5a503610cce312821a865b0dcc27b40bd8c22193c05e4325849e05ca18ec46f01f50c66417888101ca21f217bc2ab036d0bc61a9834283fb245c070886a833f0a9c1e5413f8bf601e2020c399192900a601481d5066e0c94020819f03de0bc41c8819f144e31cc4f94041808204fc17b8c6714760c6428d84f70ac207f218cca070c161824282836112a6141c0148041030204fc0ea86070a4e13d40fe89a5044e0a6c2a88c2885ef010409f8c690052181c305852509ea14b40dc86090a0e01040c0813f0a0a0d840fe8227053600a40ea8a07134a254c32281b085e3182c302811e85c7062c317424b8a1e13da08cc5ef06d50106014860b0c0a0cdc19281ef05ee07b2014c0410a2600a204ac1e502f500a601484f68083010401484f70a222902020c119146616cc17881190c16181c27784e509ba010400d8021075e092c17185b30c0e139426e88d9012a16d423988d485c714c447285b511be02542394041864a00a417881190c12181427784eb09ba0cdc199801b003e005401083af028e18dc050824b0b36236c44587dd0ebe0d340368041005e252215fc20108650a0661d867e80530bc4010802902320b8a014c0290ab628ec09f8c6680530bc4304860509d61394140802911d202542ad8a3b08020c72140c5630ace0bc419983250502007c13a428185e20a0421382be85030ea4303860b09ea149417886090c0a02542ad85a1065a194c140831911ca238c1a48a1a86330a0430586090c0e14c41b8831911b10dc6298860909ca13742da857111c2235c1b884728ca7287c4e1825d13f90d262da8349137a09744fb432d8c161824465853106322322125c33706660cb419289890cb226aa0fec333065a092c0fe43a9823228ca1a4c5b718b90c661a4850485f308e40be42f1875204643298a4b033e27ec17889950c12182c282800f06310bc617882f88cb7000c20742f985f231ca32cc1e303be26121d4c6090c16141c2828653063206a4007865913120ea45134659833e27ca1d4c6090c16141c19b833302ea31cc0d5800f07511956001861a81b3144c1c483768083182c30280d90082233c29888d08ca7144c30586090c0e13bc2758337065a141429385250a0e0d941c481a903a5046630586050231194628983768c9b124c23c464b887e10dc1a846498ad211bc1f341af835e0d0a284c3530a1119162a8867e8c870e5c1b541ad835a0862320c44b020603fa31fc61d036918f6204863b88de18522d2c1b90b4903ae1d184ab01d518e616e8205067518d630e81b28c6308d42bf462f845205c2252c4a509f918b6129817c848f069c12381708c5719fc34785428c53077c0f18b8500322b4a2f7c5ef0d75189e20489c08c4b311c1d1462394e20014587461f836a0f161e282188c33112c204861484f709ec21e4617801a2c7230ac56907d1184e04d805e8c2300141d1460f86de183664f83d88c0703ec0aa811d09e517ee19c867e8bf304c41eb45ef8c4206ca2f6c28707e917ae0f181b28bcf001c30d45df8036177600f8ac48bb707740bf45d9800e29d22e8c29b18fd173e14d8253044d16a6004861a8b4f07740d945a5831605ba2cbc39918660daa2c7c0cd000a030432783a28aff186c34782168af7103c35d836a8aef00142074575848e065c0b84573879a02822a9c307028d1546002861a8a9707540d940558116000c18f84a300a9150e1528541843206d429ac229037205ca299c56b056a08920bcc179029514361cc8346846f17fc11b43a98a5e0ea20e2c5ff038914062fe85ea89fb18042d244fb8bfe176a067c14f019d135e2ff85de89ab17fc2ec44d38dd21b5a207c697081d134636e865a88cb1c2c23244cf8e161afa265c70b0d09111e38b844689871c5c36a44bb8e2e1b42224c72b089112de39586bc896b1cd436c44ab8dfa1962253c6fd0c91128e3878634891b1c7c318448b8dee13ea23fc6f509f5119637984fa88931bbc27d44478de213ea222c6ed09f510f637284d688771b8c26b44338dc2135a218c6df09ad0c6e350831a88571a7c18d40018c1a0002207c61f0001052e3078000826b052c09a4137829604da049c15101250176301805c81430564050414782a6051a06ec15701b905160a98144880b18142fc43f98c0e179a04fc159013d0fde10d83c503690fd618d84d70dd61a8a1eec69906350f5618d86a50d450f2e10d81b7078b103c34643bf87d6112c1ec43bb86de327c1ed43b78786135c372870b0e1201720cfc60b0c1213bc2758505033e0d921d4c2f1072e26421d1c61700010e0e045807686b7094c2048132869f1a5c31e43398dba18ea193c45d07b50a0614089fe863f184c000431d8ae6237218ac6fd0e450bc618a82f114950be617c81dd03ca284217cc2f913d90c5e1a38c270cf1) (q (ReplayFast.packedGroup 6 0x8920a4c44b08120fa2096c5550a0d0456124816c821b0b54128410788fa136423d40e78ace09b411140e5892e0fe2049c20503d902360a7827f082102062e3807b897e101202ec5cb057100b6096815902a605240aa8157005a15bc2e9816b00ba0454300808d0102223c4008763038a10d403d84b901260b3c165810d020e0b4c46188ef122e16142918911121a107c071c4bb07f5024e02e81530102223c0aa812d005a174c0e2807b05f605ac08a815710020a1c21a81590ec618042b781490126230c0fd828c812701740408149025a054c44781590ec602340ab880102d60454300828702aa00b42e981c500f60bec21a8093122612e42b7851f0a4207f4486849109ae0ef415f4081811a05ac02e8115005a15bc096864f086a0a1c040823703f90206096805d029205ac08a808d058a193c143815902a603843a88155005a174c0e2807b05de02040ff86010a3a147c44d831900ce01240fd897b08560aac26581c28103180410183c3010102360b5805d022a180401685d30ade04b40ac8153029205540ab88570e8e1dfc41c8435050e071403d84b9011a0b0c16382c1109221ac42885230b0a218443284a5083d0236071815302aa017441c812d005a174c0e2807b0972215c176816b022a055c3bf8287086a05643a386010ade052407281fb0406023442481ff03fa148427d886104020ef4247843281cb18040a4828c81c7054c0aa812d005a174c02e81c500f6215c41c82ed02d604540ab877f050e10d4300856f02920a7c2db828d011b05540ac874710ae04b40fd82031092147c0ff405d805a174c09684df02a60554191808d00ba16ec0c9807a80bb04b404680e502a6055c0aa80e70ede05ac41e8287086a18040ac873d005a174c2b784df02920c8c0718835077a120c27e87190e360a54373805d095a20ec03d85550809038e0a9815702aa1dbc41e8287086a15bc27e815502b2054c39e87130e32080414a8299107e147402e883a811b05ac016856f025a05640aa865d0cbe10d414380e30e820234141885509fa1c4c38c8201052a017442c851d066e0a6624284d48507054c0aa8833095e05643a0865d050e10d43008149077a120c14c408d82a605540718833095e05643a0812d0cba05ac32f8287086a1804016856f029211440468855077a0a62046c12d08a2054c0aa80e3106612bc0ac87410cba05ac32f84350c0200b42b7814905061c4c38d82010dce0f0c42c851d0a420cdc04684d6850704b432e816b0cbe0a1c21a86610059038e096865d02d6197c14384350c0205640a9814901c6121c3a68283066e0bcc22f84570626223428e83b711210c4e1de8049086612dc1c242f382a605643a6802d0ba615bc096815509fa1c6414a805d1122147428f8067111a0c64025897a850704b432e816b0cbe0a1c21a802d0ade08da0ffc15302aa219c070889e838b137c19181938cc610120b5c5ab005b0cc419584e7066a0c8c01f83f9146e13e42da81fd0ae215e408a802d13ce05ac12888ee82d704b415589d2822b04b43298914805b28dc19584e7007e0fe42da81fd0af217fc27c812d02b2054c0a4815502ae199c03d85b910ae20043b182f311de0b4c01688b10a0606a408a890b005e256a016c1ff005a0a0c2158313032504560ac876302aa215c0fe850309fe05ac4858913022a0f0402381c48b73054c0aa812d007e0cac27383f90cce01ec2db85b88ccf137c19186668b7300fc51e41fd825a054c0aa81fc8b6b0cac273803f07f204b42da85b9147916d651b832b09ce00fc1fc812d066e15c432f8a3d025a137c0a98155064616d403d8667880a1644125465382a60554329466582b2054c44e876900d62352331c50f01a5196628785550a8d17b62b2842107d1164e1d286368637159c12542e9886a17b2097c51307120de2096c15302aa03f44e4410b835205ba084c5ab0a09033e2d5850681470e6c0f18118812704b41e1820307ea0c6c084810b01460ba40498127019d04b6101812f025a04ac18d80a305d21962179c153111e055417d82f300f6164c47b46618ade13f2261c567044e166402c44178876130c20b45b982a6055407380e50b7220fa32fc15302aa224c071885a866f054c0aa83368cbb054c0aa81570eee038c3c5465981260414067465390d20384450464f82a605540ab879701c21dfa2dbc15302aa16ec2db81fc8b6b054c0aa85b5066f0cdc44a46458ace2e2a221cba107e62c3a148c2af04490376148844301b918e60f1853885cb0b9410281d2827f04fc0db45d38a2215742f085d285b70fe416d8241044916361cd829685fb09142b0858c84170bf40b9820b02e118de28b837a85670acc13482268c2b05640aa8060815305540ab87bf01522112307c15902a60cd41918087003207ba305c41304ba3162304c3530316142a2c4c5ab0b11181e2d5850a8c0b1584111460382b2055c0c5802d0086250a2fdc48d029513360e7817280fb03e424c807c89830e640f9441f877a122421d4145899a051a062c56d018a089c6508301028a107c26040c58ada0c1c0628145098313041f441cb839a072419d41c7838e072c19d43d78a2e0e941bb43c988260f5a1d8c3c9097a0ec22f7c389039e018a2d9c4590c1d06960d281708a9305bc16e81708a8b06640b7453188b20f6a28dc0cd006d) (ReplayFast.packedGroup 6 0x269a10ec4df0656139c19185028127024c10e8275863628c2049c21d09be0cc40ac815309e20c8c367806901261b5c50789f9143a0ebc0ee801f04ea26fc12e88c90eae01b444146d78dae1b7628786d98aca13da36bc2010dab137c19584e706460ae4239802c8d9f006c4c545c989be054c0aa84e701f611cc2e48b8a863b054c0aa832b06460c742794503857a11e4016421d8372087400a801b128e261c4c1897d000a0d3210ec6bf0ace2e2c35f856709be13c42978069075e074c0a9815509ce0c8c20286cf08420d442d1859b00b211e407c821d0a0605c2367c32309be054c0aa832b09ce11cc01680fb05791afe01f82c589be054c0aa832b09ce0c8c15c82c500591996198832b066a0c8c0f181e51355036e0ac815301b619921b8c39707362632140c2810365074e1b88335065618540e94371866a0cac0e9837d03721b3c4a880131452280c007801506e2262c512824b0d7d1b3e4ec800703720df45148a03081e186c35d867f0d9d1b4e209813c8da3187402d46cf86da06d4364c44b053600b21b8c6c909be054c0aa832b09ce0c8c1b885c90ad20ae416245c989be054c0aa84e708ea11cc2e480f886e313b426f8153065613c4191802d06e20ada364c4ed09be054c19584f109ce0c8c2b5856d08e600b41b882bc8b2f165c524898d014628222cbc33102a60cac19a832302ae046450789ab130e26cc1cd81e50b2e1f4405c888682331afc4c9898303be0e5c08c46bf8732028c08c81dd13f11af62b382228d6f0c0c15e449d832e08f40b842dd84d60b7410743e1886e12741b043c58aca0f821dbc2a5078a0eda358c1df02f51abe152867f0d1e0edc354c16304311a9e2b0822483cf124c25f83608337079c0cd818888bb1a9c354845b08ba3002354cc0708be2fea353cb7f16f211645bb42f385e60f7229fcbc716da117c5e043dd8ada0f9a130c23d04c209f206ec495084609b4073801101ba0322186c56704d6168a183cbb9177a0fcc58e41078326089c2b58106858303e4183822684130b04104427d8ada088a104c27d07b9061e2b082450446082c11241838b56156c00c818703061674067853f061a08240f840b1819a001405846a58c4a086228dcbd303ca2eaa1c1cc990705020e041810085c713ac17184b6857f001428d420f8aca0afa0d5c20f051e06aa047c35f011d1a8e03c844b05360494080467182e619c40b746a18a322e9a06bc1dd01ad17362f085cc8d3f0664173467584ba19d21e3c519078d1a760ea839103f91a260d481708a7314e41fc45ff8bc2328a2fec5550a09149e2f085268a1331b41a243f9984e307c1a1850902f50de628c8378836314641fc414f83be029a0a6c14d029e02ba053c0a704520864344868b183e30940d8817a814f05c40b9818b0372029c0bd45bd8bfa17fc2de469b88b20e5c27a421784ba085a34cc1d50cb11a5e1d281fc8d2b145c06945898ab616222c3c55b0b56161a348c1a905cd1a36287852a8d0f1784292468588b60dba106c5610495028610680a08d0715dc366467b848a133233bc1b90c7d14260c58508815302a445f4675899a0b9c338c2290316312a336c2a5066514e62a785388cd314441e3466784723152330c51301a514861538520849b09740ef824c8cbf049c077458d88be1632306c45b0c1a0b0a199c25d066519760f181b688fb097423e4653854e0cca23ec2a708f9193e11484cc8c0311641538c7c8b8f175c29545b98da610622dbc2a70995150e153821085771adc35d8c470c42150a143c32309ce0cac15d82868b6b11642c645a7898a10122bcc25301911216093848507450bde0f182f68ae7078c1084085810a1cda2a5c1df0c3619cc33f854a842f05f417182168ae3077c2a5c1b30b4a05ea291c5ab0b3514862a8867f0d1e150228fc51918c514761538b6e89fb146462844fb854a097461144ef84ba093226dc39b01a9135630e8c1c8997187463f44bb846a12de12e857e895f08d410b44ad824e0a9409f431987160c6206ac1e301a91296238812e892306e42a5448f820602ca1bcc47106f10f6e30d83da890f078c31a4485895603ba23ec1df0cd911ee1f983d888af0e6414b4451873230d221ac2a7036d10ae35d8642883f107c55441238722048a213c5f10ba9107e0058009161d0f061e085a28823002459044019576002459943c987e60f2203acc7500e90fee5b3800d16150b3e11a82ce87f311c41bd43db8cfe169a1e1cbd716fe0a945f743c18bd214ea1dec44b18ad026604c805e876f0a940da42998d5a1b3414c438d800e0034530438588260d1a1a6c1df0c690cde21b840286330e341b0431380be15cc03242fb82aa056402f42dd85aa064a169c2df05ba0b4c19482df05ba028402f42f3886e101a0cec19d03110bbe135818885d310242cf42db84da061216bc30d0b390b4e03283cd00bd0b3e15282188597136426d8406858f0f941f48493080d0b1607c84788587116c1b642bf84d6088a159c2ab18390a7e14d816a85330d1c1a683da852b0a943128232851b094c2cf428788ee00b2141c46b025d09fe20985f8846f04c41ec4205829e0ba2101c56d05b5017616b805c840314545d341ff8aca0aca0fec50f080107ee2878426838b146427741c38ac6323a040c303010105161878144832715b4113416b8ada))))) (q (q (q (ReplayFast.packedGroup 6 0x12e025829900cd02a607489c880cf012c20786cd09ce13c40238045071e144c1ec89a307e6034c51b406181d2262a025c04b12da00be01782fa809b00bc02f404b92da01261c4804782b20554023806112d9011e024898b009a011c1bc81f113910126023804d0082006c1eb860f09ca07145128391089613d451540478152048410e844b02b20554192898b005e019c4b68299008227240248129025628a4501894102a609d4207861b05360a7407086bb0cfe041c023836d06de02e41bf83810722021c0ea81b30376012c10287450b2a1d2210ec0a902b205540268325131600bc033896d053228a4501812109da139c18e8347043a28aa023c15902aa055c023877300961ce218ec31d00590c9609089c90082049c017804883e30a64074c1f101d101260ac815500ce01244b64121809a02a40a98155024102a601780a883e304144d140e980820e8c25580e881530e0c4b68325009a02a42ff8a368153285c27684e70ade07c44d18407046a02a2192ca03009a0cc419581bd13b217fc192438382b205540178066822f13540ef814b0536307c027c117044d01260278048808f05540ab80470ef50c7614d827481d70a6c108404782b2055c3e180470e7503a609380e90d9203aa027c15902a605540278835008e1d3a027c15902a60554027804b0e7908761ee85ff080d074e22f848481db09ac0c9404d940603b418e8299009a087451481d313160324225827582b2054c20782110d7607541b78391010d074e02681d305320c7413a404982b2054c0aa887f105e01243a542758422078c1258a3080e301c4108404d809a0c741ba898b053208440f1827486eb05640a98019001e27c44a88003042207540ef8087074a28c2196c9c9147a0aac501431d89be139c14d802d02a60554026831d01f211e42b6809081d7049c075431d805a137c0a9815509ce03e423b42ef87220a5a16dc383063d0b16006813c809b0cac19182b902a6055407c804c853300244d1404d809a03b630a896c809b0cac19182b9142e280c4e48299043a00b42258a3d058a01342df85130b8d0136392872709a2188407681b5009a186a162c1b900b619fc4d184d118bd0a6615282a7139d07c62b7857881b7054c0aa80da808301044dc40f1846a1a9206dc46d01f5024e02089c9131612144dc406b88260a6201ac5fb0069017611c817a80830074020805d005e01ac016829b003e005c17d895d12e6259c4ba809312d1010600b80408193054c0aa80fa8083010402e802f066a0c8c00e81ed0022262c0ac8a0313e225444ec81dd0191010600e801100ba00bc035802d09be054c0aa832b09e2139c19a832301f60adc10e80db067a005c17d81ed075a0e3c0f88b3b008203c206dc0db00ba00bc0b940db865601ac0168323056e017410e856b09da137c27884e7066a091400f8407002e0eb4521898d139a0f9c0f680db08b6291a078c983130e251c4be8993000a152a049c39903ba31fc049867880bb01ac016815302aa0cac191805d01f6147c15e40c9811606f43a9406b80ba01ac064406f8a2e3202035c56700d60dd427b406b865a1942020c15902a6055402080f100d622f4023884c80d701ac03788988193017426f84e7019211d416d8472850f094c14d8192819301740a980dc80bb017450b40c7846215fa02ec2ef050e01740a98157018e03241ef821309ee144c16240c785de017400f84f109da00441b284df0646031c2b282c701a616ac084859b0a7a1012177cc5300b90a1e02e821306560c8c01682b70572108c31d405d9456004428184f30426054c0aa8323050e03e407d829b0b2e0c744a58233133205cc02e8ba705dd08ce11985c9800e189218ec2350639165e109857986620cac1274503946e13ce143815302aa03e407d84f30b96034a279c21305dd0ef60c6817a86e3063417c4287842600fc14343479392116c514431d82a605541f980f901f60a6c1de42ef850e054c0aa832b064613ca143c4df050d025e0c58353012d01b629e8504808305640a9804100da0bbc027874b00e21d4a177c15902a6055439f80710e7901b60a98155009601b4024882e80830bbc024804085df05640aa8755009e1d0a0f8c33106560cd4191865683a7159c18e402f805e080418d82c4805f00bc0e9833506460d1c0f8819905de1afa1a3c019005d0c762b285630da904660cc8188805f00bc08c850f09ee17242b6831c8233046401784df09ce087423a82f18a2a314208cc02f02a605541958323005a03ec15b8b3b0439024e0a98157184e307c1a3817f081215e2020c15302aa213c0358836805f024c0e981b909be0cc40ac8155065613c419a8323075607bc30781cf0082282c50789ab130e25a41b881e5109e1d6c024802e8083074c0e784df09e2024c1d5860f066a0c8c0f781b902b2055408c804105e229244fc899312ee0e640ee850285e3010419a832303de05640aa837105e2260c4ae81df0a07213c024875a85e30cd419181ef02b205540ab86650366213c3e8875b0cf201246138c1f12ce25cc0bd82f10c05046626f84f10756140c5264041823226340518a48805f0cd419181ef09be13c41d5833102b20cac0ab8a0b141e26ac504898706e2165c0f2804100221f443ad802f129d140e0aa8157148627d44c7839d03ca0f6c42787d1014a) (ReplayFast.packedGroup 6 0xafc5ba8135081b092c5bd42bf96fe007c59f80d700362b3213dcb6708f216ac2b38b7f16ce2c2c1fd827b16ea1b4c09e8b3f0812130a13dc9c713960cf400f8b3f02960c7c14b840f027a123435a84b10d9a10341b68015017e0ecc13d82bf14dd137e0a5834d09ab307c0ae86b0826304c405f404f8536013a256c03f16f22d9c5bb8b7f0aca092c5b88b7b03be13541d08b73036e19e425f84ad16e913565b8856504962dec5bb84c716ea131423c442b881e10aa268c09304da0b62263c1df097e0e5c33c86b306de06dc225829b00b20d6c11344c5884201ec2f644c384da167a25fc1df072e12f60a18538818f003406344b9831a08e611c86b089670f74250844b081230da256c4f916fa157c125801f16f62dc423e8b3e890b06e41c14477889611da14fc229053d11e627c8b7c88eb0df423a447788120162119c2a7046502c63618647016111d60dc83728493092419d80a50ab2033a235c0050c61098e02c84a10326098c25f80810be21932074c0e901a6170c17a4029823200a42a24345984e307c1a2860902f90b2e11181930b3a171435b427d8596193205cc27d017205aa164c9c1072e0b22221c00d046210e615386a4885308c4352407d80fa04021b1c363176d101612e8404884f05940b382a0880b31e40be43e7872e0a5a1f0cc9f017d0c0e181840487bf0ee420b43d7855208621e8c43f087212821e7c3e907c6157c16543cd81ae2f3a1e1c55f049507b6287837303fa15540fd80c903d90f062098450876b2afc0028a58875f0a6c11383a08447089c16a822287430f0c1bbc37705560a9c5b9437799522dc206bc2a701ad087610e800b000629c210ecaa9000e295a0cbc21d0149023e1d0811f032e145c31b83770496023c2c885fc832f0e8425f8636832b06540cb80a4875b05bc0b881b904520a821b1cbbf08b22ee2074c56507ca0fa406982f500f616ac1fe853d01d20d8c28240578ad6089c2cc8056873f31fc2e785da862f0e7418b865c85170a2c147827c871f10e4214438383fa0dcc1c889a086e7143c1b9405d83ba01721bdc39b03c631f21bcc51319010dd60f184ac86cb00241d14361854a197a15fc18d057d0d660038a6c868f094c1e04341889604a2194c611094e02c2184c30906522b6a184c51b03ba078c5dd407b8b560bd42cf830900f50cee12481a703460292112c22501721af219cc5ab019e142c1e7836480eb000c03a42c185620b0217ac55b0a45081617a82048307060c0c443358b3e13142ce4249849217942c44331887e1594210835d0a4603a41f440c1984e0d1460f89e9018200c40be427b891209ec1ac432f854a084214cc3d105310ca61948af8865b2cbc0ef8b208653077c57142eb89620ca2168c2eb07a9082616882088657186c3574329885e0cfc1da85b908610bfe27c8c08812b2a945508a91012a2a7a014c2ff00510c9627084e9071d0c8e2f08586863b10841a842638ada168a121c26f04c6029211fc23f0486029218cc46f0c9214cc15a85850986015a103c56507d100e617380390bdd07be30b8b848303081c182818103dd00be002802e812b025461085ea86030c2c26342fb96ae2d4c1f98b0682ab05545ea42e58aba14442e642d98b3e167418185a6858f09ac0c242bd801a29720c3c3a7030d0ade0938c8485430a9c30f429d832e098c0c44299879a14a204fc50f013d09d613080da813f03641c481cf0bde0e9404f852884b3029406d821d834605ba105c20b14c2000c54e420b8012001452b4147950600145964075811601d40a540ff8aca108416340fb867201da07bc0fb028e03fa06ec9a915ed031607b80c501b90816259850083e312f41d741ed8a4a0b9429441e797f20a9c5e6413785da04da0a3c301028d038e071872c823f155408f4135872e077c63e403d8b8206dc2f481d50079021615084b9054a0a9c09a80850a01072e15486a4838f0d7405441c58462312a0c3c39f015105660de800b0c69055e2218b9c82ab2f441f98b2082a7133c1c3412b86520cbc12740f781ba108c04980f700b104a62b18515084d04861cc83ba805b00b40c34107805a0f82074c02d03cd023e016808e81c300b418c40db805a071a064c02d039502e6016820a805300b401440a9805a0d82052c02d0675024e1368c2a80e30e640d74067881e1ab41a04061881e1aec038836e80970e641b54049872e0a12023c45906d9010635c8642805f033430884a7015900b602384f109ce00b4017838e805b00b4024829912d900b6025844b02a6055407d804b139200b4514834708be28ac6298a3c805b01041c8804b089600b41958323057a14641bd404d8a261b62020c40f0d5a012c225802d00820cac1918061009a006c51281f3070a10245158059056d0186025844b019101364c5804d015225b2026c04d009228a2026c04706fa15ea025c06112da011c1c4804b008e0df46228a28809701844b6804b145605640aa80931316019c4e480db0099024e4d18005001e2542033c041024e268c034815302aa0cd41918157000a25440098a0303da27c40ee8831014a1e12030c299009628ac0338a2509ce13c40238045071e036c4e4801b00c1019e033804b1456139c2788047008a0e3c289846b05b2102412c837a80cf280c27384f1008e01141c7804b1456036c19683750125)) (q (ReplayFast.packedGroup 6 0x5c10e84a5068e0e1210ec03f043a0e165cb8ba306c22b4a103c423040d0a1e1cb836f0d66307c09a828718350dee61286b508cd0d0e22c837a804f009c0fc40778b560f4a013c39d03c6009c1c28c9d00ed0c9e34183c8805700ac1a142db872e09de14b84ed03e5071e00182da805700ac03b4151873a07e2086c5e904ed039e0e380e7012616c42d5810c8227044c193403382a200ca01dc03b0b7d119e10f839b03c61a8c32e4441854e0cc612e8330887f0a9c624406180360182210c009164d0ff6082802e87cb0aac34043cd8ada045a0d0c1a102dd018602683cd00c22bd21e6c06107b6018400a8c5307ca2f3c1e68a810ada0e7c2a88b2a87cb01840108bb6879b2f9c1e68c00839708c40e543e3854a15ca1edc01f16a10d86153857280db0054105406180c200541a3806d06c109f602c827d09410f3e1e78005001229521e7ca5f00062a6a1b0cc5306c10ed60658b9286eb0e6c1ba43a786b22d0a1b0c01506c10e0e0068b3286c301841da806106be0d840f841c1838229ba1b0c061003e0d74010835101ae0d2a1afca89000a2cca1aeca6d000a2c1a1a8cc9114f10d2e5868a74868f0e34311415f82be2e8a198c3f7037219c2197c51515a5029e0ee82a7014d0c8664b8a78863b29d40018aaa85df2e5c0038a7c855317645c242959526000c52c427b9546000c53641f194fa001459341e59512000c55d415f800e0034535406183ca1774030815f00db0d9c036406183ca07c436e8af100c2057c2a58ae0846719cc33f857083cb057c1b3806d0dba0794119839b0842139c14b4233803e2d520f2c1f10dba01842b284210c361bfc5f5839b03ca0d1c33341f180c20b8c0af405d87b6169402e415f98a6057c2f68421094215b41b38233049607c2119c493084201ec19883fd07c908963108c7e82bf057c13d83c302bf041c36e806101fe007c0e984eb09de12dc0af81e503ba2e520e9c5231685041e2828b9681ff13545694061804201841b3806d020e2eba036c56509ee108401680ff03e216bc1af806d0b35041e0108c53020e007c5a2418787220a12083c061020e186c0c385650496074c3158ac883a70e8c255840f0d760d9c0e9853f09b614742b941d386c2087c5b64107830e2eb456c810716d1061e05a818680c3314c03040f789b203da0e3c56709a103a6074820681df159c11240c389b203ba04fc039013d020e04180c281eb126407a41878842081c2258469030e0bbc18e418786ba0d7c1a541078552074a030c06100422eaa030c367003e008403081c3168a2efc2ac8ada80c3018408383910842110402c41078842128402c8351087e11a423381c681ef119c07b83dc81df125c08383dc80c3007c010854f06ce061c0e182a500c22b445c781d316810186152831f064208cc5a38ac308be01840774233854a186c33f81b503720cbc0ea840f0d760a541c1823309b609ec56f4233978e156456e41878a9e061c0108ad1171e0a9c20782110c3615cc35d81d50cfe2e3424281b4830f00840c3852f06ce154a0c3c54f0842061c00a8bc714ee08cc13d8bc4830f061c1a8835d06be0d2c23483ce869715ac054418787220d2c1d3856b030e0f8c220c44b052d0f8e1f184410bf915ae23383e301ef127c07b4563872200f22acc2ab03a5153e1b3854f0a5e154e21085650bda01ec0f8454f8aca00841258bb2823b136408e846701ed15360078a628a73003c53e4533801a001c5324169846205a210ac18d000e186c33586730cfe1a3c0bd817d02d2058c10a81b4835b184c0524169835a05a2294c66917a904ce1cb81df0265100e24d84028a4f005c5a4451b82920dba274c56909d2092c5fa44e98ad2045a22dc1fd09220dca027c61b009e2ff21dfcb210a362d2215ec00705790dae2e983bf06450c6625b82b5803e2d22068c5110bfe149c1be854f01a10a261cc855503ba0fe433c86b3036611d41b541858a9e18e202bc63b08de0c642998185056a015c144845a89cb0e5c27243e5830e0c720f8c4210bda03fc1f284e903e2192a291c4f916ad147e1258b548a3708c425b451982ca059c1db4515801a2afa1adc5ab05ea0d6c2ce425f82ca058412f450b98760e7a282c4f917d9140e0068b2a89930034594445b8bc6094222bc45b08ad12f61ce81e5097911c627c8bfe83630e740f9408388e206c415a808283ef0e740fb839e818711c40d88519018615ac15a850309921752281c185056a154c08040c388e2061415a80c302010816102853a8a03000c08b439f8ce619fc1cf40cb801a2c82027c67f0ce6077c0278c1c8087032c0288089008513d627c8c0489e7092c57c44f189f22f5226ac4f915f505761ed815d00b9115627c8bf6882f115420b442988960a6c1bd43fb872e077c1b7828109aa1aca1f3c45907cd070e1fd81c316ee10a45ba803f16fe007459f84130242006456644298042070a1fdcb7918a613c45b983a116ce2c2c1fd842889e32d9c0e1856504d60b740c986b70b3a16ac23c44ed8812139e225820689cb07cc30c829689c30e5c4e0861906dd13160038a6e84f7159426241c384f62daa091cc1f184e17c428a817d02f6094c0ea81c302461532261c18d000e13aa256c4590da50f4e2b382d9044d0afe25f814a84f700fc25683d316ee2d9c22e827b08f20e845b88b730ab6) (q (ReplayFast.packedGroup 6 0x2d641a18b4883c7070c22b815197fa05445a841e1898206c45fe41d9816e13520e5c051044e0a6c2b941878372121a0c2c37900a1020e041800d1652020c00a838c8107020c0108af28107020c089c31b00a1034e10684f4810700845f9802100ce034c0288567003a09ac0418bf5044e0a6c2da857317b1034e0108051016e1152068c0b716b9020e5ee8c1518222d7c207814b09b6186c35d8c75170219fc23340678c8a01460288b9700ce01445694067810601440c2806701a2009c5d18b9b01a62e4a033c0d100a2009c089806681a70e642bd82a708ea18fa033c051173a034402881850106276c4eb8ba3004e07445cd8517003a004c5a18a7108262e4c15382110c3609fc36981e103b21a3c240844b08a6034c64982190c6e2e8412b822f07220fb41fa835500cd061606880510402009a094c01d1685044e2b28472814732641bd40858b5604b2028c013071a02140288aec810b0144042850f04f20344089839900a22fa405182ad17dd028e3348106810b034408980510146021408340a381a20144089839917d62fa40fc8b4d020e028c5f784590ab609cc2d582e908a1028e0518bc8822701445f380fd8a26034c2824051825201443348afd030a2b8a035c66115e9014609480d100a2021403540df8732044a042c3990abe044a035c12900a2157c03580910786314c5fe8361180101ae09480510abe02445e74051825201ac06881cb03c602141cc80df000215ec14b814300e21304319844b09060a6c153842f077212a423186db096a133c0c38387037a022c03a8051024a03f2042c399010a0a5c22c828500e20d4c60585ab0bf90a161cc8297089615ec1be85d30bfe0a6c33b41e3839604a40f1828502860a9c60342858d422fea0f1c40f0d9a15bc0a1829b054e0dac600851306d1072e06881290ade072c1cc829717a211642948bd6839704a40bfc661179d04a6094817f09f2314c581818515d105fe09480d104ee072a094c4d501a213c430d81cb073213e427a808518120a5c225867f02fe04a42f8829b0d3206da0e5c1cb08e107461cc82ac839713e45ea86a10c3605fe0f18c0c80d701ac177806b16e601ac576828502fe072c03581d107862faa142c0d100d60a145f3845717d10a16330817e83a315cc62983a0839701ac5e4417f8a0a01ae0bf84c500d505fe0358519057901ae035817f159903961b9852503a203920bfc06b06562b8a035c0d100d6070c0bf83c70656103c35d846503960a145eb4465979e139426e8bd2878f034403581c306560f1c0e141cb97c2072c59143c7881e1aec5e783990d0a2f420bfc06b0386186c35784f080d701ac0bf83c70c36058c1538464878f01ac23c417f96e201ae195806b02fe0f1c59081cb17ad11ce28b84f682ff13e459284fd03962f8a035c17f16f205fc0688b71003a103c0428b7b167e145c0354465878e2dfa0bfc61b0d5e05fa0f1c2a702c502160a58c75081e1c041ce81e30ae607e429d808500f10da60698c0c850b0e641424277873209da068c0d100e700845cc405388960004319814b18ea022c0e3807306d2049402980fd820603f2068c02101a22f920b1c67f0d1e08640b181b4846317a408f4185854e050e30d863f0d1e1aa2068c013004200fc594823103ce29fc2e48218814714441cd81e301a206e42f580a30cf20df40a181850d0d117e2f3867e8863001c53f43e38dba009a1e5c9c117a500f622f803c827304e407c427984f214121c2c51304f10d6e006800714cd061e4aa8957086104fe09f8b9e807b061c01e40bd819a02f20bfc4f90cc22f5209fc52f172604fc5c2813302fe0b2600a834682ff024c0bf42bf88ca10f20bfc03f02fd0ace01382a980c22e62143c40905e9087624c847282ff009c0bf8347002a2e620fbcb11000a29ca0bfc17f070a2e4a0bfc01b026504fe0108133804e2e62089c4c102920a5a086c17f06b6043433740bb80060a5a041c013068d009e5cf8b93004e314c09980830226009c05d813f15a62e142b6828708ee07da09fc4b307d62d0c009820f14e208a41948b0e817704cc0418113072e2b4c0f18b43172e2e8c15380ba8267044c0138017001e04cc2b6813f098e139400c82a8827f04cc00c8ba3170a077c143844b00b212fc2048679059216ec0db413386ce006409f84e516860bbc154825d09f604cc31e81c2827f2d0c5cb8ba308fa2e12089c02701062e6c5a18379172e13f45d1847d054e2e1400c8ad30c520e7405dc317027e02ec1e5408380220d1c01380830ada045c10e4083972e00740414027973e2e74159802702262e4c5a1841300262e142b381f7001e2b4a089cb9305660afc5a18b97170a11f408942bf8026009a11fc23f0c090ace008802681072e1401f81df0a862e8a013cb9f1726009c0418397173a2d0c1a381f8843b00745c24113807e2e8a041c027003a2e141a382be8057116409a4027810600ac5ce8b4316ce104c0138b85007e08740898ba2804f2e7400c80268057020c00b802a8127159c08b402b94e22b4c5b3802b01262e5a015c1e3073a0f8c152865d0cf2309c63a802a843b00fc1598ba281072e6c041821d173a009e5388ad316860e7401340b78a2602da10ec379007e2d0c5cb8ba308fa00645c2409395a600740498b850536197425e86788107087404180e6843b) (ReplayFast.packedGroup 6 0x19cc0ef8c5b0d6208440df81bb0916064415183d4806700cc06a820b0c3615740728247169216ac12485f304e2167206ac20b0c360c8c28882e30466091c06a86d90cc2078206ac55d0bfe0354064855516aa09c42d58ca4806700cc556815b04162aec54e896b12de0a9c10886a50c7e075c0ed822b045a1a4a088c6dd16a900ce2b7815b089200cc00181110abe092c5e6866117a62814001840f0d5a28045e78151079610ac0d780bb09520dfc1c08357086504460ad856f088e28045908bcd17ae28145e8817f006f103c36680bf055a0fbc1f88395072610ea019c0030066056c2b784451532122c2af824b006e198430d8673081e1c0435680ab1802302c0ef83971382081460d40ab8c361a3c2078727054e324c10885bd0d4a096c12a81d703be0cb41168a2f07a900de20787271652288c01b8bf88067000c1068661006500de30d868f054e324c10885bd042d00ce001815b0ade122c0a680330006103c39386cd02b62cb45958b330a620ab419f80368067000c20787270066000c600814b0ab612fc1258c0a8067186c347800102220a9c64982110b7a1a9412d825502ee075c11680ab00660f520a6c14d165a2cac0988b32829b15bc0ad844909160004323814d0c361a3c20786cd043a0f642fc84a90812102c11781c3180108be098844d147e10cc1aa8393035d087630d868f0cfe28b460382a7192610d410bc6a504b609540eb822d07a908360ad856f08fe134c5f9866117e2083459483ef081e1b340f38bf9066614c415684b1083108365f98bf102622fe20f1c3e1008d078619284028397108c046c55f00f60fa201bc14b091a186c34782a7192616f435282110c7e096c12a81d702ee06fc11d803710f202320e1c55b0b560a3464941b18622040407c85f7043906761d1831f054e311c6128540821f0c84289801715c6052c27b810f003e2f32087c4bd00e22f4a071c459054e06d430f810f0cfe19f4365831507b214c42df8489085a0b3407184d681b303645f5419b88b20a9c10c861f0d1e1a2c35c8c2508c2011c1b784350b7e0ecc0eb86c0832f073c06c84cc830b1094070852a81b3143c04fc55505c101fe04f80d900fe17ba020c0410465055e11986ab0d7213820a8cbcf072e2f4a047cbe7011e2faa097ca7915c6071c556409f813e03642f783b1025d04a60ef83970501048622682ea81f731ec31085708117022c0ee8233073603ea089c0c9032d03de11986b901db116460c40e58ce61a3c10b407b8ab601ea06ac5110d0d030e27180c280af056c02b407380320142033cad300ce2e7409f866300e6080409f40838aee1b3423d407380e62e640418ba300ce055c05f86cd0592103a041cb9b00e62e64047813e80e7019c5ce807300a22e12039c0730106035401380730be2039422582e481cb17c4143845081ab03542ad8ba3073211645cb850b172503561cc8ba31726077430040839736009c34a8073807e01445c280510106009c28b824b00e6107c038c61b0ce601c41c8811f03fa02d62c881d5185e04b2038c14b0aaa06bc1a983f90bfa07542c8865880970e6403884c1081e0a5c254842f0d76113c1ef804a8107009c5c28b9305122e6a039c5550712039409740678dba0aca028c07300ae019c56b805700a2018456a80d1004d019e039805700ce0aa45ce4067803a015c5a1805100ae009c322826b00e62e745d18193016a0a6c5cd839900ce0adc5b34067802609ac0c98347004e2e4c135861b0cfe019a039c05700a22b4c09f864500e604a42098ba300de04845cd406783360a6c15782b1036e02940ea819c80af0144033805701aa09ac0c980830562066c089408380ae0144322806704d6064c16e856d0d6e020c2ce40d580a2019c135819300ae15b407b82d9010716ac07f408185e6016202bc05100ae0344033405780a2019c040840900ae020c135819305360c5c00980d5001a001c53440d580a2019c041808108120de40f04057830a015c06a408184d6064c02c80810619015e0338083179e2f4c028820f04d6015c1e9829305ba078c25940d580ce0614028801304d6020c2b68263081203545ef8a7b000e037a06ac2bd0361020e0338051010603462b6824a818b0b4c14840b58ada11ca041c06700a2020c03080c48107019c0308bf501060d9c033805101ee03540e180b5037a09ac0c9842901a1035603080d5182a2f6c0098559000e2a3206ac061073603b41cd80d50b1a2f72076c00702a20adc14d80ec82a301840098a8e81ef314c03340d180b20f7421b80f7041e09ac1e98583080d03160628b4e8107020c033806101a200745ad40d180ce0184028801d09f20342041c05100ce01840418bf100ce01840de820d02a2004c218415182a2072a106c05108da0f7410782dd04d60f4c14981e38b0609420e5c06116e906f60308bcc82a3018430d867f02a206f4243805b182905460308bf50c3619fc06a82f70722036455e408380c209ac009819309fa0a6c6078bd91516117c32e406780a20c6c0338af700a2300c2b3826b0106072c5e8408380260d6a033c185010601440338af5003a2b14209864515fa11641628abe822708fc07f4067822600740c2808302a2019c28181e300260e9a0f1c39908260eec009815e82a30144135801d0ace078c1638227053605441cc81f916aa)))) (q (q (ReplayFast.packedGroup 6 0xbc0438023002a051c30d8233032e300a043c023023e0c6c0498c02805f008c0438bfb004600bc596403d847a0692017c02317e61a4404d8023180e051c17384cd0316068c1148241014a00bc5bc854b063e00f4601402f80460ac40178af70512050460180a30cdd00be541813b01f2040c017801716a5021e0118bfb0046301c0118b2d010e026c011811f021603240dc834d00ba300c57b850f0aaa17d40f58546810f008c6028023156a021c5bc845d07c9021e0118a8317e62ad40438b53002e2bdc04582891805026e11e81a702e1021e011811f019a184425380870ace03bc0818043047a0b04089405383ba1744029406387e604c202dc3f301620f2201ec2ab184a1ad4230803c80b31a74108404988b2020a011c0230ada010c13081d70225010e120829080630fac17e402380862dc40218061179a008c021817f00622ab40248b20808701840218b75008601645858023154e002404d405980b20de45bb40598ada0d9c206802d00c61aac1194043808600c40308023032201645fc80610046064427440598556003c2658af280931a240d4810b04520162021c0310092016c0214081814a03240d04043804615b434481a902162cec11481b9013a010c040409d8a962ada02dcb3b00b60024597815709fa2caa02dcb3b00462adc0ab84fd15650126024803080b306e402140498092008c34481a9021608a40dc805b00861b445994043820a0d9402c831f094e0d4c25180430159016e3688aba8093008c20080230ada042c0dc805b0cfe1ae4125809d00122cbc02483791655027655b804906f22aca02cc36502f2129c204805881372cec2b6811716f5020608b8b2e806302040184059820a128402c83eb089602cc14f8680810f02bc2be80ac810315b45c5406384fa189c5bb40318046018405c822900c62f345b8820b0ada2ab45908a7906ca16a408284a70ce602b405983eb07ba128422584090d0205e41d780310c59018e011856d00c62a9c53785010819018e05c82290046082c2b68063022e092c597406380c6008c105856d022e0e8c253856d0102313c1f584948103092c55b4063804602e41148063155a2dc45908a7907fa2d22031c023041615b408b840d0046082c2b68117017208a428f824b165e2a141fe8ab680470274040809d0ada05d40118017018a076c0704023813a05d40308023099a0904173828b039e018403f81d7063603cc0d68063014a11a40c0838b0136184c1d58086813b0274016856d09ee02e412080e103fe09a413e80c305950276030807e810300b4008800f023a020413081d701b602740b5824103c1027615780f5014a027402f41d78ada046e13481d681c302e411e8258818716bc20e82e7039e038427f852d0186080a031c06500c6046c04d80a4835b15b4113822301ea06b2079c02d0ada0f7404083a9093e09d4032408781e6021a0edc0610562076c01141e1814a036c0d041db84ce064a0ebc2b1044d00ce05a8033038710845574033816a000430d823300662faa0d7cab900122cc20c8cab100122ca208fcb2d00122ad205ac0b5023e05fe2088aac825b09dc571411f816a00043448229096e00445a4410f85c62d2205ac03f0169039615286a4816b000405a840101ab06a41d640b58002186c0ce8233181600ce0198084811f1a9429a863e810b06a43448549049e0a4c096403383520212000c00114fa00fc0008a7904162a24153833314da16dc00b8a58800302d45e4800100660d9c05a83cf0a96023a019c0b5079e103c366800100c200cc5938bed17d22f9c055803f17dd02d6000803301ca325c5908bd5046a0c62038cb0b00e22df2000c03f000101c630d868f046a0b3c3528b7916f60a6c1a08082800300045e48001079e01c430d82330ce62fac02e80b515d901c600083cf081e1b340a5803317ca2fbc5938bed17ce02ac5f486dd097e2faa000c071192e00cc000861b0d1e2f5459084af04ba043c5a44001800201c40198c970c361a3c20786bb0d5a28045ea8bcd17ae2f4c5568b21140a2f3c1e5815108560f9c25781af06de0dfc1c0825d06ae105a000c071192e00cc0008647081e1b345ea8bd7164208d4352829b06ee1b740aa8bd1016619041ec40ab88b211ea038c20b00660354038861b015608cc60540718c3619cc12580b502fe16dc0388bf8816b092c1d28697016a047a06ac20b0066064406a81bb829602ac5fc84bf181502ae30d867f02b60a9c05584350d4a122c11a832c81ab06440dd817f05c61b7430d868f081e1b3406a814d802e05320dfc61b0cfe103c39382a708b2158c156417f95fa2afc0bf8afa837716dc1448bf883232ffc6008b2b02ff0a9c078414d85f602fc5ac40d5980e301421f8b2c806719a4019817f179215bc019817f079e056c5f78b2714322854557814d01aa023a0a6c40f0d761b3450a8a1900c22fa409882ad0a62011c1f783f1096205320bfc0e5192e056c590806117a215bc3308a0517ae2ab45008bcf08b20ab4207813d09621b3435d80bf06da0fbc1f8814d86fe0afa072c20b00ba0b8c2ef4033806603942ae8bc9155e285450c83cf0ade056c30d86730cfe092c5f581df0d62306c62d82110916063c0c881bf05a103960198bef00662f245578a1514320f3c2b7815b01aa198c5f54037888e00da06ac61b0cfe) (ReplayFast.packedGroup 6 0x8e0008023026600cc1c683cc806700040998a85000e00cc17c4035801e1b7401a8565000204cc17f838d022d00d600081068067094c03b40238316181c1e88338803f2a245368a8508fa29e2000c0010cc200d2000c001165600d401b84cd003e0004011822900c219a4022815b16422ccc0cd8b2c803f00d401b81cf010e00cc00f83230bfe126c020401f8066008c0008037008a007a019cc530002008c0198b28803f2c84599801f165900ce0198b20806f013c011c00100462c9a019c0350abe2ccc1538331160e005c55f822500c5007e01a856f02b6066c29a80e2800300dc0008033003e19d41ed404b8cc62ff200fc001099a08a401980350cd2005401b804b0cea056c15a80450336007a025c0350cd201840a38bd1033a301a01bc033004600540f88036800300cc0118015000100de0118bc900ba006c5764033810600cc01b82e70352014c01a808700e201b42668229039e156c2d58271009601fc2ce83350be60c0c187808516ee03945e7408584e206c2041c03300da00dc33a8b5080ff156c28785f50b3a168c2d68581030901c601a855f0496314c0e5806d006600dc0388675169501c601a855f049600cc036803718020a9c33a814f16c101b6011803717cd012e18282d6806f00d40198087006e14442f08323039e14ac24d8c5300830cdc2f982f4806f00cc348806d006e01045e6403780661a44036803300e201fc01b808314022f5c002804b03a22b8a025ca0d15ce0b8c0254083800a020a01bc071006601b403f808517ae01c4019806d00fe02145008bd1140a001401a856f02b600da043c33b05cd0216002819d05c6021a03fca79008a056c5448a830c9e066a038c06d00e2005c03f8005010604b2038c071000a043c01a819d0296186c5ac823304ba13ac2d586d918160d140c58507081214f417a4083833a017457e407f94b22a240538a7880e32a24536844114f101b6036802317c901b6011803317921a440118bef1432285401a856f02b607c4036803717d101b601a855f004607c430d823304962faa031c3990d5a1aec28d850c8067008c05a802300662f22027c023016900d601a804f004600e405a404f80da00d401c804e806b00d45e78063006a01fc01184cd05ce073c0388675051e093c16f82d5010606a4169408382aa01941be8bd11692183409c8b7080ff018c173807f00c200d40d48bcd15c60d4413b407f80c601c401a86750a4d01c601a806d80462f2202fc3d71595007e00f8b58808329fc2908bf8806b018c0118035099a0b9c0e7812b051e093c16f804103520c4a020c4cd00460b9c147824f05aa0b7c11481cf0132014c020867516a204e40728b768083008c5f3403580da018c03f82e70352133401182e7051e093c16984cd00460b9c147824f00820b5433a82df031608a40e7805f00ca02241be808500e200d409c801b16e900d653682fb16a626dc4dd80350bf208dc090857a80e3070409c835c8083133401182e7051e093c16984cd0452008c173828f049e0b540e782df00ca0df40428041010604e403840858c56039435c82c3028d01c60e08a6f033a01c405140838cea0b9c0c5835d16aa052c0ce8123014501fe03182e70352008c0f884cd00460b9c147824f05be062c0e7806506fa008c0a5861b0af6307c119839102f607540fe8bea80db01b4348806280db314c030806305ce062c0cb806d00fe2cbc0ef86b10cde309421a835f047101fe03f8005037501fe049814f054e2a22036c02303e21334173818b039e08e406c40638046013c05a8bc8809f008c05a81c30a96008c05a8001010a2faa01cc039009d008e322802280a72214540404f80fe17bc17381cf0a26006c14c80a0805f045c605402386f200bc5eb802d179e008c5e8845917aa013c590802317a20b9c0d4808314f1013e5908bcf17aa02ac366817f081d00be016802f01162cac00a8a81000a017400d8af4805f013c045802f00a62ccc22c8197165e03ec35d821f00362afa029c0530136014c0028015150d014e02980630145014e029801506bd014e00280ab0d9608cc00a8092809f014c5958ab30012159c18d804e80a7022c0178053166601b454e80a5002a2982052c4590cb602ec30d86bb072219fc023837d08b608cc597405380a606bc04dc01b00ba2bea029c06d0046018c55d8053002a2a22029c0830c36117433f801b00a62bf2045c02f0116026c595869115020014173818b032e08e45fe409b81362ca4599819701ee2cba04dc04501362fdc51c8a35181a02941f883ef015a0ab4207839507261aec21e8153008d02b60028691150d02962d981310732001457d800f150d026e04d8bf908b2020c3488a7e81370fcc04d81310147186c11981971815026e002809b0d220d7a04dc3f30b660e5c3488093832e2a12045c02f01162fc45598b2b17fe00241f9861b0bf2159c2098b51073e005c57a408b81162ca4599845901262ccc04d845916520f9c14b840f165e0e4435d81ed013b0df402340938416026c08581b9019204a459782890bea2afc0f586588117056c0458bf7035e28e451a80371819022e01183f30136022c085809300ba04c45fc8afd081e17e436684130299024e0dc81910802002422c85b3019204a41c881fb156d022e105805d00c62fe45448afd064e021e00b8b58805f)) (q (ReplayFast.packedGroup 6 0x664317857e803f046424885448017314c0308bcd000a002c0698072801701845fc400780ce164c0134005809a001c00280b2800f007c002800b04ba018c00380610ca60112003c03f00c2001c006803501422cd2031c001000a0184033800f015201840008005003e002c12e861b014e194c3478063095e2c42031c03f00c2305c3318c14803f06f4002c01f1756002c002801f00c6198c109803702a229e40748409080a058405c406389e200da00fc0050016018c00f800107c6097403c803f018e031200fc0010cc6009c01f800b04ba007c03c800f0cc6002c049803f0705024e01f815d014e2c0203cc2a7012e194a031c6dd00c62ef4002807914ea01fe06a809880f313e4013407789f2024c0134063800a002c331855f176e2eec53a8397001e2b6c184806306ea0d3c3108b6b00f2197421a8bbf053604942378100800b002c03b80050cc601fc586855f012b02bc5dd407f8002130c013400580ee002c030800500022ef404a8b19046a01fa04ac00b00ee00140008bbd0dba2c34049c00100d22efc2728bba80d30a9c00080f1163900160028bbd09f20f8a002c25d098600dc002846b098600dc013825d05e203140568c93054e075434783f70d721212002c4c300d2278c4f08b1504ba00142bf80a5012501de005809d176e097403b8095031a13e40e28b36812b2ea45898005097501de0058663179e02d404f8bfc8017033c5a88b4900ee002c04a8b45158a000403383a702b9025604a84fd16b1025603980d3169101de00c8b4500020e140e9400b82222d24066852f019e01dc06b8073004e05940b381610542002c01f8b628017002c007809501760a0c12f8b4681af00040098b448177314c5634077801e02ec03b800100262b6a05dc52f004e02ec0ae8ac4819f033c0008b4516920334067801301a62d641788b5506ba1392069c1990759033e5a480cd019e0f8c066803f001a13e4069855f015e147a069c44316c9033e582803f16120a9c2138142819b01845a740c580022cf427c8b16818718fc5d540c180c22f340258bb4817b00bc5d740bb80e62d1205ccbab077e2f2205ac03f1801020e0308083179502ce0308bb481630ed401781ee80fb0c2c03e40af872e0a5c0a481f2815b067c01740a9886207da053c24d005d0296336802e814716dc017405d80320172050c0d7005d027e23e802e813b00045db406980d2019a04dc215005d026601f8bbe80ff01fc194409782ca0fda049c00504ba163c05e833309d6105409b82ed031e0822048c6dd17d502360008bb48117005c5a2408789f22ef401784f080ff15bc183808b010e01fa045c30701131b745dd4087800a103c35d86ad07d615bc5da839713820dbc204844b078a0c1a011c00100462e42042c691069500260048b1c80df01bc5de4083805e2ec2037c4f900dd01fe0268bb680ef061c08540718ace046a037c027170d017e0178bc880a3017c57d805100db15d40cc824904de060a02fc01300a20664173829500be01bc2b2809115f201b416d8af480df004c028869f00da0a5401f8afd15ee2b8c0288029003a2bb456282a704fe15f4352406d804201440098a5b033200fc1738aff15ca2a54001802915de01b421c4029893a09ac2b386bd0052089a02fc051033201c40288013003a01bc173820102de06e40e480c90486127414e82b903aa05c4114829300ee01f402f83cf06420edc1d68ace80bf0c7c1d18c25188e06cc575805f15c101de0a283010b4101c602882010a1e073408a809f02d901be0f4826f031101b611a8ac080bb014424e826b041e00a40c9405982e205cc0e6819480a70324085404f8a1214c2025c213005d011601f8bf880830024047403780022e4a017c037005e01040158aec8083006c011402f804600dc020801500360e34022815d005e2bd2022c15d03b101060118015004600dc020806118060d6c25c8a8280830184069403780022e5c18d8001027d00d62a68ac0806716ac04683d30812107420d82530152155c0848097019d008e0118033006a2bb2019c379006500d6000802b00cd00ce011800100ce00cc0158af480670004033802b006a2bdc019802f8002019c01f8afd09be00bc57c4035806615b408b84f280670004197402b84be0572011c023005600cc5f280fd17d200fc5f78be708b200d41fd8bea806b2fa45f78be7005e001c29c4033805600045cb402b804600cc015831b17ea132426f402f855a103c30d83910d7619fc04e845a80570de4015802f17fa003c29984de805f00ac297804b08e100ae01a80370082159c015822704a6003c2b38001005e2d540e981df072e0432015c03f053600ac007802f807e000402286d308b200ba022c00706b2057c34d8a84808300fc00080e680572d540158b58806f00d400b85670082003c1138253007e0e3401b837114d90106007829b0a5e159c01f8001008a147c2568040808b0d640af841308b20eec0fa83910461010601f800102be01640fc40378826052c36980c108b22a2201acbfb007e159c18d8c0303be0e5c27a85ab021a094c1e940338002008c099806f000204cc5cc8b9b002e00045ce8b43001e104c2b3800114e200cc5d1834702960304091825302ee03ac11340338002104c22c83470279008e01f800f006a1b740008023172e0bbc53e84b917d5) (q (ReplayFast.packedGroup 6 0x36001803f000e0024000800b068e050c30d82a70cd619cc3478a89166606340b483bc8013001c017800a800f001c0048000800f01cc001c15b0003002c0008007000600840088013004a0064028801d0a8a06640dc81cf02e208a400d800d01a600a400b400d804a2f9c557800d0a260d2402a401b801615140e7801a802700040098001003e002c00380031502000435080d31511007e0138a7c802f00fc55d4003800a00040038003002e2de4009801d0a8a2a0c010801916a6073c06e8051024e01d455a40178016001c0008003002600742a28199004200640e78171002201441148399002e003400dc01b04ca082c00f4017801600840088013002e29bc0148aa68037127402c82410045000e001801b0086016200dc0030d3e1274120802304ca0ac40cc807d0311000e0098021000a1a7c00c8051007e00441cc801d001a000c60381e503f22d62006c00517d20f3c0fc8b4c8007002c0028011033a003454180031569003622c83c1003a09ea000c00b000a001c0008bb9001a00e40e784cd176e08a400d80bd0cf62ef458e8307007e2efc05581e30d860df4085864700ca0d2c247401b8002003401c84cd0452006c10c868b007e00145db8bbf06c600d2006c001001a00b45d78b1d001600040208aaa801b0014005800d000200cc5db8bb9003600dc05e86c7007a1ad401f8bbf06c60dbc1c8801500a607ec00880ed177500360058001006600c414d801b017a00345de803f163a00145df8a75176e01245dc4037800a002c000829b003602f40068bbd00662edc5dc8b1d01560262016c005000200cc5db8bb9005a2ef401f8bbf06c600d436380ab163900d6002800b1772309435a8461036a06dc023836f0b8216fc0dc837d0a6e175c3468bba8063002c0198035017a00fc0028001163a29d45db8bb9177e0d8c01b87250b7e175c3418001015602fc0188bbc806f2c742a88a74806b000418e80c300022aac019831d14ea00140058bb713de2ee432a868f0e4a0844352821b007e2efc1b1803b026100ce005800106f22ebc00d8033063a023a019c00b00020de403f8bae803700d4005401780160e6415d8684801b09143534007800e01cc5c24007800a2e74033801b001600bc0068b9b007e2e8c15380670022001c2258016801b0034538800f00cd005e3058017168500360058025027e00bc1a3803f037e2e8a005c00517a2002c0068037175500360398013033229e40108033003a00445ea8b4902e208a402d8b2080170034008800b09e200fc5eb86610cc62f3c5e980cb0b6a006c571400d82b6002c278803f17ae00345718661179e0ed40e8400d801613c4007815b00e6002453c818d007e2f5c2ad85ab0cc22f3c22c800d07d6162c114804506a631bc0278b490812167c129826d18962f22022c0730c0e06ac084400d800a056c0398009031a0cf405f86c5184e307c0be8253002e167c19a8409071e17f41e5400997560114002804d163a00341bc8bb70096004401f8bbf06c60744369808b0011012e02b8213010e15845db804d163a0034025405789f202dc5de404b849619145df8bbb0b6a012a026c0051771012e00d8008808b02f40ad81ef0c36058c01ac2a7013100460088b99008a00fc5e6802f03ce00d40078431028501160088073176900460468011004e2f92008c08d042600fc5f280111799010e13282b10441007e30e801e806b0004033804500ee2bca019c06d00e500a603980030caa15fc33f8253003d009e0148072801700145e8400980ae2b6a002c00500ba0014013804b009a2edc00482130162002c2b680af000a009c025808880130014016800500ba009c025800906f22eda004c005004e012c02e8bbd09f20014013800900960174005856d170a1b745dd8085015d002636e8009000a0174013804b00c50026002805d004e012c55580330dba00140268c53004e012c02e8bbf00122db429f83e5163d0026002805d004e012c0268bb7001615b400480ae8067001402e802700960984038856d0086020418e86dd009a2edc04a800a804f009c002805d1755009e000800b000a034401381750426021c005800501a2314c5e9837900662f3c1ff84b28017002c00281750181002e00580b2804703240ca816e80170174002c02300160184046800b00c22e64011800b00c2020c6298005040e108c36e807b08a9008e0058061003a00145f2401181a62fe2005c0230016008c629801100022efc5d580350cc62ef40cb80d5063a01a2008c01107c5008e048801100c2008c5d7804d17ce004c02f83cf05b5017e008852f0d3e009a008c06f00be1b74008407784be028a037c15b00e62ebc27c8bbd0abe092c008406380c201ba008c005002e00d40138005007e00440e584d4802300d401380110056018a008c011006a009c005807715b62eac5dd85d9061205641b08aab05062efa03bc00b15b6004401a8027176e2eac2ec80df00ee157c5de401180220012031c03f000a072c2784035800a0044000800b1756002c0028035002e00045df8bbb15b60d2c1b04035800229d45dd8569006a2b6c184839d038e2aac1418bb70696037a01ac0170009002e00e8005800a01cc34f800b000a01cc01f80130642034c0f2400b800a002c0398013009a186c33f86dd006a094c08c801f03aa00640a8812e806b) (ReplayFast.packedGroup 2 0x3f00020024002800b0006301c2218b2c8007001c0058001001a0044007802b000601ac07f40118016001c000800d0136000427c8a810cc22a1a006c00d001e00540088001000600fc004800b000e00ac07f8afd0cc61164153813515f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21140 : (runProg 6 (evenMask 217) (s21140,get4 s21140 0) p21140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s21140 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5007,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1219 32),(R (R (R Z6453 u34 34) u85 85) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2183 u98 98),(R (R Z7747 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z335,Z5217,Z335,Z335⟩,⟨(R u32 Z1426 32),(R (R Z6840 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2349 48),Z3525⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5692,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z7169,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u116 Z2673 116),Z3825⟩,⟨⟨Z967,Z6108,Z967,Z967⟩,⟨Z1933,Z7460,Z1933,Z1933⟩,Z2985,Z4921⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5036,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6532,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u123 Z2229 123),Z3328⟩,⟨⟨Z404,Z5304,Z404,Z404⟩,⟨Z1477,(R Z6920 u85 85),Z1477,Z1477⟩,(R u112 Z2388 112),Z3618⟩,⟨⟨Z721,Z5785,Z721,Z721⟩,⟨(R u96 Z1645 96),(R (R (R (R Z7228 u34 34) u74 74) u85 85) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 Z2776 118),Z3869⟩,⟨⟨Z1027,(R (R Z6188 u74 74) u85 85),Z1027,Z1027⟩,⟨Z2015,(R (R Z7528 u34 34) u98 98),Z2015,Z2015⟩,(R u123 (R Z3050 u115 115) 123),Z4938⟩⟩,⟨⟨⟨Z187,Z5072,Z187,Z187⟩,⟨Z1338,(R (R Z6568 u34 34) u98 98),Z1338,Z1338⟩,(R u112 Z2280 112),Z3394⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5453,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),(R Z7044 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2431 112),Z3677⟩,⟨⟨Z772,(R (R Z5915 u34 34) u98 98),Z772,Z772⟩,⟨(R (R Z1787 u3 3) u33 33),Z7307,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2829,Z4757⟩,⟨⟨Z1116,Z6280,Z1116,Z1116⟩,⟨(R u48 Z2048 48),Z7608,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3131 u53 53) u57 57),Z4956⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5160,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u123 Z1390 123),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u123 Z1390 123),(R u123 Z1390 123)⟩,Z2316,Z3454⟩,⟨⟨Z621,Z5578,Z621,Z621⟩,⟨(R u96 Z1558 96),(R Z7107 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2477 112),Z3759⟩,⟨⟨(R u50 Z899 50),(R Z6036 u74 74),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u116 Z1854 116),Z7373,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u113 Z2928 113),Z4848⟩,⟨⟨Z1162,Z6389,Z1162,Z1162⟩,⟨(R Z2130 u97 97),(R Z7666 u85 85),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u118 Z3189 118),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5016,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1236 96),(R Z6458 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R (R Z7763 u34 34) u98 98),Z2189,Z2189⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z353,Z5230,Z353,Z353⟩,⟨(R u96 Z1440 96),(R (R Z6847 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2359 48),Z3555⟩,⟨⟨Z678,Z5707,Z678,Z678⟩,⟨(R u96 Z1605 96),(R Z7187 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3829⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6124 u85 85),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u118 Z1960 118),Z7493,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2994 u114 114),Z4925⟩⟩,⟨⟨⟨Z153,Z5053,Z153,Z153⟩,⟨Z1307,(R (R Z6538 u34 34) u98 98),Z1307,Z1307⟩,Z2237,Z3337⟩,⟨⟨Z472,Z5312,Z472,Z472⟩,⟨Z1485,(R (R Z6949 u34 34) u98 98),Z1485,Z1485⟩,(R u48 Z2402 48),Z3645⟩,⟨⟨Z736,Z5813,Z736,Z736⟩,⟨(R u96 Z1649 96),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 (R Z2783 u114 114) 118),Z3874⟩,⟨⟨(R u116 Z1031 116),(R Z6204 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2022,Z7543,Z2022,Z2022⟩,(R Z3078 u52 52),Z4942⟩⟩,⟨⟨⟨Z262,Z5097,Z262,Z262⟩,⟨Z1351,Z6586,Z1351,Z1351⟩,(R u112 Z2287 112),Z3417⟩,⟨⟨(R Z561 u73 73),Z5524,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1530 32),Z7069,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2435 112),Z3703⟩,⟨⟨Z777,Z5960,Z777,Z777⟩,⟨Z1796,(R (R (R Z7333 u34 34) u85 85) u98 98),Z1796,Z1796⟩,(R Z2836 u115 115),Z4765⟩,⟨⟨(R u118 Z1134 118),(R (R Z6310 u34 34) u98 98),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2065 112),(R (R (R Z7633 u34 34) u85 85) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3150,Z4967⟩⟩,⟨⟨⟨Z300,Z5184,Z300,Z300⟩,⟨(R u123 Z1399 123),(R Z6760 u74 74),(R u123 Z1399 123),(R u123 Z1399 123)⟩,Z2334,Z3467⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5585,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1572,(R Z7115 u85 85),Z1572,Z1572⟩,(R u112 Z2481 112),Z3763⟩,⟨⟨(R Z904 u17 17),(R Z6054 u85 85),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1873,(R Z7411 u85 85),Z1873,Z1873⟩,(R u113 Z2936 113),Z4878⟩,⟨⟨Z1192,Z6400,Z1192,Z1192⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7690 u34 34) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3211,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5020,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u96 Z1247 96),(R Z6480 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2202,Z7775,Z2202,Z2202⟩,Z3320⟩,⟨⟨Z366,Z5264,Z366,Z366⟩,⟨(R u96 Z1451 96),Z6885,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2364 48),Z3564⟩,⟨⟨Z692,Z5733,Z692,Z692⟩,⟨Z1624,(R Z7206 u74 74),Z1624,Z1624⟩,(R u118 (R u113 Z2712 113) 118),Z3858⟩,⟨⟨Z997,Z6140,Z997,Z997⟩,⟨Z1977,(R Z7501 u85 85),Z1977,Z1977⟩,(R u123 Z3026 123),Z4929⟩⟩,⟨⟨⟨Z161,Z5059,Z161,Z161⟩,⟨Z1315,(R (R Z6554 u34 34) u98 98),Z1315,Z1315⟩,(R u48 Z2248 48),Z3352⟩,⟨⟨(R Z483 u9 9),Z5368,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1504,(R (R Z6992 u34 34) u98 98),Z1504,Z1504⟩,(R u48 Z2406 48),Z3660⟩,⟨⟨Z741,Z5837,Z741,Z741⟩,⟨(R u96 Z1653 96),(R (R (R Z7254 u34 34) u74 74) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2795,Z3878⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6244,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2028,Z7579,Z2028,Z2028⟩,(R u123 (R u116 Z3087 116) 123),Z4946⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5122,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1359 u74 74),Z6692,(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2305,Z3433⟩,⟨⟨Z590,Z5550,Z590,Z590⟩,⟨(R u32 Z1534 32),Z7082,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2458 48),Z3710⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z5990 u34 34) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7354 u34 34) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2865 u52 52),Z4779⟩,⟨⟨(R u118 Z1141 118),Z6348,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2076 112),(R (R (R Z7645 u34 34) u85 85) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3155,Z4971⟩⟩,⟨⟨⟨Z320,Z5192,Z320,Z320⟩,⟨(R u123 Z1405 123),(R (R Z6796 u34 34) u98 98),(R u123 Z1405 123),(R u123 Z1405 123)⟩,Z2341,Z3503⟩,⟨⟨Z647,Z5624,Z647,Z647⟩,⟨(R u32 Z1577 32),Z7124,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2485 112),Z3778⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6064 u34 34) u98 98),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1899,(R (R (R Z7424 u34 34) u85 85) u98 98),Z1899,Z1899⟩,(R u50 Z2957 50),Z4905⟩,⟨⟨(R Z1198 u85 85),(R (R Z6410 u34 34) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2143,(R (R Z7733 u34 34) u98 98),Z2143,Z2143⟩,(R u123 Z3248 123),Z4996⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5031,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6495 u34 34) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2214 u59 59),Z3324⟩,⟨⟨Z380,Z5277,Z380,Z380⟩,⟨(R u96 Z1458 96),(R Z6904 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2378 112),Z3614⟩,⟨⟨Z697,Z5746,Z697,Z697⟩,⟨(R u32 Z1636 32),(R (R Z7215 u74 74) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2724 113),Z3862⟩,⟨⟨(R u116 Z1019 116),(R Z6178 u74 74),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1990,(R (R Z7522 u34 34) u98 98),Z1990,Z1990⟩,(R u123 Z3044 123),Z4933⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5068,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1330,(R (R Z6559 u34 34) u98 98),Z1330,Z1330⟩,(R u112 Z2273 112),Z3385⟩,⟨⟨Z519,Z5380,Z519,Z519⟩,⟨(R Z1514 u85 85),(R (R Z6998 u34 34) u98 98),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u48 Z2411 48),Z3668⟩,⟨⟨Z761,Z5865,Z761,Z761⟩,⟨(R u96 Z1657 96),(R Z7271 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2810 u51 51) u53 53),Z4733⟩,⟨⟨Z1095,(R (R Z6254 u34 34) u98 98),Z1095,Z1095⟩,⟨(R u48 Z2041 48),(R (R Z7590 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3115,Z4950⟩⟩,⟨⟨⟨Z288,Z5144,Z288,Z288⟩,⟨Z1368,(R (R Z6738 u34 34) u98 98),Z1368,Z1368⟩,Z2312,Z3446⟩,⟨⟨(R Z614 u74 74),Z5564,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1548 96),(R Z7095 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2472 112),Z3733⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6020,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z7361 u34 34) u98 98),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u118 (R u116 Z2879 116) 118),Z4817⟩,⟨⟨Z1151,(R (R Z6362 u34 34) u98 98),Z1151,Z1151⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7652 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3179 u54 54),Z4976⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5197,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1414 32),(R (R (R Z6819 u34 34) u85 85) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2345,Z3519⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5662,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),(R (R Z7133 u34 34) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3820⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6092,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7446 u34 34) u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u50 Z2964 50),Z4911⟩,⟨⟨(R u32 Z1210 32),Z6434,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2161 u34 34),(R (R Z7740 u34 34) u98 98),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3261,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5013,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1221 32),(R (R (R Z6454 u34 34) u85 85) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7750 u34 34) u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u67 Z344 67),Z5223,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1430 32),(R (R Z6841 u34 34) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2350 48),Z3528⟩,⟨⟨Z671,Z5701,Z671,Z671⟩,⟨(R u96 Z1602 96),Z7171,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u116 Z2674 116),Z3826⟩,⟨⟨(R u67 Z968 67),Z6118,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1946 u34 34),(R Z7489 u85 85),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2988,Z4922⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5042,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R Z6533 u34 34) u98 98),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u123 Z2231 123),Z3331⟩,⟨⟨Z405,Z5305,Z405,Z405⟩,⟨Z1481,(R (R Z6922 u34 34) u98 98),Z1481,Z1481⟩,(R u112 Z2389 112),Z3619⟩,⟨⟨(R Z723 u74 74),Z5788,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),(R (R Z7230 u74 74) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 Z2780 118),Z3870⟩,⟨⟨(R u116 Z1028 116),(R (R (R Z6194 u34 34) u74 74) u98 98),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2016,(R (R Z7530 u34 34) u98 98),Z2016,Z2016⟩,(R u123 (R Z3051 u115 115) 123),Z4939⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5078,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1340,Z6570,Z1340,Z1340⟩,(R u112 Z2281 112),Z3397⟩,⟨⟨(R u67 Z555 67),Z5459,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1521 32),Z7055,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2432 112),Z3697⟩,⟨⟨Z773,Z5954,Z773,Z773⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7310 u34 34) u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2833,Z4760⟩,⟨⟨(R Z1119 u54 54),Z6284,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2050 48),Z7617,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3145,Z4957⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5164,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u123 Z1395 123),(R Z6755 u74 74),(R u123 Z1395 123),(R u123 Z1395 123)⟩,Z2318,Z3455⟩,⟨⟨Z622,Z5581,Z622,Z622⟩,⟨(R u96 Z1559 96),(R (R (R Z7108 u34 34) u85 85) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2478 112),Z3760⟩,⟨⟨(R u50 Z901 50),Z6040,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u116 Z1863 116),Z7376,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u123 (R u113 Z2930 113) 123),Z4854⟩,⟨⟨Z1164,Z6391,Z1164,Z1164⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7686 u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u118 Z3193 118),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5017,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1238 96),(R Z6462 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2191,(R (R Z7765 u34 34) u98 98),Z2191,Z2191⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z354,Z5234,Z354,Z354⟩,⟨(R u96 Z1444 96),Z6848,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2360 48),Z3557⟩,⟨⟨Z680,Z5712,Z680,Z680⟩,⟨(R u96 Z1606 96),(R (R (R Z7192 u34 34) u74 74) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3830⟩,⟨⟨Z989,(R (R Z6130 u34 34) u98 98),Z989,Z989⟩,⟨(R u118 Z1966 118),Z7494,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z2996 u114 114),Z4926⟩⟩,⟨⟨⟨Z154,Z5055,Z154,Z154⟩,⟨Z1310,(R (R Z6542 u34 34) u98 98),Z1310,Z1310⟩,Z2242,Z3339⟩,⟨⟨Z475,Z5342,Z475,Z475⟩,⟨Z1486,(R (R Z6961 u34 34) u98 98),Z1486,Z1486⟩,(R u48 Z2403 48),Z3649⟩,⟨⟨Z737,Z5815,Z737,Z737⟩,⟨(R u96 Z1650 96),(R (R (R Z7249 u34 34) u74 74) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 (R Z2785 u114 114) 118),Z3875⟩,⟨⟨Z1036,(R Z6206 u74 74),Z1036,Z1036⟩,⟨Z2024,(R (R (R Z7568 u34 34) u85 85) u98 98),Z2024,Z2024⟩,(R u123 (R u116 Z3080 116) 123),Z4943⟩⟩,⟨⟨⟨Z263,Z5100,Z263,Z263⟩,⟨(R Z1354 u74 74),Z6588,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2295,Z3424⟩,⟨⟨Z565,Z5528,Z565,Z565⟩,⟨(R u32 Z1531 32),(R Z7070 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2436 112),Z3704⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5962 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u67 Z1798 67),(R Z7335 u85 85),(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R Z2838 u115 115),Z4769⟩,⟨⟨Z1138,(R (R Z6311 u34 34) u98 98),Z1138,Z1138⟩,⟨(R u112 Z2067 112),(R Z7634 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3151,Z4968⟩⟩,⟨⟨⟨Z308,Z5185,Z308,Z308⟩,⟨(R u123 Z1401 123),(R Z6763 u74 74),(R u123 Z1401 123),(R u123 Z1401 123)⟩,Z2338,Z3495⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5586,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z7117 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2482 112),Z3764⟩,⟨⟨Z920,(R (R Z6061 u34 34) u98 98),Z920,Z920⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7413 u34 34) u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2937 113),Z4900⟩,⟨⟨Z1194,(R Z6402 u85 85),Z1194,Z1194⟩,⟨Z2136,(R (R Z7693 u34 34) u98 98),Z2136,Z2136⟩,(R Z3234 u59 59),Z4993⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5021,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1254,(R Z6484 u85 85),Z1254,Z1254⟩,⟨Z2204,Z7781,Z2204,Z2204⟩,Z3321⟩,⟨⟨Z377,Z5265,Z377,Z377⟩,⟨(R u96 Z1452 96),(R (R Z6891 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2375 112),Z3566⟩,⟨⟨Z693,Z5743,Z693,Z693⟩,⟨(R u32 Z1632 32),(R Z7207 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u118 (R u113 Z2713 113) 118),Z3859⟩,⟨⟨(R Z1015 u52 52),Z6154,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1978,(R (R (R Z7502 u34 34) u85 85) u98 98),Z1978,Z1978⟩,(R u123 Z3032 123),Z4930⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5062,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1316,(R (R Z6556 u34 34) u98 98),Z1316,Z1316⟩,(R u48 Z2254 48),Z3372⟩,⟨⟨(R Z484 u9 9),Z5375,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1505,(R (R Z6993 u34 34) u98 98),Z1505,Z1505⟩,(R u48 Z2407 48),Z3663⟩,⟨⟨Z742,Z5849,Z742,Z742⟩,⟨(R u96 Z1654 96),(R (R (R Z7256 u34 34) u74 74) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2796,Z3880⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6246 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2032 48),Z7584,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3105,Z4947⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5137,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1360,Z6708,Z1360,Z1360⟩,Z2307,Z3437⟩,⟨⟨Z591,Z5558,Z591,Z591⟩,⟨(R u32 Z1535 32),(R (R Z7085 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2462 48),Z3716⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z5992 u34 34) u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R (R Z7355 u34 34) u98 98),Z1818,Z1818⟩,(R (R Z2866 u52 52) u54 54),Z4799⟩,⟨⟨(R Z1142 u85 85),(R Z6354 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2083,(R (R (R Z7648 u34 34) u85 85) u98 98),Z2083,Z2083⟩,Z3156,Z4972⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5194,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u123 Z1406 123),Z6797,(R u123 Z1406 123),(R u123 Z1406 123)⟩,Z2342,Z3505⟩,⟨⟨Z648,Z5649,Z648,Z648⟩,⟨(R u32 Z1578 32),(R (R Z7128 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2487 112),Z3780⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6066,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1905,(R (R Z7434 u34 34) u98 98),Z1905,Z1905⟩,Z2958,Z4906⟩,⟨⟨Z1199,(R (R Z6412 u34 34) u98 98),Z1199,Z1199⟩,⟨Z2146,(R (R Z7734 u34 34) u98 98),Z2146,Z2146⟩,(R u123 Z3250 123),Z4997⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5033,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6496 u34 34) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u123 Z2218 123),Z3325⟩,⟨⟨Z382,Z5280,Z382,Z382⟩,⟨Z1466,(R Z6906 u74 74),Z1466,Z1466⟩,(R u112 Z2385 112),Z3615⟩,⟨⟨Z705,Z5749,Z705,Z705⟩,⟨(R u32 Z1642 32),(R Z7216 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 Z2770 118),Z3863⟩,⟨⟨(R u116 Z1022 116),(R Z6179 u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1993,(R (R Z7523 u34 34) u98 98),Z1993,Z1993⟩,(R u123 (R Z3046 u115 115) 123),Z4934⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5069,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1333,(R (R Z6560 u34 34) u98 98),Z1333,Z1333⟩,(R u112 Z2274 112),Z3388⟩,⟨⟨Z531,Z5417,Z531,Z531⟩,⟨Z1515,(R (R Z7000 u34 34) u98 98),Z1515,Z1515⟩,(R u112 Z2428 112),Z3670⟩,⟨⟨Z764,Z5870,Z764,Z764⟩,⟨(R u96 Z1658 96),(R Z7277 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2813 u51 51) u53 53),Z4742⟩,⟨⟨Z1098,(R (R Z6255 u34 34) u98 98),Z1098,Z1098⟩,⟨(R u48 Z2044 48),(R (R Z7593 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3121,Z4951⟩⟩,⟨⟨⟨Z289,Z5145,Z289,Z289⟩,⟨Z1371,Z6739,Z1371,Z1371⟩,Z2313,Z3447⟩,⟨⟨Z616,Z5565,Z616,Z616⟩,⟨(R u96 Z1549 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2473 112),Z3738⟩,⟨⟨Z883,Z6026,Z883,Z883⟩,⟨(R (R Z1844 u34 34) u52 52),Z7362,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u123 (R u113 Z2921 113) 123),Z4818⟩,⟨⟨Z1159,(R (R Z6363 u34 34) u98 98),Z1159,Z1159⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7656 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3180 u54 54),Z4977⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5198,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u32 Z1420 32),(R Z6825 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2346,Z3521⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5671,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),(R (R Z7134 u34 34) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z3821⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6098,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7449 u34 34) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2965,Z4912⟩,⟨⟨(R u32 Z1215 32),Z6436,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2162 u34 34),(R (R Z7741 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3264,Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5014,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1229 96),(R (R (R Z6455 u34 34) u85 85) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2185 u74 74),(R (R Z7751 u34 34) u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z346,Z5225,Z346,Z346⟩,⟨(R u32 Z1431 32),(R (R Z6844 u34 34) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2351 48),Z3531⟩,⟨⟨Z676,Z5704,Z676,Z676⟩,⟨(R u96 Z1603 96),(R Z7174 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3827⟩,⟨⟨(R u67 Z970 67),Z6120,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1948 u54 54),(R (R Z7491 u34 34) u98 98),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2991,Z4923⟩⟩,⟨⟨⟨Z141,Z5044,Z141,Z141⟩,⟨(R (R Z1305 u73 73) u81 81),(R (R Z6534 u34 34) u98 98),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u123 Z2234 123),Z3333⟩,⟨⟨Z470,Z5306,Z470,Z470⟩,⟨Z1483,Z6928,Z1483,Z1483⟩,(R u112 Z2390 112),Z3620⟩,⟨⟨Z724,Z5795,Z724,Z724⟩,⟨(R u96 Z1647 96),(R (R Z7235 u74 74) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 (R Z2781 u114 114) 118),Z3871⟩,⟨⟨Z1029,(R (R (R Z6196 u34 34) u74 74) u98 98),Z1029,Z1029⟩,⟨Z2019,Z7531,Z2019,Z2019⟩,(R Z3075 u59 59),Z4940⟩⟩,⟨⟨⟨Z247,Z5089,Z247,Z247⟩,⟨Z1342,Z6572,Z1342,Z1342⟩,(R u112 Z2285 112),Z3399⟩,⟨⟨Z557,Z5501,Z557,Z557⟩,⟨(R u32 Z1522 32),(R (R Z7058 u34 34) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2433 112),Z3699⟩,⟨⟨Z774,Z5956,Z774,Z774⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7322 u34 34) u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2834 u115 115),Z4762⟩,⟨⟨(R Z1121 u54 54),Z6292,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2061 112),Z7627,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3146,Z4958⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5173,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1397,(R Z6756 u74 74),Z1397,Z1397⟩,Z2320,Z3456⟩,⟨⟨Z628,Z5582,Z628,Z628⟩,⟨(R u96 Z1560 96),(R Z7109 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2479 112),Z3761⟩,⟨⟨(R u50 Z902 50),Z6044,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R Z1866 u98 98),Z7396,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u123 (R u113 Z2933 113) 123),Z4868⟩,⟨⟨Z1167,Z6392,Z1167,Z1167⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7688 u34 34) u98 98),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u118 Z3202 118),Z4985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5018,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1244 96),(R Z6467 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2193,(R (R Z7767 u34 34) u98 98),Z2193,Z2193⟩,Z3317⟩,⟨⟨Z359,Z5259,Z359,Z359⟩,⟨(R u96 Z1445 96),Z6852,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2361 48),Z3559⟩,⟨⟨Z681,Z5720,Z681,Z681⟩,⟨(R u96 Z1607 96),(R (R Z7203 u74 74) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u116 (R Z2680 u114 114) 116),Z3831⟩,⟨⟨Z992,Z6134,Z992,Z992⟩,⟨(R u118 Z1970 118),Z7497,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2997 u114 114),Z4927⟩⟩,⟨⟨⟨Z158,Z5056,Z158,Z158⟩,⟨Z1313,(R (R Z6543 u34 34) u98 98),Z1313,Z1313⟩,(R u48 Z2243 48),Z3341⟩,⟨⟨(R Z480 u9 9),Z5353,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1489,(R (R (R Z6972 u34 34) u85 85) u98 98),Z1489,Z1489⟩,(R u48 Z2404 48),Z3651⟩,⟨⟨Z739,Z5816,Z739,Z739⟩,⟨(R u96 Z1651 96),(R (R (R Z7250 u34 34) u74 74) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 (R Z2786 u114 114) 118),Z3876⟩,⟨⟨Z1044,(R Z6208 u74 74),Z1044,Z1044⟩,⟨Z2025,(R Z7577 u85 85),Z2025,Z2025⟩,(R u123 Z3081 123),Z4944⟩⟩,⟨⟨⟨Z264,Z5106,Z264,Z264⟩,⟨Z1355,Z6614,Z1355,Z1355⟩,Z2300,Z3425⟩,⟨⟨Z567,Z5543,Z567,Z567⟩,⟨(R u32 Z1532 32),(R (R Z7072 u34 34) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2437 112),Z3706⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5964 u74 74),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u67 Z1800 67),(R (R Z7343 u34 34) u98 98),(R u67 Z1800 67),(R u67 Z1800 67)⟩,(R Z2839 u115 115),Z4773⟩,⟨⟨(R u118 Z1139 118),Z6314,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2071 112),(R (R (R Z7643 u34 34) u85 85) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3152,Z4969⟩⟩,⟨⟨⟨Z309,Z5186,Z309,Z309⟩,⟨(R u123 Z1402 123),(R (R Z6769 u34 34) u98 98),(R u123 Z1402 123),(R u123 Z1402 123)⟩,Z2339,Z3500⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5597,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z7118 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2483 112),Z3775⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6062 u34 34) u98 98),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7419,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 Z2939 113),Z4903⟩,⟨⟨(R Z1195 u85 85),(R Z6404 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2139,(R (R Z7694 u34 34) u98 98),Z2139,Z2139⟩,Z3235,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5029,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1255,(R (R Z6493 u34 34) u98 98),Z1255,Z1255⟩,⟨Z2207,Z7793,Z2207,Z2207⟩,Z3322⟩,⟨⟨Z378,Z5266,Z378,Z378⟩,⟨(R u96 Z1456 96),Z6892,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2376 112),Z3589⟩,⟨⟨Z694,Z5744,Z694,Z694⟩,⟨(R u32 Z1633 32),(R Z7212 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2718 113),Z3860⟩,⟨⟨Z1016,Z6156,Z1016,Z1016⟩,⟨Z1988,(R Z7508 u85 85),Z1988,Z1988⟩,(R u123 Z3035 123),Z4931⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5064,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1317,(R (R Z6557 u34 34) u98 98),Z1317,Z1317⟩,(R u48 Z2261 48),Z3375⟩,⟨⟨Z512,Z5376,Z512,Z512⟩,⟨Z1511,(R (R Z6994 u34 34) u98 98),Z1511,Z1511⟩,(R u48 Z2409 48),Z3665⟩,⟨⟨Z747,Z5852,Z747,Z747⟩,⟨(R u96 Z1655 96),(R Z7264 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2797,Z3881⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6248 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2035 48),(R (R Z7588 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3108,Z4948⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5139,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1362,Z6720,Z1362,Z1362⟩,Z2309,Z3443⟩,⟨⟨(R Z612 u74 74),Z5561,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1546 96),Z7086,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2463 48),Z3719⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6001,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1825,(R (R Z7358 u34 34) u98 98),Z1825,Z1825⟩,(R u118 (R u116 Z2867 116) 118),Z4805⟩,⟨⟨Z1148,(R Z6356 u85 85),Z1148,Z1148⟩,⟨Z2084,(R (R (R Z7649 u34 34) u85 85) u98 98),Z2084,Z2084⟩,Z3157,Z4973⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5195,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1407,(R (R Z6808 u34 34) u98 98),Z1407,Z1407⟩,Z2343,Z3506⟩,⟨⟨Z654,Z5652,Z654,Z654⟩,⟨(R u32 Z1579 32),(R (R Z7129 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2515 113),Z3782⟩,⟨⟨Z936,Z6070,Z936,Z936⟩,⟨Z1911,(R (R Z7444 u34 34) u98 98),Z1911,Z1911⟩,Z2959,Z4907⟩,⟨⟨(R u32 Z1203 32),Z6418,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2158 u34 34),(R (R Z7737 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u123 Z3255 123),Z4999⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5034,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1281,Z6518,Z1281,Z1281⟩,(R u123 Z2227 123),Z3326⟩,⟨⟨Z391,Z5287,Z391,Z391⟩,⟨Z1474,(R (R (R Z6907 u34 34) u74 74) u98 98),Z1474,Z1474⟩,(R u112 Z2386 112),Z3616⟩,⟨⟨Z706,Z5764,Z706,Z706⟩,⟨(R u96 Z1643 96),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 Z2774 118),Z3866⟩,⟨⟨(R u116 Z1024 116),(R Z6180 u74 74),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1996,(R (R Z7524 u34 34) u98 98),Z1996,Z1996⟩,(R u123 (R Z3047 u115 115) 123),Z4935⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5070,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1335,(R (R Z6566 u34 34) u98 98),Z1335,Z1335⟩,(R u112 Z2275 112),Z3390⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5422,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z7008,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2429 112),Z3672⟩,⟨⟨Z766,Z5871,Z766,Z766⟩,⟨Z1765,(R Z7291 u74 74),Z1765,Z1765⟩,Z2815,Z4751⟩,⟨⟨Z1101,Z6268,Z1101,Z1101⟩,⟨(R u48 Z2045 48),(R (R Z7594 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3127 u53 53) u57 57),Z4952⟩⟩,⟨⟨⟨Z293,Z5146,Z293,Z293⟩,⟨Z1374,(R (R Z6752 u74 74) u85 85),Z1374,Z1374⟩,Z2314,Z3451⟩,⟨⟨(R Z617 u74 74),Z5571,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z7103,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2475 112),Z3756⟩,⟨⟨(R u50 Z896 50),Z6030,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u116 Z1850 116),Z7367,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u113 Z2924 113),Z4821⟩,⟨⟨Z1160,(R (R Z6364 u34 34) u98 98),Z1160,Z1160⟩,⟨Z2110,(R Z7659 u85 85),Z2110,Z2110⟩,Z3181,Z4978⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5211,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u32 Z1424 32),(R (R Z6829 u34 34) u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2347,Z3522⟩,⟨⟨(R Z668 u69 69),Z5679,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1599 96),(R (R Z7136 u34 34) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u116 Z2671 116),Z3823⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6102 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R (R Z7450 u34 34) u98 98),Z1924,Z1924⟩,(R u50 Z2966 50),Z4913⟩,⟨⟨(R u32 Z1216 32),Z6440,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2165,(R (R Z7744 u34 34) u98 98),Z2165,Z2165⟩,(R u48 (R u32 Z3274 32) 48),Z5004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5015,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1232 96),(R (R (R Z6456 u34 34) u85 85) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7753 u34 34) u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z350 u69 69),Z5227,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1432 32),(R (R Z6845 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2352 48),Z3533⟩,⟨⟨Z677,Z5706,Z677,Z677⟩,⟨(R u96 Z1604 96),(R (R (R Z7178 u34 34) u74 74) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3828⟩,⟨⟨(R u67 Z979 67),(R Z6122 u85 85),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1950 u34 34) u54 54),Z7492,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R Z2993 u114 114),Z4924⟩⟩,⟨⟨⟨Z152,Z5046,Z152,Z152⟩,⟨(R (R Z1306 u73 73) u81 81),(R (R Z6536 u34 34) u98 98),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u123 Z2235 123),Z3335⟩,⟨⟨Z471,Z5309,Z471,Z471⟩,⟨Z1484,(R (R Z6936 u34 34) u98 98),Z1484,Z1484⟩,Z2401,Z3644⟩,⟨⟨Z735,Z5810,Z735,Z735⟩,⟨(R u96 Z1648 96),(R (R (R Z7238 u34 34) u74 74) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 (R Z2782 u114 114) 118),Z3872⟩,⟨⟨(R u116 Z1030 116),(R Z6202 u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2020,Z7532,Z2020,Z2020⟩,(R (R Z3077 u52 52) u59 59),Z4941⟩⟩,⟨⟨⟨Z261,Z5091,Z261,Z261⟩,⟨Z1348,Z6574,Z1348,Z1348⟩,(R u112 Z2286 112),Z3412⟩,⟨⟨(R u67 Z558 67),Z5508,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1523 32),Z7067,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2434 112),Z3701⟩,⟨⟨Z775,Z5958,Z775,Z775⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7331,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2835 u115 115),Z4763⟩,⟨⟨Z1133,(R (R Z6309 u34 34) u98 98),Z1133,Z1133⟩,⟨(R u112 Z2064 112),Z7629,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3147,Z4966⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5183,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1398,(R Z6757 u74 74),Z1398,Z1398⟩,Z2328,Z3460⟩,⟨⟨Z634,Z5583,Z634,Z634⟩,⟨(R u96 Z1561 96),(R Z7111 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2480 112),Z3762⟩,⟨⟨(R u50 Z903 50),Z6050,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1871,(R (R Z7401 u34 34) u98 98),Z1871,Z1871⟩,(R u123 (R u113 Z2934 113) 123),Z4875⟩,⟨⟨Z1181,Z6398,Z1181,Z1181⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7689 u34 34) u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3207,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5019,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u96 Z1245 96),(R Z6478 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2198,Z7772,Z2198,Z2198⟩,Z3319⟩,⟨⟨Z360,Z5263,Z360,Z360⟩,⟨(R u96 Z1450 96),Z6855,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2362 48),Z3560⟩,⟨⟨Z689,Z5724,Z689,Z689⟩,⟨(R u96 Z1608 96),(R (R (R Z7205 u34 34) u74 74) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 (R u113 Z2708 113) 118),Z3854⟩,⟨⟨Z995,Z6138,Z995,Z995⟩,⟨(R Z1972 u98 98),Z7500,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z2998 u114 114),Z4928⟩⟩,⟨⟨⟨Z159,Z5058,Z159,Z159⟩,⟨Z1314,(R (R Z6553 u34 34) u98 98),Z1314,Z1314⟩,(R u48 Z2247 48),Z3351⟩,⟨⟨(R Z481 u9 9),Z5362,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1498,(R (R Z6982 u34 34) u98 98),Z1498,Z1498⟩,(R u48 Z2405 48),Z3656⟩,⟨⟨Z740,Z5834,Z740,Z740⟩,⟨(R u96 Z1652 96),(R (R (R Z7253 u34 34) u74 74) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2787,Z3877⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6224 u74 74),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2027,(R (R Z7578 u34 34) u98 98),Z2027,Z2027⟩,(R u123 (R u116 Z3086 116) 123),Z4945⟩⟩,⟨⟨⟨Z267,Z5107,Z267,Z267⟩,⟨(R Z1356 u74 74),Z6616,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2303,Z3427⟩,⟨⟨Z588,Z5547,Z588,Z588⟩,⟨(R u32 Z1533 32),Z7081,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2457 48),Z3708⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5982 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u67 Z1809 67),(R (R Z7353 u34 34) u98 98),(R u67 Z1809 67),(R u67 Z1809 67)⟩,Z2840,Z4775⟩,⟨⟨(R u118 Z1140 118),Z6346,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2073 112),(R (R (R Z7644 u34 34) u85 85) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3153,Z4970⟩⟩,⟨⟨⟨Z310,Z5189,Z310,Z310⟩,⟨(R u123 Z1404 123),(R (R Z6783 u34 34) u98 98),(R u123 Z1404 123),(R u123 Z1404 123)⟩,Z2340,Z3501⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5603,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),Z7119,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2484 112),Z3776⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6063 u34 34) u98 98),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7422,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2946,Z4904⟩,⟨⟨(R Z1196 u85 85),(R (R Z6409 u34 34) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2140,(R (R Z7696 u34 34) u98 98),Z2140,Z2140⟩,(R Z3236 u59 59),Z4995⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5030,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6494 u34 34) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2212 u59 59),Z7795,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3323⟩,⟨⟨Z379,Z5267,Z379,Z379⟩,⟨(R u96 Z1457 96),(R Z6903 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2377 112),Z3613⟩,⟨⟨Z695,Z5745,Z695,Z695⟩,⟨(R u32 Z1635 32),(R Z7214 u74 74),(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u113 Z2719 113),Z3861⟩,⟨⟨Z1017,(R Z6176 u74 74),Z1017,Z1017⟩,⟨Z1989,(R (R Z7512 u34 34) u98 98),Z1989,Z1989⟩,(R u123 Z3041 123),Z4932⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5065,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1328,(R (R Z6558 u34 34) u98 98),Z1328,Z1328⟩,(R u112 Z2269 112),Z3384⟩,⟨⟨Z518,Z5379,Z518,Z518⟩,⟨(R Z1513 u85 85),(R (R Z6997 u34 34) u98 98),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u48 Z2410 48),Z3666⟩,⟨⟨Z748,Z5859,Z748,Z748⟩,⟨(R u96 Z1656 96),(R Z7269 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2807,Z3886⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6253 u34 34) u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2038 48),(R (R Z7589 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3109,Z4949⟩⟩,⟨⟨⟨Z287,Z5143,Z287,Z287⟩,⟨Z1363,(R (R Z6721 u34 34) u98 98),Z1363,Z1363⟩,Z2311,Z3445⟩,⟨⟨(R Z613 u74 74),Z5563,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1547 96),Z7088,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2471 48),Z3722⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6003,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1827,(R (R Z7359 u34 34) u98 98),Z1827,Z1827⟩,(R u118 (R u116 Z2878 116) 118),Z4814⟩,⟨⟨Z1149,(R (R Z6361 u34 34) u98 98),Z1149,Z1149⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7651 u34 34) u85 85) u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3158,Z4974⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5196,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1413,Z6814,Z1413,Z1413⟩,Z2344,Z3512⟩,⟨⟨Z660,Z5658,Z660,Z660⟩,⟨(R u32 Z1580 32),(R (R Z7130 u34 34) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z3783⟩,⟨⟨Z941,Z6086,Z941,Z941⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7445 u34 34) u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2962,Z4910⟩,⟨⟨(R u32 Z1209 32),Z6424,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,(R (R Z7738 u34 34) u98 98),Z2159,Z2159⟩,(R u123 Z3256 123),Z5000⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5035,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1284,Z6524,Z1284,Z1284⟩,Z2228,Z3327⟩,⟨⟨Z403,Z5303,Z403,Z403⟩,⟨Z1476,Z6919,Z1476,Z1476⟩,(R u112 Z2387 112),Z3617⟩,⟨⟨(R Z720 u74 74),Z5767,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),(R Z7223 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 Z2775 118),Z3868⟩,⟨⟨(R u116 Z1025 116),(R (R Z6186 u74 74) u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2009,(R (R Z7527 u34 34) u98 98),Z2009,Z2009⟩,(R u123 (R Z3049 u115 115) 123),Z4936⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5071,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1337,(R (R Z6567 u34 34) u98 98),Z1337,Z1337⟩,(R u112 Z2279 112),Z3392⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5436,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1519,(R (R (R Z7043 u34 34) u74 74) u98 98),Z1519,Z1519⟩,(R u112 Z2430 112),Z3675⟩,⟨⟨Z771,Z5872,Z771,Z771⟩,⟨Z1770,(R (R Z7297 u34 34) u98 98),Z1770,Z1770⟩,Z2822,Z4754⟩,⟨⟨Z1103,Z6278,Z1103,Z1103⟩,⟨(R u48 Z2047 48),(R (R Z7596 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3130 u53 53) u57 57),Z4953⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5147,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1377,(R Z6753 u74 74),Z1377,Z1377⟩,Z2315,Z3452⟩,⟨⟨Z618,Z5577,Z618,Z618⟩,⟨(R u96 Z1557 96),Z7104,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2476 112),Z3758⟩,⟨⟨(R u50 Z898 50),(R Z6034 u74 74),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1852 116),Z7369,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2927 113),Z4825⟩,⟨⟨Z1161,Z6371,Z1161,Z1161⟩,⟨Z2121,(R Z7663 u85 85),Z2121,Z2121⟩,(R Z3184 u54 54),Z4979⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5213,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u32 Z1425 32),(R (R Z6839 u34 34) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2348,Z3524⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5686,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z7144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u116 Z2672 116),Z3824⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6104 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1928,(R (R Z7452 u34 34) u98 98),Z1928,Z1928⟩,Z2984,Z4916⟩,⟨⟨(R u32 Z1218 32),Z6448,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2168,(R (R Z7745 u34 34) u98 98),Z2168,Z2168⟩,(R u48 (R u32 Z3280 32) 48),Z5006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21140 ok21140)
