import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s25921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 9150512897748741242926) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629963) (lf 1157555961956515948) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307900154029) (lf 945866983831388234) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112161730035850) (lf 9371765723749927010320) (lf 112161730035850) (lf 112161730035850)) (node (lf 11879653521) (lf 9372081008709192351820) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 8781596013080202592270) (lf 121510330785989) (lf 121510330785989)) (lf 138555109966036)) (node (node (lf 47832447049751) (lf 8043555121041219354652) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 909815645347594260) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 1044928582105497622) (lf 120410684874907) (lf 120410684874907)) (lf 3318163)) (node (node (lf 34636696870927) (lf 9150512888952648220702) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 1157555957258895398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 7748380198661611896868) (lf 1892547) (lf 1892547)) (lf 3522881))) (node (node (node (lf 1171591) (lf 878287699444989976) (lf 1171591) (lf 1171591)) (node (lf 11879686315) (lf 9372080995515052818484) (lf 11879686315) (lf 11879686315)) (node (lf 131405666967751) (lf 7305586271203111387150) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 8560181070686570725444) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113810124955787) (lf 6641539518842936737816) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622757) (lf 9298239994716249522262) (lf 12416622757) (lf 12416622757)) (node (lf 52232641470487) (lf 6125057704176870785044) (lf 52232641470487) (lf 52232641470487)) (lf 13872528070710259286072)) (node (node (lf 31337759301653) (lf 8855274910680699322396) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228341791) (lf 1044923634303172630) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 8707809041183276679190) (lf 14832853149) (lf 14832853149)) (lf 3522833)) (node (node (lf 270365) (lf 8855220874082240544808) (lf 270365) (lf 270365)) (node (lf 8486430125394151096454) (lf 127554758647912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 7748524313849688014884) (lf 16040911047) (lf 16040911047)) (lf 3539273))) (node (node (node (lf 11342651537) (lf 981891931754414110) (lf 11342651537) (lf 11342651537)) (node (lf 131403519221927) (lf 9371909862027747311674) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965263) (lf 7453223274187839537166) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 8707908146763358076998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11879456911) (lf 9150404799263056248856) (lf 11879456911) (lf 11879456911)) (node (lf 3825639449) (lf 1157506477624295438) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962077846) (lf 93468421439508) (lf 999917878962077846) (lf 999917878962077846)) (lf 2072701)) (node (node (lf 1270046982769180699) (lf 9372062967922403770396) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325151) (lf 1157552657918656538) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 747682208457998362) (lf 17114587355) (lf 17114587355)) (lf 3162395)) (node (node (lf 125905692598437) (lf 9372062974519473537064) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 1157552660737228868) (lf 14564270279) (lf 14564270279)) (node (lf 128108608430249) (lf 945849391376908326) (lf 128108608430249) (lf 128108608430249)) (lf 3440993))) (node (node (node (lf 11476885643) (lf 6862873421732043227152) (lf 11476885643) (lf 11476885643)) (node (lf 3288719405) (lf 9372026963314640552008) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 909820592747266062) (lf 5839167571) (lf 5839167571)) (lf 132507192074417)) (node (node (lf 10182981059645284720644) (lf 6346391615862070296604) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1414164371881811994) (lf 1044913187533422606) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711885013) (lf 7305649325995941199894) (lf 16711885013) (lf 16711885013)) (lf 2105473)) (node (node (lf 1286173) (lf 9297978755151535980574) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 1157552658589745188) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 7748542322750639390746) (lf 1827025) (lf 1827025)) (lf 3326247)) (node (node (lf 1035923583082487942) (lf 9150666019036560490540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 181425459019851) (lf 945866983227408458) (lf 181425459019851) (lf 181425459019851)) (node (lf 1958123) (lf 8560235097389424853030) (lf 1958123) (lf 1958123)) (lf 3342703)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 9371909855430677545006) (lf 15637881001) (lf 15637881001)) (node (lf 15906513101) (lf 6051198666989325418510) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368016167084) (lf 1044950573680230482) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789811215) (lf 8043708236831480463376) (lf 43432789811215) (lf 43432789811215)) (node (lf 12483739828) (lf 9150666037728258162766) (lf 12483739828) (lf 12483739828)) (node (lf 117112149942421) (lf 1044913186795225102) (lf 117112149942421) (lf 117112149942421)) (lf 138553767657652)) (node (node (lf 10256777044239291965446) (lf 7895990175650529263644) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 1157509776696098838) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 7305793441184017317910) (lf 6241869909) (lf 6241869909)) (lf 3449251)) (node (node (lf 52228882882575) (lf 8043744273325080887326) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026937276696404162) (lf 141300398899268) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908965) (lf 909820594223661092) (lf 1908965) (lf 1908965)) (lf 3227973))) (node (node (node (lf 10134610055) (lf 981891931351760920) (lf 10134610055) (lf 10134610055)) (node (lf 15906218155) (lf 9150512902146787754038) (lf 15906218155) (lf 15906218155)) (node (lf 122609439694991) (lf 8707538820807587446798) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192058063) (lf 8560199085085080240196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113811198828687) (lf 7526983234382605828120) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633159703) (lf 9372081014206750490710) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 7748371182666264117268) (lf 65427317907479) (lf 65427317907479)) (lf 17114833131)) (node (node (lf 10330573028833030774804) (lf 7896107269240841109532) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228243487) (lf 1071945232067444758) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 765702106941521946) (lf 16980353181) (lf 16980353181)) (lf 3293461)) (node (node (lf 1319069) (lf 7527172394363048755240) (lf 1319069) (lf 1319069)) (node (lf 44535120453701) (lf 130853293113377) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7748542328248197529636) (lf 1908841) (lf 1908841)) (lf 3260747))) (node (node (node (lf 92369178460294) (lf 1117004870861127756) (lf 92369178460294) (lf 92369178460294)) (node (lf 131403384971431) (lf 9371927876426256826426) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965257) (lf 8781388847497343172622) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 8781596046065551425610) (lf 1974385) (lf 1974385))) (node (node (lf 1450129) (lf 7896107267041817853976) (lf 1450129) (lf 1450129)) (node (lf 8120639513) (lf 738678859104550926) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 882786898744475668) (lf 8120901719) (lf 8120901719)) (lf 14020102025498287898684)) (node (node (lf 87421711769739) (lf 6862963501421172195358) (lf 87421711769739) (lf 87421711769739)) (node (lf 466993) (lf 1157555956453589018) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 945849390571601946) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 125356406571173) (lf 9371846803936382615596) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906181) (lf 141300398473284) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 93469629399078) (lf 132506789159081) (lf 132506789159081)) (lf 3539297))) (node (node (node (lf 11611021451) (lf 9371630615761105649680) (lf 11611021451) (lf 11611021451)) (node (lf 3288702993) (lf 9298086866831360507980) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 1071950179332898830) (lf 120410953392339) (lf 120410953392339)) (lf 132506789224625)) (node (node (lf 117110136316053) (lf 6862900449926877265948) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548475) (lf 141296774594574) (lf 1548475) (lf 1548475)) (node (lf 16711884953) (lf 8707601875600417259542) (lf 16711884953) (lf 16711884953)) (lf 1056881)) (node (node (lf 10478164998020239958042) (lf 7822257243650597011486) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105505) (lf 1157555957124677668) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 909811795043631130) (lf 2105565) (lf 2105565)) (lf 3391789)) (node (node (lf 26940786663461) (lf 7527091332868290822190) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058123378647646346) (lf 1071967772794011722) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925291) (lf 891820489767960644) (lf 1925291) (lf 1925291)) (lf 3457393)))) (node (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064430763) (lf 9298276001523035996206) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707854109071898132676) (lf 7453151216593801478158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007367613317292) (lf 1062977066817650792) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961593097067841052678) (lf 5829873772398985314328) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1482805) (lf 9372062995410194464846) (lf 1482805) (lf 1482805)) (node (lf 14564368533) (lf 765694409957359636) (lf 14564368533) (lf 14564368533)) (lf 69827109511255)) (node (node (lf 100615985488007) (lf 7896026204447548293148) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685107373) (lf 93469294116886) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 882787998256103446) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 105014032031887) (lf 9150566932148176764958) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468216364308684806) (lf 111062083518497) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 15906676933) (lf 1071950180809293860) (lf 15906676933) (lf 15906676933)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 878304192388087836) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486564) (lf 9371909859828724056118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 7453178238191565750286) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485231) (lf 945863681806843972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600842271574581174410) (lf 9150296712871999160344) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639127) (lf 9372081028500401651824) (lf 12416639127) (lf 12416639127)) (node (lf 122609976631495) (lf 7305658332095684329492) (lf 122609976631495) (lf 122609976631495)) (lf 16980336827)) (node (node (lf 12416393365) (lf 8043735265026314502172) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 738678859909857306) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 7748371185964799000602) (lf 8523604059) (lf 8523604059)) (lf 3277079)) (node (node (lf 29140078370853) (lf 9298077839840896450600) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321028) (lf 11409825910) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500509225) (lf 8707809048879858073636) (lf 66527500509225) (lf 66527500509225)) (lf 3277139))) (node (node (node (lf 109962438312080) (lf 1080980471888609364) (lf 109962438312080) (lf 109962438312080)) (node (lf 131403384938639) (lf 9298077857433082495048) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 7305658328797149446158) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913457) (lf 1071967769908330570) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944596496389) (lf 8043744270026546003992) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622839) (lf 93469294051342) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 6051225692985136201750) (lf 8120901705) (lf 8120901705)) (lf 69826975227999)) (node (node (lf 102815008776331) (lf 8043564129339985739806) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564857) (lf 93469494509601) (lf 1564857) (lf 1564857)) (node (lf 778321) (lf 93468824092698) (lf 778321) (lf 778321)) (lf 3227941)) (node (node (lf 1324087979945549830) (lf 9371864818334892130348) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 15638143177) (lf 1157540566243360838) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 7453376409769309945894) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195245))) (node (node (node (lf 13758734475) (lf 8043483056850111528976) (lf 13758734475) (lf 13758734475)) (node (lf 7583703057) (lf 9298122895628379537484) (lf 7583703057) (lf 7583703057)) (node (lf 119861130453186) (lf 8781532962685419290638) (lf 119861130453186) (lf 119861130453186)) (lf 974931)) (node (node (lf 954862087519273109) (lf 8043492070646436053020) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819325083) (lf 747686058761961492) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 7305658333195195957270) (lf 52232909840411) (lf 52232909840411)) (lf 2105585)) (node (node (lf 12684861589) (lf 9150422816960100646942) (lf 12684861589) (lf 12684861589)) (node (lf 1663171) (lf 93469629751334) (lf 1663171) (lf 1663171)) (node (lf 1777825) (lf 945840592062660634) (lf 1777825) (lf 1777825)) (lf 3359035)) (node (node (lf 10920724719606218145828) (lf 8855337970971087274030) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 59928820162629) (lf 1157552661676752978) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1071964474863108164) (lf 68727060930605) (lf 68727060930605)) (lf 3375481)))) (node (node (node (node (lf 4764852231) (lf 878285499884830736) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 5682272792713718054926) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 129753781551212) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87420906365067) (lf 8043483061248158040088) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548469) (lf 9298239993616737894484) (lf 1548469) (lf 1548469)) (node (lf 8117540287063797563540) (lf 6051225691885624573972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800631)) (node (node (lf 963870386419859607) (lf 7527109337371195686940) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091061) (lf 891801246972297238) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 7748542320551616135190) (lf 8389369885) (lf 8389369885)) (lf 3408145)) (node (node (lf 8191210140627843104910) (lf 9372062969021915398174) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486189767) (lf 115460130742354) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369543845) (lf 7748515306650433257508) (lf 15369543845) (lf 15369543845)) (lf 3342663))) (node (node (node (lf 13490069639) (lf 981891931620196380) (lf 13490069639) (lf 13490069639)) (node (lf 91277957943850287122137102) (lf 9372062982216054931510) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 6125057700878335901710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407143362735) (lf 7748542346939895201862) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10035389090458612408334) (lf 7600842268271616311320) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 105015642742935) (lf 141300800765985) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176198) (lf 945849390168948756) (lf 999917878962176198) (lf 999917878962176198)) (lf 139654890078394)) (node (node (lf 32437673631771) (lf 9150566931048665137180) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 141298653937690) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 738675009203240986) (lf 8523604047) (lf 8523604047)) (lf 3424537)) (node (node (lf 1315075283132653572) (lf 7896161319033439420456) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 13490512069) (lf 909834887673495620) (lf 13490512069) (lf 13490512069)) (node (lf 1621361843598065704) (lf 1071946879187402788) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424597))) (node (node (node (lf 1663115) (lf 1144046259834699888) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651726) (lf 9371873840927309676616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 8781397854696597929998) (lf 16174948557) (lf 16174948557)) (lf 111225898279994892218925104)) (node (node (lf 46732801187861) (lf 9372026936926361485336) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 891801246435426318) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 8707556839604143472662) (lf 14564384969) (lf 14564384969)) (lf 17114718431)) (node (node (lf 981871590655615114) (lf 7600878300367170224158) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548465) (lf 891802896977936420) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 7453376403172240179226) (lf 1056857) (lf 1056857)) (lf 3211559)) (node (node (lf 127005338443943) (lf 7896161321232462676012) (lf 127005338443943) (lf 127005338443943)) (node (lf 1486237360290627659) (lf 1157555959406379078) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040960235) (lf 7748542329347709157414) (lf 16040960235) (lf 16040960235)) (lf 3211631))) (node (node (node (lf 13758734493) (lf 9371720687753653223440) (lf 13758734493) (lf 13758734493)) (node (lf 16174686383) (lf 9298239989218691383372) (lf 16174686383) (lf 16174686383)) (node (lf 12544200349672429731860) (lf 891790799464349710) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16980418773)) (node (node (lf 17044108140551) (lf 9371657643955939688476) (lf 17044108140551) (lf 17044108140551)) (node (lf 1532075) (lf 141298653888532) (lf 1532075) (lf 1532075)) (node (lf 14967070931) (lf 882798995519864854) (lf 14967070931) (lf 14967070931)) (lf 3227907)) (node (node (lf 1302559) (lf 9371864810638310735902) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 891803996489564198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1892581) (lf 1071941381629263898) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 128104447402149) (lf 9371864819434403758126) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 141301337997394) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639378441600868396) (lf 1044943976610463814) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3473785))))) (node (node (node (node (node (lf 17314136068) (lf 3375485) (lf 17314136068) (lf 17314136068)) (node (lf 12416524453) (lf 9298086850338686091310) (lf 12416524453) (lf 12416524453)) (node (lf 14832738507) (lf 141303082827884) (lf 14832738507) (lf 14832738507)) (node (lf 130307497500845) (lf 1044946175633719370) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112161730035856) (lf 8043618164838932889616) (lf 112161730035856) (lf 112161730035856)) (node (lf 16174686377) (lf 7896161339924160348238) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 945833994992893966) (lf 14832804051) (lf 14832804051)) (lf 138555109966004)) (node (node (lf 10256632915856673923078) (lf 9371720694350722990108) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094124061) (lf 1157540562887917588) (lf 4094124061) (lf 4094124061)) (node (lf 14698569883) (lf 1062942980615012374) (lf 14698569883) (lf 14698569883)) (lf 3326211)) (node (node (lf 52228882915343) (lf 9371873817837565493278) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907840344261) (lf 91270270599206) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 747687706016137252) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 1237127) (lf 918841536568459288) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 9371846809433940754486) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858267791) (lf 7453160223793056235534) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 8781541999571487998020) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113811198697611) (lf 6715326495137909162008) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622741) (lf 9372026971011221946454) (lf 12416622741) (lf 12416622741)) (node (lf 65426781003847) (lf 765702106538868756) (lf 65426781003847) (lf 65426781003847)) (lf 13872528070709319761976)) (node (node (lf 48929945346069) (lf 9150422815860589019164) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341883) (lf 1157552657650221078) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 8707908120375079010326) (lf 14832804045) (lf 14832804045)) (lf 3178773)) (node (node (lf 270361) (lf 7600878305864728363048) (lf 270361) (lf 270361)) (node (lf 8486466154191170060422) (lf 141302814818408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 8707755005684329529380) (lf 16040911015) (lf 16040911015)) (lf 3162443))) (node (node (node (lf 13490135185) (lf 1144021519950659638) (lf 13490135185) (lf 13490135185)) (node (lf 131403519221903) (lf 8855419042361449857082) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465169) (lf 7748371179367729233934) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762365821102) (lf 8781713137456840015942) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879456911) (lf 9297978751853001097240) (lf 11879456911) (lf 11879456911)) (node (lf 8120639541) (lf 725162012908371982) (lf 8120639541) (lf 8120639541)) (node (lf 999917328870719638) (lf 7305793440084505690132) (lf 999917328870719638) (lf 999917328870719638)) (lf 1711438235534458972)) (node (node (lf 1270064574955225115) (lf 9372080982320913285148) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 516145) (lf 1062938033081122842) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 882798995788300314) (lf 14967070879) (lf 14967070879)) (lf 3195163)) (node (node (lf 98967590600869) (lf 9372080988917983051816) (lf 98967590600869) (lf 98967590600869)) (node (lf 15638012103) (lf 1157554859760517188) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 1044928583179239462) (lf 128108474212521) (lf 128108474212521)) (lf 3473761))) (node (node (node (lf 13624369291) (lf 7600743184681767469072) (lf 13624369291) (lf 13624369291)) (node (lf 3288719377) (lf 9372062992111659581512) (lf 3288719377) (lf 3288719377)) (node (lf 6107603027) (lf 945849389766295566) (lf 6107603027) (lf 6107603027)) (lf 132507057856721)) (node (node (lf 10182981059645553156100) (lf 6420178592157042720796) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1414164371881811994) (lf 1157552657113350158) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564368537) (lf 7453223278585886048278) (lf 14564368537) (lf 14564368537)) (lf 1056895)) (node (node (lf 33537051025429) (lf 9371765731446508404766) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105529) (lf 1062939679260966945) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 8560199061995336056858) (lf 2105567) (lf 2105567)) (lf 3408169)) (node (node (lf 1035927981128999046) (lf 9372026947921477763116) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410416455883) (lf 1157540566511796298) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 8707809049979369701414) (lf 16040943819) (lf 16040943819)) (lf 3375473)))) (node (node (node (node (lf 13020250246) (lf 3473789) (lf 13020250246) (lf 13020250246)) (node (lf 8560118009301034123428) (lf 9150666020136072118318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738501) (lf 6124985643284297842702) (lf 14832738501) (lf 14832738501)) (node (lf 8855504637150434525356) (lf 1062964972189745234) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863553039) (lf 8855364976076177129488) (lf 43433863553039) (lf 43433863553039)) (node (lf 1491124) (lf 9298239990318203011150) (lf 1491124) (lf 1491124)) (node (lf 14295916693) (lf 8781713106670514438158) (lf 14295916693) (lf 14295916693)) (lf 8523817079)) (node (node (lf 87421443301511) (lf 8043564128240474112028) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107757) (lf 738678859641421846) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 7453367393773962166294) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 52231030431767) (lf 9298122870339612098590) (lf 52231030431767) (lf 52231030431767)) (node (lf 1026937276964839618) (lf 108863060230177) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638241477) (lf 945849391242690596) (lf 15638241477) (lf 15638241477)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 878288799225069596) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 9371873831031705026614) (lf 15906250925) (lf 15906250925)) (node (lf 131405532717199) (lf 675618017350172686) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 8781560013969997512772) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6420178585566483398790) (lf 7600770210677578252312) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437260579666835849238) (lf 9298239996915272777818) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426780905495) (lf 8781388850795878055956) (lf 65426780905495) (lf 65426780905495)) (lf 17114833083)) (node (node (lf 10268893333) (lf 9371864809538799108124) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 1157555956185153558) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 7231862351899992031258) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 1319065) (lf 7600959370658021179432) (lf 1319065) (lf 1319065)) (node (lf 48933166964805) (lf 130853293531246) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 8560199067492894195748) (lf 66528037642313) (lf 66528037642313)) (lf 3293515))) (node (node (node (lf 109961364504710) (lf 1144026468625399884) (lf 109961364504710) (lf 109961364504710)) (node (lf 105015105904783) (lf 9372026955618059157562) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 738668412133474318) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946281) (lf 945866980341727306) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1712273) (lf 9371864807339775852568) (lf 1712273) (lf 1712273)) (node (lf 12416639157) (lf 747686058359308302) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 7748524305053594992660) (lf 5973385289) (lf 5973385289)) (lf 14020102025498287898684)) (node (node (lf 102815008792731) (lf 8043555122140730982430) (lf 102815008792731) (lf 102815008792731)) (node (lf 466977) (lf 88521021767706) (lf 466977) (lf 466977)) (node (lf 17114587343) (lf 1044928582373933082) (lf 17114587343) (lf 17114587343)) (lf 3490077)) (node (node (lf 1368103) (lf 7600977387255553949740) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 909835987185123398) (lf 14564270277) (lf 14564270277)) (node (lf 136904835670185) (lf 7305793449980110340134) (lf 136904835670185) (lf 136904835670185)) (lf 3178857))) (node (node (node (lf 13758505099) (lf 5829873768000938803216) (lf 13758505099) (lf 13758505099)) (node (lf 7583703085) (lf 8855392030659290234956) (lf 7583703085) (lf 7583703085)) (node (lf 981902380739748034) (lf 93468018786318) (lf 981902380739748034) (lf 981902380739748034)) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 7600770212876601507868) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107371) (lf 725162013311025172) (lf 12685107371) (lf 12685107371)) (node (lf 1794139) (lf 8781388851895389683734) (lf 1794139) (lf 1794139)) (lf 2105599)) (node (node (lf 10478164998020239958036) (lf 7896044219945569435678) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 9445588753034933305504) (lf 90170758971428) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 8560235090792355086362) (lf 1810593) (lf 1810593)) (lf 3440941)) (node (node (lf 31338833174565) (lf 7896026214343152943150) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 1157555959674814538) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 909834888277475396) (lf 15772246187) (lf 15772246187)) (lf 3482023)))) (node (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438154) (lf 9372062977818008420398) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695823) (lf 7748299121773691174926) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1071984266072408168) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863934074886) (lf 6715317487938654404632) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416622741) (lf 9372081009808703979598) (lf 12416622741) (lf 12416622741)) (node (lf 14832804037) (lf 7231799298206673846292) (lf 14832804037) (lf 14832804037)) (lf 69827109511223)) (node (node (lf 118209782210711) (lf 8043600157037493141532) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107357) (lf 141298653904918) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 7453376400973216923670) (lf 6241820701) (lf 6241820701)) (lf 3244303)) (node (node (lf 7010483411371519295630) (lf 9298140884738121613342) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468220762355195910) (lf 111062084231242) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15906676901) (lf 93469495181348) (lf 15906676901) (lf 15906676901)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 900827138327379996) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 9371927874227233570870) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 7748326143371455447054) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411798191) (lf 8707908145663846449220) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7600842271574581174406) (lf 9297870665461944008728) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819292327) (lf 9372081032898448162936) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631447) (lf 882798995385647124) (lf 122609976631447) (lf 122609976631447)) (lf 17114554555)) (node (node (lf 14563877013) (lf 9298122869240100470812) (lf 14563877013) (lf 14563877013)) (node (lf 12819325087) (lf 747686059164614682) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 8560027925209495666714) (lf 6376087583) (lf 6376087583)) (lf 3293463)) (node (node (lf 24741763391493) (lf 9371864816135868874792) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455614661) (lf 17248370806) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098120) (lf 8781596025174830497828) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3342675))) (node (node (node (lf 1171595) (lf 1135023667417153620) (lf 1171595) (lf 1171595)) (node (lf 7010555477762724118670) (lf 9371864833728054919240) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948559) (lf 7453232281387094294542) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991999184944) (lf 8707908153360427843666) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 29139004497941) (lf 9298122867041077215256) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 141298653839374) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 765696609114865686) (lf 5973286937) (lf 5973286937)) (lf 69826975227967)) (node (node (lf 120409073901723) (lf 6862999530218191224862) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 93469495533604) (lf 1564849) (lf 1564849)) (node (lf 778273) (lf 7453367395972985421850) (lf 778273) (lf 778273)) (lf 3309861)) (node (node (lf 1324087980348203014) (lf 8855364991469339918380) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8560262142083443769540) (lf 1157552660871446598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 7748524314949199642662) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244397))) (node (node (node (lf 11611119761) (lf 6862900443329807499280) (lf 11611119761) (lf 11611119761)) (node (lf 11879702701) (lf 8855419052257054507084) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 882783600209592334) (lf 1744981) (lf 1744981)) (lf 16980582613)) (node (node (lf 116560313385109) (lf 8855148809891132719132) (lf 116560313385109) (lf 116560313385109)) (node (lf 1564859) (lf 1157516373631746068) (lf 1564859) (lf 1564859)) (node (lf 50033349713947) (lf 7453232285785140805654) (lf 50033349713947) (lf 50033349713947)) (lf 3162371)) (node (node (lf 14832345237) (lf 9297996769550045495326) (lf 14832345237) (lf 14832345237)) (node (lf 1728707) (lf 141298654036006) (lf 1728707) (lf 1728707)) (node (lf 2105553) (lf 8707908122574102265882) (lf 2105553) (lf 2105553)) (lf 3522875)) (node (node (lf 10920940896786848227366) (lf 9371846805035894243374) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 59929625468997) (lf 1157554860700041298) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 107763548995652) (lf 62129722466349) (lf 62129722466349)) (lf 3408249)))) (node (node (node (node (lf 2617434119) (lf 954870333050617872) (lf 2617434119) (lf 2617434119)) (node (lf 59927477723173) (lf 8855355988668131672116) (lf 59927477723173) (lf 59927477723173)) (node (lf 61029271330891) (lf 6051207674188580175886) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826438094895) (lf 130853293178990) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87420906365063) (lf 6198817661073102192664) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148056213) (lf 9372026969911710318676) (lf 12148056213) (lf 12148056213)) (node (lf 1761367) (lf 7453178241490100633620) (lf 1761367) (lf 1761367)) (lf 69826975031351)) (node (node (lf 963870386017198214) (lf 7600896313666168111132) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12684992669) (lf 909815645481811990) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 8560199059796312801302) (lf 14832853205) (lf 14832853205)) (lf 3440913)) (node (node (lf 8191210140627843072142) (lf 9372080983420424912926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 113812943986823) (lf 115460130480210) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040927463) (lf 8781532974780047196196) (lf 16040927463) (lf 16040927463)) (lf 3424585))) (node (node (node (lf 11342651527) (lf 1080971123422527516) (lf 11342651527) (lf 11342651527)) (node (lf 97318524510375) (lf 9372080996614564446262) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 765702106136215566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 8781560015069509140550) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10035389090458612408334) (lf 7379517368183718068248) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 855785096552431766) (lf 141302814277665) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8191327264458147414166) (lf 1044928581971279892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139654889947322)) (node (node (lf 50029859676187) (lf 9298140883638609985564) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 882794047985975322) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 765703206453166106) (lf 8523603999) (lf 8523603999)) (lf 3473689)) (node (node (lf 1315079681179164676) (lf 9298122875837170237480) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128107132035271) (lf 1157536168062566468) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803303) (lf 882798996593606694) (lf 136905372803303) (lf 136905372803303)) (lf 3490133))) (node (node (node (lf 10403045515) (lf 1144052856904466556) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 7896161336625625464904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 747675611388231694) (lf 16174948553) (lf 16174948553)) (lf 132507192107241)) (node (node (lf 10182836931263069331460) (lf 9372062965723380514840) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16711622825) (lf 945844441963970574) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 693636813906198550) (lf 16711885015) (lf 16711885015)) (lf 17114718399)) (node (node (lf 981886983952629915) (lf 7896026205547059920926) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 909817289648668705) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 7748524308352129875994) (lf 729121) (lf 729121)) (lf 3227943)) (node (node (lf 127005875314855) (lf 9298122878036193493036) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486237360290627659) (lf 108862456643654) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941739) (lf 8560199068592405823526) (lf 1941739) (lf 1941739)) (lf 3244399))) (node (node (node (lf 94568470151306) (lf 8043564121643404345360) (lf 94568470151306) (lf 94568470151306)) (node (lf 11879686313) (lf 9372026965513663807564) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 7748542316153569624078) (lf 119311307530437) (lf 119311307530437)) (lf 16980418741)) (node (node (lf 30238650343447) (lf 7895963154052764991516) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532059) (lf 882794047583322132) (lf 1532059) (lf 1532059)) (node (lf 14967070923) (lf 891806194774622230) (lf 14967070923) (lf 14967070923)) (lf 3252619)) (node (node (lf 17044242358287) (lf 7896134291938117009438) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459208065542299652) (lf 945847192018108454) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1925349) (lf 765703207124254756) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 11879653543) (lf 7896134300734210031662) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323595) (lf 1157554862176436328) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639371844329504812) (lf 1062958375119978566) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3506553))))) (node (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 7896161322331974303790) (lf 15637749925) (lf 15637749925)) (node (lf 15906480331) (lf 141303217045614) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 1071967773397991498) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 9371864802941729341456) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 9150548944137946316878) (lf 16174686353) (lf 16174686353)) (node (lf 121510330785941) (lf 8707908115977032499214) (lf 121510330785941) (lf 121510330785941)) (lf 138555109834932)) (node (node (lf 10256777031044749778950) (lf 6862972507520915324956) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107771) (lf 1157552657516003348) (lf 8389107771) (lf 8389107771)) (node (lf 14698504347) (lf 1071950179869769750) (lf 14698504347) (lf 14698504347)) (lf 3350935)) (node (node (lf 52231030431771) (lf 7896161313535881281566) (lf 52231030431771) (lf 52231030431771)) (node (lf 954875284611965122) (lf 107763548586017) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128658297356482) (lf 882798996459388964) (lf 128658297356482) (lf 128658297356482)) (lf 3178821))) (node (node (node (lf 1368199) (lf 927848735823216664) (lf 1368199) (lf 1368199)) (node (lf 11611234469) (lf 9371864823832450269238) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717255) (lf 7748308128972945932302) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090799) (lf 891820486278299716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113810124955783) (lf 6862900447727854010392) (lf 113810124955783) (lf 113810124955783)) (node (lf 12148056213) (lf 9298276023513268551766) (lf 12148056213) (lf 12148056213)) (node (lf 47834326425623) (lf 7305649324896429572116) (lf 47834326425623) (lf 47834326425623)) (lf 16712016089)) (node (node (lf 84628054252200188107210772) (lf 9297996768450533867548) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 1062938032812687382) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1071939182606008342) (lf 14832803997) (lf 14832803997)) (lf 3195157)) (node (node (lf 270353) (lf 9371765736944066543656) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 129753781903468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 8781541981979301953572) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 13490266257) (lf 981891933633462330) (lf 13490266257) (lf 13490266257)) (node (lf 105015105904807) (lf 9150566947541339553850) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965261) (lf 8560027918612425900046) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762097385646) (lf 1071965570885075014) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026940559) (lf 9371765728147973521432) (lf 14026940559) (lf 14026940559)) (node (lf 3825541145) (lf 1157507577135939598) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 7453367392674450538516) (lf 1777753) (lf 1777753)) (lf 1711438235534458940)) (node (node (lf 1270064576834273307) (lf 6862945487022662680606) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516129) (lf 1157554856941944858) (lf 516129) (lf 516129)) (node (lf 14967038159) (lf 891806195043057690) (lf 14967038159) (lf 14967038159)) (lf 3244315)) (node (node (lf 125355869667493) (lf 9371765739143089799212) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107132035269) (lf 1071964474259128388) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 1062942981688754214) (lf 136905372803273) (lf 136905372803273)) (lf 3490145))) (node (node (node (lf 13624500363) (lf 7895891089861657165840) (lf 13624500363) (lf 13624500363)) (node (lf 7583703087) (lf 9372081006510169096264) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 1044928581568626702) (lf 6107619411) (lf 6107619411)) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 6641539521041959993372) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107371) (lf 1157555955648282638) (lf 12685107371) (lf 12685107371)) (node (lf 16711885001) (lf 7748371183765775745046) (lf 16711885001) (lf 16711885001)) (lf 1056893)) (node (node (lf 51129237069845) (lf 7379535385880762466334) (lf 51129237069845) (lf 51129237069845)) (node (lf 1450145) (lf 1157554857613033508) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 8707773014585280905242) (lf 1826977) (lf 1826977)) (lf 3424553)) (node (node (lf 1035927981531652230) (lf 9372062976718496792620) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478226456770) (lf 1044946175029739594) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943787) (lf 8781596026274342125606) (lf 16040943787) (lf 16040943787)) (lf 3408241)))) (node (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 9298239972726016966702) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480325) (lf 765693310043062286) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368015970476) (lf 1071972171444502610) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863667727) (lf 9372026932528314974224) (lf 43433863667727) (lf 43433863667727)) (node (lf 1523892) (lf 9372026966613175435342) (lf 1523892) (lf 1523892)) (node (lf 14564368581) (lf 1062927585304739854) (lf 14564368581) (lf 14564368581)) (lf 8121147479)) (node (node (lf 100615985504407) (lf 6862999529118679597084) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 747686058896179222) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 7748515298953851863062) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 9371909846634584522782) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 108863060975686) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1044928583045021732) (lf 15638241445) (lf 15638241445)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 13355835527) (lf 13355835527)) (node (lf 15906218149) (lf 7896161326730020814902) (lf 15906218149) (lf 15906218149)) (node (lf 131406606491847) (lf 6051225688587089690638) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735727) (lf 909834884787814468) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600770206283894702214) (lf 7822131139562495524888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544570728470) (lf 9298276037806919712880) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311441748167) (lf 738671710668357652) (lf 119311441748167) (lf 119311441748167)) (lf 16980467931)) (node (node (lf 12416393367) (lf 7896134290838605381660) (lf 12416393367) (lf 12416393367)) (node (lf 8523341855) (lf 88520753332246) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 7305649328194964455450) (lf 6376087639) (lf 6376087639)) (lf 3211543)) (node (node (lf 1319057) (lf 9371846801737359360040) (lf 1319057) (lf 1319057)) (node (lf 57729259987013) (lf 141303217471598) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 8781559996377811468324) (lf 66528037642281) (lf 66528037642281)) (lf 3342667))) (node (node (node (lf 109962438246534) (lf 963883583041880142) (lf 109962438246534) (lf 109962438246534)) (node (lf 105015105872015) (lf 8855355999663247949896) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 765703205647859726) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946257) (lf 8707908148962381332554) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202705) (lf 7896134288639582126104) (lf 14027202705) (lf 14027202705)) (node (lf 12416639145) (lf 1157516373229092878) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 891794097999233044) (lf 8120901717) (lf 8120901717)) (lf 2072813)) (node (node (lf 120407060603019) (lf 6862972508620426952734) (lf 120407060603019) (lf 120407060603019)) (node (lf 401441) (lf 747687708901818404) (lf 401441) (lf 401441)) (node (lf 14966972575) (lf 1062942980883447834) (lf 14966972575) (lf 14966972575)) (lf 3359007)) (node (node (lf 30239724216359) (lf 8043699245025388494892) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012101) (lf 1157536168196784198) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 7748515307749944885286) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211625))) (node (node (node (lf 11611119755) (lf 6862891436130552741904) (lf 11611119755) (lf 11611119755)) (node (lf 3288670225) (lf 8855401037858544992332) (lf 3288670225) (lf 3288670225)) (node (lf 117661972979906) (lf 7748515294555805351950) (lf 117661972979906) (lf 117661972979906)) (lf 9445818464106941382832)) (node (node (lf 98966516727957) (lf 7822131141761518780444) (lf 98966516727957) (lf 98966516727957)) (node (lf 12685107355) (lf 725164212334313492) (lf 12685107355) (lf 12685107355)) (node (lf 51133398278171) (lf 738672810179985430) (lf 51133398278171) (lf 51133398278171)) (lf 2105597)) (node (node (lf 10537361557) (lf 8043618172535514284062) (lf 10537361557) (lf 10537361557)) (node (lf 1614019) (lf 141298250989604) (lf 1614019) (lf 1614019)) (node (lf 1777873) (lf 8707809043382299934746) (lf 1777873) (lf 1777873)) (lf 3359023)) (node (node (lf 57727112241189) (lf 9150404811357684154414) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 111061479899210) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 945863685296504900) (lf 1941613) (lf 1941613)) (lf 3506545)))) (node (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 1053944578930204810) (lf 9372080992216517935150) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 52232104534087) (lf 8559955861018387841038) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574799) (lf 127554758295656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723245044590043142) (lf 6862891440528599253016) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1515701) (lf 9298122900026426048596) (lf 1515701) (lf 1515701)) (node (lf 121510330671253) (lf 7305586274501646270484) (lf 121510330671253) (lf 121510330671253)) (lf 66528440148023)) (node (node (lf 819742003801809030) (lf 9371765730346996776988) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12685058221) (lf 882794047717539862) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 7748524306153106620438) (lf 8389369933) (lf 8389369933)) (lf 3293455)) (node (node (lf 8191075032088930599054) (lf 9371927861033094037534) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468220762757849094) (lf 141300801552458) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1876165) (lf 7305793448880598712356) (lf 1876165) (lf 1876165)) (lf 3260743))) (node (node (node (lf 10268844167) (lf 927848736091652124) (lf 10268844167) (lf 10268844167)) (node (lf 34637770711055) (lf 9150666024534118629430) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 8707556835206096961550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 1044942873609175108) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 9371657641756916432920) (lf 1187857) (lf 1187857)) (node (lf 12819292311) (lf 88520216551438) (lf 12819292311) (lf 12819292311)) (node (lf 118211661586583) (lf 891806194640404500) (lf 118211661586583) (lf 118211661586583)) (lf 15772377275)) (node (node (lf 7969822190145161576596) (lf 9371909845535072895004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325179) (lf 93468823396378) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 8707601877799440515098) (lf 6376054863) (lf 6376054863)) (lf 3326231)) (node (node (lf 10773132750418941878276) (lf 8855364989270316662824) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 119310502125765) (lf 891820489163980868) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098088) (lf 8707908128071660404772) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375445))) (node (node (node (lf 1269899) (lf 1135024766928781398) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 8855365006862502707272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 7748380186566983991310) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 8781713156148537688168) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46731190542357) (lf 9371909843336049639448) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 882794047180668942) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 7453178242589612261398) (lf 8120901657) (lf 8120901657)) (lf 14093889002893308837950)) (node (node (lf 120409073868939) (lf 8043591150937750011934) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564833) (lf 141298654019620) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 7748515301152875118618) (lf 761945) (lf 761945)) (lf 3326245)) (node (node (lf 100617059377319) (lf 9150512896649229615148) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1157554859894734918) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 8707755006783841157158) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309933))) (node (node (node (lf 13758603409) (lf 7600770206279531741200) (lf 13758603409) (lf 13758603409)) (node (lf 11879702697) (lf 9298140910026889052236) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 7453376396575170412558) (lf 46734814781461) (lf 46734814781461)) (lf 16980582581)) (node (node (lf 116560313417877) (lf 9150296715071022415900) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819325083) (lf 93468420743188) (lf 12819325083) (lf 12819325083)) (node (lf 14832853203) (lf 7748380190965030502422) (lf 14832853203) (lf 14832853203)) (lf 3187075)) (node (node (lf 121508719730837) (lf 9371783745845017919518) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 882796797234806822) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 1044919783864991770) (lf 1712289) (lf 1712289)) (lf 3350935)) (node (node (lf 10920940896786848227364) (lf 7600977388355065577518) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 12249124504285802504266) (lf 1157555960211685458) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792233005) (lf 909835987789103174) (lf 68726792233005) (lf 68726792233005)) (lf 3424633)))) (node (node (node (node (lf 4764917767) (lf 963877532305375248) (lf 4764917767) (lf 4764917767)) (node (lf 1351112876781576228) (lf 9298239976024551850036) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 61028197556239) (lf 765694409554706446) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253582) (lf 7453376426261984362564) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 96217938927759) (lf 6346391613663047041048) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482917) (lf 9372081013107238862932) (lf 1482917) (lf 1482917)) (node (lf 48934106587159) (lf 7748326146669990330388) (lf 48934106587159) (lf 48934106587159)) (lf 2039929)) (node (node (lf 963870386419851398) (lf 7822257242551085383708) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228341815) (lf 1157536164975558678) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 909809596020375574) (lf 14832853197) (lf 14832853197)) (lf 3457297)) (node (node (lf 1318945) (lf 8855211866882985787432) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 141301338423378) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 882795694837497892) (lf 15638257863) (lf 15638257863)) (lf 3457353))) (node (node (node (lf 13490135175) (lf 878304192522305566) (lf 13490135175) (lf 13490135175)) (node (lf 97318524510351) (lf 9371864826031473524794) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 7231862345302922264590) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 909835984299442246) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023082331373585) (lf 7600878297068635340824) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 3825655833) (lf 141303082745889) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962176150) (lf 1062942980480794644) (lf 999917878962176150) (lf 999917878962176150)) (lf 138554170359994)) (node (node (lf 50031738724379) (lf 9371927859933582409756) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 891801247240732698) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 7453232287984164061210) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 1315079681447600132) (lf 9298239969427482083368) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14027399367) (lf 945863684692525124) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 891806195848364070) (lf 132506789404873) (lf 132506789404873)) (lf 3318163))) (node (node (node (lf 11476787339) (lf 5756068777307456864272) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9371909869724328706120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027399313) (lf 882798994982993934) (lf 14027399313) (lf 14027399313)) (lf 132507192107217)) (node (node (lf 10182981046451145187332) (lf 9372080980121890029592) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622809) (lf 1044913185855119374) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 765702106673086486) (lf 14564384921) (lf 14564384921)) (lf 17114587327)) (node (node (lf 981886983818403978) (lf 8043600158137004769310) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105533) (lf 1157536165915082788) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 8707755000186771390490) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260711)) (node (node (lf 127005875364007) (lf 8855419034664868462636) (lf 127005875364007) (lf 127005875364007)) (node (lf 181424653697099) (lf 141300532691014) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906726091) (lf 8781559997477323096102) (lf 15906726091) (lf 15906726091)) (lf 3285391))) (node (node (node (lf 112160656195722) (lf 7896026197850478526480) (lf 112160656195722) (lf 112160656195722)) (node (lf 11879686289) (lf 9298276018015710412876) (lf 11879686289) (lf 11879686289)) (node (lf 14564368595) (lf 8560199055398266290190) (lf 14564368595) (lf 14564368595)) (lf 16980287669)) (node (node (lf 47830836387863) (lf 8043537106642709839900) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550758555) (lf 1157532866306408468) (lf 12550758555) (lf 12550758555)) (node (lf 14967070875) (lf 909820593284136982) (lf 14967070875) (lf 14967070875)) (lf 3260675)) (node (node (lf 34636696870935) (lf 8043708244528061857822) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463588810756) (lf 1157552658723962918) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1876163) (lf 7231871364596804927524) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 128104984289447) (lf 8043708253324154880046) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027432139) (lf 1157555961688080488) (lf 14027432139) (lf 14027432139)) (node (lf 1639378441399271468) (lf 1071965574374735942) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539321))))) (node (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 9150548926545760272430) (lf 15637815465) (lf 15637815465)) (node (lf 14027432133) (lf 5534689832924518449166) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368016167116) (lf 111062083878986) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25840603766799) (lf 7896134284241535614992) (lf 25840603766799) (lf 25840603766799)) (node (lf 12550856885) (lf 9371909873022863589454) (lf 12550856885) (lf 12550856885)) (node (lf 14295916741) (lf 8781695092272004923406) (lf 14295916741) (lf 14295916741)) (lf 136354744402100)) (node (node (lf 10256777044238889312262) (lf 7600842270470639566876) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094074909) (lf 1157554856539291668) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 93468555657238) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3416479)) (node (node (lf 34636696838159) (lf 8043735266125826129950) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026932878649893058) (lf 107763549347908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 891806195714146340) (lf 15906709733) (lf 15906709733)) (lf 3195205))) (node (node (node (lf 1630343) (lf 963877532842246168) (lf 1630343) (lf 1630343)) (node (lf 12684992683) (lf 7896134305132256542774) (lf 12684992683) (lf 12684992683)) (node (lf 113813078204559) (lf 8559964868217642598414) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735783) (lf 7748542345840383574084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198697607) (lf 7379409281792660979736) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 9372062999808240975958) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 7453223277486374420500) (lf 65426781003799) (lf 65426781003799)) (lf 1153058409375531192)) (node (node (lf 10330573028833030774806) (lf 9371783744745506291740) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 1157554856673509398) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 6125057707475405668378) (lf 14832738461) (lf 14832738461)) (lf 3227925)) (node (node (lf 1319071) (lf 8043618178033072422952) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 141303083253868) (lf 1646665) (lf 1646665)) (node (lf 1071984270166769830) (lf 891802894092255268) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3244363))) (node (node (node (lf 13490266265) (lf 1135017070347386952) (lf 13490266265) (lf 13490266265)) (node (lf 96218744414351) (lf 9298140900131284402234) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 8707601871202370748430) (lf 5436448785) (lf 5436448785)) (node (lf 9372022478413690945710) (lf 8560235117180634153034) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114910844559503) (lf 8043618169236979400728) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639529) (lf 738668406630522894) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 7748515297854340235284) (lf 5973401685) (lf 5973401685)) (lf 1711438235534327868)) (node (node (lf 1270064576834289691) (lf 8043537107742221467678) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 499745) (lf 1071945232335880218) (lf 499745) (lf 499745)) (node (lf 17114587351) (lf 909820593552572442) (lf 17114587351) (lf 17114587351)) (lf 3277083)) (node (node (lf 125356406538405) (lf 7527172396562072010796) (lf 125356406538405) (lf 125356406538405)) (node (lf 14027399365) (lf 1157555959272161348) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 1071950180943511590) (lf 136905372803241) (lf 136905372803241)) (lf 3514795))) (node (node (node (lf 10537279627) (lf 9150269686876188377104) (lf 10537279627) (lf 10537279627)) (node (lf 3288703017) (lf 8855365009061525962828) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846528083) (lf 1062942980078141454) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 132507057660081)) (node (node (lf 117108525703317) (lf 6715326497336932417564) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107355) (lf 88520216461326) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 8560027923010472411158) (lf 14564270233) (lf 14564270233)) (lf 1056889)) (node (node (lf 10478020867438799962132) (lf 7600896314765679738910) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 2105521) (lf 1071946882073083940) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 8781559990880253329434) (lf 1810649) (lf 1810649)) (lf 3506473)) (node (node (lf 1384489) (lf 9372080991117006307372) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 1157552661139882058) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925323) (lf 8707908129171172032550) (lf 1925323) (lf 1925323)) (lf 3441009)))) (node (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 837765199746654346) (lf 9372026949020989390894) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15906611405) (lf 7231790287708884205582) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 115460130390098) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961448981879765196806) (lf 9372080975723843518480) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1523894) (lf 9298276019115222040654) (lf 1523894) (lf 1523894)) (node (lf 119311307415701) (lf 1071934784559497230) (lf 119311307415701) (lf 119311307415701)) (lf 8121147447)) (node (node (lf 118209782161559) (lf 8043591149838238384156) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 93468554960918) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 8560172038198548529174) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 87421577519247) (lf 8855419026968287068190) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 141300533116998) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 1062942981554536484) (lf 1941733) (lf 1941733)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 878301993364799516) (lf 11208417415) (lf 11208417415)) (node (lf 15906349229) (lf 9371900852629469298742) (lf 15906349229) (lf 15906349229)) (node (lf 122609439662223) (lf 765696608577994766) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773485263) (lf 8781596042767016542276) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600842263877932630150) (lf 8043492068447412797464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639143) (lf 9372063014101892137072) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748119) (lf 7231871355800711905300) (lf 119311441748119) (lf 119311441748119)) (lf 16980467899)) (node (node (lf 14563877015) (lf 7896161312436369653788) (lf 14563877015) (lf 14563877015)) (node (lf 12819325111) (lf 738675003700289562) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 7453223280784909303834) (lf 6376087631) (lf 6376087631)) (lf 3227927)) (node (node (lf 1351717) (lf 8855355982071061905448) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321030) (lf 11409473569) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 909817292601770020) (lf 62129453998121) (lf 62129453998121)) (lf 3391821))) (node (node (node (lf 109962438312070) (lf 981901280086278228) (lf 109962438312070) (lf 109962438312070)) (node (lf 131404458746023) (lf 9150503904843137646664) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448525) (lf 7231871352502177021966) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913489) (lf 1044946172144058442) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 7896161310237346398232) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 93468018089998) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 8560199058696801173524) (lf 5973385241) (lf 5973385241)) (lf 2089087)) (node (node (lf 120409073885339) (lf 7600842271570151194654) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 1157516374705487908) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 1071950180138205210) (lf 17114587295) (lf 17114587295)) (lf 3178789)) (node (node (lf 1324083581899038726) (lf 9150503889449974857772) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 15638077641) (lf 945864784204152902) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063144) (lf 882796794349125670) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178861))) (node (node (node (lf 13758603403) (lf 7822122127965194256400) (lf 13758603403) (lf 13758603403)) (node (lf 7583703081) (lf 9150548943038434689100) (lf 7583703081) (lf 7583703081)) (node (lf 119860996235458) (lf 8560172033800502018062) (lf 119860996235458) (lf 119860996235458)) (lf 9445818463007429755056)) (node (node (lf 116558702772373) (lf 7895918118056491204636) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819325099) (lf 1157509776561881108) (lf 12819325099) (lf 12819325099)) (node (lf 51133398212635) (lf 765703206184730646) (lf 51133398212635) (lf 51133398212635)) (lf 2105593)) (node (node (lf 12684861595) (lf 8855274911780210950174) (lf 12684861595) (lf 12684861595)) (node (lf 1630403) (lf 93469628743713) (lf 1630403) (lf 1630403)) (node (lf 2105561) (lf 8781596019677272358938) (lf 2105561) (lf 2105561)) (lf 3359031)) (node (node (lf 57728185999397) (lf 7600959373956556062766) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 141300801126474) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 1044942877098836036) (lf 68727060930637) (lf 68727060930637)) (lf 3252619)))) (node (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 1053944579064422538) (lf 9371765743541136310324) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 61028197556295) (lf 666610818095415310) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 1071986465095663724) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105864873598982) (lf 7895909108658213191704) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12685058197) (lf 9371909876321398472788) (lf 12685058197) (lf 12685058197)) (node (lf 14295802005) (lf 675621315885056020) (lf 14295802005) (lf 14295802005)) (lf 8523800663)) (node (node (lf 963857191877664902) (lf 7379535384781250838556) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058205) (lf 1157532866440626198) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 891795197510860822) (lf 6241755165) (lf 6241755165)) (lf 3375377)) (node (node (lf 8191210140627843104918) (lf 9372026940224896368670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393167559) (lf 115460130095137) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876133) (lf 7453367401470543560740) (lf 1876133) (lf 1876133)) (lf 3293511))) (node (node (node (lf 11342585991) (lf 963877533110681628) (lf 11342585991) (lf 11342585991)) (node (lf 61026049777679) (lf 9372026953419035902006) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781587041621250719886) (lf 693632415859687438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773452463) (lf 1071964471373447236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023081257508878) (lf 9371720692151699734552) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 12282290327) (lf 88520619204628) (lf 12282290327) (lf 12282290327)) (node (lf 122609976533143) (lf 909820593149919252) (lf 122609976533143) (lf 122609976533143)) (lf 139654890078426)) (node (node (lf 1269787) (lf 8855419025868775440412) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 93469294149658) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 8781388854094412939290) (lf 6376054815) (lf 6376054815)) (lf 3408153)) (node (node (lf 1315079681447624741) (lf 9150512894450206359592) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128106595147973) (lf 1157533969039278148) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551554600) (lf 1044925281423130660) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391829))) (node (node (node (lf 1400971) (lf 1135039060579942512) (lf 1400971) (lf 1400971)) (node (lf 8781442908838841073806) (lf 9150512912042392404040) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 8560036925811680657422) (lf 14027432137) (lf 14027432137)) (lf 111225898279995991730552880)) (node (node (lf 46732801155093) (lf 9371927857734559154200) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 1157532865903755278) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 7748326147769501958166) (lf 14564384981) (lf 14564384981)) (lf 14093889002892771967038)) (node (node (lf 837756402579759242) (lf 7379517371482252951582) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105535) (lf 882795697723179044) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 882790197279359002) (lf 729169) (lf 729169)) (lf 3162407)) (node (node (lf 96218610196615) (lf 9298086849239174463532) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 1071965573770756166) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052578913616040) (lf 891803993603883046) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342701))) (node (node (node (lf 13758734481) (lf 8043492064049366286352) (lf 13758734481) (lf 13758734481)) (node (lf 11879702673) (lf 9150666036628746534988) (lf 11879702673) (lf 11879702673)) (node (lf 51132995510293) (lf 7748524301755060109326) (lf 51132995510293) (lf 51132995510293)) (lf 16711852213)) (node (node (lf 1237015) (lf 9297870667660967264284) (lf 1237015) (lf 1237015)) (node (lf 12550758555) (lf 93469294100500) (lf 12550758555) (lf 12550758555)) (node (lf 14832853147) (lf 747680009434742806) (lf 14832853147) (lf 14832853147)) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 8043681222930297585694) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 1157532867514368038) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 1062934182374506522) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375425)) (node (node (lf 11342766245) (lf 8855355985369596788782) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285802504260) (lf 115459526410322) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1639378441600868428) (lf 945864784808132678) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3449251)))) (node (node (node (node (lf 4765048839) (lf 1135014318145765392) (lf 4765048839) (lf 4765048839)) (node (lf 1351139265865973805) (lf 9372026952319524274228) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 61028197523471) (lf 7231799294908138962958) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253550) (lf 7748524331441874059332) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113811198713999) (lf 6420178589958019465240) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482901) (lf 9150666042126304673878) (lf 1482901) (lf 1482901)) (node (lf 65426915254343) (lf 693635714394570772) (lf 65426915254343) (lf 65426915254343)) (lf 13872528070710259417144)) (node (node (lf 1253401) (lf 8043618171436002656284) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 945844442500841494) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 8560235088593331830806) (lf 16980353243) (lf 16980353243)) (lf 3490065)) (node (node (lf 270367) (lf 7600842277067709333544) (lf 270367) (lf 270367)) (node (lf 7896134315035445444742) (lf 127554758180897) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 7453376408669798318116) (lf 15638257831) (lf 15638257831)) (lf 3490121))) (node (node (node (lf 13490266247) (lf 963877533244899358) (lf 13490266247) (lf 13490266247)) (node (lf 97318524477583) (lf 8043735281518988918842) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 7305649321597894688782) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017710) (lf 945864781318471750) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187983) (lf 7896026202248525037592) (lf 1187983) (lf 1187983)) (node (lf 8120639543) (lf 725160913396727822) (lf 8120639543) (lf 8120639543)) (node (lf 972895731106496662) (lf 1071950179735552020) (lf 972895731106496662) (lf 972895731106496662)) (lf 139653681987770)) (node (node (lf 50031738740763) (lf 9372026939125384740892) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 1044923634571608090) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 7748380193164053757978) (lf 14967070927) (lf 14967070927)) (lf 3522841)) (node (node (lf 99517413531813) (lf 9372026945722454507560) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906183) (lf 1157540566109143108) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 909820594357878822) (lf 136904835915977) (lf 136904835915977)) (lf 3408225))) (node (node (node (lf 13624270987) (lf 5829855753602429288464) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 9298239987019668127816) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 891806194237751310) (lf 1728595) (lf 1728595)) (lf 132507192107185)) (node (node (lf 10182981059645553180693) (lf 6198817663272125448220) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1531963) (lf 1044923633766301710) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 7231862349700968775702) (lf 14564368585) (lf 14564368585)) (lf 1153061708313116862)) (node (node (lf 981886983952621706) (lf 9150404802561591132190) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515697) (lf 945846087204503585) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 891797396534116378) (lf 1827033) (lf 1827033)) (lf 3309863)) (node (node (lf 819750800968704134) (lf 9298140892434703007788) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 181425459003467) (lf 945866977925742625) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726059) (lf 909818392113397798) (lf 15906726059) (lf 15906726059)) (lf 3309935))) (node (node (node (lf 112161729937546) (lf 9150404794865009737744) (lf 112161729937546) (lf 112161729937546)) (node (lf 16174686381) (lf 9372062994310682837068) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530389) (lf 909805197973864462) (lf 119311307530389) (lf 119311307530389)) (lf 15369674933)) (node (node (lf 47832447000599) (lf 7895981168451274506268) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 1157533965818052628) (lf 4094124085) (lf 4094124085)) (node (lf 14698569931) (lf 945849390303166486) (lf 14698569931) (lf 14698569931)) (lf 3293443)) (node (node (lf 52228882915351) (lf 8855364983772758523934) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857246212) (lf 1157554857747251238) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1925351) (lf 7453232293481722200100) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 12416524455) (lf 8855364992568851546158) (lf 12416524455) (lf 12416524455)) (node (lf 13758980293) (lf 141302814392424) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873069) (lf 108863060623430) (lf 132507057873069) (lf 132507057873069)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p25921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19142bf86429eb30bdc1474f578ade0da41b1802302693d56030800a9ea70bec1474e998b2e3a627a8c05b02bd3d3e7a78bf28f63000c3d887dd0df93d3e3388c029e9b0bec0ab4f4b8b420e92765c6ed0dd61adc28180a28ec31d8476583929e930d9c1ab8033005a094a7a3c4b507493d1602d800a82a30ccc0a88198874b0dbc1d24f258ac61bac7924f4386ae158c0cc4f41859a0b4c1454f3f85aa0a2a79ec05502bd3cde0d485211e6d3cee0d48313065e0daa79cc599038d227e0458089113d3cde29f85769e4f0db4228853f1e6e3c9c2bb83e309be0e2a2e0c5c10b861612337c6f10cdd3cde28d851d07153cd61f184349e6722ac04388b89e631de41a74f2f86623cb619b828e9e57192c3104f2788a23c9c2bb4f2986da0e22793c3b508693c9621a843b0bc618fa791c05500f53c8638787c895e71c243fa416795e6059a3dbc8070f6d1f1638687c50ab9204640988109e3f0f8c28347438e861cb6400872c9e3b139435347458fde1d1278dc58b07113c662d285849e2f176c3074f1585e60acc1474f138b2e0722305c5db0c153c462f485849e1f161c2c24f0d862a09ec1b54193834e064a579c74b069e1c343bf4af195e22bcc1b54f0b96e22dcc1b54f098bc23be2783c373090e11ba782c29f05193c0e14d80ec95f32bdc57c836a9e0317842d185849dff0a741454efd834e0ccc0c947118e2220043d24efb8eb21e9277cc5a10b093b9e1868ee69def025c77ac75b1de71fbc3894ef185960aea250c3710bd60faa24ec4a1093a1572777c48b08dd3bb62f48eec8ee3204c3b84ee186e63b82776c2f9042d3bae2f085849dd3168470d4ee78dca14641a7816b0ef2201c3a44ee58dd2195c1a787e90fd61df2771c22d03913b86244846e9dbf015c112807a9db3165c2c247cf8ffe1f3a769c2a503912d5616f828e8ebb1d74398c7dd0e611bee37886ed0dd62a4c30b8a8a885708dc56940a383961bc437686eb0ad2158c1b383570df6178435b86b905f22d5431e863f04a6028c053842b0a0e0dcc00547978f7a1e5a75dce9f07c11be637c80029ce7014c7394e5d804202b25aac6fb0bc21bb437586b905f21bc476c864304661adc2bc859b1d7615a42b185071da61bbc7528af91d321a0c5aa8e5d052200340e781bb1dbb3a9c3ab4edb9d261d1276ccebb0ac61bec2d08573086a3b5e2c08e6e9d771bec2f086ed0dd61adc27f8eba8e0b1c143c64ed580061bfe38086fe9da71bec2f086ed0dd61ae417c801f1da616845c74ed3803e1bec2f086ed0dd61ae417c81cb0de20d9c1ab863d0c7e094c2188b8e9da33a241c84ecf8e0a1d82766c761072a3b2e38287989d9305ec0a380970e863b1e40087109d8b15cc2b184ff086a3b0e25a803102393af600f86f10dde17342e783a703ce0e440e787970f7a1d7a739c3731cd91e9e3f787a68df71bb43758e730df61ada4cec01103791bee73986ed0dd61bec75e86b905f226745d649a18e0a1d524cecb9d0ad2158c28385890b1e165c338835d06ce08c40e5835704aa300c5d1836306ce072c105864b133a07b45b6499d8de21bb437589a1137a26fc4ce861b0bea26d41f189ae9d7b3af42b485630df6141c1b88e730b093b062ca85849d7715e435c82f91d753afe1b883ff07153aee37786ed0ade15a475d4ebd9ce61bb437586b905f215e42b485630df6141c377856f1d770da41ae86810d063a6414f817709321bc4376836706ba01641ff86070462020275cc67117653ade10c8e75800639d40de4eb58ffe1c8a759c02300153ac600f81d09d5f005c11b81d28df739cc37686eb09fe1ae417c86fa9d5b301420b8bdc9d570eb41c84ea9890e1a02753c7ff0e9d3a9637786ed09161a02751c3df1d3f000c3d38e938fde1be237dc6fb17593a1e05f802100a602ba37dce930af213ac37886ed1d0e181c304821907da13ac37d4e9b8d36284a37dce9b0df61e4c3ad87510ae6158c5ca8e9f08662e3c00f8417072a0e441d38b8f003e15e40e586f10dde1bac5d985a70bae079c0e8869b1d431a545484e9f8af21bbc376859d0d023a642438b551cba2e2474ec01103713a6e3d383df17293a460298e909d331bbc376829d0d053a1e2bc8b951d0e2e9a749c3730b0a2eb42c48e929d2f3a0c1bd47ab8f7a1eaa749ce930b2e397274ac3ef07bd3a4e2c783730b2e0d8c1b381cb04160d5c12a86f10dd615cc2b18ba71746192c4df89a1046e186c56989b500a610cc748c02d001539ce37686eb0bb6179c2f48e730d762e9c5ca85690ac6141c275857b1d0d3a3e20b8e8d87c23a2e1ca8e899cc61e92743c6ef0dda1a042458473090e2be45c483ef001e3a161ef837f1d071e8c3c2c7ff0f093a06007837e9cff11a43404e7d8702104273dc5730ac600c425a83a5023a10e4050800a9ce717a42f386b51ce62e5273cc029001539ce2bd835d0dde2ce4376856906d21a0c14f81771ce239ca73bc1bb000639d63a787ff0de539ce5d681cb06ae0d9c12a85730ac60da421c819915a6107411b89fd129e04ec4834e718b0639be0298e6d8042002a735c053001539a61f7837e9ccf1bbc37686829ccb0a1c3414e6390021e425a4cb4917d613cc5fa4e61896a11c2555c5f30bea2aaa3acc8010eb1397e20b83949cbb2e8c0f68b549cb7007c0e94e598ae615bc72bc39707a5) (q (ReplayFast.packedGroup 6 0x2f438c8707100a1b122c6c597038d07e62c686f10dde167c0fc85ce89931324351479d86f63d7c0dc46118dde1bb42c786828c1b1bb4378858f0bb6181a2ebc749100e1cda2eac70b0fd10fd6308857b0c190b0e00581f5037e01a402641f586ce0d7402b8230836b175c2bc85d483171a8c1d887f90fd61e720a6c3f50dd61bc451b86ef1472062c51185ab09a211243768a3b10861b842b7856906d20d8c1ae82c30b121a0c0da89c504d617c418586590fca1f9c3838709100a1fd436586a30a3214341648915146623140758177026a053475941b58586162437786ed0de2062c34185d707ea06d4375884306ce0d740df823100ae07d446280e90e0907d637586f1146e1bbc51c818b144616ac26884490dc20b2435187f50e1207d40d1871b122a01cc4408271017907d637586f1146e1bbc51c818b144616ac26886ed14761b845a781f50bde220403b8a248e0b3d5c00542c387ea11cc37586f1146e1bbc51c818b144616ac26881b50dda28ec5fd85f10bde271451287af00ee01e4440891503ea0b1c16482c3134a231450b81bf01d21c123d7c6eb0de228dc3768a3b036a1bbc51c818b144616ac5fd85ef144a17c44e283f509a2210c2b7836906c6125c03b807900e2220448a81f505923dc21fac6eb0316210c1fa859507110fd63758a2f083615a42b981b50dd61bb451d86f1146e062c51187af144a104402c86ef147216ac4218bfb0be2271403b8079110224541fa82c705922694462803b00151ebe2f78377178519562c485ce883716241fbc6ef0dda1a020fac6ed0dd628ec18685190de228dc2268271034a1bbc51c86e106d207d21fac6ed0dd628ec18685190de228dc2268271034a1bbc51c86e106d213340fac6a30fe61fd438387090e921c6c3e081690172157409b8183010a3d0c4b1418b8dd61bc451b86ef147207d42d689a50b5206d43768a3b0dc23d9c7b58047008a231444081a309aa11340c58a250a2a17bc05e87190e361c7438f87070e121c2c38687af0e721f0c3f683f707ea049c2ae865506ea106c5158e59146212a4601418b8dd61bc451b86ef147207d42d689a5008a220402388c5007e3dac7b386eb0de228dc22686ef147213540d18843017a1c6438d871d0e0e1c2438587490e721df43e1812703162454329c06f0015062e07b86ed0dd628ec370856306d20d5c28c830d0aba05a41a7818b026e065c4b141f5836a1bac3778a390de228dc3768a3b108615cc2b7856906d20d8c0fa85f10bde27145128f69176e3d94208805900ee01e44408915034a09c428c830d0ca61c64383874902d205ac0678f6309aa3dc64628eb302693da637586ef1ed628e25dbc6eb0dde28e451784cd0dda28ec37086a30fea1c2438d86f1146e07d42f78a250be227147b3865380ee22040d28bb683eb06d437586ef14721bc451b86e117f60f0c7b386530fce1c243fa8f6b03ea28bc26686a283eb1bac3778a39036a3dac5fd83c3079a1bc451b8f670ca61f9c384876517862f541d384731ed2132426a88c5008e26940f981f5003e00447b7c3931edb0df43c2878e9ed70b1c16489a5008e23127b4c1b517f60f0c37586f1146e3d9c32987e70e121fd43778a390dc21a8a329c6eb0de228dc37085730ac619643298441089a184c5158881017e10ea7b3c26f04e2269402288809ecb06d437586f1146e1bb451d8381144a17bc1e68bfa9ec704dc37586ef14721bc451b86ed14761b842b4836906ba033c0bb89150d462d3c3fa85f10bde1c244e28a250e3601dc4408f6184e22ede22680bc836b163c2ed86eb0dde28e437886ed0ade15a430381b5176e133426884d5145e288c4628381093203a43414f5d8342146418686cb101a1c343a5816a9dbb09c42268658976f1bc437685db0c0e18243758bb700f224525dbcf5d0bda1bac3778a390de228dc3768a3b0dc2146418686cb169e20141a482c705921c1c4d288c50fca1964023844914452d3e18685190d461b2c57ec7f306f3201c40241b58de21bb42ed86070c123d742f686eb0dde28e451b86e1036a2694163826f06f22d3c351437986f2033c37886ed0bb6181c30486eb0dde28e442184d5118a3d5c2abc07100150de637586ef147206d44d282c71eba1b845db86a30dc21bb43758a3b0dde28e47ae845f036a26941638afd06f21bc451b826f0bda155c32c87e70e121d940fa4bb78dd61bc451b826f0dda176c30386091eba17b43708b4f8fea1c243f38659089a01dc4404afd899a144435184790f6e1fca1bcc1b50de21bb42ed86070c1208647ae86eb145e0de42458b048f17004437a837e86f31bac51786ef07da1bb437885d7074e0e041bc874f85221a0a1bcc3791d4a2bf21bcc37900221bd63c689a1037906d637886ed0bb6181c1f6860904323d7437588430dde0d9c1b1835d06ae079c34086830b0a3a942398487052206fc382859f0b3a1bd40da8aff15e2007c0db87019dba074237acecb169d06d600681b50e9e1d4c37a87010eae1e2c1bf8b771d622eda382cb6117822c14006870503693d7e3a987558f7a1e2a382c7550e0a0dfa7aec5db0dd61bbc51c86f1146e210c37685730ade16a42d685ab134a288c2c786090c0e1a047ae838107a51cfe387873e9ebb1bbc376836706c6161434185a5037e082a7adce7104b119161c086808c87) (ReplayFast.packedGroup 6 0x1c6400545d7927e1464069884b0bae04923b4c77b069d1c661b4805312550fd610e86f10dd6216400586f10dda1bac1b4836706ae015c02980550e32094c7a18a0f132e021c446806b00d2026c1fa820d174d1c66029805501462b3232ac58b0b990afe58e8b270ae615a458b841107de026a10ec6eb0de2087401d88d90dd61bbc3788aaf0046009c0128039006e20140da82bf1645087637586f10dde0d9c1ab888d0caa00840118027004a00fc10e8719141e096c2cd85890b991c6637586f10ac60d5c1b4819b132e00ec38c88d8843b1bac378888d0caa00fc530844b0ac600841ab83690046066c4cb8025004e00ec46c836706c6082c10e8253141e1c6604382bf158908760d786eb0de200ec46c81a30dda2ac411289e3061609a410e80bd0ed2201c38c47638de21bac2b98f250c851c3637886eb06ce0d5c0eb825304b6179431e46558dd61bc444689bf04da00ec46c86ef155e0b2426a81a30042008c013802500a2195405e871b0e121ce415f81268cab1bac37886ef0ae615bc2b184470886026c546843508760ffc1e9859b0ca91b2e0d18129017a0c9e39c87f70e350afe37886eb0ade158c1b1835709820aec55180ff02990aae2b985690c223a942c782678b2a104201ec70d0f7500ee01d8023007603dc37886eb10b20da41b3836306ba0d5c005805700a6015401e8f43127e265c0c3814d01460adc7854187864e1bac37786f1155e0afc3768ab1061a146437080a30d8e0aac401810b90261dba01ec56906d20d7402a806f0c2205da01dc6f10dd61bb455888590dde2abc2b7836906c604d40678267001600ec01e810b006a00844df81b5100a265c44682c715762c8c571826d030e05ec7738b4102da24fa133c36906c615bc09a80cf0dd61bc42b1835700a6066c4cb82670ee224fa133c19f00a6015c37686eb0de22ac43778aaf0dc20d9c1ab8519061a212c3a487070ec61de436589e313a226fc1638267069e0ca41938321141e0534525825303960a1c0f881b1143d274637586f1008e0104530888d04d22742365c6ed0dd61bc45588519033e212c3a5870d101a1d243838719061a014c02b86e106ce0d741ab806900e2223404d8447017a098c1368a0f137e094c0fb82310bda1b2a4e8c44b03421c6405e49c58f8e1cf24d9c3ad1792128c5df49a580be26924d6c6f10dd6168c128863e934b00ac005484b861a05aa402c6f10dd620142d5884a900b1bc4375880514c125e62c786088e171c2c38e410b8ac60da41ab810b0042066a3f1c7e30e9b204c3a646118c221bb4377829f0d09258e09485d702d51846308857d11951846245832501363a6414f8611110208347a7492b80aa3d0a48ac12b023518365ea8bf30946300a106c6f10dda1bac106860d1561232e37786ed053e1a0a442cf5f06f922060fa800a909716c44df484397920fbc5f748058b5a26b23b8c6ef0dda039c072868483131bb4375856306ae0da40cd899b0dde2acc37085730ade0f4c5718bc117a62c8c5328189075615743518af30f8118362f989e68837165c341432586c60d5c14f802500460aec145420d8de21bac2f785f513c5026e37886ef0dda1bac53d8a811096183474c809b0ee217c44e881f50b1208340058325036a1a0c340803901d601f2192c03700fa162437786ed083603ac341420d900a026c2d486ef0dd629fc3788a7b0dc2210c7ab88cb0346135435187f50e121c6c10680371ec22212106c8430136162474c860d0dd61bc453d86ed15021dc42f889d103ea0d741b382310dde0d8c1ab85cf0afe167c2cd8683041a0aec143802904b6085a106c35d1d321bbc04d86ed0de21bac53d89b304de29fc2d488050dc2210c7ab88cb09aa1a8c3fa87090ef6068c306836715021dc42f889d1046215a41b4814d051e083417b89f902ee0c94495830d069d210e74c860d0dd61bc453d86ed15021dc42f889d103ea212c00548059d32183437586f114f61bb454087710be227440fa884b0dde29fc16389b300161bbc3758a7f059200ec46547718c1a3a645b2809b0dd6212c37786ed0b121a0c3408291053e11cc583800d0ee2079c3f88bc30fe70f341c347f186fe1fa67af81ba8ee3183404d85890e1e2dfc37786ed0d060a7c34086f10ade15a40da85cf079a15fc76584988e1f1bc4377859f0402173a362c46902bd0b8602e8e6c82cf1c3c390409b8dd63a6430686c503ea212c005802300421bac3768a8106ba18341b38e990d8a08c404d86ef14fe1bc453d87e9136616b40fa884b0016059c5a082f7147a0c1438288cb09aa0b1c370856306d20d5c0cd897906421a8c17087710fe1059e37786eb14fe1bc453d87e9136616b42b1836906ae059a04dce990dde1bac53f86f114f61fa44d985ad0c1a1b140fa884b0ac60da41ab800b0136059e09b802300421fca04dce990c1a1b140fa86eb10960d741b3800b019e1bbc53f86f114f61fa44d985ad157609bc16382310dda2a04370856306d20d5c5a0816d05ee24ac03e8a3d02ae0c340b3831d01360534088819a8fe72c8c0cb8ae302f625e23f4ce990c1a1b140fa83670dd6212c1b1820b0fcb009400547af82f62b8a362c60d0dd61bbc53f86ed15021bc453d89d10be22fec2d585ad14a626cc02286f10dd629ec442844d0c1a1bb454089d10be22af4185826b0dc2))) (q (ReplayFast.packedGroup 6 0x16ac0c58b0516460dd407e80fb1cce062428b8aa9147611dc54e82870d8900fe01180270dda1bac3778ab3007615cc2b7856307a600fc39c89c3097616b4425420d8dda1bac3778ab3064a08347ab88dd059200144a1803b0dc20da42b18357004e008c010819b13360afc53285ab03162c145918ae306ea035407e817b0a2e2a745548b4108d2056215fc5730ade12741e9420d86921bac376894303421bbc559885b00760d8c1ab820d0592135415f85ab0b5a29944e18045111e09c422680bd0e2e1c7440987eb0eda1cec09380f700161c644cd80fd01f62aa451d8e590576075454981cb142a0224194861904710afe37686eb0dde2acc10684d50592250c0d0885b0dc21a8c3fd87c70e7a049c00586ed0dd61c6402a805313361ebc5a0426f89822aa2106c3490dda1bac4a181a1064a1bbc559803b0dc20da42b9856f06c6237409a820d07a6010c023888f138609c422685ad058e02f428b871f096a1f1c55487fb099108361b48363064a15bc37586ed11ba04d41a482bf1442250c0fa86ef1566216c01d86e10ae615a453284490b5613445828bc1001e1a042398611138609bc16386a30fea1fdc3f386590bda0b0c1068a8108221a7e02c8eb28c232c1437586ed11ba216c020800b111e01545a080590e32014c0708be713362b8c391813b01121ffc3d183e08a2f1bb4375856f0ad212643088a9c86931bac376894303421bbc559803b0dc20dd428b8a65089216ac268818b07620d2416382c90f36270c46e87f700821c6c05e888e8a2f1bac376849d128512a637786ed0c89127637686eb0dde2acc24e82c70592270c02388dc893b0ee439c83250dda1bac3778ab300761b842b785630d3e237426a849d0b5a270c022888f04e211343dd86a109722aa42548a8107022a7406a8b030e9e2bfa254c1a10a2e02f4390871d0f061fac3e4873b0aba12a409347bb8076113413881a10f75127637686eb0dde2acc34f88dd09aa0ee439c81a1064a00ec370856f0ac62c145f886a301aa1fd43fd8a9d0fee1f1c1c087c10e7a2a0409384450a2e03dc24e84bb15511a7e1dc873903421bb437586ef156600ec3708043008e223c4e18271089a16b45f88bd30e9e1a7c3ddc7f50fee1c6c05e474f8dda1bac2b78563094612e4554418b889216ac268818a857f07d437786ed0e9d07d619286ed0dd6216c2bd85970b1e162444682bf0cfe288446c89e703ea1eec4a188810dda1bac3778ab300763d5c46e80d3160a16ac2d68a65007e270a3ddc6ed0dd6216c1b4856906ba01cc03c8177111e002c3dd850107d1236637586ed057e19fc51085970b12165419286ef1566216c1b485730ade15a41b3836306ba23640bb80550016009c01283d30416270c402892691b3165c2c482190b1e16542b9856911f2104402c807b0dda1bac4a182bf0cfe288419286ef156600ec4958a650b562d8458281b101a6270c02088dc857f1bb43758a9d11b20afa495c5970b121bb437586ef156600ec01c8045057e270c33f85ad1442249e0d88b6091f3086437686eb0dde2acc01d8a81010617cc5fd85ab0b5a299402289c291b3009c37686eb0dde2acc1928f5711ba0b240d185890b2a00ec2b9856f07a6299422485ab004600845828bc108ee062215fc6ed0dde16242ca86eb1566216c01d85730ade002c15f83d314ca16ac02b8ba2857f223437686eb10b60c941b186ef0d0a11b42c785950af60da42b784b500b21c6409a82bf1336237407d86b9050e28ea446c5890b2a0c9437686eb0dde2acc01d856f0ad2126454e86110b5616b453289c3008e011446e888f007e09c401d844d0dda1bac3778ab305921334192885b06d215a41ae86cb01aa250c3bc81768c232c145e0847517e10c9637686eb10b615cc2b48611064a232c2ca858f0822216602c800a90972f4c5f88b23094a2aa23ddc6ed0dd61bbc559803b06d215cc2b1836706c60d5c01380250046008410584350336270c549899b0b5a0224571477b8b2e3b4a3b7c36f00151d2e25a81168e930dbc1dc83868e7316543bd473788e61a02384c7c70e951c1e1dc804e87130e2449e8927027e23e21c4c38912ea04ec52445d786de39821c4c13d02722652155c30d0a321b1c57e86a0843b0a1c34241878b320e2201dc6ed0dd61bc455886ef155e00ec46c81a309aa0b240c38a1f0556175c2b4836906ba08743848176843b1bac378821d10b21c1a384c6eb0de2087442c87788e0f002c037861085571bc4375803b11b21dbc4cb80fd154603dc0c38a1f043a21642b785690ac60da41ae84bd0016014c02a80590e0e24fc15581768e0f058406980ed15de05ec56041878dd61bc43b78997043a1bbc557803b11b20b2426a86ed156221642b785690ac60da41ae8707001601540bb893f0a320c3440180d51536061c07b80fd01f62a8c0a684bd07eb11a414386ba830f1bac378835d0e0e15a41b4821d10b20fd4005805502ee24fc3b78997030e053415b8287161204e45254707843a1bac37786f1155e00ec46c82c909aa068c3768ab110b2033c3dd800b02521cdc39c87070e121d2438d884b127e01b4033806f13c6223404d8269088e02f2403c5890e1d200e0d189628f771bb437586f115621464288893f01d62a6a3bdc6ef0dda3aa23bcc05500151dc63fb87388edf087437886eb10b2) (q (ReplayFast.packedGroup 6 0xa519c6f10e321bac31e4a3186da39aa05dc1a5017506360cf818c8caf14fc32b47058dd61c12517c6ef1e390c960d5832488ef0db423b40b9834a02e2515c6e91db928a60188f468ec71c643b14151834e0542513c36d1e351bee30d86fa82ef06a40bb438786da0e1a1f3c37107cd066e0d3819a832f069c0cb466d8de219b2335c6f10cd50e161b6838487170db41c5446d86e611b2235c37308d50e8e1b783a2873f0dbc1cf43a186de0e82237c37308dd11c61b9847087cb0dc41f243eb86e20faa09ac1ab02690fa61b883e88dbf1bac36f46a78dde1a9a0cac1a7032906660d38198942f015c50b449d86da1272087c1ab021d128603284a0944b23745c74915804624523b2c7f70ec91e061a7855d1e421e023bbc777069d288e1a787830f011eee0c780ac887b014c3dd4437831e3d4212ec43d0ac210da12bc25706a60972510c47313fd204e425861b0d891db6409876c8587007c161495b97de128c5f142bf80ba0afa46ec5e912b5212e42586ef0dd6237246cc02f11b1287e00c8e8c942f177c1148214942b3a241f046fd8dfa000a507c247005607920dbc1ed036d28262ca83d2940f3db41c849ff80220df24fcc1d113df0a9c14549ed8e3216124f5c0230ef1279e2c4858493c73bdc0e947158f7a1c523f8c0110fe1274633f828a939712ac1ca4975837e1a0a425c6ef0dd6212c750814c90971a4434d8a288e331c644ba884a92bf2f643258bd490ff257c044887e90b71bc442d89cb0b6216b452a49cb8de21bbc54485af14ad270e37686eb09fe1ada4e0c01106fd267e37886ef133e28042d689fe9357009c00547198e3216043f248dd91ba2a1a42dc6f10dde216a4cdc9ab176525fe4cd897f17b126fe37886ed13fe17c450149b596e608dc5d649ab973a128c5c7499b883a107c5e6495b8dda1bac3b3487d90fa021c4ad499785f208524cac15f0222002a4bfc41917d525d6375857f0dda1d9a4b1c935027229023a7c6f10dd61d3a3edc7ef0fb5250e3ac8786927f17bc04d46ff80061bfc3af47f5803e1fd2495cc0509562caa493ca911402185c544484b8dd615fc37686b906ce0d8c1ae835710963c2a47cc6ef0dd600ec55385ab14b9237651386931509236615b811c911f129400e887a90970bec05147eb8de21bbc37687ea900b1bbc375803b100a212c2d78a62911b0074255887a9117126c43d48818dde1bb473f487b872a1e46001879110021bda42dc9b5136e16ac4d5484b8dde1bac40289c08d8b1bbc37586c510961a4c34889ea90971bac37786c5029a1a5450447d990021f623facecd03a51fce39c8bc88fd72ab44de85b114bd1f9e2c08579070d1f7e74c82308f7702fc03f47af97ea19c460247a183ee071238cc0570e311e6e32584171511186e30d861900751d9e17c86b88e7b1cec43b808d10f51cee044808b12a11c8e53a8a730be22732390c09b0de21bb45338615139617c453447198e4615cc2b1836706c60d741ab805900a62e545698721175a10e412c841d0e7a2e9c38c864b0e762e8a38cc7190de21bb44ff897f1516021c445806b00d2299c2fa89d28e7b15fc2bc86f10dda103430347218afe15cc2b187208e4715fc2b9856300b2014c39187218e42168421a472380a62b4c02c8b950e7a2e8c5c486f10dd615cc2b7856306ce0d5c5d6843904b210743918b8f07a60eb43a7c9ef14b2185c52a472386ce0d5c1b1835d0b4a1c8a39ec36706c60d741ab873b8b3e1c8e785805501451c4e0bd8015012e000c74987128e431bc4375836706ae190c31e85a304a51c7e0d080d5058a04a233cc6790b091c7631083dd0f561f7a382c5410dbd1b262a384b88d8b27b474d8a06826304c40794659856a0a3c19981148caf113c79a465588ae14742bb46118dd2195a28bc0230239132618686c8893b162c3f9410f821e0b3c19244778b220e1a224c5c50b8e01321d8c02901550da60018edb02810d261b98eee864b137409a42c38ec2074215fc247042d09be37886ef0b3a0edc32a420d80ae002a0fac59b0b9d062e1ff818980b201f207dc4d5089a09c40d285ab017a0ec439087830f41010e3f6803f8f8e1c7a01cc6ed0dd61bbc559803b0dc20c9401f85a900863d5c46e81a30592135435187f50fee1c6c0c580378de21bbc01c8037036902e6138844d0171010e01f80fb03ea1c3c2d486ed0dd61bbc559885b00761b841b38357031223740218047111e270c0d28271089a0b1c05e871f00161f1c02b80530ece1fb412981f30cae10ac50a4189807e16a437686eb0dde2acc01d86e103460b2426a86a30fea1fdc38d818903173d8444741898dda1bac3778ab309aa0b240d1803f0b521b8435187fb0f8e1cf409380f701f60f0c1b4856f0ac60d5c05f819b133603f413740fb83ea00fc38785a9064a1bb437586ef156600ec37886e10ae6158c1b3835714ca06d42e6844909a216742cd80fb11ba012c16480bf0d4610ec12d87f5152628543fb861904ca1f9c32b40fb8dda1bac42d803b0ae6158c1b383570e0a010402c80570e32014c447843304a6266c5498a15010e1864572403f807e0d74192856906d208340bb80550dda1bac42d800a807f0d74192856906d208340bb805503ea1bb437586ef156600ec370856306ae3d5c46e81a30592009c01180210336266c01f8a650892) (ReplayFast.packedGroup 6 0x28c3d78bd917020adc49547af91ba0e9c1b38357124e09540ea88050f5e216a4adc5730862158c38c860d06e616142f0843311ba3e1c1b3835712fe2faa47cc4310ae6158c38c860d06e616142f084331f0e16a437886ef0ade256c54f8a8909823ab44af8bd917fa23e24afc6ef0de200ec46e836706ae249c75c825492b715cc21885630e3218341b985850bc210cc46e8f87074e1774377856f06ce0d5c4af83ad11f22a14260895b12ff3d6c493495b8dda1bbc54785dd18022f1c2f883871d6601c44ea48f992fe105c5728bc70f370084518460d88623e1c1d385dd0de21bbc37685730ade158c25c88490bc210cc3068a9f154a23e4542861518022fac2f7879a8c1b15cc2b184330c1a256a424c6ed0dd615a42b18f708f5f1a5c756479b8ac610c42b784b91f0e177438c86f10dde15cc2b4879b0822212453b8a6f0b0a26cc2f0895e8f37158c218856f09723e1c1d387190de21bbc2b9836d0b0a1784219860d11f22a1454f86150f5d18362ee860d0f362f443388bdc8f371bc4377879b0f5d3d3e01983a29d730adc34c8a34886310c41b78f891ccb3ae45ce4a018e320dbc77544318e320dbc78884311f0e177437886ef0dda15cc2b4836706ba2e5439c8e9908222e2411883ef139e29f42f88a7687eb1bbc37686eb0d020fd4341443186de1c641b383571f1210c42c285e11eb522062ee8f4e886310c401983a70e320e8c0f286ef0dda1bac2b78563056e12f44408e6488630dbc7c387191e2217745bf80a306de0d9c1ab843104aa3004500805b1cd910c638c86f10dd61784218863c9f131c6478844318e321bc4375836706ae10c42f082530c7d298e531877c9f0b00947c24f878b5600ec34588dd1765399673286ba9f0b07dc0274f838e323c445d94f818e323dfe01383a09efb06fc1184f7b83da073a7bcc2b702293dde0158e6a88ef103423b479d80221e727afc4130fe93b1658982b71d89177637586ed0bb61adc35c85dd0ad2158c5e685db06e63d7a7bac2a71ee70a441454f718d721adc5e6c2fb0a0d256e4ad8bcc97fb2ff41d68bd89edb05ec04b46f58dea0dea7b5c1e71d393da61b38357005a00cc12d4e7f83da39fa7b3c237002e073a7b2c02707451dbe019876e9ec7177c11480570425267e20e899e9ec3176c7ab4f5f8e323d5e2c785849ea30dbc02a89aa94170de43be4043808602e2493ca0b0de21bbc37589269403282c37785730ac610e42158a00941b185450649b580c226d27a3c7191e3a1bc4377836706c6082c1e185cc88570d9c1b1835d06ae10ac78549b585ee085a3dec8dd12fe26d43de4f43805628c2509c1f713e1282e30d86f10dde1bac505861514253cd627586b693e700441d6879c93e300940f0474f8de21bac3a7861b13e218544f945dd8b1e0dc42ee89ec9e67164c2c24f2585a21a9a790c05f00153c7601981e49e37095c12c803304ea078a56bcad515ae15da786c50308dd3bbe3c883909dcf0e9c2e84edd882e0f72591c41710f52c865918b2106d53b6e3638ed386f23cc21bfc3ef06fe0f7c23984eb08dd3b36239846c9d97166c2c24ec18a0611c275ec29d05193aa600a8bb69d430dcc3bc4e9b86e63d1274bc6fd0e8e050a749c31504e60daa746c5a107413a2e33e86bc9d0312e408b4e7f8036074252cc00f14fe2962150c2a10b1939ee35786889cf30f742f986209cc315e41d04caf8b3a0e825e9c3cd144d2efe25a8a29074611441d18471077e2bfa5dbc6f915761e9c51b4b8f88de11b42568afe96e7108454d4b4f8d7a1ae419d870496830fb41c2449f8756127c54843bb87760efc57f847108de12c42418576963b162c1db8386962f29fc1bf4b09890a11ba51bc3a7146d2c162758b03893611c257fc4f509f215da577c00d195d2b8e2ca8386958b121c2364ac1818201ea55dca7f06f52ace0b781568fef0bec3fb4ab18bc22902557c1fd03c12a9e74b83dc95470aa400d81d2953b0ee47944a9b87660e82549c4eb07c12a4600f8392951b0db42c58584950f04ac0274a819d060f7253fc785000529ee0fb81c294eb006420c8e8b07b929ce0c783b094cf0ba414642ed85da0bd41b54a6589d203ca531c3790d8d298619c819a94bf00741c94a5d853e272a51bca37074129661f784751d01295e24d84130749295612881e094a70adc1474a4b856e3d4a524c05506da002a520c36d1d8128f609580ee947716641c54a3986de1de251bc41307b9272e17d828c9337016c73c489f874e0fb41c348018dee398c1c947ff80321f4a3fbc05502da05723eec36f0fb91fbe1dc802700951f7601887788fa710641ca45d58baa1efa3e6c3731cf50aae37282aa8f9700744e547c7913e3cca3dec7191d791e7e46e899a8e3f133c38f44c98dca1322386c7190e191e0e1698f0c8d471b9c3514169834205a20b5c1a102d51b5637186d48daf1b8c36b40b7834a02da350c6e70d4102f60d280bc8253068c094412583460492093c1a3024d1b1e37286c68d871b9436147738f061dca3bac7c70f3d1c0e3ba87028e6b1dd439a472b8eea1caa399c7bd0e651ca63de87288f731fdc3dc47478fba1d1a3e4c7ef0fa51f0e40087cc8f831ffc3e5455d8f9215723dfc7c30ab91dfe3e0855c8efb1efc2ae434f8efe0d3a379c77d069d000e37980028e071c0c00146f78dee)))) (q (q (ReplayFast.packedGroup 6 0x27c31f82330c7a104c44085690ac60d9c1b1835d06ae028c28388dd16723c2c4d6819915a625fc76242678de21bb4391409f8b2e0b1c04f85c30ae615bc504888107e22e54163809f0b860fc42ee83b9175a099c37886ef174e2e8c5c48bb30c960fbc01d868b14ed0fc6163809f008a099c26883f0899b15f400543f180ae01fa163c8dd11022e542c482c687b31eac3a942c7910217742b985690b2a165c20884d111ba0f645e185dd17f630042b9856306ce0d5c21e82c7087209643a743d98b2e16541f88b6907b22f1a1f8c4cd0c960fc2266c5970b2a2d845e083d980220f621f8c5970ae622042b485dd0b2a104426888dd099a0fbc5c443d98ae622042b485dd0b2a10441f786ef0dda0fc434282911386026c04f81e70af61bac0dd87530ea21eac3e485b10c2a3cd41ec45b1899a08642fd43f191ba2eb42ca859709a211cc1f78573110215a42ee841107e21332268c3670bba0d744ea44cd86ce220437885730ac60d5c46e843d08720964390861b13ed0fc62b988810ad217742ca841107de026c2cb864b0c2a2d840088a811cd10ebe37786ed14fa17c44e742c78bba15cc2b183ad17aa3e0421e8438843b015c3b7409f938e087404f89c30c9613341f785890b2a2f0204fc9c30b6200e410e89c70c960fc442d86ef0dda027c1338a6914fa0e5c53886910b122ffa133c8810bba15cc2b483830821027e2d880391386087430b83f110b6220437786ed0ae6158c1338a8f142210e47b4809f0099099e2d888810bba1bb42b98569058e099c52842c79386271c10e864b0b62193442d838d09a20ebc3ba87fb0b2a22042ee86ed0ae615a420889b1058e1a8a10ec57311021bb437885b107e22a2c3778aad0072271c2ee85690b2a16242088a7910861a44550821d1cb20fbc3f58bc08b63271c4e185890b62192c46e8ba28b63162437586ed0af61adc275803b099a15cc44085690bba165420883f1138e165c37886ef06ce0d742d885f510861a2c4ea89e08b6300ec37886ef14ee26bc1ec87a30f0a1a2c5ff8bc916da16c446544cd91022fbc10ec9c3138e22042c48be70c9600ec2bd86f10dde1bb437586b70d7219c434c86970d162f8c51a821d153d0fc62ca89c31102177437886ed0ae615a420883f10136133430a8a7887e315cc2b489c307e2107442d89c70afa15bc2b183ef1d222b5a266c9c3138e15cc44085690bba104449f803b0b2e16241f8841d0c36104c42d87190de21bbc4d78a7713ee3da41d083a70bf213343458b6c899b15cc44085690bba104437886ef14ee00ec2b7856303da13344658ad716ee091c5c448cb80220dea266c2c70f121f242fd868b061606c450d867f14d6144426686c715fa1a822fcc573110215a42ee84110de21bbc53b803b0d162ffa1f9caf30efd0fc64e1861b0826216c4e3859711021c6437886ed15722d7446580391366185429c8f69137a0e841d383b917761bc43768573110215a42ee841114f20fc41f980110dde2ab416389d308e619fc1be8a1d0f1206c43e485f893a71bb437786f1155a00e43708a99099a1f143fd868b0d41232e2ca89c7138622042ee85730ad21044465893f8c2a24fa465c03b110215cc2b485dd0822271c37886ef13a617d44658a7693a7165c2ee836706ba274c4eac8dd0461274e01d86f10dde2784465c8810d162fba42dc8811386216c46e8b95082e289242dc59706ba0d9c2ee88dd046222042b985630866271c4e186f10dda15a442d89d71516192c2f988cb14d1216e2cb835d06ce177446e8231110215cc2b18433138e270c2b489d30bea1c8420883830b16216c5d149d38b2e0d741b385dd11ba08c444085730ac610cc4e389c30de215a44e9864b0bde1c84465c8cb08210876234821c938f177446e8ba693871774600888117d61bc437786ed0ae615a41b3835d0b2a165c5e3841107de026c602868b14fa29dc46e85f10462273a4dfc3ed010526ce01c86f10dda283450149a9807617bc01c488191022374732474382f600540a38743021125fe00a8ec892eb01641f4495f80ca08524adc065042d24ae02c83ff07cd23e6118807a910315ec4e146fb8ae615a42ee841107da0f743d187cf1102192c2fd85950df522062b985690bba104444088cb8b162e8a440c5730ad2177420883ed0e321bc43778ba304de173451283a710090fde1c0838307ed1bee2b9856308721e7c7c085dd0dde1bb42b486fb0c8a104237dc36706ae09642b98563087226fc10c8bad0e4217d437d4805883200643d7ced107b91e7e3cf87af0e7222023d7c5dd0f3e10c42d486ef0dda15cc2b78bc307a61ebc7528681160e11cc007837d0f1a268474c86ef0dda1a0c1488ea50bba1c642b7836316ca06ec0f381ed16fe00940f1804f056e04d23d7c6ef0dda15bc2b48681119612623cfc60d11ba10c42d485dd0de21bbc37685730ade15a41b3835d0f3e1ebc2088b8907a60fbc5268a4f138e16b4118897513511ebe46e87391cc91e7e2d486ef0dda15cc2b785630f5e0f4c39c8681070212e43cf88050be217cc53848058de21bb43cf8aa10bea29b23d7c60d11ba10c43d7836d0e722e743388f828f5f17742b9856908222e241f786f10dda29342f88a508c1b23745ca443192b615cc21885630e3218341b985850bc210cc7c388f9093611c435a8503051e) (q (ReplayFast.packedGroup 6 0x7160e28315038d1bbe01983a48ddb113c21c46eb804a07fc0ef46e18b4a3c72369c4ff08e11b4610b831104251b1610089f08d371364137468d883a0f82175c2eb04291956109832f0ca70b343124651842e1894109464f8672044c2a4819a8c9b0f8438880968c8b17ac4af462584f60c4405145f1805617c2306c1ad03560094306461b834e06ac7bc460f834e06a417b81568c1b07dc02445ff835a069c2f845f9835206ac78145f1848e02aa2f7c5a5074117762bf85790c1e182422c866c8b871644244838b1e5211b423783cb0a7a09ba2dec549032916e608483950e6a1e622d9c57b0afe009c1dc87491e520e8c1d0840b089e16c626b85778a8a05322b9c4ff07d115be1f783dc8ad3014c05f843d00fa158e18d81768ab7136c35345578bc214562cd89e6895315542ac855b06463b6a222c10d026910c605980af0a92044c19c805b032d10ae274813487ef17fc312866a87eb19bc33585bd0bc2279a0a8c54902a10eee2c0857d0b9d0ebe27f846e873b166c32d864087371484292846e86d71474291846e86cf176c7874037806e3a4a1b1c03707750d7601b8bbe86af00dc5c742ed806e2bfa155c03705d909be01b865484cf00dc79341f9806e3cda0ebc0370f0505ae01b8f3a829b00dc2bb40a3806e0daa04fc69b0c4500de01b85e706e2027c4f6409b80320e4201dc3ed08260f9a01cc0110fd20df201bc1d706de00dc005805303ae027c500803900761f740eb403b86ce05342ee835d0fbe15a40eb8719007215cc2b184391452141c1b38357029a096404d803b073618341338b39169213cc0b589268077028c01d81d70ae615a42ee8411006e027c38c8563087212a41d040398072053458940398c1a026c0fc83ef07da075c1b7809f0e3228042c28749178e39c401c426b865a1b5a01cc6130072075c1b7809f0e3215cc2b1836706ae10e44938f1104b107e674c85730ad217740fc841103ae00dc38c826f074200dc2b9856304d509be2b985690bba07e41fb841084d728c4051843883f300e404d85dd0de21bbc1b3835d14ee0ebc0a6823082d314ec1968780807300e40b441ef91ce03f4449416b8d162fe20a6c1d706de170a01cc0a300710486470894b027a2522051c5f903ad00e601c80a30d163012051c1d7006e1c642b980530ac610e41d2836706ae015c12c8055013e1bbc37686eb01461a043418121029a1aec74c82871e8d05362b48563024711a4283412186ce0d5c12c85730ac610e401b860d013e1c6437886ef0b9e07845be8acd0856267a07dc0bf0095039e2f482fd042900ee01b85dd0ae615a45188410807303dc07d85730ad2177404d839b082200ec01c85f103ae0dbc01b809f0dd615bc1b181350772033c79480e702420c3428c812302d504862ab890281f703ec090809b07360534038816983ae0dbc01b800a829b026c01d80390be21bac481830d0a3205a4091c709101a1b1a07dc5730ad2177404d839b08220dd401d80390be2027c37786ed0dd601e403a88b710f203ec32289c88243026c1cd81d706de00dc32981370ae615a42ee809b073610441ba80390c1a1bac2b181230fe6141c09084f3127a235c16484d50555048e2b985690bba026c1cd84110ce21ce4090c1d70ae615a42ee809b07361044137803b013e2fc4500864b17e9026e0eb809f0bba1bac2b785690ac60d8c1ae8357180619c45008bf3073a3a940fc80a3168a05dc5bf85b1164e065c09a85ef01361a2c347814d07ea0a1c4b1898c81371774601867117e6027c0eb8a01073a028c5bf85b1164e158c1ab81970ade0d8c7528135168a2c1c74c8b650e722f0c00886ef0dda1a0423981f9052215a41ae81770e320dbc7888367046215cc2088c01157a1b8404d86d10da61c3c5fd843106fa1e1c3c687c30e5626842d985b901c2038c0de864f0ca207bc091830902ca1e0204dc6ef0dd61b8401d8039013626644f2894111b6111428a830d02fe05f4135812302421e022f7c6ef0dd61a5c346899901fa236a2d8c1d70e320adc3e6439d8dda1bac28182fb0d750e6e4d4809a84cf1bc43768267139a277c2f789dc84cf086437886ed1556099a0fcc09f1ccd075e1cd81d70396237404f85730ac610d42d881f9144a1ef4569439b83ae028c02d803700163a6c2c1884883af075c0fcc09f0c99075e46e836706c60d741ab88071e1500de306809f0bba1c6437886ef06ce0d8c1ae8357000a0e6c01388dd0f3e28945d38f0b174600ac2e781f9006e2b4c0eb823108321d8c5d686fb00fd0e6e306809f0bba1c6437886ef0dd615cc2b487210b9e17343918031005a09bc1cd839d006e1c3420886430c362ba46018c05108608dc20e89f48c370d8c1ab81cb05761bc437586430ac6066c42586c510262cac57282a90c3621f2391c09f0de21c6437787210b9a0e9c2e781e711ba2894391802916262ecc3a7c4ab05520b0a391ca2511ba1bbc3788719013e1c842e781cb0ae6158c21a870d15a61d8c3de4721813e009c326c8dd0f3e2e8a30dc14d0dde107443f8691176630142f28a328bf3027c50045c3813e3e222d8c5e114651346523813912750fc615d828e813f237404f42c78afa26aa04fc2c700aa13342bd86f10dd61c6404f863f0c7a22042b985631e92029c21a42c78dd61bb42bd86b905be1adc27586f10e32) (ReplayFast.packedGroup 6 0x5fc09088450356231c0d481ad1106069c4b6826d02720b1416089a71432171c1348a430712113429d81ab118e06a448f81a712da067433b8675147e134428984cf14c505fe0908845034e25b40d4857506ca1ba437186e514860e2426886a90cd619bc31389e682730484180826d027206ac46381a9123e069c4b6819d069e3cc44e2837902fe269c38f81d9147d05fe090830104da04e40d688830b8e05fc2268a42860321140d3896d03520cb418e426d8352048448f81a712da0c1c1868a190cea13420bfc1ab118e06a448f81a712da06741a78f31138a0de40ec8a3f0a26133c06a878102fe04920ecc67309a214643634139835a220c1368271134e171c5214121835a069c0ce889903b204e41818877024215642aa84cf09a613544c3897713220fdc1908493144609b413889470602263a249c1a7058219dc4aa4321834e203c339832087ef069c42081a906460c7613483888243069c0ec8139035a21dc4208303113206a4090894704da0b1418e838907ee263c22682690e9a2642221c34f007e02f21fbc1ad034e21dc0ce857506ca19ac315812912fa02c44a884430e760c7c55a86f2863b226416281ad034e04e443b826d060606742ba83650dc60c8c511834f102e00fc05e8551089a1b5c4c786130cd504860d381d90272226409082c9058226444aa81a70272210413486750d7509a62b8856506c20d54131c4930d4d04860ec8139034e21040d48121063e0c74191895112ba0e240ea826904c618c435e426386ca0d5413142698aca0d54354897113621b7a131c255047317a435e41298aea0d94316866a8243076409c81ad034e21dc0d4857506ca04a4134826304e204844a8898f07ee19ac31686be8253076409c81a70252255444c819d04720c0c3b487711446203c2e4867d0b9e261a094c19d03b204e411c83030ed21dc444c80d30251173e06a81288b9307641818139034e26a4190c6c713250c062ba83650b9219ba156c44b017908e60d386e90dce263c2e3899083b322640d681a7033a06a40d588f110e20c84156893b03b219d4339890f01e224c417f82c101ae133c55b830111fa171c49b827104710c061368239909204a20ecc1a9055a24ec0d388f1064206b44388839113215d41b28939059213542e7866f126e09c422689af0d5208e418082ff1202243c33d858503b223f43a6c5ad0d461fe4347c70b017907661b0835b06ca06fc118820b00ae076410b4239835206b4438844d04e2135416486e7033a288c3bb834f0ffa1d343b6803f0d461f242d68239035206b443881a711e2060c05d42398aca0d5436f8613035223f40d6887104e2069c478883906c21a3c48989b112161f74043823901ee072c15d49b186c20d9431b81d51db2082a4d7c1a906ca15d444c8939059213542e7866f126e1afc2f485e1135b2eac5d0864b1749173e0d489390dce0d6c0d388f1064206b44388839033a15d41b285a90aae1624351866b0ffa24dc1388a2306020bfc480890f12e21afc2bf85e91efa173a4b8c56506aa124a156c6c10d761b042b283550dbe178435e410b82160ab2350c19d0d41248e0d681a710e609c44b748a5834e06a44b8813b124522560d381a90356225409d88a48d431f143fd86a0935304e428c89929133069c0d481ab115e04e444c45c78aea0d942e3866e8de702ec38586f2933f06b40d4835b06ca08c402b807c9333257c00f8799072123e61b2835b035206b447c433f867e18dc36f45638a42158a4c6c2e7051925fe12381e08927155c36f4113822615240cb448d891a124c0a649639e961a6c746495f803e1c0a326c41d046e19324a5c3a308a20e924a4c3e9089e0faa4a0c5db0d9a1af2314c62908a619b249fc3b91ec91c463d683e0830f14740c384570e2124f628084708ca70a34165828e8b1b0cbc0e486530b1916c6227836b08e216c4237492788f6289a0c3c36d030d240e2ba856b08222372473c5710aca069c0d58e8091bb06b40d4807c91b70a742c648d78a0a2cea45bc1ad034e0d941aa80b1015a00ac12a4893834e06ac45580ff12f5220601480ac90ff06b40d38e5c90fb06b40d3802d084e02b2425c0270ae206b42ba81ab07a6212c0284879874e012a3a5c1a703561d2a42dc361035a0d940d580490096170410546f580221bd2425c36106ca009410548498ee21da2421c30d0d8d204e10c8082900f104c056412385a60b2c0f140b38a3614f409140b18162001405947f385ce028a3f5c3c31efd1fa62c38eca8fcf006420c887a8fbf107c75544c3800e00241408275015d0c9e138844d0c21049e16484d5024e0c9c05d44bf8986157c25f47dd810e0ca40c647cd86da0dbc2b0855f07a51f2616486a08a9f153c0cd47bd8f920a3c77e8333033212cc3de47c98672193c0cc87bd8a8611c23cfc3ff0fcd1e0e2bf877583ca078c145828f066209d4169829901451dbe26f84d707451d8e1f7871c8ea30cec2a386de8e73017c21383e68c83178432047358056168c52a472b8b3e174215cc02f05720792391c3410a9e0662390c7d90fa11c662f58337065e256a31ec63d0c8e09e433747118a7a053426c84d7030d1a6e29e869a8e1f08cc109470d8bca084a384c4d709811bee2a481988bdf00cc2f7445b88b619b20e2c1f70389094601585a304a20792378c5230299))) (q (q (ReplayFast.packedGroup 6 0x29e05c80a7035206b440940b9834e06a40ad803f035a02e476f8b30817308e40d780a7034e06a40ad803f168602e40d681ab0d8217f42f486bf0faa1f5c3aa89a101e22cec008837b1d3a0e9c092c1e700a103c62f48565133e290419f8210814f069c0d4815b007e2d0c05380b9035a15d42b5841100ae0db403d82190b2a17a435f8f110472085c36786370d8225c41198b470bfa2cfc3e8864b0fb2187a06bc00d15d9029e0d381a902b600fc25080650bd60fa406b8b43168e0fb432282190bd6256c119841306e215942ba80a71666091c21d85a50b0a162459f864b1e561c842fd40a786ca17ac4ad864506aa072c12d80a7044a03c2090c671169503c60e5837110b5035e2f5806507d20fb4322821912b612841b881a70352056c01f8639084a092459e8b330b0a165c2ca858916622cec59f81ed13e502ee02c807a817306b40d483ed0106022e76f899e81130a740e4403f807e04940908089027e04f401f80d70352069c05d88f3011606a40d3882b0bc202e4286850911ee19e447640b9817206a40d681a710d6113413886e9033a1a3c3df408b835206b40d3886b089a09c40d588910ae20d842cd85a10b4618dc31a86a711c602c447588f501162b9c56c8adf159616ac2d6874f024d00fe2b283550dbe00fc2bf86be817306a40d3882b0356224426a826911e900fe06b81a90242022409f81ad034e04f443580bb11e6113413886e9105606ac448819d007e23dc28683050d8e20343e284cf09aa23b447a867704d223941c482c1095100fe06b81a90242022409f81ad034e04f443580bb11e61134374882b035622440ce803f0cea19f433d88f511da3c4416484d50a121dfc57986a30b5226b201fc0d703520484044813f035a069c09e886b017623cc13886e9035622440ce836506aa239417f82c1030a0e2435f83230bd20d3c511803f102e1b5c30b88e304b2021405c40d7824206a40d3856506aa14c41c486df03520484044813d027e069c29788eb0a620e24415863501ae0c1417f88f711ca19ec77540d78112048409f813d034e06a429883890a5e23ac31d88e3063e06ac448882b04d223d416481ad10d602ec479844d04e21ba40ce8442817702240d38121027e04f40d4882b0aea0d940bf4089835a069c2ba8365011220f443980bb089a112c4b783f512c902ee0d38089024222540d488e90176229426a81290a1e067406b83890a621f143fd868b0f91035e0948121112a02ec45284d5034e06a404488e90a1e067406b87c50ff60b242ba836501e219bc2d486a281e3069c04481290242225405d88a509aa06a4474850f033a035c2ae81ad10e6248c0b380bc81af048405d88a5034e022441e852d09e214bc4b5896701ae25bc07881850c5e18d409d81a7072e10944b285ab17c904ee2b8856509721af433c846e81e315941aa86df0112069c41e855681af15d41b2862b0cd502ee09481a7011220f409081a901e2035c05d8531063904a60d38089107a06a42ba83650dd21b8c4b7838912e219ba06bc1a7011206a441e8121112a15c41b084d312ca09a41c486a701ae248c0d3896f01e206b4439836506aa06ac2d485cb128a0b1405e871b007e1d943f681f30c22072c30986170c2a25344b3825b014e012206bc57506ca035a078c1a7035a21cc2ba8365089a112c4b7896501af171433740bb8242069c0d4808911d2143c0ce87c50aba203439f8121034e06a404488e90a1e22540d381a911d2210c4b986730cea25a44a982c10b9d02260908895035a069c0ce81a9035604ec299886d01120e2437180bb124211340c186bf0bce04a445286730cea247448680f10a12133c06b877d16021edc2798478825315ac04486bf0bce15ec2bf81ad0352048409d886d0176248422681a707121b8c29988950aea0b2426a826304d616ac48b81d90352048409d80bb1242069c04483890d1604a2135c19d17ca1a8c27783f284c71a740d681a910da2484226819d0aea15ac2d485cd0d461fec3e281d98a16142448c8e7d1239060e04486ba824b178435f40bb834e06a40448389024a06b40908533112a15d41b281ab0cd619bc30985a90dae205457980bb114a171c2e2805081770b2426a86a2811306a4090813b106215d41b2808902fe2482044c1a9024204ec41885710aca0d841aa8089030a02ec13188a4817706b40d4813b10da2414043844d04e21ba42998895033a135405d81a9106215c40d681a70aea143428484ed124a24742ab86a90306168431a80b115be2b6c2d5848707a6245a0c2c56506aa1b7a044c1210aca0d5404486de8253048444a84d5059206b40d4813b10da113437485330d4102260d681a9027621b44188533112a18c431b863b123602240c1812904d22292094c4d50251060e0d488310a1a14244928679123904a60d681a910da113413886e9033a02ee2ae8167017504960d681a9024204ec4368831112a069c1a1832d030205f41948389120a04a41348921114a11340934121824221142ba8365024a290c0bfc66b0aae19ba09cc53b04d504960d58121118e04e452284d5059205fc0d4891f035a220c0d3896d033a09c42268183024a058c36541838356231c0d68883034e25b40c0817d024d04960c1844d04e21e041a78165007e271405c817b0249060e138818503060d3c01f80b88273) (ReplayFast.packedGroup 6 0x1a6c23749258a7e0532378cf29070e135c378492387fe0e1a490cdf1046e36ea48fc59d13cd0296052815e923b167470a45cf89ae173a0adc1a502b50d76018835c8113163c04441c5804a07121cbc5e7072d02ee02c80ba830f061c51d491b8dca3d7248cc3731e21185e2d186168c1f015c30744418bd2265a0c2c441030903ee01080fa8daf018c36b44d38b3a134a30dc02f0c35245e05f80210099244e0b68156921f0dbc748442580b21092486c2490b460782485c5db0b1e0b02482c55f0a0d12a636686b6871300ac1c484a88b1b167c100858c92030dbc4d5465580ba0852254c05d0ca9109e02f8427005a12a247ec371134923de3668f1691eb005c61048f38c0e189c35b48a5803e398c3ac8391114a073a36bc5e70dad23b61d681ed058503760d081a301b919ae2e982830cd523ae15388728f9313cc20b87c891d31b3430348e589e60f82471ceaf185d0226116808891971b344a086b90bba0d4c38248c78cb61742452c1e71dcd22661a086de912b0a0410548898dfe3aba436c6cd10da2502441c6cd0d1121f6792868690ef1b7c35b48438f1a1eb44214873802a05ec39cc7390df912a61d084a90749051e00a817b028e1bf239cc7310211071630681c489530c8421384a90e7121c6112877a8f4317a44f341c5838a284c0fb87a103c6071c13983370246028a421c3ef108521b635b885b866a1b7a424c6890d02211616b855a8bc7156c34344258bc61092421ca3706f521063388d16907b13cc1f78e84907307b400b87fc812f08dc04b4831846e3caa2ffc4090bfd15be2b78e831cd11dfe2c7877e902b163c2c48c848ff7163c3fd47fd8dfe3d9a211c42f08460532276c4ed1d391fee2c48e408ff319c46a047f58ce234e23f9c67b0d711fb620e871c8b5f1e1446587cf1d4e16ba3f5c0bf00f91fa63388c168fbf19c466041478e8e051a3eec0150e051f5e2b3856d082215a23eac4f31d291c4620c869d0e211f463388d108f93285431747c18832287a350c5950d411efe20c87128e77163c39d46798b2e19e23d8c5970b1234ca3a6c5970e991e762c7879c81b706840d180da8f23163c3c8473b8b2e1cea3cec5891a451e462c48de68eff162470847778b1e162472947718b12163c726476d8f5a3b723b4c3ad15751d362c48daa8e9716246b1473f8b2e1654695473b8b1236d2374c17b0dd11c862cb858f1b611c7e2a681968e3716242c78d728e1f0fb458b47079d8e0242379c00d198d1bbe20f82370e251ba625581088dcf00440078ca08daf14141f546cf801e32b2365c00d19911b061d687990f1a0e4401d826a8d53107c43d46a380323b52350c5890b1e38ca34ec0190e051a3e05f807a8cf31624673467588ea2c5a31ec57b0af218f2070c11f01c119ce0f68eb08cab15ec2bc8247141e0fdc32a82be8c83012c2fdc049074e079c3ce45af8bf616bc74e463f891e0f2c1c2463b89e63aea175c2eb0099185630a80488c6f0eb400e8eee8c6b19c4712463184ee028a317c4a5003a0e52316c4f30f62119a30fc01d0f22187a315cc6d0be719c463945b7875a3a9c3c287c11d3a09ac2f985b68c3f129452f4619855e079230bc24903c9185609a84e70099184603d807f0a4e05da307c221042917fe207814c8bfb0fbc5db45f184fe0a1403f45d58af60bbc1478337042d173e00284dd09b203bc033804a8b8b0eb42e245c9835206b403d4169833e05a22e3c337006d171600e88008b73053c2d545b1865e028a2d6c32f0b59164e2bc85928b5b0cc437045ab862605da2c9c4ad0ede11b22bbc3eb129215da2c6c02503c515ce012855983fe078a2aac543032915460128ea08a9f0b3c09a433d867a066a299c1ab035203b21dfc4ad077e0c0a113c057044d14c6117822b014514be12481e0884b10941f5896307cd14b615b828a8a1f0be450b450d8a36148c1f4450b875a2a42284c4af08d913c617c828c89db0864387439789fe0e5c2d883ea89ab146c0a644d3804e0f0c1d144d189e63a8a267c2f7051913264a1837c84db07b41d68038844f089c13644a98d360faa249c16104320202225c3ed074e2aea0b4c6e302d1056e374815a888b0cbc3f94443803a16e21aec59d06b910ae2d08640830f0db40c342698b2e1632132c44f04d10616132818487f300643ef43f7805625fa1fac595092e3ca21e4c3c9124d0e762ec839c87e70b3c22243978bce15ca1c4c05d0bfd0d3e02e85f0839f007c0e74343804e1c1a19fc51909910b262f582c882270ce4089432380621d2a190c05f10f90c7e2d286ee863b16743f543078b263b8a182c3410a9d0c0e2d28f4e8603018430740e780c2039a16ec2dd08550bfe2f5895a85d70b6409a42c980ca0fa2160c36f1e3109b62f482ea84d70eb4465426988a22b8a131c41f046e1fd211cc5a3005e09040f24151800a04ac48a815102290816255839283e708dc75786230fb61d6a0ecc27304a5061630c8610830715fc2bc83f9070e11441f3417f8aca0d542cd86de82b711342ea8a2a827f17647ab413d8466084209dc59b151900fe4a0803e825306b40d3897d1112021c4fe41278bb2196c2cd863e81e317643f440a78aea15ac1b8836d082100fe0d381a902b600fc0538b36817706a40d6818b0ae215d40d5887d004203ec024820507a502e60d681a90175)) (q (ReplayFast.packedGroup 6 0x5ec0d3889312b10c160d681a900fa0db42ed85910b0a001423b83610aea0d940d583cd0092082c2d1866d0d9a01d2094c1ad034e1cf4094429b882e107456c425b8356012c2e08048832b08941b2835b0462237400280090bb6163c2b88361035a15d41b281ab009601242e08195041508961b2835b046201c42068b86832b0b041e9407180e206542f5806506e2089412d829b09410b8e00b801516190a6e1ba85650aea002c170884b004e145421d425b80e20654032837104320fb412d800b002600440d681ab1576000c1d38ea71ed6014212dc29b00e206542f5837104b6161214dc37500e208940ca806506e2002c2c4884a84b70dd40388225032a01941f1887f1592096c5a6837116d6002c011884b004e2c2c2cd8b59055212ac1318b6684b701c40ca806506e21f9210fc1ad034e22020cac07106ea061e2ba856b0452104205dc371043d01c61ba83ed00e2096c1168903014e179c05d818706ea13fc4814187801617e41b0835b06ca0d5457c800f053502ee2fc8375045a240c05d856b06ea0fac0c3857109320fac2b285750016009c21d857106c206542ab86a6830f3acc0058027030d0a6e009836106b60d941aa8b990cea2be212dc25b06b60d9411884051725096e1ba821907da15d42b583d5082208b411486010c061814038825b16a60b8c003829a85fb13ac16f803e85c700442b883610b0a167c353800b00261cdc58b425b87da15d42b5837507aa1044116822904b50b6674f83dc84b72d4c1ba82190aca15d41aa825b0536009c010884b03b210d41ce82c9971a0d840d3835b06ca0d540d58bab1e162b44588841d046e29d445c80fd129d0a6e0d681ab0c81096e0d681ab00461902113c48f092a053210fc0211e4107c616c83248387151425e41b383b60a2a0d8c4970b2a1a1a0cec3a70ba5066e29285aa832b0a742cb86868327050c09a418788e211bc26b8545098105de29e846e82e71a9c2ad84e108d905760f1827503c905562ed8b4e829f07ec11f89f0829700cc12081e1050610aa0a4c6df0e0a151c238414389ba138c2364113877a0132087c4d91cad03be19c811b0329039e0cb81990052046a06fc023022902760a48198811f09d402440758af215fc3034073866e18c201ac03500ae03bc0d181a1034a01cc42e80bf00ea06840d180ef00e620840478339006a02744f5819a813b150c17e815c80eb06840d181a501de01cc42e8821011e02fc0a14073811e01cc08980df067203bc0d180bf00ea06640a185430a9a0dc41b98823104e20a441283d708ca2f7a039c0df011e0ce401a814b021e027413b8073042a160c2f287e504b5037e01a80ef011e0ce406f80e70346069440c800a81cf008c01080e70325037e047833901de00d40d1819d034a0c6c11080df0146008c01082d1029e219a06fc049059a037a0a7c339068e0d142a981a3034a193c0c9830510ca04dc0a5886910c21a4417186d50ee6205a0a1c3391d66064a047c143029e17b40d180ef0342067c4488313034a217c01a834d06960d1c0ce82a7017e03240398f6302d616c444e8233059a2284183821f11361dac0d88765158e07c400b81d31dea023a0a7c1a301de06840cf889102860c4c0d2885f006a06740a785290d620bf44578177019201d40398871069205ac2d882c9113a0b34450889b03622cbc5ad84f316bd053e0d180ef033e050c45981a30342067c4488313034a217c0ce80c900ea01cc0b585b11152227416688a1038617d444d81b116c5050e0d1819f01de00d40d08891034a217c2f480730429043e039820e81df03bc01a40dd9d6a0372077c19d059e089a06fc31b014609ec06f4035806a03ae06d8b9681bf09f402440db8ce22eba033c48b01dd00d615380db01be043c14d8b51166a0dcc0d181a1034a067c7378acf0f7a019c448886b01d204ac020803508da2c3c46f800b093621cc03481b311c1019e1b98e6f159e0a6c5a881a3033a06940cf80eb01ca05cc236846f10be126c29e80cb00ea019c0a6860f0c7e21cc0088b84821f037c59a80db06e60a9c14682df021e11b423780f3093613ac0958e6f161e1d0c567410f8916036a06fc0db06e6037c146814f0691037e14f80db95ea0a9c0aa829101b61c9439680df06e6068c0cf89eb1d422c3c009810281bf2bd40aa829101b61c9c3a281a30342067c59a814309d611c42378113021e224418b894281b7068c0d0819d01b6037c007800d08e62e145a8846d030e11ba0aac1a1033e0a3416f89cb166a05043a08eb502aa0e6c2d5415593960dcc0aa8e6f0f79055657a81a3034206940cf889110d6043c020846d08e60374007800d170a3ce45a84153890611ba0a7c1a1034a067c0aa814f02a6002c076803510d5183e7598b0e8b630b2c2d845c78b02001c3ba4441859611042e38eec844f17a417c8057044e183c4a28eec85731b342ed89410d72150428d8506849f093c15c49498b12122c237846d0a7a24c426049478bd21afa4a2c337014515de28685768c8f0abc0178647051519be1478ef10519191e15882d50229190e32386430b3619ba38fc15706720a3a057c0ab0e3e02ba4a1c52502ed24ee01782b703bd24e617b8061041d09a614e828b04d20a3249bc46d0b2a1a6a2bbc4d70aed1a6e34d8f2892632994343492785960b44341469b8716) (ReplayFast.packedGroup 6 0x6a40c4808285fb022c00a86fd0e8e0bf2294c05907350bf60bd814105fa0492292c5bb0d4d14562c788f68107237402b808285c705ec56a42298bb23be2092c01502f63a5a045c515024a0fb40d681a90a4a0b8c04585150a4a08a4171c2e30249149609283ed010706b40d48082839f079c11981ce8a2b04941f681ad03520622280c2490e1904960538125163606b40d4818b00b22c541cdc50111b90496053812516210d6e2ba856b0b0a29042c78410838f00242e4417f80a61722092c0a708562b0c0928b1908320f743d684f1053a0a7c5858aeb001a1a72092c12509d60be401f412586de10ac0538ac3024a2c941b0835b06ca0d541ef87a50f461f640e385e91e220b040bf859d0b422c3459088311651071e0538b2507aa0d840d681a906b615d42b5836506aa16242cb859516422c2c58a8411102616ba0bfc0a70832107458c85a116510496053858f08562b0c09283dd0832107458c8b2906de16847884125814e071c585817f162a0044366858f035a06ac3d18ea70f0a27041bd8473074e1a241488125037505fe36685df14820e6c28a817f0ecd14561b282290bb90e6e2ef80a71482071c585842b15860f542b8856506c20d6c2ba836506aa0e6c2d185a116422cb435382bb161a082c58c843503da106453a89a30d2a26da25ec1a7035212f2280c0710b9107260d481ad031616640e48edf016112f6280806302b112562f4891e891f029c59d8ad5028e2c5212dc1ad04b5120e0d681ab079a012a23bc36f123d10ae0d681a7069e0d841aa80a70576106e17c828e82cb0a7c299416382ca058c3c041c7835a06a476f40a7838e06b40d4805700fa172411480a71d650f6e245846c87af104c445439b8bca04ea1a3c69d0f310c8e72d801f0ec1073e00f86ff039d0a6e20e88e4838f0c6c5c983d700a60a6c0d3803f0356001408a82870a66045c24d861b07360d841ad836506aa071c5a68b8315e22b2c00687e716f20c8c1a343459592003455f41c787ae069c0d58005022a0a9c08b849b068a0c8c0e38b8c87af0c6c05885c8873b0dcc759439b863602c414d803f034e06ac06f82871e250d362cd8eea868f19c45bd432586e2216214dc29b06370dc434f429b8aca069c0d4856b05360c1628380551e990b265f0867117d90a6e5c98323016213ac0d381ab171a0b2414d8ad085c706b40d489be85930d541b0835b0c360d947858323171a069c0d58029022a0a9c08b849b00a600a40d681a707620d1c056429b8f82126c08b80050b9109660078702845b00440dd422587da3a12041c0b10105087e20c87ff1d120f6a0ecc4170f5d070635a89e6837f079c1d382c28163089430680b0825312942558bf6810f15942ba8435035a069c1b2835504b208c44bd8887010e27ea068c8c1117e1a4446240b182522e3409481c1000a02c40d581ad0092239c02583a703ce034458f8b7b0e9e2fda068c225038206ac00281ad009202c409481bf11ce2dc458884a513de0342058c0b1038204a418d82a703b2014c56541d986c200140d3835503560aec08b81d900a62b620ecc49b038f06b40d5804901a306b40d581e710f20b0a058c2251d7a070411285f9038e02c409485650aea021421a857f06ca0d540ec822d0c8600140d581a701a204542b8859b06c21a9c14386ab0835034609485650aea10d41aa81d9038e08942fc80b10afe15c41b284c10cde11c4359822d0c8502c60e08129000a02c4068821f16e1034605882e301a108c61188bcb05362f5a118c419083e2fa2068c36506aa09542b285750866069c0d481ab17262eac5c68b1115ee106411889071172253c06880fd10f5087e0d381ab022a045c153849b1756098c5c640b1835a069c2b2857508660d941aa825501622b420e3c2251dfe087c2f081c706c20d540e080050356069c08b82ba838f06b40e0800506ca0d5412a85650aea04a421984310936087c1128ebd17260a9c2bd8287038e079c5688b71002e07443af87970ffe2e3210fc2250382002476c41c1825215c42b281ad034e06ac0e082c9060a00a41d8821f0c6618e408b834d09710c165b88129171a0b24010801f05922e4c0e08225035a069c0d480ab015a18e4319832502b217e4182836d06e62c4459b8af7170e2e6400784a508ea18b2192c5650ad60c941a68506864b069c0d48157064a0d361b98304868f08cc7af42c9825215942ba843506aa07641b081ad034e06a41ad836503562e4c7858b8d15a21064164887510c601f41f6880514ea0f741d3849b01fa1e94588875902320a9c0928eb08593069c0d587c70832007c0d681a9035601f41f6880514ea0f741d387a50eb2012c028802303ce2c4407f81d08383089411685650aea04a421988b7035a06a4481807d06da0fb4005836506aa09542b2857508662e4c01182c8825304a4112834703822eac1a5c36f1e110d1e46d822486373bfc11241298636014c0944345976219c45cc412982522b4218dc129004e0d941aa861304aa06b40d380ab15a10c161128f330b0a16644814129860a15942ba8613010a10e41b2835504aa00c4191831b051a0c9409482fb17262e642798b36864b15942b58bcc863708940d681ab037e0122182c355044a0d8415d8efe84630d841ad836506aa0c6a112c35b06ca08c4112830503290c6e11b8f0a860f))))) (q (q (q (ReplayFast.packedGroup 6 0x16ae0298ac0869f0aa41a7459986e60d322bbcc770ce231e22b8c2010ae115d638386f68a47014c0c7852301460534559452380a6090c06083b0874b11b41d2894b0a7e146c3b780d884630c3c11842ab8a8a0aaa26bc58b09a62f4c3a4831d09ae148c2a2832101b10fa602c81c8870319c470c41ad8bce06b41c084fb07d115c6012836d079a1274026806b0fc915ae11f81de8acb064c271854f1e7d154e17c82ff851a0bfc147450988fe142229cc2d10b7e28ba17fc2cb05fe191438c80368a670a1c5a7453180462a1a25ec023025612f2294c7010375135603281c8897b013c024845d07a512ee24d84b99d9a0df224cc3ef10090dee0f6822c807700ec1bd448f896a123a058c0b108e1123e2388031016112362bd82870fe5120e15b86e088d70a343298036865301847a9825b099d063614182cd014504460888a60830b061404683290319116e17986bf06760a3a222c0270e920ee47304327865e062a021c043064d110600380090f750b6e2be85810ba2173413a82db014510d629c843f0f8910ae0d0851914160cfa212c6a501b1108e291845701b110866fc8dfb0c9637f21f1c1e502ba048c14783d7861e0cc405142e38b3e00bc15b858903520b8c2c24267890e099a1e2c59b0b0e231a0c6c7e303190e6e23486888733152425c4397884203620ccc011110a06f2077c0ef03310e0e0088e6886d709ec30441038036040a1b2c5670d4d0d8e24482c886c3169418f894b0a7e03621aec0091e110d6e00b8aa302f63bda1abc2870a2d0d562a1854908e10d3e00d81d30eba04221a2c12b022d07fe0fd81ff01450c8622783c5070d0c1e1b98366860b0f0c013804c8603318c17ec67118d50b26164846c85db0a3c14585ad04d30c3c051403f807e09a2171c03f0b8d0b2601f869a80e700fc03942ab807e1bc2113c03f044d09be01f857684cf00fc49b425b807e1102118c03f0b61076e01f85fe83af00fc21141c9807e0e5a0e3c03f084906e601f8530835b00fc24641ab807e11120d4c03f0f05069e01f85c2832b00fc328418b807e18920c4c03f0b6500de01f8036830f00fc1b1417f807e0d720b2c03f06ad056601f82ec829b00fc1554129807e09ba090c03f04cd03e601f81d681b300fc0a640a3807e028a06bc3ad01ae00041be8e8307c1035e1d68a15072102c601f8579074a14fc4a5846d0b26135203dc27f08b5019e01f83b9096a0e7c1d1857901ae3ca42eb836b089e11ec492403f80ce06a40d6818b007e015403d83010161035e2bc8399070d029e2ca834a807f035c01f408b88320f7201fc15900ce121c0ac847301b215c40538565098200fc04581a70ad606ac283812117b62f3c59e8bcb094e18b427988d101f22622090c08b0252007401f86f71cc60b2409087ff15b610ac5cc4121807e18b4090415980ce16542b880a70aca0364260815908d605945ed8671179d0596045803f003a04a437b8e63011600740338393074e3ca20acc571014e159406c84c10ad611b428340d98356019c0d687ee81af019c0d481ad0315034e2ce8366810f00742528b2281070014025407180ae1f9201fc03f00ae0364033836d0fc900fe0ac80d3007e03640388067035206b40c58083081a0db404580a70ae215940d588f9000a014c06b82870a660d143f78049009613040ed8383070211b4775808702522e3206bc28b053e01c403381a9035a062c041840d11f20564029800501a603641b6808b014e15c42b285750356035c1a287ef0096165421a838108de12ec1838f01046105660388067035206b40c58083081a015418088f881a7036403381a9035a062c04180a70ae215942b581ab0a0e1fbc01280d281b3029c1b0835505760a3c17c80d881af01c406b8b3081b301c403381a9035a062c041840d11f20014038806706c206b41b281ab0092120c10540d38982012c1c0846c80e3019c14e81c880cf01c4294806681730aa4758408987da1342038c5750ae206b42b581890356019c1cd8005009601c40e384110bb6096c1e9804901120d841b2890b0415019e05c82fd00cd02e604581ad034e006c00a8b7515aa18341a7819502fd019e05c81890aea15ac0338bb90822061c0e3817f15aa176c20e8419178a2ed42d0835a80cf02e4209806709d6179c02c83ea8173034c5dc80031d4e06b40d481ab017208645c38edf16ae06e40f3804900a2009c01283a7176a26645ba40d383120fb416c406781b22b54029818900ce061c2e4406781b22b54029806701a62ef40458321176a00740ac85e707d60f5c238415981b22b54029818907c621fa06cc06701a62ef404280d9097a056206cc08b002a019c0c483ed1d462ee2033c0d900ce2bea06cc1ad0352003406c8b5680cf034c5de81a90356019a0acc48f05be13fc01f40d38312034c0b28159030e022c0d681a91e46172459d805305c5061e0c380b082cb15ac069845f0aca069c0d4830482b3117c0b2849881a7069c0d4805901a600fc16f80bb02b20bf424744998352069c47881ab115e15c42b58afb093203544c340d381a60bf60d681a9170e3b7c5ab800d02ca2bea069c1ad0352034c06ccedf170d034e1b880d31cde2b52069c8d7011600545ab845f05fa05ec0a382df170e191410c8e75052214cc2b881a70ad606ac57d849901a603644564189835a) (q (ReplayFast.packedGroup 6 0x15b433186a681fb1094336403d8b1e1b342ed8609040a00f414386bd0d72150419d86df0cbe12ba073c4db01ce1b240e740e78a3a14f406c403d807a00242ed858f0d9a18241028299053e3d4c14782f3095e0a1430840d5839e250436e8268807b176c2c786cd0c121a0401e85bb06cd00f610286cd0b1e1a0416b86a70d9a157c28a80d5039e14742ed86b9007a117c17d84050a0d035628a85db0b1e1b3430484590d02081406a851d0a820364352855b0b09035628a85db0b1e1b34304845905ae250419a830f0146199432f886d0abe0b2201ec58f0bb616142ed858f0d9a182434085bb007a1af42ad86b8807b158c102858f0d9a1a042ed86090b7600f424d851508b215cc28e86b30b7211b414382fb05f20bcc07f81190936039c2c786cd0d02081416b85ed01fa1a9c26284e501a9046628e853f1e3d03fe27482dd0a2e150c06c40fd88da039c08c8cfe81ab03f408080ff1156229c44880d5116503f60f781390a6e03f418f88bb117a230c371843f085504e64ac895712c2035629a843f0dca10aa01ec5db0b1e1b343048681040a0b5c01e85251ec100f628a85db0b1e1b3430484590d020814352803d06b20c3c33686b90c4e161201ec2050b1e1b3434085db0c12158c2b985850b1e1b3434084db09ca13a435284c50a2a14742ed860908b2081416b85ed0ab61ae42dc81a3014618a411883d70cda0ccc309803d152a2a5c4ec8a0514b6233c4978a83145a261418682610a3205a201ec139007a035449989351252225c47f8909125a2444477830b04c205a621f82bd02d103560d080d51192235446988cd0dc61b0c21a880c8347097c1418279050a069409c81a313b6234c4dd8933058a0c2406a880283471b9436188091016203c3dc870b08f20ab444b88ff11f624240d1830b058a288c1958934855b035446482ad10c9069654a81a5152e27644dc8a05119e24bc372830b058a0cac769833e8ae70b5c2ed81cf12820cd418780a30cca197c353855f10d9158e14f82048273144c2888932807b11e43da803d10222034361898b02722aa22adc5db0b1e1b3430486b30c4e232a271c5db0d9a138c2a082870d71138e14389408973106c12dc25b09e10bde03082f7136a11ac10a44af852a0a6405144a98a063c344e582fb1ea619f474586bb067617840a440e78a86039a1adc29f091603ca04dc23706b500ee01d809a890b0dcc67a867119ed11763738aef1af910be0108053017e02ba1f1c78d13421e1c3ac83c19d6209567ba822c83ab09d419b81d504a90e7601985a503c10e6e0b68f22808b0edc022407b8d9a16541c3851500f6181a19ec6cd12f10c860958082863f231408088b4834b06940d0886e860720cc48d884685931b64353835f0cd9094601782b7038509362a381ce835b179c49589231d7e11440d642058b1e220a0f2c1ed0a51078e27086771e4a0a2a0e7c5db0951070e1f1828a833f0eb452f4197803a0812091c15d03ca048c1eb41758b160d8a0a0c29714cd03d602f81c881bb12c424080d881b701f42b1807e81a31ac41cd40a988a2117405640a189e61c42036c01b0e05011e1d684bb0a1501162c583a307420c842c582aa80830e8c0e183a0806b010407a8b8b004e00d4023839e806b00d402080db172e011407a8b8b004e12bc28b83bd0bae11b42a1851b01b1011e07a8b8b008200d406d8b97008a009c08d804716de0b245c2891515ea003c28b8373034a067c209800b01422b3c00b8574808f009c2d28303008e078a022c0f51716009c01a8041034606940cf8b0f00da2dbc2d28303063e078c3708045008e217c2a680a9067901b607a8b8b0082036c5cb806d077a0f0404ac15908e101b607a8b8b0082006c013803501b62e5c1d1839f0b42104c5d78ba905520254567846d01ea2e2c2178baf0082068c0cf806d03ae138c27088a311320342036c47305922e1406d8b97090a2bd400780dc808301b45c280f51716009c5248040820b16542438f28808303d45c580db172e12d45878b350936068c0d0819f006a0104082872f0e8a2d540a0406d81ea2e2c06d8b9702ea00440078b5115ea01b44804175839e010607a8b8b004e00d406d8b97096a2c3c5d784b1095a006c00a8b6f159e16942c6825103ca15cc0f1824d0dbe156c74d8197073a07c4023804102ea17ba1cec1a3033e228c45a86931161073e07a8b8b01b62e5c25a85b3161d03d61648b8501ea16f40e7839d0b7e2b3a1cec0db1ce62e5a0e7c03505922e1425c83ad173e16345b783a7073a2e442098419159e3a1c0e78916897316f453f85bd0b82398c1c885c11cc600d41ce8b9105922e1420c8417159e2ea41288b6f1522126c06d84b9172d170637b85bd81b62e5c1b980190b790e761648b8501ea0e74587801d0b8216ce24d85b28b8300d41ce8b0f003a0b245c280f501b62e5c0d0819f127a2cd45aa8368873b036c5cb8059073912be257812f023516ce0d1819f0b65037e09580de8b7f06940cf857489b3136423645bd9cde2b3a06ec0dd00050b262ca80db172e121c06d82c9172d10b60148a30872f10b41cb4175834206940cf80a9047e075c4358175014516ce37b872d020916c614f828a81eb004401f8b50812b005c0d2819f046e3abc77a809480db1dec152848b00da03d22d7c48b0bc60f6a2d6c5bd08e1) (ReplayFast.packedGroup 6 0x12c426c815389ea054a26cc02701b20e5c1de8e8c89970eb424c42e185c234a21e5ce6f18590b863d8858f1a6a1cfc2be83cb1a5a0eb424c82e118590f2e1e5858f1a6a1ec4325873f07de243c616825f07ba1c7469387a504660e743e187d91a72079c30e868b0b690f2e20e8417185a243c69643b787960eda1aec4f105f2106c25c85e90cfa19fc1ae8b4e89933d4c78a8019186e0b4425744c78ce20adc14389cb19b50bae75883ad0991012e175804a898b12b40eb44bd8aaa16b209fc5a3027d128665c800d1b15048e091828a89230d942c244819b1633742eb8d8681b7016406d446398c208dc6df444f89be13621dac3b50e92009c1c285790edd0e7e013839e872b1654424851f1e0d07c625684b509620ee416b80d9072a032c24481f10fdd0b5e24082d687670ecc79443c78766009c54e83850af2113c54d43b7878e0362082c3b7020906962ca81a4887f167418341358a9e3cfc09a43e58a7a15141f24435890e00f2215c0d902b212cc238435b82560d6a214c7ad0f1a0f7c2318e68884f3b747448e5e86ff1eb41bf40ed8b4a11b40768470884712943e04401851e0c3c14543fb88020fec06c41c7804e071a1e0c2a910e5095615b81a884970bcc147828d0676123211ece2f0ce238da0d1c23d049600dc1eb8654821b043405540ed8066068a04ec7870f1a1d644d081ed04aa39fa03bc01900ed026609580230642013c140809904160d44169809d01d905ce2378589051a1ac40b9404783da00441e083e30f32011a1c4c1ed00360aa429442ff895e0cd2168c1fb02d106560ca82ef057d0a5e14b898c839b12ac221411f8a1212f2081c223042100ee01d87710206205408f87fb0032106439d86a100223aec2758103102a047c3fd801900761dc420c873b0d42004443d849b08ca11c43bb411f858e015c3bf41038afa39ba032c01100c3000c37b8ea70eb206ec14889f880771dfc030877f00ca00ec16387fa80771dfc01d801f00321e441c48814807715f401d8e6f102900ee38d877f00ca0b443c687990e761a84008857d0af6108c01d83a71d661e740818413094213ac0a382df05fd040e00880031d4e040c276871282071bdc76386fd0e62079c0bd87130122073405a8103023e0142211c77f00ca15f43f28790881f009419242d18af615e42118815084e1fec1688791003e103a212c01d0e050b462bd85790846205421387fb00560b443ce801d081d108e2078013002a005c3ce82d10f210f0676789a10781103e39d86a100221c0a205c02f05a30adc1b240618af601842ea82f682e70a2c34282d102e5102600884058df21c0c3d3837f8f1a0dfa1cac40707090d962bc81c286c30b5401b430386a60c0a1a2c1ff13e10d0602a891285db15ec17c821101f20a32046c0150e72257c3cc8395011a1bfc72d415d806605742ac82ec867f107c3e5433594ce0a2c15780a286630a3c35e828d06320b2c05142938282028c149832b85620a2a193c67118950c7e3388d82861b143426f842901b10c2e08f80fa8613179c5204303850202ba17ac0151ed90b7600d801718450b5e2058384859333e41538873094e37ca162c00d10710af66e682b98ce2373a156c6711be50aae3388d5685470ccc05542858ce238d2141c66b0b9909de4908c5c84d311cc01e42658b420dbc09f42618d061a242708f2484bf08dc3f641f58cc207d2127c27304ee1842118c65d0c0d068e28d876f0345081601985a5127e0ee410282ab074108161328a9a82630a8c09841ef857200f20edc01d0dd106c62488930835b005c44441a580b206b20d1c03306c10686178871e8297168c0a54185802e19320b4c02b0ad5056e011834480cf009c03341578b422dca087c451021d053614f81b082730b34193411989be108a080c59f0d8903fe2d1824e81ab116c43b40458b3a011203cc4db0d0101de20c8eee807b1b34102858f0d020b5c01e831500ee01e413f80a305e6176c2c786cd0d721b6c06a85bb0b090356336856d0d4d01e603b82050d9a176c06a80f10a6601e414740fd8a8e216a03cc03d0d9a163c340820505ae01e2073c331006d0356102858f0d9a1a0416b803d00f21b342ed858f0c0e00f41028681108a0b5c06a86a70abe159c35e840508da141c7a9833b037103562c786cd0d02081416b85db007a01e435c4077840a00f418a858f0d9a1a0416b837106e603f403b80d504560b5c0518335039e1a9c2b3890481ab176c35e86b90a820d94283407985e606e203bc6cd040a163c34082d7007a0c5403b827f01460bcc03b86cd0cb6176c5a7828e80ef1b342c78681007a081416b81b90b1e1b3434085db0c0e0dcc1b7820505ae00f43528581027217441e780e700f216a400385ed06a6103c03b81db009214ac06a86dd0a7e150c35c8231066203fc08080cf1236214c42b8855103e131c08c4139807a1b342ed858f0c0e01e434086a50b520dcc003836f040a0b5c2f685cb01f209ec207840900ee076c073804b0a56035436e853f09c6150c07f86b9019e0cc418181011236214c42b881f09960466289815a820320ac41d882d106a20dc4178101030903f6102803d062a163c366868105ae176c07e8607023206e40048335068201e40ab41198bb61b3435c82f5037103f62ed86cd04fe053405186bd0d721b6c36e84f701fa))) (q (q (ReplayFast.packedGroup 6 0x24542a48098813b02741b3836d0b2a095a1b3c671013a099c2ca836686f711bc23686ad109106260c48a4086cf0db47888d4886cb11bc236835589d6126c7474333890e0ecc0b242db84660b6c1d3832284c30fbc045425b80ae3aca12ac2190421082e10c899c83830a440f2409d813a07041048d42813b070404e82091aa10276338820b03820a9c04e8d391a8235c46ba80111aa2246412a81e5052213c212ac01f0036357c2478cda813b082c0e0804f04aa0274104c05704b5027602783551a7609841b283210022352c6a48209091e0a446698173013a0cca1b2c011054e35b46b980471aba123c66c801b0dfe39fa130c32100220dbc2c2820905220a34357826086ab1b347b0858f04c20dcc14381ee84ab349c6988d3306e609bc7b08eeb1a6a34dc1f7864b04be0f2a105c1c104160aac02786711a7209546bb8d4106aa0dbc6af83ef0022257c21443558b12095e7888d508417082c6aa83730f42350a105c20b1a7e0dcc2c48f111a75082e0e0820b009e095c12a858906aa35241abcf110012096a1aac5890b32246418ecd4d1a8a353c00f83ef1dba109c3d1849b0f0a0ccc23642558b0e176c18386cd03de0cbc49382e904aa028a12bcd3106e616247888d2884170a9c027820b04ae34fc0bf81d71a75095e1b783670b123c446a68d4906de162478885570022061c0a9825706fe3b3c4718d4e84af00b427483a2841734c40bf8d2903af246417c824b0cdd070610581d704ae19c40e0426d8bb60a5425782558cca06e419e41c184aa013c0e0831d04da106c190cd4d1a9635141f781ed07c609aa136cf61007a0dcc2398d5b1ad63dcc136431d9a6234cc696801f075a0a0c69a83ef03b30dcc0ec826f1dd634da141c3731ec1070612a804f050607041b9841b1a91070618e841b1a923534190828f0f1e07043c2846f066711cc1c143218aae106c6a28d491a9e007c1478e5f03822c0a18ec36705160a3c179803d095e19dc332820707750a0e6988d2d060e007c69a83ef06e60a3c2ab81c11a6e11c424d842683af075c338820b883635420ebc1d7041634e46a08d571ae235d40f6801105160e941488cdb0503006c73b420b8416095620d8d428417075c105825504af106c69d42558022106c7b982088417106c69442099a9635241c483a519a5075e1b789e70bd2075c100c6711aa1075e1b789e70bd2155c1b38d4f1a860c74269854506de155c0278d491a9a354469d8201095a0fbc0a981d704ae30bc376823713d108066a48d3b02fe0aa466941df805e09520dacf1505fd06a6257828c80df16541b68eb3092e0e2c0378a3c833f0a7c07941238772048a0c9c06b064105de0648207009105a619081690a61048e1908531024605a614082cd0415048e480891501be12dc04c40c582560aea027c04f0ce235a2059c2f903dd013e01f80b31ad234bc6b0804f08da11cc2718d5907b62b1423e8c9b1aa6003406282b7055e153c66a801d09563dbc1d383ad1ac61d2c2cf820102460402062c0251ac2013c5628d5308da11cc2718d590b1a0a2c14781c31ac60a4414a85a3075a00e46b389ff03ce1e1c0ef8e6307ae0fe40b48c30816734bc69e8d691ac2013c236847309c635645628d530166358c0f683ad07c627fa059cd61009e2b146a9801109c6356400f80b3018a079c10482070a520a44145828d065e299c05140c5816635840278ac51aa600441ed846d08fa11cc2718d59003e05dc66a813509563dbc04683a718620144062809482ef05dc0118d61009e11b423e804d019602520bbcd61009e11b423e83cf012902ce6b0804f08da11f4238851b054e0aa4145828f19aa19dc1ab833306aa12bc06c8207079e06d2027c03f09ee0dec24d8d2f0326358c01284e31ab20eb40088d6101660adc66a801d033e3dbc0bb878f08e611bc29e84c1007a13746b285b703ce013a0c9cd2f01660dec2b88d530022064a0bbc49b074e113c7b784c108e605da0c9c37b0ae2354c080820109c635642cf8d6104a2335400e82af093616242768283032611bc2398f6f074e048e02885d300e619dc53340b385160a3c1bd84df004a06a41b281230b46358407e8507016619f435b450788de1ac442444df8b1a0dea26dc1c108dd0dee2838d61093634f426d8d6306f6138c6ac88ed04ce354a1bdc4e31ab2126c69e84db1ac60a9c14584f70522142c3c78ea706f63bfc69744db9a7a137c2cd849b1ace138c6ac8d6106e61424153826309b5143602e84b88a13106c6a34507807e34ba27bcd5304ce358226dce6f18610a0e2c483730a7a13042ab83070ada0f4426d828289bf35842c4837309bd13b61ad829f1291138e6b084ed1aa6138c1cacac5096212b42ca8487072a0ecc06c44ed807e34bc00884e31ac213dc2d28d3d09da335425a846d06ba351a276cd6909da358a27bcd6109ee03b401984ad0962070c0a984d90ea2351c48c848d09e113de6b084e31ac634f41d28cd5002235a4276c389052213c46a344e9898a0e821d2c4b500620e942eb44e58532299a0dac6690369138e6b083730b3a16a43a584df9e22351a170c28b051a0cbc15d82cd059e013a137c2e11a5e09bc27042e185c2137c696426f89fe15ec238846f00b209ba26fc7b10e7e163c69a857d09960f2a170c2e11a6e137c270c7f51a61137e01380b10b26) (ReplayFast.packedGroup 6 0x36c09083e90bce060c6f6412181b60fa409080590262007c2f3801112be1b04704412181b6179c09083eb07d237b21f5c0db02620dc42ab83ea87fb0fb424943eb87d600441f48c630dde38321f5c31b07d233fa06dc55301b50f9e0068cb281b7069406d419f80220ab206dc0db0262007c21d8671033e00446f9419f9be61c0c02c85e70f321e34317841307ce0fac1f6840307fa13ec4e080d908e604cc0cf443b8ce20c6c68340db834a036a0c1c1831481036e05d81310bce19c421d80db026212dc0068455058a37ba22ac00d08ea007c381878d13fe0eb41ff40db8bce04c433880db08771f7c00684a500b2007c38187990f6618bc20983eb09d6119c23a8df281b704c425b867100b20dc406d8eb31a21036e00f800d0e061e3402c85e706e211d44e083ed12ea0f9c27d8557071a04dc21d845501b512de338805906e23acc64b449784d232f2162c1ed003e0b120e0c2a7038112367ba8e7688cb19c470d445989560f02227c1ad1c250ffe3388e14870f37cc1e08cf8826305a4098412187fe24ac4ba858b02420e1a21ccc5f064b37e4186c01700c307b4030425f8b3619c472241318262154c17541838306097a175c6711bfd097e2bc879f07fe24ac0908974830701642bc879f1d7e24ac0c1830c826305a41f4813082d3009c19241318aa637da027c0d702d201e4027825f08b219c469c81311af2168c6a041318ce204c4006801f1aea07b4162c6f71cee1d64144c29113de19ca098c6711aea327c0f681310b62355c153801111da1184175425f887219c46bc85a11abd013e06b8169009e097c22c8671058a113c69c424583ba09142578288889f105c227800d0ce2105c6a0888f0862336c15b84c90a59113e3388d751a82327c0988f050b62355c26380110c6d10c620b83e2858b01e40b4825f0c260e340e585a684bf05a403c84310ce2097c6af85a51a81097e6ba8d390396184c2d3844f193e0b1412f444f9e0a0be46a8443181ae01e4227843088b308046a4444f81ae01e40b48d31089e32746b58581058a10a2227cf0505f2352221ccd6f0b42356a218cd3f0b4a356a214ce6f1865109e0138067153a0ee423d856500960d0c7a0889487f3122c01e40d78402035a199cecf1d610c86510803c84bf243c61b40d781ae099c6a140d79a52097c0b4807901ae013a0ccc1530d9a00f423981e308fa1a0c14881990432145419e8459049b056406c824d0129035e6a583211a76168c78a8d4f0292105c17f80d707de3532190c3ad071a07b41ab832084bf351403c85a51a7601e42bc825f0666350a12fc04f00f205a469485a11a9607b41e58d4f1a9a192c1f7825f121e30ba1e5c57f0af21b3401e847303c61a0c14885330fe20a3c1f682f30a2a01d413f84ae878f0f1c0b240d7839e00f4275847301ad0d5601b821682d308040b4431d86920d541ed41978d9a055617c8155083505a61e580790b3e05a402780790b3616741e584e1032e0c746bc8d5f1ae2105c00f83f90716327a1fcc01f082e00341f1cebb08ca21ea18ec31d0797099c0cb43bf890e0d920cbc1971aa20c763388d48832f013c03c83bf1a52350c008831d0796166c6a7819705050c7602780791a8634a42cd859d0b3e004406a831c879716746a243bf9dae01e206ac1530b3615fc01e86cd08e611f421585610cc60354112c07509d6089218ecd43063a34ea1cbc4ab0fcd0e2e2ca849707ea0e2c1d3818987da1eba063c48908da0d54770409d8b2a0d8a043c105072901e603c80c7013a013c1288189156229041d186711a72357c66d8d79193e00340434079818e02740278189072e094403c8d311ae2335c5588a411ade0e8c20b8c9d001a223203cc2510b2a29042438ac51e0e13e4356807909810e5e0c480c704ce356a0c4c189018d0dee1f78428841300ac11f8aae818f031c100c2090835031e10080c685ff09ac3c487a71db90a0e20b81df90f62c1475d4197803a006460c40c7813a013c0ef80c71aaa34c46b58d710506356c1d682ff1ada0fbc13587871cc609440cb8cd685ff004417f825119ad0bfe1d684ab003a09a47b742839a9208240ae41d989ea2c22063c09d03b2031a137c0150809076648c84b91e2a095c0da8005029208ec17f40c78506077c027809d04a2031c0ec8d43036a09440278d451a960dec015826e86f70eb4008837b099630ba1bdc077186909be11f81e100a60c0a0eccd2b1a6634b469a8cd1075a0fbc00e81d8818f09bc0638d4282970e5c0a54173853e122c0b940c7802200cc0e180ed04a2054c0da80c71a9a334c61783ef1d51031e25884ad01b200cc262823f018e10c2137c0ed095a12c41b98d2b04de34d42c2837b02a611cc24580d919320ef400785ef082615ba1ddc417111907f622a843883bf07f40ef8589036235220efc589123235442c489191a86162448c85991a9e013c183858906e6279c48c809d03be35146a68cd307de0eea17fc2ed0a5d07f61b785891e22352404e8187877e162478a80ed030e054c25885ef01b2114c39581fd05fd0eee255801d084d0ece1d68391140e1e4c23987a7152611ba1d1c595092e0a7c73d8f048713257c3b6436788c220021abc03d07c6288212bc4f1091a106a0d8c357083505a63fc8d3e813305a404c41318b2a125c0a6829f036204c4353409981be)) (q (ReplayFast.packedGroup 6 0x1ec0c281978832005c0ef418586e6017c2ab8cfd0dde381203dc06f008a005c03d81818832077a03dc13700de1ef4022837300f6155c02f8e0480f7005c20f887b035a126c1538516808b080403d818500be01bc02281970302069e24483c6830307640a6813701de01140088017039609dc0c08def1ef61d7c38a8cf91be2107417a4197804e072c0cb8067084e164c058813503e20d0a022c027039601140bf83c3032e0a7c1704197801a0044659418580f60034008806f00be072c0c28197196a07646f48489034e0d8c770846d1bea092c27584f9076e0e141f686571bf207b40d8866f09821acc2b6863c83630f7c3d287591ece37f20cbc35b04ce330a0c2ccb502ea37a20bbc49d079a0f2416b84070855048e25a835d08d901ee03d801709e2106c17c85e90dee1d64153829102ee074a03dc07b024601bc0138017026e1ef40308185091e3b0c1a582a7089d03be01380ee829b009c0a641939d5e3bec34641859a0238541e082a90936113c058834a81df175c25a812b030a13e4077414d829a0d2a0c2c4b502b505362c980b109621362091c32500f701bc03d848717a501ee037805f0402005c381807b024605fc21f84d3093605341bf8386829b38641e08d028247005c381814d024637ea0a6c37f1bd1048e00b87030fc20dcc2c38429046e107431181ad0d3237fa085c37301e2065a03dc2011bea05fc269849b19fa0f04703406f80f601bc085800d1826004404d8c6c821701bc03d800d002218ac04d87e881673a241ef409b829a0e8c2d883f50a722902037c20100f602cc037810b00be380420c800107161282037c0b300f6042c04d84a100de37dc01383b9120216840c2409b80be01ec059810b1c02072c250809b024638347008001046e107467f82f51de63b1c3ad87a51ef60f741f6849d1c11048e1b68eb30326048c71f409b80de383420e809b19fd042e0088dec8167080403d810b016613cc211867103620034660806f1a0d064e24e83cd032506c6100819e830300446f5410b840201ec08581810c2601ec006801103960ab43388dff19823ba40d841818bc20034008859b027608046f48cb30786022401389010302134a0d8c3b9004e24040918185927e06062e78040821702cc085820108c9042e2798001053608dc20e81850f4a05ec0c08ec70eb21f640498f671d5e188422681eb03d202f4338810b0e2d02ce100805f0451029e6fa84d71bd501ee053807b0402318a04fc0991d6501ee03d80a7013e02ca093c1ed0ea61d7c14481ba8167007c03082011c11027e03d805f014e027c059411d8bc204ea04fc01f12be1bdc3d687e10eb206c43f384191c1e027c08e85e10276382c1308dec823b161c03b83a70fce126c3ac8419026e116404f859b0cb603c41e288a5000e079c1198eb1024e33fc15387230239027e7068237013e06b2059c2011c01029e03d805f014e02cc33882c5191102ce0d2895f0f5a19c409b80b3191a0dec4728c73082e0db42c5834d191d02ce0598c6a814f017c03d86a30ebe007c05381b18bd20be420d828d054e0a4472d817784660722098c5db0261029e34e87ad014e08a2090c46113fd029e20c88e480f701ec0538c7718c6015c48040a780be01ec0908201014d04861008df71c020dbc09080170dee3b1c11b841d0ffa024c0f380b50609029e1868e08811304ac011865902ee0a4a03dc07b04020bf203dc07b011206c4100805f014e095427980170e061eb41ef83e107da104c222425580be029c00b87030f5a0a6c76a875f080609543ea8dee84ab395401dc03b0695029e70188391c0a029c19041b1840210e2044c01700be06c41b782550112125412f408981122c7212fc0170e061eb414d825f0faa0aaa12fc0170e061eb414d836f0aae385a12ac36f00be1254114c6711c0d06c600b87030f5a06c41b6858b06360a6c100858b06da10a20d8c1b1002e1c0c3d682011bf61f546f441b1840237d203dc05f0bb606c412f836f04aa10342c8822900f5095602f81b104be017c21d850f04a9100e0f6840284ab005c38187ad0536099412a80f51c2510ee2878321802e380c07a8dea84bf143c21c41b181a6161c00b87030f5a06c41b6825f063506c600b87030f5a000c3c28ed50ea606c414d850f0bb637a46fe83210cb6079c74e821906790c866f48dfd078a0e9c1904429869a37f20d8c587063616040d88df4880712340e8425f8536176c12f8a8c86370d3471d81ad054e036a155c36f123e155c2f48df084ab099411e41c984aa39d2069c36f01a506963388c7e81eb07b403240db883637d202fc3e900bd0236652800f1b29017e07a80db011a10ec02f8d3081eb036c046843b00c634c206dc1a500be069407a80db011a069404283710851069602c81c901b6023403185531a91057e02f8062811b023402f8063011b100c3fa81a50176100c046801105550236201815f08aa154c18d84c5094a02341548d5082bf05a425b40a5894a110a02fc5050dae017c1b882fb014a3d12031c0630a0a1b5c2f3849302bd13162a98cd282bf0bec0af854b0d7d057e7a982fb14c2057a25bc5531a89124e031850506e23d4c17d899488ab154c617443b81b6154c6c584038aa6036c0c143eb8ce236e20c1c6711b2504c6257865f0679036e05d80da8243155c70640db8aa6) (ReplayFast.packedGroup 6 0x72c02240658a1a037c2868cfd039601140328df4817b08cc16d8323089206340ce40658036187c03283a703ce245a022c5b11e0a162423b82f30d5e249c15d402d814e02f402f804f00761434022802d017319c44af87ad00f6042a016c05f0076013c28684f305d600b433883c3195e104c75d801b1a0d011628684f3008a257c075837b08ea125a022c50d09e6117c3ef8475107a3a141f6850d008a0dbc738891e808b37ec02281ef0336014c3f540a780be013c01d80a70172034c071410b9be6047470d40e38a1a1e6c15640d38a1a00a4069801f00ca079c09586590092030c14940d39e0a0a7c2c482eb06de034c48f86af0d1219c4239883d1c31037e3cd8dea814f00ec05380bd0076017c02780df0a1a00a43388a311be5037e28684f308ea20f474283ed01d6038c06f40eb803e257c75d87b30f1a119c1c789fe81c7034c1c040df88be37ec28a81ef045e08ac17984af0656028a05ec03b00be02e62868228814f14343ef4093894a1f9a037c28318d101561348e0a808b00f46fd403b80760034008805f008a013c17d805501260db417d8f53065201bc60640939e0a303a037c7f7068227ac06f405580be011402789cb1ea60a9c148803b000201bc0f681d10ebe1d5c3cb8ea7036e086425482fb1ea60ca4006800101260db405c8a49014e015465c89eb1202324465a84a50fa502e617d8f530652042c65b40a781d61fda049c9cb1ea60b2c194800d002232cc02a814102da0e6c0d080c9014501be02f8045009e00ec006801100de0bec7a983291bde042c65d406f80be0114027803b0952029c02f8045009e3d4c15384a905f60ca400680010172024c20e823700de278c25081790681024e2c5836d069a0ca40718cbe80df107411b8eaf03e6278c3af875b065a14ec38a87ab0fb6024c03786210ce2111c13886d5017a059c40b40e3893a2f4c3fb840709fa089a05cc2fb1ea60ca4006801101c632ca053cf53054e0ca40068011022200447008deb014e02e41b6858b069a3812088c2fb1ea638a4667810b8fee2924075c34109fa0442071c7f701120d0406fc4fd14c100ee01d805f008a013c19484a901be318c02f8045009e0ca417e40df80be01140278f53054e272c14884a90652005c0f28e0900be0114027832913960a447a982a7002e07941ff40d58bb6145419e83ed0c921c72045c94101fa073a01dc0d500be0114027803b09520ca4180403b80be01140278f53054e272c14884a905f60ca42d48017007603ac06f80e30c26178409d810b1c162e6c6f683ef093214a404583a903d607a43d287a30eb23a9c3c287cf1cb62674734823504363cc477283790bee1444363410b9e0a0e043388cc114b237ca071cf53054e272c148832901c5037e02f8045009e0bec7a980df139500ee02f8045009e3d4c4e584a905f60ca406f810b0076178423b8df68077011402f804f13963d4c17d80df0216178409d801700be011402782fb065200ec7828477196a29646f4403b865216a401d8dfa8217017c02783291ea60a9c4e582910952038e0718e0d0216382a071cf53054e0ca4071410b883a08dc757875f0eae1d6c3d58ea70fb639e40de40e38ce206b470d40df8bb609b4366833b0d71035602f8045009e12a402f8045009e0ca4700805f008a013c19482288173098c2518e0681330a9c0d6407b882e2392037c41d07b9011603780d1008a01bc06a804500f6026400f806f00be042c06f8061026e309c0ba801f00c210146428283190e17845708add00063ad437b872d0e061e6476a875f0b1e1b3401e8c89033211cc0f180b90f960aa424f84ab07521a0c0f581e9082a0424148817d02c6038a085c05f00de011404c811f003e0a0c09e806f0132007c2028283008a0dcc2ab8c8b021631a208fc20118c101ee03780d100de011403d80d58022003408f407b80be01bc0228099003e01ec06a80610506321c0ad817584ce31ba0adc405190a17840a9858f007a1b34239847d162e10ac1f6823081ab304463e800d00c101ee04c801f008a01bc03d80d5002200340bb8c0e81ab0a0c06a813d86e6155c1338c7081ab10141b9855719160354183407b80be0114608800d0132007c03d8c60826f301c04f8c14813302640068011008a01bc068811f84ce303a068c34907b605cc782829f01a1037e16e806118f9027e00d806081330264133806e8133011404c820118b9026604c804500de027c1008c6518be07b4030801b183a0e942eb84b50b4213ac23684731d0a0f2c1f78c66813f0264022806f0402317c013843f0b3a05fc633884300da307204cc04500be31d402f804500de009c1b9820d18c10116100804480f7106c15384f105220be42f486f71cea1d6410c813d1cb50116022806f026e1ef403d81d9013e004406f84190302026408f84891dc211b427584f90936087c1db8b40823f33e40bd8df309560aa422140df813e0044037805f04ce37aa04fc06f032e037a04cc3730396056c04c809f09660eda06fc06f03b20dcc02f81cb023e3b840ba84f9076e027c06f411f826e01bc3de805f0302026406fc01700c2061204cc38d06e6072c0ad8eb301be047c24d8099054e06fa0c0c38d09d901ee037807b002200341338cb280f701bc0228017030201ec00b805f00c2380a0c2cd1b08b2393a03dc04500de)))) (q (q (ReplayFast.packedGroup 6 0x1b425487bd0062000422f838d008a33742408ec309d60a9c0c94097800233ac0918d9080db00c41ea84a901ae05ec00b86f91de601b4030800104023642036c017083a025a030c031000216841d280e3183601b41328c4706fe0182071c0e3006102f601380bc81c7072c2d083a503ae000466e83d50952035c0e585a1074a075c00080e309360f046c940e38b4202a401380b0819b0a441054031806203b425685a5074a038c07a8051826a03b425884ad036a054c0fd80d9077a033402840b9855e0acc05c80a3063214ca082c27b03c103f607684ad036a054c0a540e1814601d612083448063080401880e3072a36ea018c0fd07aa04142bc857f020e1ef403a84b50062175c236811709d613e427a8473028603641ae83bd073e104c376845311d20f843d187851cd2371203ac1050afe15e407e80e301c21b3401e815508e6078c23e868305220a74299828f05e6052425781cf02b2199c03a80a707da08643c58d7a81c3080407041078a063b0417d8f530ea21afa082c36f074a3d840eb80e199de0dd407040fd82a6053207ac48b07b612b40b985b1053e21f205ec0a902ae02c405e816481c7061c07140eb806603b40e1849b11d5038e0bf859d01c6075c67740e3820a16740bf843f03ae03866e28dbb04de313206ec23b0489034e22d8330819f09d418140c386b2093a05ec47b01b902e678a8334816f0dcc09f40a986e63baa053c5db0679027e29085b8800306bc00040899eb20bdc19b89b480c32ac461e4029800200a2022c099083500e60bc8f3c806b12bc14540298402362a000c02901a600ec0008035002214343cd8dec800300ec28680350002027c704402981a600e401a80010076017c0148d191a3e014c02280b91a1901160f68011075a049c3aa826b07de0d5c69040298072007c01a803b008a02240538061001a10b40148cc6814f022400f80f4811300d4000803b0a1a3822022c0350002017c723803b0072007c21680f51c4d00e6069803b006a143407140358076143405e8035003600e40cf8060807300e400880b68073029c02280010076017c01c804f13963d4c17d865305220a9c00d80f70a52079c0108088807300e46f740a7808a006c07b80010076017c05480a7009e272c17d86530522008405f8e771cea079c10c839b0c2902a6008890f1c41029e03686710f5a37bc3ea8df91c220dbc48e8f60811302fc7828614808b000402f8e02806b00ec28680bd006900e60088044806b022401c8035058a029c00887d0814f022401c80350076029c162800d003e19c46648029817e39bc0298029025603ec32c8049074e0a4c13d84c300fe104c0c440a7803e017c0088045019d00d60008035002237ba01ac01f000200ec02f80351a1e011402789cb1ea60bec3298291054e14a40108e6f017e079c30a89170092029c3fb87cd026604a201ac001050a017c01d8045009e00a400f838d00b6272c7a982fb0ca6063c14882a7056a10dc7a6852909fa0c5c0f380a31336030c01a8917088202a421940cf809e272c0e08f528073022400f805f0072033c6858011075a049c3cb875502420e4a067c1ed003e000401d805f00520b14008800d198a39bc05f812b01f6196402483a70526130c209810f072224543cc82a7066500e6000805f0071022601d850d011102f61b68e6f007502de0008284811300ec48782ea807319c4727402d802200346624001805a0ca401684a9007600b402d80b9007600b401c80b7001a00440008cc701c23d4c05e8089054e324c0f38eb1094a1d7c1618733074e0c2c08340b794ba00b2053c05b02da1faa01cc02d13960a7c01d802d014e00e2044c021016d00e601689cb053e00e401d802d017a272c14880210ef2243c04480cf1a29038e4878df6807300ec01680bd13960a4401080390ef2243c04480cf1a1103864878cc2807300ec01689cb0522008407184750ef202240f3822d00721d4c1d3872901c203ea071c03b005a02f44e5829100421de44878089192a033e0f38280817b3d4c4e582cb0042016c0c782b50a461de405f808903aa02aa05bc779011302fc7a989cb05960bec010805b0111029e00f8f53054e272c165829105f6008402d852903ce1de405f8089922e18541e883cf031e10dc22081f91e9900d67a989cb05960ad4291402d806a00ec0168e730f3600340088cc701120504686890f1c3e38c425580a6806b00ec3cd80d30076143401a40ad804202fc2fd80fa806b00b46f6805f009e00b405e803b1c02038c075801f0aae0024381878d0f5a00841c68085006a2e6c70583ef07062aec1ee83df07560ea42098415071e13bc2ae877d02ce1edc23c80cf016e02fc3eb881d073202b2075ce0b1c1a0fbc1c440e3803e161c0f786cd01c60bcc1748665095e028c493828a81c7176c01e86cd08e61c3c30340df8d6e03f435e40d39ce600ea05ec03b0a1a02f4487803a817b00ec739802d1bed02e61b68e6c80cb128c2528d10808b13cc00f80eb09a20ddc1b3402d807600b4008800d00ca00440e5850d0282022402280e30f36004467c84a5014f014c73685810042133405f85b11e0a0a9c19780bd085d0196286879b196500b602f804f0076029c01680650a1a037c06980b901c714343cd8de881bf143427980d305d603ac4af867108e60dec01e8e1881a7) (q (ReplayFast.packedGroup 6 0x16940198e07176e0fbc7b08e18801b0adc07f82390069002e020800d081e002c636807b0b460194016812880cb168c03282511a1901960328e3080f70104006800b18da103c1c6825d00f638c47138419071a03dc25584bf109a01c46f6407b9a1a0adc20d8dec80cb0e5c713400b801a17cc032800d001619c42d1803981ea00b601280dc80170194207800d008201f403d8039012a00bc15b825114a6292c2c0804f001600b427987c0805b054401640958ce2025201cc041001a01f403d838d081e097407b84bf0136013c7a982fb054e038420c8423014a13ac01c40e19c56009420f884d0ef1026e04c8dea80fb0104207800d05f20ca452980ef009d0196020800d081e01f42d1825100ca19c43f38e2c80fb026c03d807c81370be4529806500fb1f9c05a8e2a80f7128c6f9400d80f601f4006809b023a32e203ec671004a003409c809b198101ee020807b026601f2030c2b3055e03841ac806080fb04746318019023a103c7008419028233fc205807c8283383c3ee8799026b0cfc25587ff1c9104761b6807080f704cc020807b05fa103c338811c80f700941b680411eaa154c027807b05f2294c0d28671191e1f24615407b8d3a1eb417c8a530ce204d4252807a823b006470d84311c0d015e3f380b51c09010602b8041029e003408e809b1995047600686710136333206ecf150282070c15780e080d70abc27280e08083087402082ad1bd90106102840b0081015e02b80dd0aed010601985a50772081449f82c700820ed426e806b0fdd037602b862b01ba047463140dd823a0bf202bc0dd029a0552002c4b9000a015a0a6c1330066015c6f6834b1e2a06d4120839d05da0ab206ec14d01ba055c70e8e231c3e10746f48e1d05f20ca4529804f1a12005431d415782ae009c6f641578b4a09440ab802719f1055e2d2801502ae1c0c3d6823d0ce20a6c6f9832900f1055e6f58e2d0652106c253813b91d6013a06ec15706da165409d8df705f23c445298d15002a037209dc13b05d60be452988408277165400a815905d603762bf82f901ba13c409d821082b30db478882ea82af165410241558266053e31a8e1e829b057c2a9814d1bd237b46a185a502ba0944164414d8aa60c242d28dff0ce237da0a5c41900320f8a09fcc67027e30720a1cc6518d204dc633413f803a102209ec78d075a12ec400413b85223ada09ac69d0f321ffc05a8e5080af015c09a413986da083209ac5e50492243430b85010272085a091c1710145048600682828217032c6d2405d87da2a9a02dc12300ba016c09a813d00b7048402d810b1c1a37dc70588fd1c023d0c6f683ef05fe3824738813a824f049c0da4135826a1cd202dc05b05d503be338823d1a221f24716405b824223f43388e1b1c0e105c78a81b5047e03bc02d888f1a0d01ee68e807b1a4904f62ed813b036a163c01e86cd03c61a0c29982d0827700ac2cf81270172070a02dcf4300b603d209bc3ef05fd016e02d842e826b17840da858f0d9a197c1b541218b460482099c5a3156104160658db280b7016c015877902da16040d081c3052e0abc051823f020a16aa085c1071b41017602e82470056042c09981350afe0afc10986d105de02bc13e80a3055e1baa09ac13302160174123802b141e0fdc30c82b3019e028c172828d062a083a099c05d048e0adc49d8a0f036615fc1698194825300443794049817e0122093c59f0411032e1008613020e032c0188d86819708040654027804e17a417c836f0b4a0b042488b4f0cf60a32091c5a50243053c0da411f8b4a0adc2418f2f1e3504762f485a51481045e65084751af9044e1b980708217091c0448f59099e24e42bf82b301f20fda083c201011500a60148d808117022c065810b1ce631241f48dad022203440834111883200640ef410b8196022c7398c3b00320fa46c480d1012e0a0a07ec46f0e1211c2077c2b705a206d2076c0df01d719f429640e387d2365a06cc179100d032e0c18d8a816b006435440b185e23cb204cc4f30845022e0c182671b15021e00c801d1835020e00c801f187101f616c889f1ddd000e1d6800310021e1425d4073816a01f2033cddf0ce23762030c1ab035100c648780308097022c2384031807e021c0b48031009601842d080fd074a075c6c440618062012c07e80010b420e940eb8dbe809700c402580611b5a365c01884b501da35fc62084a901de1ef46538ec3001e0262030c031009612d40768001024636fa025cf510062035c0258dad188236bc67180611afe08dc0bd8d9705520d3c0d6849b001e020c65340619b2e1694075800f194e05040ec80728097012c018800100a308046df404b81da12b40688050808b095c48c403b98a600ec62040318062019c1dc81a700c2012c54e85650089012e01383d50af202c42c983a1096207f4025403181a2009c1b7820d007e00c404bc09701c50256688801119d9020e013890108da11fc04a83bd01960b84074808280e7009c2d280ed03863c5425684b1055e0d140ff80d900e6044a07ac0f500221b3a083cd9b001e32aa07ac6cb1b39038e1f38d84817b02f461e800d181d02f6008800f1811025e008800f194501b661c8011189d01862d080bc806300fc018404586de009c3a487ef00d6002a018c031000201141008c3a808b0184018806d012e) (ReplayFast.packedGroup 6 0x14013802918860dcc0188c3f020e020c2ab8c45005a311c21a83f9007a30f405e8c0908e60eb41be82590f1900b6013802918860dcc0188c3f020e155c62280051872017c01d8083005a00bc61e80bd07de1da2017c0270052099c621402d804e00a46218373006230fc0838557188a001461c805f007602741a483db187a13ac24d83ef0166142a014c327004f009c00280290402060a013c2670062009c1008d86804f0014013805f09aa35ea013c2010032041c1b98d851b1210640688557012e0ecc6c6400b9b1a03c46c74005800a01141338005800a002c01c8c43006230fc08383e91882168c1288087187a02dc0688c47017a1012002c03900160014013804f005e0adc0168da1006a16840e1402d801600e40028027009e00c412885a30215009e0058039004e366401a80051b420dbc2d081c71b5200cc00a8eeb005a0374654402d801e2edc1f78720804f00140058031021600c4013840f1b3d009e01885a31b2a009c016808c804f00c400a8405016e368a002c039001600146cc81070b4609442548d2b01c6337c0bd8d9d0956041c02080a8800b002c08385a30072001401381070b46094402a83e919c5015608385a3015219e405b84cb19d100160058005020e168c02a8057001e009420780dd194d015e08385a3003202a41f487dd027a1d3202ac055020e168c1ea841900f205ec030802503860a9c0e6805680c310643ee87130c6e1e6411987cb020236da02ac1070b46009403081c2800b002c0838039000a362a027cce50062338201cc00b064e117c01a800b0ce2013c01c8d39001a33b404c840f1b5d00e6005845f006a19c401c80631b5d00e60278a4b19da168c01c8092809f168c6d3836f0066071c6d7804f00f2003467685e109220a9c02a805781ba03d202ac01510e6295c31d404f9b4e00cc51c4045826600d6005810500160fac00580ca804f0944672400b801615440228027006a168c0028251183900d60058027008a01543de807100ca01d4037804f00d6307446c803508d200f2027c05700f6106c02782b713420dfc614406b8bb63c540a4806a80f73074171814280cb308c0328c6080eb307c0328c5c80e313fc2a980351839015e0188c5f00ca3082022c00b081e0154013806f00ae007407b8373008a001462e8c6b18c212ac2e2813f01e23192022cf1502920112037c02700160dcc008807118b90116022806f18c101162f484f108360be4022829103ba0722035c41b05f2011405c81dd0205015e018820118bd009e03a8026808310643e0844309d60a9c4e8846e804f002c2548026806b09442bf80cd11b1009e00587bd006a009c020801900ae01ac008807b1c0a341420c82e30766384a035c0570402099c6f84057803201ac008807b00fa236424d805680fb0a0c67e407b8022013c351875280d70064100806b04a223642bf82671bd60d94075846901bd01ae67e8cf9018e0484648404187d2002a01ac00b081e00d40138019008200443518753009e386c1418e06809f3c540a4807a808300640898e1b1c0e37cc0638121198100d6013800b095600d41ea84190ffe1e54398803104ba12ac07b837309523c5425e804f029205ec0ed898312f60a9c349828b051e260442286770b3e136a01ac0270082004420784ab006a015a020c0270016103c018825d01ee12a478a84bd009e05240bd804104ce38aa020c4ab083e260c34c8442804f01d403e800b0062009c1ea825d09521ef406b806b012a0102035c031012a01ac6fe80950136191c05240cd81da11ba052cf15056e100405182e3083a025401881ff127608cc13980d51bf610843b1409b806233ea035c0951e2a0524008803102f637f400a841d00d6260a04acf1502920044018841b05f217a403d8045128e02e43a989a103ba13ac3d5837f04221a341118e4280fb002c100803104ce37a2035c6fd0e621a5c34c8108804f009c005806b00620fa468982b701b501ae00a8f15002200c40a4806b1daa1d4c6fa807b883613c402282f90bd2077403d406b81ee004401884ff075e179c36980fd08e61c3c1f2405584ce002a020c0311bfd009e005803107d2099c70e400b804e01040058c25056e106c631400b804e0104005800518c5002e020802700aa31dc2078c7b0016004464083bb190501560138041043a318a020c05500d6009c2078e4b1c1e0104207800b00220be419485e9009e1efc35182330ea613c403dc0cd042101ae03580758b463c540da835900e901ae03580558082009c207800b002201ec1008419003233fc128859f1c120eb42658055140d01ee68c82b708363802035c0270082103c09a800b00220d1a020c027008201ac68a82b7083637da035c5a5043a094467f40418402103c013800b008200540088df70b4a00cc48585fd1c15010671c821d1c01009e02080270ce231ac20d82b718550106338802700820014635404180d619c400e8027008231aa035c0270ce231e410e8c6a804f002c0088027029619c42078e07004e00640028040804f19c401385a3000a3c546ff806b02b9010600580110bd2106c17c828d01720a4411d81c8806b0ca409d841a804f002c20780110ce200d4005840f002201040138d1700cb0adc20d4041802a08747228e3d083a18ec194804e806b00d46ff811f1a0d00d66ff801506de))) (q (q (ReplayFast.packedGroup 6 0x16a014c029006f0dcc0108e6b000900b61338dba805700fc011c001020d00860158004803b3d4c2ed82fb13961b3435c833b0a66272c7a982cb037204c200ac0611b81002600380311ba200546798011006600244468dde802b00441b98ddf003a001c01980150d3a155c09e8dda802b3774019869d001202d43f0825b0d2e0054311401d8032006e01980079cde00fc003401588c63772004c41f08323772003c3730036005400e8023000e012405f806b0575001e00e801500ce012414784010516001c0048037019e0d4c010842f06c200ea011c29506be0054145828d008a012200ec067005a008c158801d051500b60048583005a0a3c14682b500720d5410a4039807200541b9804e805b00540338373005a010c027c0011b15010e033802d0073060c0008014805b001c004858305de0b9405180c904421844109812b011d00561b8858100ce01e41b9801b002a00b401380330086008c027805f06e216040338079002a00b40138373003600cc0218023009e0db415c804f09e60b7c1b9801b06de002400880a100ae0fb41f78dd500aa32c423a805d0072020202ec313013e250c4274055800e0024095865900a9015e279837300360dbc1ef8e850f5211cc23a8747196205140b08a3c809f0dcc00d836d06de15f400483711b9a374c008804e80ab06e403f80810192048a027cdd90832006438187ad05d20bcc1ee826101460fb46f185f10372182a021c03305be0dcc1b6836f00120dc477e848500b605ec0218dcd1ba637640088419084a0da437b87ad02c23b1c1ee809107da01ca021c37106de0db41b982df090a05ec0218dd1094a12fc41f404389e602640a380111b9500b600a806706e6006c004803706a60d7c01682870086008402780c50185010e1af8353017e001c0048057019e09d40c584c3025602ac21e854d01f60464079402d805a005401b835906a602fc033800706da0024145804301f2015c06784c3040e00ec48a810f01f5010e148835f06b20d4c05f808506e2160403c83730036001c1b6836f0afa002401089170076139c10c80e704fe10bc74380ab0256104c2a6845108ba10cc1e986130b5207d433b8043022e017c0de83d911c900b600a803706be0d641a9806706e6006c1b6800906e237346ec802d00220174010891700aa0e9c1458291007608640dc86f507de378a01dc0bf00760394308405d86e6006c1b88dd906da37341af835306de062c2618207087a104c03d805c80ab0dcc00d83711bb20dbc6e9836d1b9a0d4c0108917074e013c1398243087a37941f68417154d013e05f8007001204342174037806e0a2c022c045059e0b340104045865e05ac0518311007500de05f800700120c3c00e83d70546028a00ec2d505a6008200ac06706e6006c147828d059600540168045006602fc035801d01460c5418b803a803b0dcc00d804500660a3c05f806b06de374c1b68dcd051a0b2c003800900aa121421780cf003a00dc027405586b202fc1b9801b06da3734147800700123c14061805500ae01f4055404586e6006c1b68dcd00220dc46ec836f1ba6106400c828d052200242c1869d0e2239d43d684eb04320f7406983ed019201fa00ac28d05220a3c1b8858100ce01e41b9801b06da0dbc004807509e6018c2428083008a372c00880870066005409284d107fa39d2043c2cb017e01ac043842e80d7001c004806a808b0dcc00d8063090a0dc42c0806700f201d414782a706da026401980bf008a3c1422e4045803a001c004804481070dcc00d831e80c70dc42c0806700f201d41b9801b063e0dcc00d836f0106018a043c37300360dbc2c181a31b79020e1b9801b06da0ae414782b5051a0dcc00d800900220284019829f053206a405f805500ae030c1d8807d87e6008203ac37106e6006c02f406b866e0ce4055406780ea01ac1b9801b06e2019a035c373003601d41b682bd00ea01ac03e4039807206e203ec36f06e6006c2c180891b7901ae03a8373003601ac01980270022052c1b9801b00ea160c0448dc080eb0124035c2fb00ea0d7c003806b001202fc055819114e60dcc00d83f080f737346e983ad1bc101d6003806b001202fc055819105f60a3432980a302de0c5401d406b80d60bec329406b8162160c0448373003601ac12980a305ce05bc235803a80d7001c1b6800906e209d413c80c904e6013403f8f2308ae149c0538410803715f42c081c50051005600a801b0067004c0358c548027012401f80050066004c1b9820d189900ce0198041807e0012019c04900660fa462940338092010462783730066155c62c803118a20c74605800f0505010602483730066155c62c803118a2121c1df83af18a500ce133804918ae313c03a8033001e165c6058041054a16ba03ac0310092000c628406580ca36f2011c35100460ac4096811b0df60452021c8510086206a038c0f1027a370a037c03f194501b62bf857911e501ae3388c5a80cb00fc0008d8680c719c46eb40618ce2372202fc6711bbd016e00c801519e1015e1ac827b0c2101562b38569017e04bc1f68611043202b2027c011122e112c21e4049807e00040134045894a223c06c87388083080c150403b80a61a3a01cc2b505e60a3a01ac01f003623d2019c00500d900be01884ec80430084024402d9b0200a602d8004804f) (ReplayFast.packedGroup 4 0x8040048003000206bc01b400180020032001c2010006003c0158dc2801f000c00980290402003c1f48e02801f08041b98f7718ca0fbc24c801914ea0e9c007849b1f0a00940fb87e5197611b4074804d00d229ea004c03f0115000e01f81070022002402c803106e61f9475980bb002e000a004c013040200fc0838047000e002409b8dc6802700fc08380130402384402380291b89001e00380408027099c01f801f0002004c00e82011b75007e00e82011b09007600e8007004d00760098001002200f40a9847d049a158400f801d00a1007e01e847d0d9a0dcc7b084ff07f601b4025401d87aa002c01e84730d9a0dcc7b080310b4e012c331822480273c5400281b506b203040ff801d1e2a00140da823f1276008402980ae801b0804016400b807e004c1338201001a002c6dd8267001608040008d848017004c0068033040200d400580011b11002e01a801f0402099c068809706e600e4037825906fe04f40054039800200d6100826701a2004c006809706e601442ab8dc3075a01dc01c4013807e00d40038031000a005c013826704020dcc0688013012e1a740008dbb00e2010a01ac007000a00ce100803100c9005e00b80350065010e100803100a236f46778dc5084a0dfa01dc007009100e60038012803300642024017802e)) (q (ReplayFast.packedGroup 1 0xfa4000802f0006002400d80050006099c100803f012e00240888050801300fc01180058066000e000803f024e0012000c0010062080400380648003) (ReplayFast.packedGroup 0 0x3b000e00041008014800300041f4800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25921 : (runProg 6 (evenMask 217) (s25921,get4 s25921 0) p25921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h57 h68 h70 h73 h89 h122 h123 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u68 Z1025 68),Z5563,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1958,Z6676,Z1958,Z1958⟩,⟨Z2770,(R Z7660 u21 21),Z2770,Z2770⟩⟩,⟨⟨(R u70 (R Z298 u66 66) 70),Z4848,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u96 Z1244 96),Z5816,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,Z7154,Z2167,Z2167⟩,(R u122 (R Z2993 u121 121) 122)⟩,⟨⟨Z531,Z5097,Z531,Z531⟩,⟨(R u32 Z1521 32),Z6202,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,(R Z7337 u21 21),Z2339,Z2339⟩,Z3326⟩,⟨⟨Z738,Z5289,Z738,Z738⟩,⟨Z1749,Z6436,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z7494,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4052,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u70 Z1124 70),Z5652,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2009,Z7059,Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),Z7735,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z341,Z4924,Z341,Z341⟩,⟨(R u122 Z1348 122),Z5858,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2202,Z7202,Z2202,Z2202⟩,(R Z3075 u58 58)⟩,⟨⟨Z568,Z5144,Z568,Z568⟩,⟨(R u32 Z1575 32),Z6270,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z7378,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5336,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1814,(R Z6470 u21 21),Z1814,Z1814⟩,⟨(R u113 Z2613 113),Z7532,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4236,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1181,Z5742,Z1181,Z1181⟩,⟨(R u48 Z2038 48),Z7087,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2836,Z7782,Z2836,Z2836⟩⟩,⟨⟨(R u70 Z382 70),Z4999,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u32 Z1425 32),Z6104,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2240 u123 123),(R (R Z7236 u21 21) u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3158⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5191,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),Z6328,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R Z7421 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3441⟩,⟨⟨Z922,Z5416,Z922,Z922⟩,⟨(R u68 Z1853 68),Z6548,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2664,(R Z7571 u21 21),Z2664,Z2664⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4740,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1203 32),Z5785,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u57 Z2086 57),(R Z7110 u21 21),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2873⟩,⟨⟨(R Z483 u9 9),Z5058,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1487 u21 21) u25 25),Z6147,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u112 Z2280 112),Z7311,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3264⟩,⟨⟨Z671,Z5256,Z671,Z671⟩,⟨(R u96 Z1653 96),Z6380,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z7461,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3506⟩,⟨⟨(R Z985 u81 81),Z5503,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6602,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7612,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1035 68),Z5576,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u70 Z1966 70),Z7039,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2782,(R Z7667 u21 21),Z2782,Z2782⟩⟩,⟨⟨Z309,Z4878,Z309,Z309⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5832,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2171,(R Z7161 u123 123),Z2171,Z2171⟩,(R u122 (R Z2997 u121 121) 122)⟩,⟨⟨(R Z538 u9 9),Z5109,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1533 32),Z6236,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z7353,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3333⟩,⟨⟨Z742,Z5298,Z742,Z742⟩,⟨(R Z1762 u66 66),(R Z6456 u21 21),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7504 u21 21),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1131 70),Z5684,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2018,Z7063,Z2018,Z2018⟩,⟨Z2819,Z7742,Z2819,Z2819⟩⟩,⟨⟨Z346,Z4928,Z346,Z346⟩,⟨Z1380,Z5862,Z1380,Z1380⟩,⟨Z2208,Z7208,Z2208,Z2208⟩,(R u125 Z3133 125)⟩,⟨⟨(R Z591 u4 4),Z5151,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1580 32),Z6278,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),(R Z7399 u21 21),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5373,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1819,(R Z6477 u21 21),Z1819,Z1819⟩,⟨Z2628,Z7539,Z2628,Z2628⟩,Z3666⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z4612,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1187,Z5746,Z1187,Z1187⟩,⟨(R u48 Z2047 48),Z7091,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7799,Z2840,Z2840⟩⟩,⟨⟨(R u70 (R u68 Z391 68) 70),Z5015,(R u70 (R u68 Z391 68) 70),(R u70 (R u68 Z391 68) 70)⟩,⟨(R u32 Z1432 32),Z6114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R Z7255 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3182 u61 61)⟩,⟨⟨Z646,Z5211,Z646,Z646⟩,⟨(R u32 Z1636 32),Z6336,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),(R Z7427 u21 21),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3452⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5472,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1858,(R Z6564 u123 123),Z1858,Z1858⟩,⟨Z2673,(R (R Z7576 u21 21) u123 123),Z2673,Z2673⟩,Z3764⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4750,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1215 32),Z5794,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R Z7114 u21 21),Z2110,Z2110⟩,Z2885⟩,⟨⟨Z501,Z5062,Z501,Z501⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z6164 u123 123),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u112 Z2287 112),Z7315,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z695 u6 6),Z5261,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1657 96),Z6388,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R Z7466 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3528⟩,⟨⟨Z990,Z5523,Z990,Z990⟩,⟨Z1922,Z6614,Z1922,Z1922⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z7643 u21 21),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1090 u81 81),Z5584,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1971,Z7045,Z1971,Z1971⟩,⟨Z2786,(R Z7673 u21 21),Z2786,Z2786⟩⟩,⟨⟨(R Z322 u5 5),Z4904,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1307,Z5836,Z1307,Z1307⟩,⟨(R u122 Z2178 122),(R Z7176 u21 21),(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3005⟩,⟨⟨Z555,Z5132,Z555,Z555⟩,⟨(R u96 Z1547 96),(R Z6246 u21 21),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R Z7360 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3384⟩,⟨⟨Z764,Z5304,Z764,Z764⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6461 u21 21),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2554 113),(R Z7508 u21 21),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1143,Z5697,Z1143,Z1143⟩,⟨Z2022,Z7074,Z2022,Z2022⟩,⟨Z2828,(R Z7752 u123 123),Z2828,Z2828⟩⟩,⟨⟨Z350,Z4934,Z350,Z350⟩,⟨(R u89 Z1389 89),Z5871,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2226,Z7218,Z2226,Z2226⟩,(R u125 Z3141 125)⟩,⟨⟨(R u68 Z605 68),Z5173,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1600 96),Z6294,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),Z7404,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3427⟩,⟨⟨Z894,Z5388,Z894,Z894⟩,⟨(R Z1844 u4 4),(R (R Z6486 u21 21) u123 123),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2648,Z7547,Z2648,Z2648⟩,Z3703⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4660,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1193,Z5759,Z1193,Z1193⟩,⟨(R u112 Z2061 112),Z7098,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2847,(R Z7813 u123 123),Z2847,Z2847⟩⟩,⟨⟨Z470,Z5042,Z470,Z470⟩,⟨(R u96 Z1446 96),(R Z6122 u21 21),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z7293,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3228⟩,⟨⟨Z658,Z5230,Z658,Z658⟩,⟨(R u96 Z1644 96),(R Z6353 u21 21),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2458 48),(R (R Z7432 u21 21) u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3491⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5480,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u68 Z1864 68),Z6576,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,Z7597,Z2677,Z2677⟩,Z3811⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4763,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u32 Z1221 32),Z5805,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7133,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R u57 (R u49 Z2907 49) 57)⟩,⟨⟨(R Z508 u73 73),Z5068,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1504 89),Z6182,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2310,Z7323,Z2310,Z2310⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u70 Z714 70),Z5265,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6402 u21 21),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2483 112),(R Z7472 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3589⟩,⟨⟨(R Z1010 u4 4),Z5547,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1936,Z6632,Z1936,Z1936⟩,⟨Z2749,(R Z7648 u21 21),Z2749,Z2749⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5603,Z1095,Z1095⟩,⟨Z1990,Z7053,Z1990,Z1990⟩,⟨Z2797,(R (R Z7680 u21 21) u123 123),Z2797,Z2797⟩⟩,⟨⟨Z328,Z4916,Z328,Z328⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5848,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2184,Z7188,Z2184,Z2184⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z561 u73 73),Z5139,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1558 96),Z6258,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z7370,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3393⟩,⟨⟨Z774,Z5311,Z774,Z774⟩,⟨Z1797,(R Z6466 u21 21),Z1797,Z1797⟩,⟨(R u113 Z2558 113),Z7524,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4172,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1173,Z5706,Z1173,Z1173⟩,⟨Z2027,Z7082,Z2027,Z2027⟩,⟨Z2832,Z7769,Z2832,Z2832⟩⟩,⟨⟨(R Z377 u6 6),Z4971,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1403,Z5922,Z1403,Z1403⟩,⟨(R Z2236 u123 123),(R Z7231 u21 21),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u125 (R Z3153 u121 121) 125)⟩,⟨⟨Z621,Z5184,Z621,Z621⟩,⟨(R u96 Z1604 96),(R Z6304 u21 21),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),(R Z7409 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3434⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5397,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u68 Z1848 68),Z6538,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7562 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4720,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1198,Z5767,Z1198,Z1198⟩,⟨(R u112 Z2070 112),Z7103,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2866⟩,⟨⟨Z478,Z5053,Z478,Z478⟩,⟨(R u96 Z1456 96),Z6134,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z7302,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u125 Z3251 125)⟩,⟨⟨(R Z666 u73 73),Z5250,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1649 96),Z6366,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),Z7453,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3500⟩,⟨⟨Z969,Z5488,Z969,Z969⟩,⟨(R (R Z1892 u33 33) u53 53),Z6588,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z7605,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4812,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1236 96),Z5812,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2159 u58 58),(R Z7143 u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u122 Z2989 122)⟩,⟨⟨Z517,Z5072,Z517,Z517⟩,⟨(R u125 (R u89 Z1510 89) 125),(R Z6188 u21 21),(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u125 Z2333 125),(R Z7333 u21 21),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3321⟩,⟨⟨Z724,Z5284,Z724,Z724⟩,⟨(R (R Z1733 u33 33) u50 50),Z6414,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2506 113),(R Z7484 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨Z1019,Z5558,Z1019,Z1019⟩,⟨Z1951,(R Z6648 u123 123),Z1951,Z1951⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7654 u21 21),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3873,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u68 Z1029 68),Z5564,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u70 Z1959 70),(R Z6684 u123 123),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2779,(R Z7661 u21 21),Z2779,Z2779⟩⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z4854,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1245 96),Z5817,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u122 Z2168 122),(R Z7156 u123 123),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u122 (R Z2994 u121 121) 122)⟩,⟨⟨(R Z533 u9 9),Z5101,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1522 32),Z6208,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u125 Z2340 125),(R Z7338 u21 21),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3327⟩,⟨⟨Z739,Z5291,Z739,Z739⟩,⟨Z1750,(R Z6442 u123 123),Z1750,Z1750⟩,⟨(R u113 Z2516 113),(R Z7499 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4088,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,Z5671,Z1125,Z1125⟩,⟨Z2010,Z7060,Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),Z7737,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z342,Z4925,Z342,Z342⟩,⟨(R u122 Z1349 122),Z5859,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2203,(R Z7203 u21 21),Z2203,Z2203⟩,(R Z3078 u58 58)⟩,⟨⟨Z569,Z5145,Z569,Z569⟩,⟨(R u32 Z1576 32),Z6272,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z7383,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3412⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5355,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1815,(R Z6472 u21 21),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z7534,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4512,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1184,Z5743,Z1184,Z1184⟩,⟨(R u48 Z2039 48),Z7088,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2837,Z7787,Z2837,Z2837⟩⟩,⟨⟨(R u68 Z385 68),Z5000,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1426 32),Z6106,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2241 u123 123),Z7248,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5192,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),Z6330,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),(R Z7424 u21 21),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3443⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5417,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u68 Z1854 68),Z6552,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,(R Z7572 u21 21),Z2670,Z2670⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1209 32),Z5787,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u57 Z2089 57),(R Z7111 u21 21),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2878⟩,⟨⟨(R Z484 u9 9),Z5059,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1490 u21 21) u61 61),Z6148,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u112 Z2281 112),Z7312,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z677,Z5257,Z677,Z677⟩,⟨(R u96 Z1654 96),Z6381,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z7462,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3509⟩,⟨⟨(R Z986 u81 81),Z5505,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1899,Z6604,Z1899,Z1899⟩,⟨(R u113 Z2719 113),Z7613,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3877,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1037,Z5581,Z1037,Z1037⟩,⟨(R u70 Z1968 70),Z7040,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2783,(R Z7668 u21 21),Z2783,Z2783⟩⟩,⟨⟨Z310,Z4879,Z310,Z310⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5833,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u122 Z2172 122),Z7163,(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u57 Z3000 57)⟩,⟨⟨Z543,Z5110,Z543,Z543⟩,⟨(R u32 Z1534 32),Z6238,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z7354,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3335⟩,⟨⟨Z743,Z5301,Z743,Z743⟩,⟨(R Z1763 u66 66),(R Z6457 u21 21),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2551 113),(R Z7505 u21 21),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1137 70),Z5686,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2019,(R Z7066 u123 123),Z2019,Z2019⟩,⟨Z2821,Z7744,Z2821,Z2821⟩⟩,⟨⟨Z347,Z4929,Z347,Z347⟩,⟨(R Z1381 u25 25),Z5864,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2209,Z7211,Z2209,Z2209⟩,(R u125 Z3135 125)⟩,⟨⟨(R u68 Z593 68),Z5164,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u32 Z1581 32),Z6280,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z7401,Z2401,Z2401⟩,Z3420⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5374,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1820,(R Z6478 u21 21),Z1820,Z1820⟩,⟨Z2645,Z7540,Z2645,Z2645⟩,Z3668⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z4620,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1188,Z5749,Z1188,Z1188⟩,⟨(R u48 Z2048 48),(R Z7093 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2841,(R Z7801 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R u70 (R u68 Z392 68) 70),Z5028,(R u70 (R u68 Z392 68) 70),(R u70 (R u68 Z392 68) 70)⟩,⟨(R u96 Z1440 96),Z6118,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z7258,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3184 u58 58)⟩,⟨⟨Z647,Z5217,Z647,Z647⟩,⟨(R u32 Z1637 32),(R Z6342 u123 123),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2435 112),(R Z7428 u21 21),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3456⟩,⟨⟨Z936,Z5473,Z936,Z936⟩,⟨(R u68 Z1859 68),Z6570,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2674,Z7588,Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4751,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1216 32),Z5798,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2130 u121 121),(R (R Z7116 u21 21) u123 123),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z2890⟩,⟨⟨Z504,Z5065,Z504,Z504⟩,⟨(R u125 Z1501 125),Z6170,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨Z2295,Z7316,Z2295,Z2295⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z697 u6 6),Z5262,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1658 96),(R Z6394 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),Z7468,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3530⟩,⟨⟨Z991,Z5526,Z991,Z991⟩,⟨Z1923,Z6616,Z1923,Z1923⟩,⟨(R u113 Z2726 113),(R Z7644 u21 21),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R Z1091 u81 81),Z5585,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1977,Z7046,Z1977,Z1977⟩,⟨Z2787,(R Z7674 u21 21),Z2787,Z2787⟩⟩,⟨⟨(R Z323 u5 5),Z4909,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u89 Z1336 89),Z5837,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u122 Z2179 122),Z7178,(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3006⟩,⟨⟨Z557,Z5133,Z557,Z557⟩,⟨(R u96 Z1548 96),(R Z6248 u21 21),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z7362,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3385⟩,⟨⟨Z771,Z5305,Z771,Z771⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6462 u21 21),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2555 113),(R (R Z7510 u21 21) u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5701,Z1148,Z1148⟩,⟨Z2024,Z7075,Z2024,Z2024⟩,⟨Z2829,Z7754,Z2829,Z2829⟩⟩,⟨⟨Z351,Z4935,Z351,Z351⟩,⟨(R u89 Z1397 89),Z5872,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2228,(R Z7228 u21 21),Z2228,Z2228⟩,(R u125 Z3147 125)⟩,⟨⟨(R u68 Z606 68),Z5181,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1601 96),Z6298,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),Z7405,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3428⟩,⟨⟨Z895,Z5389,Z895,Z895⟩,⟨Z1845,(R (R Z6488 u21 21) u123 123),Z1845,Z1845⟩,⟨(R (R Z2649 u50 50) u51 51),Z7548,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3706⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4668,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1195,Z5760,Z1195,Z1195⟩,⟨(R u112 Z2064 112),Z7099,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2862,Z7818,Z2862,Z2862⟩⟩,⟨⟨Z471,Z5045,Z471,Z471⟩,⟨(R u96 Z1450 96),(R Z6124 u21 21),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R Z7295 u21 21),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3229⟩,⟨⟨Z660,Z5236,Z660,Z660⟩,⟨(R u96 Z1645 96),(R Z6354 u21 21),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2460 48),Z7445,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3495⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5484,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1865,Z6580,Z1865,Z1865⟩,⟨Z2678,Z7598,Z2678,Z2678⟩,Z3813⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4773,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u96 Z1229 96),Z5807,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R Z7135 u123 123),Z2136,Z2136⟩,(R u122 Z2984 122)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5069,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z6184,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2313,Z7324,Z2313,Z2313⟩,Z3317⟩,⟨⟨(R u70 Z715 70),Z5266,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6404 u21 21),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2484 112),Z7474,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3596⟩,⟨⟨(R Z1014 u4 4),Z5550,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1941,Z6636,Z1941,Z1941⟩,⟨Z2750,(R (R Z7650 u21 21) u123 123),Z2750,Z2750⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1113,Z5621,Z1113,Z1113⟩,⟨Z1991,Z7054,Z1991,Z1991⟩,⟨Z2807,(R (R Z7683 u21 21) u123 123),Z2807,Z2807⟩⟩,⟨⟨Z331,Z4921,Z331,Z331⟩,⟨(R u89 Z1341 89),Z5849,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2189,Z7194,Z2189,Z2189⟩,Z3018⟩,⟨⟨(R Z562 u73 73),Z5140,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1559 96),Z6262,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z7371,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3394⟩,⟨⟨Z775,Z5312,Z775,Z775⟩,⟨Z1798,(R Z6467 u21 21),Z1798,Z1798⟩,⟨(R u113 Z2602 113),Z7527,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4176,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1175,Z5707,Z1175,Z1175⟩,⟨Z2028,(R Z7083 u21 21),Z2028,Z2028⟩,⟨Z2833,Z7772,Z2833,Z2833⟩⟩,⟨⟨(R Z378 u4 4),Z4992,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R Z1411 u123 123),Z5930,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2237,(R Z7232 u21 21),Z2237,Z2237⟩,(R u125 (R Z3154 u121 121) 125)⟩,⟨⟨Z622,Z5185,Z622,Z622⟩,⟨(R u96 Z1605 96),Z6310,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z7411 u21 21),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5406,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1850,Z6540,Z1850,Z1850⟩,⟨Z2659,(R Z7568 u21 21),Z2659,Z2659⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4732,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1199,Z5768,Z1199,Z1199⟩,⟨(R u112 Z2073 112),(R Z7105 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2867⟩,⟨⟨(R Z480 u9 9),Z5055,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1457 96),Z6142,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z7305 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u125 Z3252 125)⟩,⟨⟨(R Z667 u73 73),Z5252,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1650 96),Z6369,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),Z7454,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3501⟩,⟨⟨Z971,Z5497,Z971,Z971⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6594 u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7606,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3821⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4821,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1238 96),Z5813,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2164,Z7145,Z2164,Z2164⟩,(R u122 Z2990 122)⟩,⟨⟨Z518,Z5082,Z518,Z518⟩,⟨(R u125 (R u89 Z1511 89) 125),Z6194,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u125 Z2335 125),(R Z7334 u21 21),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3322⟩,⟨⟨Z735,Z5286,Z735,Z735⟩,⟨(R (R Z1735 u33 33) u50 50),Z6422,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),(R Z7489 u21 21),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨(R u68 Z1021 68),Z5560,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1953,Z6656,Z1953,Z1953⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7655 u21 21),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1031 68),Z5566,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u70 Z1960 70),(R Z6696 u123 123),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2780,(R Z7663 u21 21),Z2780,Z2780⟩⟩,⟨⟨Z300,Z4875,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5825,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2169,Z7158,Z2169,Z2169⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨(R Z534 u9 9),Z5104,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1523 32),Z6212,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u125 Z2341 125),(R Z7339 u21 21),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3328⟩,⟨⟨Z740,Z5292,Z740,Z740⟩,⟨(R Z1760 u66 66),(R Z6453 u21 21),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7502 u21 21),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4092,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u70 Z1127 70),Z5679,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2015,Z7061,Z2015,Z2015⟩,⟨Z2817,(R Z7739 u123 123),Z2817,Z2817⟩⟩,⟨⟨Z344,Z4926,Z344,Z344⟩,⟨(R u122 Z1353 122),Z5860,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2204,Z7206,Z2204,Z2204⟩,(R u122 Z3092 122)⟩,⟨⟨Z588,Z5146,Z588,Z588⟩,⟨(R u32 Z1577 32),Z6274,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z7393 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3413⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5362,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1817,(R Z6474 u21 21),Z1817,Z1817⟩,⟨(R u113 Z2617 113),Z7535,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4536,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1185,Z5744,Z1185,Z1185⟩,⟨(R u48 Z2044 48),Z7089,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2838,(R Z7792 u123 123),Z2838,Z2838⟩⟩,⟨⟨(R u68 Z386 68),Z5001,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1430 32),Z6108,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,Z7249,Z2242,Z2242⟩,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5197,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1630 32),Z6332,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2432 112),(R Z7425 u21 21),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3445⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5453,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1856,Z6554,Z1856,Z1856⟩,⟨Z2671,(R Z7573 u21 21),Z2671,Z2671⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1210 32),Z5788,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u57 Z2095 57),(R Z7112 u21 21),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2879⟩,⟨⟨Z497,Z5060,Z497,Z497⟩,⟨(R u89 Z1497 89),Z6156,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2285 112),Z7313,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z678,Z5258,Z678,Z678⟩,⟨(R u96 Z1655 96),Z6384,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z7463,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3510⟩,⟨⟨(R Z988 u81 81),Z5507,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1918,Z6606,Z1918,Z1918⟩,⟨(R u113 Z2720 113),Z7614,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,Z5582,Z1070,Z1070⟩,⟨(R u70 Z1969 70),(R Z7041 u21 21),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2784,(R Z7669 u21 21),Z2784,Z2784⟩⟩,⟨⟨Z320,Z4900,Z320,Z320⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5834,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u122 Z2176 122),(R Z7165 u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u57 Z3002 57)⟩,⟨⟨Z544,Z5116,Z544,Z544⟩,⟨(R u32 Z1535 32),Z6242,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z7355,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3337⟩,⟨⟨Z749,Z5302,Z749,Z749⟩,⟨Z1765,(R Z6458 u21 21),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z7506 u21 21),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1140 70),Z5687,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2020,Z7068,Z2020,Z2020⟩,⟨Z2822,(R Z7746 u123 123),Z2822,Z2822⟩⟩,⟨⟨Z348,Z4930,Z348,Z348⟩,⟨(R Z1383 u25 25),Z5869,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2217,(R Z7213 u123 123),Z2217,Z2217⟩,(R u125 Z3139 125)⟩,⟨⟨(R u68 Z599 68),Z5166,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u32 Z1582 32),(R Z6286 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),Z7402,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5381,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,(R Z6480 u21 21),Z1821,Z1821⟩,⟨Z2646,Z7542,Z2646,Z2646⟩,Z3670⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z4628,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1191,Z5757,Z1191,Z1191⟩,⟨(R u48 Z2050 48),(R Z7095 u21 21),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2843,Z7803,Z2843,Z2843⟩⟩,⟨⟨(R u68 Z398 68),Z5030,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1444 96),Z6120,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),(R Z7263 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u125 (R u122 Z3189 122) 125)⟩,⟨⟨Z653,Z5224,Z653,Z653⟩,⟨(R u32 Z1639 32),Z6350,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2436 112),(R Z7429 u21 21),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3460⟩,⟨⟨Z941,Z5476,Z941,Z941⟩,⟨(R u68 Z1860 68),Z6572,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,Z7590,Z2675,Z2675⟩,Z3794⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4757,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1218 32),Z5803,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7130,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z2891⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5066,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u125 Z1502 125),Z6174,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2302,(R Z7318 u123 123),Z2302,Z2302⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u70 Z702 70),Z5263,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6396 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2481 112),Z7469,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3536⟩,⟨⟨Z993,Z5529,Z993,Z993⟩,⟨Z1924,(R Z6622 u123 123),Z1924,Z1924⟩,⟨Z2734,(R Z7645 u21 21),Z2734,Z2734⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1093 u81 81),Z5586,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1988,Z7047,Z1988,Z1988⟩,⟨Z2795,(R (R Z7676 u21 21) u123 123),Z2795,Z2795⟩⟩,⟨⟨Z325,Z4910,Z325,Z325⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5841,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2180,Z7179,Z2180,Z2180⟩,Z3009⟩,⟨⟨(R Z559 u73 73),Z5137,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1556 96),Z6254,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),Z7363,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3388⟩,⟨⟨Z772,Z5306,Z772,Z772⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6464 u21 21),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z7522,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4160,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,Z5702,Z1165,Z1165⟩,⟨Z2025,Z7077,Z2025,Z2025⟩,⟨Z2830,(R Z7757 u123 123),Z2830,Z2830⟩⟩,⟨⟨Z353,Z4936,Z353,Z353⟩,⟨(R u89 Z1398 89),Z5883,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2230,(R Z7229 u21 21),Z2230,Z2230⟩,(R u125 Z3151 125)⟩,⟨⟨Z614,Z5182,Z614,Z614⟩,⟨(R u96 Z1602 96),(R Z6301 u21 21),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),Z7406,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3430⟩,⟨⟨(R Z904 u17 17),Z5393,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1846,Z6534,Z1846,Z1846⟩,⟨(R (R Z2650 u50 50) u51 51),Z7552,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4688,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1196,Z5764,Z1196,Z1196⟩,⟨(R u112 Z2065 112),Z7100,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,Z7833,Z2864,Z2864⟩⟩,⟨⟨Z472,Z5046,Z472,Z472⟩,⟨(R u96 Z1451 96),Z6130,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z7299,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3234 u61 61)⟩,⟨⟨Z664,Z5242,Z664,Z664⟩,⟨(R u96 Z1646 96),(R Z6356 u21 21),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),Z7446,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3496⟩,⟨⟨Z967,Z5485,Z967,Z967⟩,⟨Z1871,Z6584,Z1871,Z1871⟩,⟨Z2679,Z7600,Z2679,Z2679⟩,Z3816⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4776,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1232 96),Z5809,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2145,Z7137,Z2145,Z2145⟩,(R u122 Z2985 122)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5070,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u125 Z1508 125),(R Z6185 u21 21),(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u125 Z2327 125),Z7325,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3318⟩,⟨⟨Z716,Z5267,Z716,Z716⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R Z7477 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3613⟩,⟨⟨(R Z1015 u4 4),Z5551,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1948 u6 6),Z6640,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2754,(R Z7652 u21 21),Z2754,Z2754⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1116 u6 6) u21 21),Z5648,(R (R Z1116 u6 6) u21 21),(R (R Z1116 u6 6) u21 21)⟩,⟨Z1993,(R Z7056 u21 21),Z1993,Z1993⟩,⟨(R (R Z2808 u51 51) u53 53),Z7733,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z334,Z4922,Z334,Z334⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5852,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2193,Z7195,Z2193,Z2193⟩,Z3052⟩,⟨⟨(R Z564 u73 73),Z5141,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1573 32),Z6264,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R Z7375 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3395⟩,⟨⟨Z777,Z5323,Z777,Z777⟩,⟨Z1800,(R Z6468 u21 21),Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z7529 u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4212,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1177,Z5724,Z1177,Z1177⟩,⟨Z2029,Z7085,Z2029,Z2029⟩,⟨Z2834,(R Z7774 u123 123),Z2834,Z2834⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4994,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u32 Z1419 32),Z5934,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2238 u123 123),(R Z7233 u21 21),(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u125 (R Z3156 u121 121) 125)⟩,⟨⟨Z628,Z5186,Z628,Z628⟩,⟨(R u96 Z1606 96),Z6314,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),Z7415,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5413,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u68 Z1851 68),Z6542,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,(R Z7569 u21 21),Z2660,Z2660⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,Z5778,Z1200,Z1200⟩,⟨(R u112 Z2074 112),(R Z7108 u21 21),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2869⟩,⟨⟨(R Z481 u9 9),Z5056,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1458 96),Z6145,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R Z7308 u21 21),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u125 Z3253 125)⟩,⟨⟨(R Z669 u73 73),Z5253,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1651 96),Z6372,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),Z7456,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3503⟩,⟨⟨Z980,Z5499,Z980,Z980⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6596 u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z7608,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4843,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1241 96),Z5814,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u122 Z2165 122),Z7146,(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R u122 Z2991 122)⟩,⟨⟨Z519,Z5083,Z519,Z519⟩,⟨(R u125 Z1512 125),Z6196,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u125 Z2337 125),(R Z7335 u21 21),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3323⟩,⟨⟨Z736,Z5287,Z736,Z736⟩,⟨(R (R Z1736 u33 33) u50 50),Z6428,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2509 113),Z7491,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩,⟨⟨Z1022,Z5561,Z1022,Z1022⟩,⟨(R u70 Z1954 70),Z6660,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7656 u21 21),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1034 68),Z5574,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u70 Z1963 70),Z7037,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2781,(R (R Z7665 u21 21) u123 123),Z2781,Z2781⟩⟩,⟨⟨Z308,Z4877,Z308,Z308⟩,⟨(R u89 Z1281 89),Z5827,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u122 Z2170 122),Z7159,(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u122 (R Z2996 u121 121) 122)⟩,⟨⟨(R Z536 u9 9),Z5107,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1531 32),Z6216,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,(R (R Z7341 u21 21) u123 123),Z2343,Z2343⟩,Z3331⟩,⟨⟨Z741,Z5293,Z741,Z741⟩,⟨(R Z1761 u66 66),(R Z6454 u21 21),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2549 113),(R Z7503 u21 21),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4100,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u70 Z1129 70),Z5681,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2016,Z7062,Z2016,Z2016⟩,⟨Z2818,Z7741,Z2818,Z2818⟩⟩,⟨⟨Z345,Z4927,Z345,Z345⟩,⟨Z1360,Z5861,Z1360,Z1360⟩,⟨Z2205,Z7207,Z2205,Z2205⟩,(R Z3103 u123 123)⟩,⟨⟨(R Z590 u4 4),Z5147,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1578 32),Z6276,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),Z7398,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3415⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5368,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R Z6476 u21 21),Z1818,Z1818⟩,⟨(R Z2626 u123 123),(R Z7537 u123 123),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3665⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4584,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1186,Z5745,Z1186,Z1186⟩,⟨(R u48 Z2045 48),Z7090,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2839,Z7797,Z2839,Z2839⟩⟩,⟨⟨Z389,Z5007,Z389,Z389⟩,⟨(R u32 Z1431 32),Z6113,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),Z7250,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5203,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1634 32),Z6334,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2433 112),(R Z7426 u21 21),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3446⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5464,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u68 Z1857 68),Z6556,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,(R Z7574 u21 21),Z2672,Z2672⟩,Z3763⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4748,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u32 Z1212 32),Z5792,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7113 u21 21),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2882⟩,⟨⟨Z498,Z5061,Z498,Z498⟩,⟨(R u89 Z1498 89),(R Z6162 u123 123),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2286 112),Z7314,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z692 u6 6),Z5260,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1656 96),Z6386,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z7464,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3514⟩,⟨⟨Z989,Z5508,Z989,Z989⟩,⟨Z1920,Z6608,Z1920,Z1920⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7618,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1089 u81 81),Z5583,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u70 Z1970 70),Z7043,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2785,(R (R Z7671 u21 21) u123 123),Z2785,Z2785⟩⟩,⟨⟨(R Z321 u5 5),Z4903,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5835,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2177,(R Z7168 u123 123),Z2177,Z2177⟩,(R u57 Z3003 57)⟩,⟨⟨Z548,Z5122,Z548,Z548⟩,⟨(R u96 Z1546 96),(R Z6245 u21 21),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z7356,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3339⟩,⟨⟨Z761,Z5303,Z761,Z761⟩,⟨Z1770,(R Z6460 u21 21),Z1770,Z1770⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7507 u21 21),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1141 70),Z5692,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2021,(R Z7070 u21 21),Z2021,Z2021⟩,⟨Z2827,Z7750,Z2827,Z2827⟩⟩,⟨⟨Z349,Z4932,Z349,Z349⟩,⟨(R u89 Z1388 89),Z5870,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2219,Z7217,Z2219,Z2219⟩,(R u125 Z3140 125)⟩,⟨⟨(R u68 Z600 68),Z5172,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1599 96),Z6293,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),Z7403,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3425⟩,⟨⟨Z883,Z5386,Z883,Z883⟩,⟨(R Z1843 u4 4),(R (R Z6485 u21 21) u123 123),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2647,(R Z7544 u123 123),Z2647,Z2647⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4656,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1192,Z5758,Z1192,Z1192⟩,⟨(R u112 Z2058 112),Z7097,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2846,(R Z7806 u123 123),Z2846,Z2846⟩⟩,⟨⟨Z459,Z5036,Z459,Z459⟩,⟨(R u96 Z1445 96),(R Z6121 u21 21),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z7266,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3211⟩,⟨⟨Z654,Z5227,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6352,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R Z7430 u21 21),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3488⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5478,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u68 Z1863 68),Z6574,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2676,(R Z7595 u123 123),Z2676,Z2676⟩,Z3810⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4761,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u32 Z1219 32),Z5804,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7131,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z2892⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5067,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u89 Z1503 89),Z6176,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2304,(R Z7320 u21 21),Z2304,Z2304⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u70 Z705 70),Z5264,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6401 u21 21),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2482 112),Z7470,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3572⟩,⟨⟨Z1004,Z5543,Z1004,Z1004⟩,⟨Z1930,(R Z6624 u123 123),Z1930,Z1930⟩,⟨Z2748,(R Z7646 u21 21),Z2748,Z2748⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1094 u81 81),Z5597,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1989,(R Z7051 u123 123),Z1989,Z1989⟩,⟨Z2796,(R Z7678 u21 21),Z2796,Z2796⟩⟩,⟨⟨(R Z326 u5 5),Z4915,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u89 Z1339 89),Z5842,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u122 Z2182 122),(R Z7186 u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z560 u73 73),Z5138,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1557 96),Z6256,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R Z7368 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3392⟩,⟨⟨Z773,Z5309,Z773,Z773⟩,⟨Z1796,(R Z6465 u21 21),Z1796,Z1796⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7523,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4168,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,Z5704,Z1167,Z1167⟩,⟨Z2026,(R Z7080 u123 123),Z2026,Z2026⟩,⟨Z2831,(R Z7764 u123 123),Z2831,Z2831⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z4965,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u89 Z1400 89),Z5887,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2233,(R Z7230 u21 21),Z2233,Z2233⟩,(R u125 (R Z3152 u121 121) 125)⟩,⟨⟨Z618,Z5183,Z618,Z618⟩,⟨(R u96 Z1603 96),(R Z6302 u21 21),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),Z7407,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3433⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5394,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1847,Z6536,Z1847,Z1847⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7555 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4716,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1197,Z5765,Z1197,Z1197⟩,⟨(R u112 Z2067 112),Z7101,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2865⟩,⟨⟨Z475,Z5050,Z475,Z475⟩,⟨(R u96 Z1452 96),Z6132,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z7300,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3235 u61 61)⟩,⟨⟨(R Z665 u73 73),Z5248,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1647 96),Z6362,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z7451 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3498⟩,⟨⟨Z968,Z5486,Z968,Z968⟩,⟨Z1873,Z6586,Z1873,Z1873⟩,⟨Z2680,(R Z7603 u123 123),Z2680,Z2680⟩,Z3817⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4779,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1235 96),Z5811,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2154,Z7138,Z2154,Z2154⟩,(R u122 Z2988 122)⟩,⟨⟨Z512,Z5071,Z512,Z512⟩,⟨(R u89 Z1509 89),(R Z6186 u21 21),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u125 Z2331 125),(R Z7330 u123 123),(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3319⟩,⟨⟨Z720,Z5272,Z720,Z720⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,⟨(R u112 Z2487 112),(R Z7481 u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3614⟩,⟨⟨(R u68 Z1018 68),Z5555,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1950 u6 6),(R Z6646 u123 123),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7653 u21 21),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1119 u6 6) u21 21),Z5649,(R (R Z1119 u6 6) u21 21),(R (R Z1119 u6 6) u21 21)⟩,⟨Z1996,Z7058,Z1996,Z1996⟩,⟨(R (R Z2809 u51 51) u53 53),Z7734,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z4923,Z336,Z336⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5857,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2197,(R Z7200 u123 123),Z2197,Z2197⟩,(R Z3074 u58 58)⟩,⟨⟨Z565,Z5143,Z565,Z565⟩,⟨(R u32 Z1574 32),Z6266,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),Z7377,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5332,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1813,(R Z6469 u21 21),Z1813,Z1813⟩,⟨(R u113 Z2605 113),Z7531,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4232,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1180,Z5733,Z1180,Z1180⟩,⟨(R u48 Z2035 48),Z7086,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2835,(R Z7780 u123 123),Z2835,Z2835⟩⟩,⟨⟨(R u70 (R u68 Z380 68) 70),Z4996,(R u70 (R u68 Z380 68) 70),(R u70 (R u68 Z380 68) 70)⟩,⟨(R u32 Z1420 32),Z6102,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2239 u123 123),(R Z7234 u21 21),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u125 (R Z3157 u121 121) 125)⟩,⟨⟨Z634,Z5189,Z634,Z634⟩,⟨(R u96 Z1607 96),Z6326,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),Z7416,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3439⟩,⟨⟨Z920,Z5414,Z920,Z920⟩,⟨Z1852,Z6544,Z1852,Z1852⟩,⟨Z2662,(R Z7570 u21 21),Z2662,Z2662⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4734,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z5784,Z1201,Z1201⟩,⟨Z2083,(R Z7109 u21 21),Z2083,Z2083⟩,Z2870⟩,⟨⟨(R Z482 u9 9),Z5057,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1466,Z6146,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z7310,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z670 u73 73),Z5255,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1652 96),Z6373,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z7459 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3505⟩,⟨⟨(R Z983 u81 81),Z5501,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6601,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2714 113),(R Z7610 u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4846,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1242 96),Z5815,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2166,(R Z7150 u123 123),Z2166,Z2166⟩,(R u122 Z2992 122)⟩,⟨⟨Z522,Z5096,Z522,Z522⟩,⟨(R u32 Z1520 32),Z6200,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u125 Z2338 125),(R Z7336 u21 21),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3325⟩,⟨⟨Z737,Z5288,Z737,Z737⟩,⟨(R (R Z1737 u33 33) u50 50),Z6432,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2511 113),Z7493,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨(R u68 Z1023 68),Z5562,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u70 Z1957 70),(R Z6668 u123 123),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2764,(R (R Z7658 u21 21) u123 123),Z2764,Z2764⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25921 ok25921)
