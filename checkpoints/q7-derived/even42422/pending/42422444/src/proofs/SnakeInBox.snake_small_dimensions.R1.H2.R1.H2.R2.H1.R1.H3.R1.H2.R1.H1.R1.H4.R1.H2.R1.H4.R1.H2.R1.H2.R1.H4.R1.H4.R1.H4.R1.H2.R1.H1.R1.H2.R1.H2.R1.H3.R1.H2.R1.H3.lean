import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s16508 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 801715503818375176) (lf 1204363) (lf 1204363)) (lf 135801968418967) (lf 16980353243) (lf 9371864809538799108124)) (node (node (lf 927837191354310794) (lf 78067741655054) (lf 927837191354310794) (lf 927837191354310794)) (lf 12819325103) (lf 68727597867061) (lf 9371864823832450269238)) (node (node (lf 120409073885339) (lf 801723200399769622) (lf 120409073885339) (lf 120409073885339)) (lf 59928551710733) (lf 3514795) (lf 88520215658510)) (node (node (lf 59926403964941) (lf 91266713419814) (lf 59926403964941) (lf 59926403964941)) (lf 65426781003847) (lf 3227987) (lf 765703206922960934))) (node (node (node (lf 110511187435657) (lf 9224137723566407106568) (lf 110511187435657) (lf 110511187435657)) (lf 16711622839) (lf 14967038159) (lf 8043744273325080887326)) (node (node (lf 14161207443) (lf 945833992576860174) (lf 14161207443) (lf 14161207443)) (lf 2105533) (lf 139654621749462) (lf 9372081006510169096264)) (node (node (lf 17044242358287) (lf 1125984577425539098) (lf 17044242358287) (lf 17044242358287)) (lf 14027448519) (lf 3244315) (lf 1157562552718147598)) (node (node (lf 96218744414351) (lf 1125997771565334578) (lf 96218744414351) (lf 96218744414351)) (lf 9076770979996205891734) (lf 3285391) (lf 1157562554597195818))) (node (node (node (lf 7453250302387237781643) (lf 76968230027276) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 138001260109995) (lf 2105565) (lf 8043744281021662281772)) (node (node (lf 1252047979033116695) (lf 111055640756244) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 117661570236615) (lf 1702429936701104218) (lf 9372026969911710318676)) (node (node (lf 270353) (lf 909820588183601188) (lf 270353) (lf 270353)) (lf 14027432137) (lf 3244331) (lf 141297311055894)) (node (node (lf 168229171806259) (lf 135247849947204) (lf 168229171806259) (lf 168229171806259)) (lf 16711885001) (lf 3187075) (lf 141300532674630))) (node (node (node (lf 918820095555379338) (lf 76973061996556) (lf 918820095555379338) (lf 918820095555379338)) (lf 12685107381) (lf 68727060930605) (lf 9371765743541136310324)) (node (node (lf 84628054252200188107194376) (lf 97861098684436) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1663051) (lf 14093889002893308837950) (lf 1157540562082611208)) (node (node (lf 101716168335497) (lf 909835981346619428) (lf 101716168335497) (lf 101716168335497)) (lf 46734814781461) (lf 3178821) (lf 1157560354500165658)) (node (lf 12617949362) (lf 120410684874907) (lf 9371864802941729341456) (lf 1157562559697469558)))) (node (node (node (node (lf 303113) (lf 945830694041714696) (lf 303113) (lf 303113)) (lf 9076653869361651925158) (lf 14832803997) (lf 7527046288075924013086)) (node (node (lf 26939175854089) (lf 765690004797423630) (lf 26939175854089) (lf 26939175854089)) (lf 17114325175) (lf 8523817079) (lf 9298140897932261146678)) (node (node (lf 8043492070650799079562) (lf 945838390623109142) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 121509793849485) (lf 3244303) (lf 141296773922830)) (node (node (lf 97318390292621) (lf 801734196724121642) (lf 97318390292621) (lf 97318390292621)) (lf 119311441748167) (lf 3391829) (lf 1157536166049300518))) (node (node (node (lf 109961364504713) (lf 909801896486141960) (lf 109961364504713) (lf 109961364504713)) (lf 67624193450027) (lf 14966972575) (lf 9372026945722454507560)) (node (node (lf 945853788618670227) (lf 801723200399654932) (lf 945853788618670227) (lf 945853788618670227)) (lf 2105521) (lf 139654554370230) (lf 8855419052257054507084)) (node (node (lf 52228882882575) (lf 945840589646626842) (lf 52228882882575) (lf 52228882882575)) (lf 13893197967) (lf 3391773) (lf 10805084180)) (node (node (lf 11745419407) (lf 108859436351556) (lf 11745419407) (lf 11745419407)) (lf 8120901719) (lf 3482023) (lf 141299190497330))) (node (node (node (lf 42333143965709) (lf 891789696731086860) (lf 42333143965709) (lf 42333143965709)) (lf 9224227824150620029098) (lf 974919) (lf 9298239971626505338924)) (node (node (lf 118208171548823) (lf 135247849357332) (lf 118208171548823) (lf 118208171548823)) (lf 1646665) (lf 139654890217658) (lf 9372026973210245202010)) (node (node (lf 1319057) (lf 1125993373518610468) (lf 1319057) (lf 1319057)) (lf 185823505580115) (lf 3162419) (lf 141297311383574)) (node (node (lf 102266796671155) (lf 9076743951245441122378) (lf 102266796671155) (lf 102266796671155)) (lf 67626072694859) (lf 3375485) (lf 141300801044554))) (node (node (node (lf 1171471) (lf 6567806579146423091212) (lf 1171471) (lf 1171471)) (lf 12685058221) (lf 1639371844329504812) (lf 9371864822732938641460)) (node (node (lf 972878685320454280) (lf 111055641018388) (lf 972878685320454280) (lf 972878685320454280)) (lf 181425459019851) (lf 2105473) (lf 141296639574028)) (node (node (lf 163830319906859) (lf 1107994367903711268) (lf 163830319906859) (lf 163830319906859)) (lf 102762089264516544363790356) (lf 3293511) (lf 10805084196)) (node (lf 30239992635415) (lf 8191345281055680184474) (lf 7822230218754297856024) (lf 630578721870413832)))) (node (node (node (node (lf 565261) (lf 1125974681820889096) (lf 565261) (lf 565261)) (lf 9076653868811560468630) (lf 6376087631) (lf 9371765731446508404766)) (node (node (lf 82209907429036952849055752) (lf 78073110495246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96718788214909369626001440) (lf 66528440148023) (lf 8043699252721969889338)) (node (node (lf 15944730714125) (lf 891795194289618966) (lf 15944730714125) (lf 15944730714125)) (lf 990906280989769868) (lf 3490065) (lf 88520216051726)) (node (node (lf 846773498580123788) (lf 93466273546282) (lf 846773498580123788) (lf 846773498580123788)) (lf 135804116164807) (lf 3408225) (lf 801734202965245994))) (node (node (node (lf 10403029131) (lf 1107960283043233800) (lf 10403029131) (lf 10403029131)) (lf 67623924883483) (lf 729169) (lf 7527109346167288709164)) (node (node (lf 46732801155093) (lf 84664811470868) (lf 46732801155093) (lf 46732801155093)) (lf 5167980613) (lf 13872528070710259286072) (lf 9298276018015710412876)) (node (node (lf 7010483411371519295630) (lf 891803990382395428) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5436465225) (lf 3490079) (lf 17247862804)) (node (node (lf 7583703081) (lf 111058459639876) (lf 7583703081) (lf 7583703081)) (lf 8120901705) (lf 3211639) (lf 141300800766020))) (node (node (node (lf 112709673787531) (lf 6272586616372495335436) (lf 112709673787531) (lf 112709673787531)) (lf 9224227823600260169882) (lf 1974441) (lf 9372080991117006307372)) (node (node (lf 118209782210711) (lf 909818389160312852) (lf 118209782210711) (lf 118209782210711)) (lf 12101460473106039078920) (lf 2072701) (lf 9372081028500401651824)) (node (node (lf 100617059377319) (lf 945853783786012708) (lf 100617059377319) (lf 100617059377319)) (lf 120410953375891) (lf 3309875) (lf 1157516374034399258)) (node (lf 29140480991253) (lf 138003542139091) (lf 3506557) (lf 141301337915474))) (node (node (node (lf 1216014782356914191) (lf 7453286323483111211020) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 16980091053) (lf 17047617742) (lf 9372026952319524274228)) (node (node (lf 50031738740763) (lf 135247849619476) (lf 50031738740763) (lf 50031738740763)) (lf 113263389532298) (lf 2105599) (lf 141296639705100)) (node (node (lf 102816082649227) (lf 1126010965704917028) (lf 102816082649227) (lf 102816082649227)) (lf 120960776315090) (lf 3162443) (lf 141300800765988)) (node (lf 93694038668630720082395158) (lf 9224371956382669815962) (lf 9372080980121890029592) (lf 74769206771720)))) (node (node (node (node (lf 1122313) (lf 9224119709167897591816) (lf 1122313) (lf 1122313)) (lf 8120639513) (lf 14967070935) (lf 9371783745845017919518)) (node (node (lf 7674638256168252850312) (lf 765690006542303246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564833) (lf 13798732086666477617206) (lf 9150566947541339553850)) (node (node (lf 103914386186381) (lf 84666959036442) (lf 103914386186381) (lf 103914386186381)) (lf 44535523139599) (lf 3326231) (lf 1157540562485264398)) (node (node (lf 97318524510375) (lf 945849388021465130) (lf 97318524510375) (lf 97318524510375)) (lf 135804116066455) (lf 3514795) (lf 1157536166317735978))) (node (node (node (lf 13624270987) (lf 9076707886164538376200) (lf 13624270987) (lf 13624270987)) (lf 138001528610995) (lf 1827025) (lf 9150503889449974857772)) (node (node (lf 47830836387863) (lf 93461307228180) (lf 47830836387863) (lf 47830836387863)) (lf 5839069255) (lf 69827377979483) (lf 9372081009808703979598)) (node (node (lf 8191210140627843072142) (lf 91267250044964) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7583965257) (lf 3211559) (lf 141297310793750)) (node (node (lf 1466419) (lf 115456506216516) (lf 1466419) (lf 1466419)) (lf 16711885015) (lf 3449251) (lf 141303753916484))) (node (node (node (lf 112710479126669) (lf 765688905285795852) (lf 112710479126669) (lf 112710479126669)) (lf 4094074909) (lf 16712081577) (lf 7822239241346715402292)) (node (node (lf 1253401) (lf 93463052107796) (lf 1253401) (lf 1253401)) (lf 13490512009) (lf 114852675792886373586534460) (lf 141296371138568)) (node (node (lf 12215238823) (lf 7248314404) (lf 12215238823) (lf 12215238823)) (lf 119861130453138) (lf 3350935) (lf 1157536165243994138)) (node (lf 103366442524850) (lf 138003676356819) (lf 6862963493724590800912) (lf 17247928428))) (node (node (node (lf 113811198828687) (lf 945832893065232396) (lf 113811198828687) (lf 113811198828687)) (lf 4228309023) (lf 1974385) (lf 7896107283534492270646)) (node (node (lf 87421711769747) (lf 1126008766681628692) (lf 87421711769747) (lf 87421711769747)) (lf 59928820162635) (lf 3285391) (lf 1157536164304470028)) (node (node (lf 102266259726474) (lf 7305676356389798494246) (lf 102266259726474) (lf 102266259726474)) (lf 14765719765) (lf 3293515) (lf 17247928356)) (node (lf 135802102669479) (lf 6241820701) (lf 9371756723147742019612) (lf 675614715459846152))))) (node (node (node (node (node (lf 1196170) (lf 74771354386440) (lf 1196170) (lf 1196170)) (lf 135802505322663) (lf 14832853149) (lf 7896161312436369653788)) (node (node (lf 1187857) (lf 78069889138702) (lf 1187857) (lf 1187857)) (lf 12819325087) (lf 66528305913909) (lf 7896161326730020814902)) (node (node (lf 102815008776339) (lf 82467935780886) (lf 102815008776339) (lf 102815008776339)) (lf 44535388872717) (lf 3547567) (lf 141296773791758)) (node (node (lf 59926672416805) (lf 1107976775717650470) (lf 59926672416805) (lf 59926672416805)) (lf 47834326425623) (lf 3277139) (lf 1157518573862993958))) (node (node (node (lf 110512261177481) (lf 801715505026449416) (lf 110512261177481) (lf 110512261177481)) (lf 12416622761) (lf 17114587351) (lf 9372026940224896368670)) (node (node (lf 12013756563) (lf 1107963581578117134) (lf 12013756563) (lf 12013756563)) (lf 1515697) (lf 139654621749430) (lf 9298113888429124780108)) (node (node (lf 52228882915351) (lf 765696603612069914) (lf 52228882915351) (lf 52228882915351)) (lf 13893198023) (lf 3277083) (lf 141297310679060)) (node (node (lf 11745452199) (lf 909835981346619460) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061472918) (lf 3375473) (lf 1157533967831318578))) (node (node (node (lf 1155085) (lf 747674506507747340) (lf 1155085) (lf 1155085)) (lf 138001260109979) (lf 2105561) (lf 8855401020266358947884)) (node (node (lf 87421443301523) (lf 115454224138260) (lf 87421443301523) (lf 87421443301523)) (lf 13826064583) (lf 1702428837122097210) (lf 9372081013107238862932)) (node (node (lf 1319071) (lf 945849385739436068) (lf 1319071) (lf 1319071)) (lf 1728595) (lf 3260715) (lf 1157533965952270358)) (node (node (lf 102816619602099) (lf 135247850012740) (lf 102816619602099) (lf 102816619602099)) (lf 1794139) (lf 3219847) (lf 1157560357452955718))) (node (node (node (lf 918828891648401546) (lf 76973598867468) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685107373) (lf 62129722466349) (lf 7822320306140008218676)) (node (node (lf 119307280507017) (lf 891810587452260372) (lf 119307280507017) (lf 119307280507017)) (lf 1486237360290627659) (lf 17114816759) (lf 141296371859464)) (node (node (lf 12416524455) (lf 945864778902454308) (lf 12416524455) (lf 12416524455)) (lf 64327135158293) (lf 3227973) (lf 1157562553523453978)) (node (lf 12617973941) (lf 138003407855771) (lf 9372026932528314974224) (lf 630578715964833800)))) (node (node (node (node (lf 565257) (lf 74774038741000) (lf 565257) (lf 565257)) (lf 9076653869361651925142) (lf 16980353229) (lf 7822230222052832739358)) (node (node (lf 44531361882121) (lf 78069889269774) (lf 44531361882121) (lf 44531361882121)) (lf 12819226783) (lf 69827109511255) (lf 9372026953419035902006)) (node (node (lf 8043618171440365453450) (lf 1107967979624366102) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 120960239378634) (lf 3293455) (lf 1157516373229092878)) (node (node (lf 103915460059277) (lf 891806189405896746) (lf 103915460059277) (lf 103915460059277)) (lf 135804250415303) (lf 3424597) (lf 141298385125414))) (node (node (node (lf 109962438246537) (lf 945830694041976840) (lf 109962438246537) (lf 109962438246537)) (lf 32439015923739) (lf 17114587295) (lf 9372080988917983051816)) (node (node (lf 1946361877) (lf 82467935666196) (lf 1946361877) (lf 1946361877)) (lf 2105505) (lf 66528440393817) (lf 9298140910026889052236)) (node (node (lf 86441664369572614550798358) (lf 1125984577425801242) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14966972615) (lf 3490077) (lf 8657600532)) (node (node (lf 7010555477762724118670) (lf 1107994367903711300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5973385289) (lf 3506545) (lf 1157560356110778418))) (node (node (node (lf 42334217707533) (lf 675616912335618060) (lf 42334217707533) (lf 42334217707533)) (lf 9224227824150620029082) (lf 974887) (lf 9372026947921477763116)) (node (node (lf 118209782161559) (lf 137447141048340) (lf 118209782161559) (lf 118209782161559)) (lf 40136939708425) (lf 1144052860663316666) (lf 9298276025712291807322)) (node (node (lf 1315079681447624741) (lf 97861098684452) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 185823505596499) (lf 3195187) (lf 141297311449110)) (node (lf 100067639189650) (lf 50033349713947) (lf 3391869) (lf 141300801110090))) (node (node (node (lf 25840603766799) (lf 765688907030675468) (lf 25840603766799) (lf 25840603766799)) (lf 12685058205) (lf 1639378441399271468) (lf 7896161325630509187124)) (node (node (lf 1269787) (lf 115454224400404) (lf 1269787) (lf 1269787)) (lf 120410416455883) (lf 1056895) (lf 1157507577001721868)) (node (node (lf 163831125213227) (lf 1126008766681628708) (lf 163831125213227) (lf 163831125213227)) (lf 102762974726248130400632852) (lf 3457353) (lf 17247535140)) (node (lf 65424633258023) (lf 9224371956933029675162) (lf 9371765728147973521432) (lf 639585915219591176)))) (node (node (node (node (lf 303125) (lf 747672309497905160) (lf 303125) (lf 303125)) (lf 8120639543) (lf 6376087583) (lf 8043618172535514284062)) (node (node (lf 79724190736521) (lf 1107963581577854990) (lf 79724190736521) (lf 79724190736521)) (lf 1564861) (lf 8523800663) (lf 9298077849736501100602)) (node (node (lf 85837127663781805736280084) (lf 909809593067536406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120960038027404) (lf 3522833) (lf 141296774184974)) (node (node (lf 103365905588364) (lf 1107978974740906026) (lf 103365905588364) (lf 103365905588364)) (lf 118211661586583) (lf 3440993) (lf 1157522972178006058))) (node (node (node (lf 11476770955) (lf 1125974681821151240) (lf 11476770955) (lf 11476770955)) (lf 138001394393267) (lf 106390194915959185433296928) (lf 7896044227642150830124)) (node (node (lf 46732801187861) (lf 84666958954516) (lf 46732801187861) (lf 46732801187861)) (lf 1459212463857270853) (lf 13872528070710125068344) (lf 9372062994310682837068)) (node (node (lf 8191075032088930599054) (lf 909818389160312868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5436465169) (lf 3178789) (lf 17247928340)) (node (node (lf 7583703057) (lf 1107996566926999620) (lf 7583703057) (lf 7583703057)) (lf 8120901657) (lf 3252619) (lf 115459526115396))) (node (node (node (lf 95118293049483) (lf 6567734521552385032204) (lf 95118293049483) (lf 95118293049483)) (lf 1548349) (lf 2040009) (lf 9372026949020989390894)) (node (node (lf 963870386017198226) (lf 945847186716147732) (lf 963870386017198226) (lf 963870386017198226)) (lf 114912455614601) (lf 68727732084845) (lf 9372081032898448162936)) (node (node (lf 100067236446375) (lf 108856349327396) (lf 100067236446375) (lf 100067236446375)) (lf 119861130461395) (lf 3326259) (lf 1157518573057687578)) (node (lf 64324987412517) (lf 121510733439131) (lf 3359103) (lf 141301337981010))) (node (node (node (lf 1216014783430656015) (lf 9224173754562449391628) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16980091037) (lf 17047617710) (lf 9372080995515052818484)) (node (node (lf 1270064574955225115) (lf 137447141310484) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 119860459298954) (lf 2105597) (lf 1157518572118163468)) (node (node (lf 102266259734699) (lf 115456506216484) (lf 102266259734699) (lf 102266259734699)) (lf 120960776315090) (lf 3195211) (lf 115459526115364)) (node (lf 93696104730989123407757334) (lf 1810525) (lf 6715326497336932417564) (lf 765686706262409224)))) (node (node (node (node (lf 22541666230281) (lf 765686708007419912) (lf 22541666230281) (lf 22541666230281)) (lf 12416639157) (lf 14967070927) (lf 9298077834343338311710)) (node (node (lf 7674638256168252833928) (lf 7453250295785603809294) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2105535) (lf 140204444672215) (lf 9372026955618059157562)) (node (node (lf 990895282853224602) (lf 891797393312612378) (lf 990895282853224602) (lf 990895282853224602)) (lf 43435743043599) (lf 3408153) (lf 141296774512654)) (node (node (lf 11879702699) (lf 909824986230325298) (lf 11879702699) (lf 11879702699)) (lf 9076798002144061571270) (lf 3539297) (lf 1157540564364312618))) (node (node (node (lf 11476885643) (lf 1125974681821544456) (lf 11476885643) (lf 11476885643)) (lf 138001528610987) (lf 2105567) (lf 9298077842039919706156)) (node (node (lf 47832447000599) (lf 97859890610196) (lf 47832447000599) (lf 47832447000599)) (lf 5839118407) (lf 69827377979451) (lf 9298122900026426048596)) (node (node (lf 270367) (lf 1107976775717404708) (lf 270367) (lf 270367)) (lf 7583965201) (lf 3227943) (lf 1157516373765963798)) (node (node (lf 32439284441139) (lf 1108000964973576260) (lf 32439284441139) (lf 32439284441139)) (lf 14564384921) (lf 3473785) (lf 1157536168196784198))) (node (node (node (lf 112711552868493) (lf 76970377641996) (lf 112711552868493) (lf 112711552868493)) (lf 8389107765) (lf 16711753897) (lf 8043600170231632674868)) (node (node (lf 13745439023113) (lf 945849385739436052) (lf 13745439023113) (lf 13745439023113)) (lf 14027399305) (lf 140754468700348) (lf 88519813136392)) (node (node (lf 1384489) (lf 7785185316) (lf 1384489) (lf 1384489)) (lf 64327403610195) (lf 3408193) (lf 945844442769276954)) (node (lf 103366442524850) (lf 138003676356811) (lf 9371765723749927010320) (lf 141303753916524))) (node (node (node (lf 783713206245908618) (lf 76973062258700) (lf 783713206245908618) (lf 783713206245908618)) (lf 8523341879) (lf 1657395039200706608) (lf 9371846809433940754486)) (node (node (lf 102814874558611) (lf 135247850012692) (lf 102814874558611) (lf 102814874558611)) (lf 59928551710789) (lf 3350935) (lf 141296640294924)) (node (node (lf 1417261) (lf 801731997700866086) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 3342667) (lf 141303753916452)) (node (lf 105015642841255) (lf 8389369885) (lf 7896026204447548293148) (lf 693629111821877256))))) (node (node (node (node (node (lf 106505) (lf 891787497707962376) (lf 106505) (lf 106505)) (lf 135801968320663) (lf 14832804045) (lf 9372026939125384740892)) (node (node (lf 9346855575561) (lf 693632412504244238) (lf 9346855575561) (lf 9346855575561)) (lf 17114325179) (lf 1675407239156768820) (lf 9371900852629469298742)) (node (node (lf 120407194820755) (lf 891795194289356822) (lf 120407194820755) (lf 120407194820755)) (lf 59928551661581) (lf 3383707) (lf 1157507577135939598)) (node (node (lf 59927477723173) (lf 891803992932794406) (lf 59927477723173) (lf 59927477723173)) (lf 65426781003799) (lf 3293523) (lf 1157522971909570598))) (node (node (node (lf 110512261243017) (lf 7453286321284087955464) (lf 110512261243017) (lf 110512261243017)) (lf 12416622745) (lf 14967038111) (lf 9372080983420424912926)) (node (node (lf 14161240211) (lf 891790799330131982) (lf 14161240211) (lf 14161240211)) (lf 1515681) (lf 136356019486902) (lf 9371900864724097204300)) (node (node (lf 52228882915343) (lf 801725400631099418) (lf 52228882915343) (lf 52228882915343)) (lf 113813078204559) (lf 3293467) (lf 141297579147284)) (node (node (lf 11745452175) (lf 945864778902454340) (lf 11745452175) (lf 11745452175)) (lf 9076798001593970114710) (lf 3441009) (lf 1157536166854606898))) (node (node (node (lf 1946296333) (lf 801717702841499660) (lf 1946296333) (lf 1946296333)) (lf 138001260044443) (lf 2105553) (lf 9298122878036193493036)) (node (node (lf 100615582834835) (lf 7248052244) (lf 100615582834835) (lf 100615582834835)) (lf 14362935495) (lf 1702429936633724986) (lf 9372026971011221946454)) (node (node (lf 1319069) (lf 93465736462372) (lf 1319069) (lf 1319069)) (lf 50033618231379) (lf 3309867) (lf 1157536164975558678)) (node (node (lf 100617462112403) (lf 1126035154961088580) (lf 100617462112403) (lf 100617462112403)) (lf 51133398278219) (lf 3244411) (lf 1157562556476244038))) (node (node (node (lf 918828892453707914) (lf 1107962482066227212) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685107357) (lf 68726792233005) (lf 7822338320538517733428)) (node (node (lf 972878685320454294) (lf 1125997771565187092) (lf 972878685320454294) (lf 972878685320454294)) (lf 181424653697099) (lf 17114816735) (lf 141296371925000)) (node (node (lf 11342766217) (lf 108858899480612) (lf 11342766217) (lf 11342766217)) (lf 64327672045589) (lf 3260741) (lf 141298384551972)) (node (lf 1499191) (lf 138003407790235) (lf 9372080975723843518480) (lf 630578717038575624)))) (node (node (node (node (lf 172045) (lf 74774575611912) (lf 172045) (lf 172045)) (lf 9076626847213796245654) (lf 14832738461) (lf 6863008537417445982238)) (node (node (lf 82209907429036952849072140) (lf 891790796242845710) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 17114325151) (lf 69827109511223) (lf 9372062982216054931510)) (node (node (lf 8043618172539877081226) (lf 747680006079299606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 990906280989769868) (lf 3375377) (lf 1157518572252381198)) (node (node (lf 103365905588394) (lf 909820588183814186) (lf 103365905588394) (lf 103365905588394)) (lf 119311441649815) (lf 3473749) (lf 141298385190950))) (node (node (node (lf 109962438312073) (lf 74774039003144) (lf 109962438312073) (lf 109962438312073)) (lf 67623924949035) (lf 778329) (lf 9297969755648862617644)) (node (node (lf 29139004497941) (lf 891795194289242132) (lf 29139004497941) (lf 29139004497941)) (lf 9445588753034933305504) (lf 66528440393785) (lf 9298239989218691383372)) (node (node (lf 86441664369572614550798350) (lf 801731996492808228) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 13893165199) (lf 3359007) (lf 17247535124)) (node (node (lf 7583703085) (lf 945866977925742660) (lf 7583703085) (lf 7583703085)) (lf 8120901717) (lf 3539313) (lf 1157562555134066738))) (node (node (node (lf 42334217805837) (lf 675616914483101708) (lf 42334217805837) (lf 42334217805837)) (lf 9224227824150619963546) (lf 581671) (lf 9298276000423524368428)) (node (node (lf 100615985488019) (lf 765703198936973332) (lf 100615985488019) (lf 100615985488019)) (lf 12101460469257547055112) (lf 138555311210682) (lf 9372081016405773746266)) (node (node (lf 1368103) (lf 891810587452260388) (lf 1368103) (lf 1368103)) (lf 120410953392339) (lf 3227955) (lf 1157560354231730198)) (node (lf 102266662445202) (lf 67626072694811) (lf 3416479) (lf 1157560357721391178))) (node (node (node (lf 43432789811215) (lf 9224137725765430362124) (lf 43432789811215) (lf 43432789811215)) (lf 16980091061) (lf 16174932143) (lf 9298113875234985246772)) (node (node (lf 32437673631771) (lf 7248314388) (lf 32437673631771) (lf 32437673631771)) (lf 113813212455051) (lf 1056889) (lf 1157509776025010188)) (node (node (lf 163831125229611) (lf 945866977925742628) (lf 163831125229611) (lf 163831125229611)) (lf 102762974726248130400518164) (lf 3490121) (lf 108862456250404)) (node (lf 65424633258007) (lf 9224371956933029609626) (lf 9371864807339775852568) (lf 639585916293333000)))) (node (node (node (node (lf 565269) (lf 747672312182259720) (lf 565269) (lf 565269)) (lf 8120639541) (lf 6376054815) (lf 9150422816960100646942)) (node (node (lf 114908697043081) (lf 747675608032788494) (lf 114908697043081) (lf 114908697043081)) (lf 1564857) (lf 8523800631) (lf 7896161328929044070458)) (node (node (lf 85837127663781805736280076) (lf 945838390623371286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 120960239378572) (lf 3211543) (lf 1157533965415399438)) (node (node (lf 1433647) (lf 1125993373518823466) (lf 1433647) (lf 1433647)) (lf 135804116164759) (lf 3473761) (lf 141298653233194))) (node (node (node (lf 13624254603) (lf 891787500795248648) (lf 13624254603) (lf 13624254603)) (lf 138001394393259) (lf 1827037) (lf 7896125292435443646508)) (node (node (lf 1237015) (lf 909811792090447892) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 1153058410315055288) (lf 9372081008709192351820)) (node (node (lf 8191210140627843104918) (lf 945847186716147748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7583965261) (lf 3227941) (lf 141304022384660)) (node (node (lf 11879702701) (lf 1126010965704917060) (lf 11879702701) (lf 11879702701)) (lf 14564384981) (lf 3408249) (lf 17247862852))) (node (node (node (lf 112710479093899) (lf 693631312992616460) (lf 112710479093899) (lf 112710479093899)) (lf 4094124061) (lf 2039977) (lf 7379517383576880857140)) (node (node (lf 963870386419859607) (lf 91267250044948) (lf 963870386419859607) (lf 963870386419859607)) (lf 14564270279) (lf 68727732019293) (lf 141303753916449)) (node (node (lf 11678318759) (lf 111055641018404) (lf 11678318759) (lf 11678318759)) (lf 117661972979858) (lf 3359031) (lf 1157522971104264218)) (node (lf 64324987412501) (lf 138003542139083) (lf 3383707) (lf 1157560358258262098))) (node (node (node (lf 1216014783430770703) (lf 891789696731480076) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1564735) (lf 16107815086) (lf 8043618185729653817398)) (node (node (lf 1270064576834273307) (lf 945864778902454292) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 119860593516682) (lf 2105593) (lf 88520081833996)) (node (node (lf 95669055742090) (lf 1126015363751493668) (lf 95669055742090) (lf 95669055742090)) (lf 14497259730) (lf 3244363) (lf 141301337702436)) (node (lf 101717107957927) (lf 6241869909) (lf 6862963500321660567580) (lf 74771354255368)))) (node (node (node (node (lf 40133852274697) (lf 765686710691774472) (lf 40133852274697) (lf 40133852274697)) (lf 12416639145) (lf 17114587355) (lf 7896161313535881281566)) (node (node (lf 10403111059) (lf 891790796243107854) (lf 10403111059) (lf 10403111059)) (lf 1548473) (lf 136905775308983) (lf 9372080998813587701818)) (node (node (lf 8117414157133615939724) (lf 909811792090529818) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 52232104534031) (lf 3490073) (lf 141296774578190)) (node (node (lf 11879702695) (lf 945853783786160178) (lf 11879702695) (lf 11879702695)) (lf 8191327264458147414166) (lf 3178861) (lf 141298653560874))) (node (node (node (lf 13624369291) (lf 639588115316588556) (lf 13624369291) (lf 13624369291)) (lf 138001528610971) (lf 1810649) (lf 9371864818334892130348)) (node (node (lf 1252047977422454807) (lf 4563697684) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1468220762757857351) (lf 68727731871803) (lf 9298140914424935563348)) (node (node (lf 270365) (lf 93463052107812) (lf 270365) (lf 270365)) (lf 14027448525) (lf 3162411) (lf 1157518572789252118)) (node (node (lf 168228903354419) (lf 1126015363751493700) (lf 168228903354419) (lf 168228903354419)) (lf 14564368585) (lf 3506553) (lf 1157540566243360838))) (node (node (node (lf 112711552966797) (lf 891789696731217932) (lf 112711552966797) (lf 112711552966797)) (lf 4094009373) (lf 136355549610152) (lf 8855256909476329340980)) (node (node (lf 84628054252200188107210772) (lf 93466273333268) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 14564270217) (lf 2089087) (lf 74771354361864)) (node (node (lf 97318121824393) (lf 135247849619492) (lf 97318121824393) (lf 97318121824393)) (lf 64327672045651) (lf 3522881) (lf 1157540563290570778)) (node (lf 103366442524850) (lf 138003676356763) (lf 8043699229632225706000) (lf 141304022384748))) (node (node (node (lf 927828394321764490) (lf 76973599129612) (lf 927828394321764490) (lf 927828394321764490)) (lf 8523341855) (lf 1657395039200477232) (lf 7896125297933001785398)) (node (node (lf 120407060603027) (lf 747680004066017302) (lf 120407060603027) (lf 120407060603027)) (lf 42336231399437) (lf 3416479) (lf 141296640360460)) (node (node (lf 24741897609229) (lf 909818389160558630) (lf 24741897609229) (lf 24741897609229)) (lf 48934106587207) (lf 3162451) (lf 137449758998564)) (node (lf 100617327796375) (lf 14832853205) (lf 9371765730346996776988) (lf 693629113969360904))))) (node (node (node (node (node (lf 172041) (lf 909801896485879816) (lf 172041) (lf 172041)) (lf 7010591510958326464662) (lf 16980353237) (lf 9372080982320913285148)) (node (node (lf 26939175854093) (lf 747675606019506190) (lf 26939175854093) (lf 26939175854093)) (lf 12819292335) (lf 2023543) (lf 8043744286519220420662)) (node (node (lf 6862900449933387776138) (lf 909809593067274262) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 114912724082829) (lf 3211535) (lf 1157509776159227918)) (node (node (lf 59926403915789) (lf 891803993469665318) (lf 59926403915789) (lf 59926403915789)) (lf 65426780905495) (lf 3342675) (lf 141298384797734))) (node (node (node (lf 92369178460297) (lf 891787497708224520) (lf 92369178460297) (lf 92369178460297)) (lf 1531963) (lf 17114587343) (lf 9371765736944066543656)) (node (node (lf 14161436819) (lf 82465788182548) (lf 14161436819) (lf 14161436819)) (lf 2105529) (lf 1144050661371592886) (lf 9298122895628379537484)) (node (node (lf 34636696838159) (lf 909811792090791962) (lf 34636696838159) (lf 34636696838159)) (lf 122609439694991) (lf 3375389) (lf 10804822036)) (node (node (lf 12819226791) (lf 108858899480644) (lf 12819226791) (lf 12819226791)) (lf 5973401685) (lf 3457393) (lf 141299190431794))) (node (node (node (lf 24740957921293) (lf 76970377510924) (lf 24740957921293) (lf 24740957921293)) (lf 7010609527555859234970) (lf 9445732885817342951584) (lf 9371909854331165917228)) (node (node (lf 118207768879251) (lf 7784923156) (lf 118207768879251) (lf 118207768879251)) (lf 14362984647) (lf 139654890217690) (lf 9372081014206750490710)) (node (node (lf 1319065) (lf 1107978974740693028) (lf 1319065) (lf 1319065)) (lf 185823237144659) (lf 3326251) (lf 1157540563022135318)) (node (node (lf 102816619585683) (lf 108859436662854) (lf 102816619585683) (lf 102816619585683)) (lf 52232909905995) (lf 3277179) (lf 1157540566511796298))) (node (node (node (lf 918828892453732493) (lf 1125976880844144652) (lf 918828892453732493) (lf 918828892453732493)) (lf 16980091067) (lf 1639378441600868396) (lf 9298077846437966217268)) (node (node (lf 7969822190145161576584) (lf 108856349327380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 181425459003467) (lf 9445881521099733975230) (lf 1157503178955145228)) (node (node (lf 1400875) (lf 108859436351524) (lf 1400875) (lf 1400875)) (lf 64327135043605) (lf 3211591) (lf 141298653020196)) (node (lf 65424767508503) (lf 9224371956933029675210) (lf 6715326495137909162008) (lf 630578719186059272)))) (node (node (node (node (lf 303117) (lf 1107960283042971656) (lf 303117) (lf 303117)) (lf 9076653869361651826838) (lf 6376087639) (lf 9150404802561591132190)) (node (node (lf 82209907429036952849072136) (lf 945833992576598030) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 516145) (lf 8121147479) (lf 9372080996614564446262)) (node (node (lf 1286173) (lf 765694404588814358) (lf 1286173) (lf 1286173)) (lf 114362968260748) (lf 3440913) (lf 1157522970298957838)) (node (node (lf 96768634470540) (lf 945849385739649066) (lf 96768634470540) (lf 96768634470540)) (lf 122609976631495) (lf 3318163) (lf 1157560355305472038))) (node (node (node (lf 9597722763) (lf 74774575874056) (lf 9597722763) (lf 9597722763)) (lf 67623924949019) (lf 761937) (lf 9371765739143089799212)) (node (node (lf 46731190542357) (lf 1107967979624251412) (lf 46731190542357) (lf 46731190542357)) (lf 46734412161093) (lf 113643749955258445950812216) (lf 9372026965513663807564)) (node (node (lf 86441664369572614550765582) (lf 91264028819492) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8191291231262545068174) (lf 3408159) (lf 141301337702420)) (node (node (lf 3288670225) (lf 111057922768964) (lf 3288670225) (lf 3288670225)) (lf 5973385241) (lf 3178869) (lf 141300532297796))) (node (node (node (lf 95117487743115) (lf 693631310845132812) (lf 95117487743115) (lf 95117487743115)) (lf 9224218816401005428890) (lf 1974473) (lf 9372062976718496792620)) (node (node (lf 118208171532435) (lf 91264028819476) (lf 118208171532435) (lf 118208171532435)) (lf 12101460473106039095304) (lf 139654822838458) (lf 9372063014101892137072)) (node (node (lf 1324087980348211239) (lf 909824986230177828) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 118211795902611) (lf 3277107) (lf 141297579229210)) (node (lf 102266796662930) (lf 67626072629275) (lf 3441021) (lf 1157562556744679498))) (node (node (node (lf 1215997190170869775) (lf 801717704049704972) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 12684992669) (lf 17114456239) (lf 9371900851529957670964)) (node (node (lf 50029859676187) (lf 7785185300) (lf 50029859676187) (lf 50029859676187)) (lf 120410416439435) (lf 1056881) (lf 88520081571852)) (node (node (lf 102816082665643) (lf 111058459639844) (lf 102816082665643) (lf 102816082665643)) (lf 120960776315090) (lf 3539273) (lf 141300532297764)) (node (lf 65424633159703) (lf 9224362949183415074970) (lf 9372026936926361485336) (lf 639585918440816648)))) (node (node (node (node (lf 565285) (lf 747672312719130632) (lf 565285) (lf 565285)) (lf 8120639529) (lf 8523603999) (lf 9297996769550045495326)) (node (node (lf 7674638256168252850316) (lf 747675611254013966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564849) (lf 7986667575) (lf 9298113878533520130106)) (node (node (lf 85837127663781805736230924) (lf 891795196839772182) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1695823) (lf 3293463) (lf 1157536164438687758)) (node (node (lf 25841409253391) (lf 891806192492920874) (lf 25841409253391) (lf 25841409253391)) (lf 135804653068487) (lf 3490145) (lf 1157533967294447658))) (node (node (node (lf 11476787339) (lf 909801899304763400) (lf 11476787339) (lf 11476787339)) (lf 138001394393243) (lf 1827033) (lf 8043699245025388494892)) (node (node (lf 30238650343447) (lf 91262015537172) (lf 30238650343447) (lf 30238650343447)) (lf 5302198343) (lf 2056315) (lf 9372026966613175435342)) (node (node (lf 8191210140627843104910) (lf 91266713174052) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436448785) (lf 3309861) (lf 88520752660502)) (node (node (lf 11879686313) (lf 115455969345604) (lf 11879686313) (lf 11879686313)) (lf 14564384969) (lf 3424633) (lf 17247928388))) (node (node (node (lf 95118293082253) (lf 9224065668171392303116) (lf 95118293082253) (lf 95118293082253)) (lf 4094074925) (lf 1646761) (lf 7527091336166825705524)) (node (node (lf 963870386419851410) (lf 1107976775717404692) (lf 963870386419851410) (lf 963870386419851410)) (lf 119310502125705) (lf 114852675792889672658288700) (lf 1157502079175065608)) (node (node (lf 12215189671) (lf 115454224400420) (lf 12215189671) (lf 12215189671)) (lf 119860996235410) (lf 3522871) (lf 1157533966220705818)) (node (lf 64324987297813) (lf 138003542139035) (lf 3506559) (lf 1157562557281550418))) (node (node (node (lf 113811198697611) (lf 909804095509397516) (lf 113811198697611) (lf 113811198697611)) (lf 4228341791) (lf 139654084542638) (lf 9297996782744185028662)) (node (node (lf 1270064576834289691) (lf 108859436351508) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1679437) (lf 2105585) (lf 141296639967244)) (node (node (lf 102266125508746) (lf 1126035154961088548) (lf 102266125508746) (lf 102266125508746)) (lf 14765695186) (lf 3260747) (lf 17247862820)) (node (lf 101717107859607) (lf 8389369947) (lf 7527046286976412385308) (lf 675614713312362504)))) (node (node (node (node (lf 92919001391241) (lf 765686711228645384) (lf 92919001391241) (lf 92919001391241)) (lf 12416639129) (lf 14967070879) (lf 8043735266125826129950)) (node (node (lf 12013723795) (lf 909805195021025294) (lf 12013723795) (lf 12013723795)) (lf 1548465) (lf 140204310192311) (lf 9372026963314640552008)) (node (node (lf 990895282853224588) (lf 945840589646364698) (lf 990895282853224588) (lf 990895282853224588)) (lf 14027448523) (lf 3195163) (lf 1157560353694859278)) (node (node (lf 105015105904807) (lf 1107983372787417138) (lf 105015105904807) (lf 105015105904807)) (lf 9076798002144061571222) (lf 3244397) (lf 1157560355573907498))) (node (node (node (lf 13624500363) (lf 639588117464072204) (lf 13624500363) (lf 13624500363)) (lf 102816351084699) (lf 1810641) (lf 7896161321232462676012)) (node (node (lf 1252047979033067543) (lf 108856349065236) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 118211393167559) (lf 69827243499579) (lf 9298239993616737894484)) (node (node (lf 270361) (lf 891806189405683748) (lf 270361) (lf 270361)) (lf 14027448521) (lf 3195179) (lf 1157522970835828758)) (node (node (lf 168229171789875) (lf 7785513028) (lf 168229171789875) (lf 168229171789875)) (lf 14564368537) (lf 3539321) (lf 141300532609094))) (node (node (node (lf 774704907479523466) (lf 909804095509135372) (lf 774704907479523466) (lf 774704907479523466)) (lf 8389107741) (lf 68727060930637) (lf 9297978767246163886132)) (node (node (lf 84628054252200188107210760) (lf 1107978974740693012) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 972891882211819656) (lf 69827243728959) (lf 74775448289288)) (node (node (lf 11879653543) (lf 137447141310500) (lf 11879653543) (lf 11879653543)) (lf 64327135158341) (lf 3547567) (lf 141297579819034)) (node (lf 12349513906) (lf 138003407855819) (lf 9298077826646756917264) (lf 141303753916532))) (node (node (node (lf 927837190414786698) (lf 1107962482066489356) (lf 927837190414786698) (lf 927837190414786698)) (lf 12819325111) (lf 68727597867093) (lf 9298077847537477845046)) (node (node (lf 102814874558603) (lf 765694402843934742) (lf 102814874558603) (lf 102814874558603)) (lf 59929625469003) (lf 3449251) (lf 1157562552583929868)) (node (node (lf 59926403964965) (lf 945847186716393510) (lf 59926403964965) (lf 59926403964965)) (lf 52232641470535) (lf 3195219) (lf 141304022384676)) (node (lf 135801968418983) (lf 14832853197) (lf 8043699236229295472668) (lf 765686706262540296))))))
set_option maxRecDepth 524288 in
private def p16508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bc35b87070eb20c6c3ab468b88820aac1508685013a046a2e6c44105560a842e6468585560a9c22180e48d0300e4001467b89ee13c40d48472822f097c08b44d989021362334c215096519860ad845c8bb71ea43c682a705361d2c10385da8b87038428781168b63170c2d8465d868e27840de462f89ea13c4317463d80622882317c399094117b63df87d107021f6a088c4f709e613c408885ed0da1189e04d85e28c031ee417d87cc8bfb0e7425045ed88c619422f5c4f309e213dc368844505560aa4150809b03261794328804b08c61bea088c4f709e204422f0c7ab13ba1e3a088c45f08ca192a087c5eb0bc213c427b86af09e61ad408884610c7a043c27a86b30886110415382a103c602341b986690bda1a942fcc4810cb917ae2f084f109ee1abc27986b50222118431e810f0f45178627884f30d6a13d435982a70542076c33484810ef21ea40e8873282231ddc009873080cf13c427986b509ee1abc15482a1032618f408885e100ce28bc30045db83d20172088c4f709e21abc27986b505420aa40c9863d08c205f422282ab012e00dc00184f1145e180427b86af09e61ad415082a9032618f423086fb0eee0a9c39881110ebe028c3d381d903a219a22e6c031023516ee22282ab0552008c04d456b8b7612ca287c5290b9a146a087c2a90542064c019818c80cf043c0bd8461008e019c37d447b814a000a157c5a90ad5049605880af0bf1034e15382a103c5017651c805c811b110c15582a713a2039202ec4f309e21a3c27a868d0d0a11fc27b868b01a619ec2228441054e0a840928681062a010c3ec84610c5e016c02e85db0bfa023410a847a824b117c15787b481a713c427a868d09ee1a2c279868f024a1a0422f80d30a1d11ee0f1866081a711ec00c8443088a0b7c27884f70d1613cc34781250d02117c22082ab054e1cc407483710bd6036c3a480a10726034a287c68508fe1f62092c50f0fb213c427a868d09e61a3c221844108fe0492308c0350005143e23d801909e213dc34584f30d1e1114221844108c2189c3178a350bb60c54021805d0bfa0234092c3790d09023627984f10d1e097c1fd84f70d160cec0d9814109ea1a3427482ab08fe0eb425985b50b6e13f427f85290a1e164c08a808d086603ac092806914421842371c03d000511ee3138a3908f5189e27884f50d1a110c15582a70432189c07485ea88f713c427a868d0d0a13cc347847f0dca13c427a868d0d0a0eb4279868f08fe13a425985b709fe143c27b868b08f6117c34084610c5e11142208a3b062a010c02d85db028228da23dc4f109ea1a3427b868b09e61a3c27486e3147611ec2d284ff0b6e189c51c868508fe0eb42594627842e086431380250bd511ee27884f70d1613a423d4a3b836206cc31380230bb528e6221844106f128de19d80908f8f0f3c3e344d984b6136251ac44505560aa402d809a9467028c1264a318236028c001417d8f3a1bec0be8776945f110415582a1023d28b6150829b00ee092a50ec243143928ae27b84f108e128a61218106944f0e4c1634a2587920d22511c4f108e5288614d843b026d287e0a2811a943b028c0e74589886616241b645d38a0a174c2704a1b89e213dc23940ff828a046c07dc0fb01fe000a132c14504ca09fc1564a198062000a37bc3bd06e51bd637a86f70559285e1c182bc942b112c4784a138062017a508c22d0381166e281859a82a305441034a0f89fe16da206c145081a017408e45898b2217342c445978a02165c2194a0d8016282e00388bc8a3f147c28ac5c30a2928264ba83cb12e1281e1a48a0581ee1604290c5b30a4126263b5876905591dfe117898883f708e40fd81ce8ddf1bc437782ac8efb1df43bf82ac9407051c07384430559280601980028f2309a40db82ac8263050c09847838f261e4415647818f021e0c15649ff8a4627f62d0854293f7001c00580091179275e17289d702d5039e0a380e693f30d244fbc2e713eb15d42c049f3800a211a284c5b30a1127c605388c293df09040bc49ed89c612a2275c4e308e1138627584e089f303dc29184f90aee0ba22e2c5b30b8927ae004894a8b3b17042ce4657888210ec05380a307d501de0a684f709e613c4220843b05520a6c32b84c7099209042388473035601dc19483e90f47029c00145698b1e15a22a3c19702d913ee27d85468cbf0ba44eb816c8caf053427b84f509e613c4220843b0cae131c264865f08e2128425183c3044e0fa41bd81e506461e8c4f1844d0f791e8e22687a28caf112c32b49df824203dc03a851f0a0f170c283465788760a6c15584f109ee11cc15084f30992091c0d28137098e11c40a682a70412111422087ab089a1f0c19187df03b61dec3ed830b07d2074c4f489df0cad27a6222843b07be0284197839301ad15d62d9857493cf120423f89e5837e27841a445858b1e16122c1c5a10b05278e1a581c113c316142c7855093bf07ac4ee465f89ea13c4153829b0942128c1ca82068cbb02c4399465789ee13cc32b865d08be197a4eec1e90e9914ce2e0853293b7074c0df49d98b42153a4ebc5450af3163c2bc49d585f60b9a2b0c5c10ac1274e27a84f10722128203fc02f012601fa4e8c09f0005273e01780028acf170c2b345418b6615024e6c44b0f9914e62e18538939713dc27881a308e5) (ReplayFast.packedGroup 6 0x44c29484fd0a36164407084330032022c3134067804a02d427884f708860aac15380c509e213dc033808d0d8202bc392406789e213dc14d843b004a02d415581350c460a8409180ed0d36021c06386c1019217bc0578067096e022412640c9804a02d434240c789e213dc01280b50556110c153808d018b03942f7408d89e213dc14d843b004a02d415581350c46110c22080b90d8a0d341b7408789e213dc14d843b004a02d415581350c4603b434d82a1010e092c1ef80a880cf13cc27884f70da2097c1fd813d009e13d436784e9088a0aac154847f075a135c2e585cf0ba213f427f85010a3616442c5852b08660db408b830300ce0bac35b83330662178c34f809b0b76008400c86290bde085c0704087816a13dc278844305560a9c0e3805d01ca02dc2f74025811a013c27b84f1088a110415482a705420a6c0c983110c96021c06386ef02fe1bcc01f800309e613c427b86d1004a13f4294804f0dd60a9c15080c5013e17bc0ec82130ce1031e04384f109ee013c15082a90326192c2208445011a0c4415580470302061c2f187670e72025c01f800302ea05dc04e809f034228b43b2408789e213dc01284fd0b9613cc36883fb09ea1b3c27484d9010d023602784f709e20aa4150810f0326192c088804d0df5022601f8002804b13c427b8025010f034c3384051811a0762012c55b0a5e146c27984f109ee1b4412f813d009e13d436784e9088a0aac154821500a217bc063842d07520ec4362869f0d0a0324065862300ba09e4148812f00d2025c2f1808909ee13c422182a7051e06bc0438629025e009431180c901cd022627884f709ea1b3c06383b10d3e0ea4362842d0a3601442f782150ab614bc27986d104be04f402784e90dd60324065862300ba09e4148812f035e022431480250dad031e27884f709ea1b3c10a84f30da212042da84e90965014610a813d076602b406e404f89e613c427b86d109ea1b3c02180c70bde04fc1d9821901a619c402780d7009e13c427b80510c46031c2f7813f08820aac150811b01d600c407d812500061a6c2e480fd04ee1414364852d082604aa092c4f309e213dc36884f50d9e034c338848104b613a401880fb00061a6c07e86c907ee12f426b404f89e613c427b86d109ea1b3c06986710902014431180c70bde08641d9804309d20a9c14d80b5016e0174027820b090e12bc2da84fd0a52084c30281f3006204940014213827e0fec056811683e7110415582a10235013e27b84f1018e17bc028862301721b1405a80d30ce2013c221844108760aac15081f1073e029c001802f0062140c056872502421c0a0f8c4f509e207fc25140cd827e170a05dc09d1431014605d8051000610ec155829b013e028c09a405181760a9c14d805103e2082c066800283e302ec00184f109ee0a6c21d82ab00a2013c1028135018e17bc092c0a501f1014627884f50946014207cc4f309e213dc36884f50d9e110c22082a7054207741b9841480a3017405d80510005035e30283fb015a045c28780dc80a313c427a84f70d9e110c21d82ab0536014424886c5019e0e7c052813481770aac017863c80a313c427b80c70bde110c21d8051013a02943a6839f0175014621d82ab0536014409a406b88820aac15080f90235014627884f700a1013e27884f701ae013c0018051818e04942f7404f89ee13c415582a9053600cc0178031042606ac51086530c4601ac2f18051009e043c088879d03e21e2a092c4f309e213dc36884f50d9e110c22082ab054e0a8404f80a1013a07741b9811b0ce21b0409284810e65035e27884f7018e17bc06b81f30426000c27986d109ea1b3c22082ab0542129c33884810e66176c05680a30a07046c30240bb81761b12253c4f709e210ec15582a705420a6c0ec81c50146017409a80b70c45105636085f90ce1084e27984f109ee1b44220843b05420a6c019802f006200d43858077049a0fb4390869b097a1b220f9c0d709e213dc06385ef08760aac153829b00d204e431180b70242017410381f3000600cc018875303e21d420f9c4f709e2110415582a1038a028c338811b0e4a02b430240d781ae13dc278847106461d143a4844508821d0418582fb021d07c627b84f105520a6c03481970356194a08ac0a703b9035e39d844d0e85031e34280d7018b02d427b84f109e61b4427a86cf09d2030c34580c7018a027c050809d0c461814362805d094e0ea4248821304f21d843ea87ab01de03b44f3869b095e28b42df81f30a06155a06bc685016a010c27b84f105560aa4150829b000600cc0178031006a173451086050c46035c0f8805d01961b1420a811501da1a6c12381fd035611ca08ac4f309e213dc368825f07f604f427482a105360454293852b0a0a140429685d10256135c13b84b7049a1a6a0f8c4f309e213dc368825f07f604f42748441087609e40f881150a4e14ac28285010a5a174409584d7082612dc1f686c883e309e427884f509ee1b3c10984f30da2097c1fd84e9088210ec150829b01de03b4364869b07da091c25b80770372135c0f885c90baa155206bc4f109ee0aac510862309e61b4427a86cf0886110421d82a7054211fc24086c10ce20dcc0ee868d01ae0d640fe81c307da1a6c03b80ed0ea11a3627884f705562884311844508760d341c986c9065e)) (q (ReplayFast.packedGroup 6 0x14e279810f0d2612e434840498c6217d402485d880a31aac35484610c6d01360868359084a04e2025c34107fe111a011c4ef08f9007e065821f0776039200dc4f109e6008c00d801f006e012a00fc01f0047006c017806909e613c401282ab08820a8402680190126000c2f28023028206cc19d808f0c0e143408d80fb00d603f42ea80eb0d3a1894366852d04ee104c096404d89e613c400d802f009a181c0118002809b0a9c15084f109e6110c22083790d8613d4369804d090619cc0ee82ab003600bc518404d89e213cc15582a7088603a42f8844106f21b0c15086e50e6602bc06d86070e9602ec08d401f8882111400f830d003600e427984f10097000c5178607004713cc278844308820a9c15083790d86008c05980af0ce601442f8402389e613c4221844106f21b0c27a86d3054e0a84399872d09060d7c33981150e5d007e27984f105520a8435a81910ca2021c0268a2f0c0d00760d081788037006c063871c8037006c00e82d909e613c4155844308820a9c15081e301d2031c1bc86730be21ccc05886c2803b007401284f309e21a8419c84f50da60ec400d82b5059e15b42cc85bd09d20a9c15081e3018e19a4339401d89e613c435082ab088a0aa400c80990bca021427884f305560a9c22180e90be213d43698025003a012c37280b90db1006e00d801f088a13cc2788441062a17ac35a401b89e613c400d8607088a0aa4155801f0132008c2f2404b87660cec0d98141003a024416885130abe15ba011c4f109e60aac153844301d217c4222844105be0de435086c3003a02bc36c401b89e613c400d804b0c4a008c001404b855610ec14d8139017604da00dc4f309e2006c350844505520aac00f80990bca13cc27882ab0886110421d82a7054203a408d85f10176029407e801d06e60e7436686e10d860d14363402389e213cc22282a90556007c04c85e5004a10ec01a805300aa0cbc32886b50d72118c036401b803e110c222802309e213cc15482ab01321794220843b054e0a8414d80e90db2046c2f8801b017600c431581390e46000c50d8625016e028c0a8868e804713cc27882ab0886110415382a101d2046c2f880310006029405186f703ba1b0c0588672803f007c06480d709e213cc01185e50282006402b85990a22024402184f309e2111422082a905420c540c986b50096194202bc01f01ae032401284e90119008e00f801909e613c427a86d305561114154809700460084021862b0be2085c1d9805914721b0c02d865100ae181c06e825901a619ca02dc4f109e61ad401284630fb21ed405c873080b313cc27884f50da60ecc02184430882016c02c86510c0e097405680dd815e0fe406640d7803213cc27884f50da600941558445088611041548431085e0cec19a85e50d6a025c011802100b60164021862b0be21944303821704ba033405780ac8193009427984f1036206cc31580230bc902e627984f1088611041b380ac803f13c427980b90be213d436986a10762009419c84f709d20a9c150845d003e078c2f286730366085423e85a70b52031c2b540b9817202d427984f109ea1b4c35083b1003213a409f821901be14742cc85bd0966031e27984f109ea1b4c2218441054e0a840f183790ce6120c36140b989e213cc34285f10d42006405c84f309e2110c22082a70542078c33980c70e6602c405640b989e213cc34285f108760a6c15581390c4a1a8400c87790e7202e438440c789e613c421d829b055604e431281d70e461c0c05cc129017103163ec877703ae1cc205cc13b09e613c427a86d30762009419c84e90886110421d821901721b1c1d18487096216dc2de85b90b32164c28e843301c20d94056c3790d85026e018847a811b16ac23e408b83420202043c08b021d019e0338087045e08c43c940878f4208ac3d640678ea61d8c1168754809f08bc4f1402589ee13c422082ab0542013c012811f0c09009602784f109ee111415582a9054e0a8414d8025016a021c04d8a030bc617bc033810f00921b5c06d86e88117044437d4067888a013c03384410621021e27884f70032021c51c86c0810f019c01280b509e613c427b86d104be0fec27a86cf09d2110c220843b05560a9c14d847f075a021c07581350c4603bc36483ed07d212dc1a184d70b9e13fc2c5836b015e0312043c4f109ea13dc36784f30da2009405a825f07f6110c15582a70119019e01280b509e613c427b86d104be0fec27a86cf08860aac153806701d6022c00c80870d82023606283ad027a086405780e10a1e044a043c06709ee13c404386c907c2110c22083708117019c27b84f1010e1b241f083e5004a02d415482a705420a6c50185ef0116195c07c406d80da1c6a043c067007a009405a84f109ee110c21d82ab0536021c2088413081e1adc31186c502720c9423d839c810f019c04380a301171b8c033408780ce03ac0458025016a013c27b84f108860aac15380e50dd2021c2f7408b804a02d427b84f108860aac15382a101ca17bc05681dd0ce1019e01280b5009e13dc27984f108760aac14d81350c46019c36480ef08261bb406485ef016e017404380ad0ce2022c2638762811713cc27884f70da20a8414d84b7097a1a6c0e1824a810f13c427a84f70d9e08641d984f30da2097c1fd813d009e13a422282ab0552) (ReplayFast.packedGroup 6 0x2c40b44b5837a045c0b444b3877e0392258c01511a512be15982c9058a04961bd8124843308642bd41118222056224bc0a7039d11f6115811a88eb27c44a843d78726289c162833f08f9007e00f83d7092d11462288474892f1124241c953070f005445f401f8866007c1eb8487070e11b223fc19502d911f6162835905aa063a236ca0d100611ae00a87f088bb0d5c1aa8389031d0f5e1eb845c84cf133c26382670361117622484a688b70594016443184da06c21ecc46d08b90f5e00f8433090e0ccc1c3c2d902ca0b0c162815502ae0e24236845d06e708840d743338012005c00987f4822707b40e040cb814e073200fc4330196044c06589570892258c19981f7058a05940ab801f00590cce16c81f68227121c2248333002e0024089882b058a0ec41c684ae8667004c47a414b82d206f40ca814a842305ac08b81be841b084414a820c8523005445d41f7801620220c7c3d107b2111a089c2d91055042e0b181548197032c08581f70226112400a88bf002a04941af88c6824b0d1c2c0857d0aea158417283330565044e0658373019610cc08581f705222464243895b031e216c0c08113062e0b0c16c80051005044e0928581068e0b944eb85710af6089c2ce84fb08d605a423f81950376044a0fbc0cb05f607dc1b9c44912a507de21980cb05f60c0442d810b0686121c0c7891907960d3419c827705aa252c2c0847d0aea0ba4227831708e210c4163418f868622f405d80070762200a085c4830702032c219818f070e042c1e5837305ce15dc2bd89d909f605b424b8195038205640fe894c8217254c008891b013a0c344a9876f0eda217401883d705ce0f0c005880502ca05540ab81a703ee0ab41fc811902150f5e48d885d00620274186876f0eda254c170857b09f6002c402816502aa055c0ca81a703ee05a415683f902f604640328a13021602541eb830a831f10cc241838506f6032c16382c5062e0b6424b818f075a0a3c23e894b001620020c7c37b058e0c5c172857b09f60b1416c833f070a123c0c783ad0962246400587fa831f0b840b3804303020c3c0b4819502aa057c22d818f0c7112c616282d90176216c00587e4890710cc065838105f6254c1bd82c5058e0c5c1c289030602216c23e894b0176246424b828e86e7089c1b942a3852e0a8c0ce815f0416054a065c4490196129a186c19d02be0552065c4330906121c186817f002e002400780cb068604942c08347076212c2186c43309060c32258c82f06c61fd2257c16505b205540ab82c308da07dc0d7845c861b0bec180817f0686121c00480cb061a0ec60b282d905860b14016832b07760e7a186c00900260bec3fa40cb895e0c340b282d902ae032c016430d8fce02ec3fe833904ee208c2c0830d0a820ec2257c2c7058a0c5c16c87e701761ff41a2c3cb0689120e1c08483094f005c24c4483802e120a24cc01311cd1246059854489070dec162848185b211ea23ec1fd08ae055a23dc01308f300243fa446783da103210cc4fb02d1048e10c812288c31454060443388961052218c4e5073d105620a842f925e10b600a88b6882b005c208c013119d103e00b8009102510360e981bc87f308dc11e82ac8763089c0b543af8ac20aca1d6c7f70016240a1c3c381070a24121b9c22b061a25320ddc1e502b1052e0f281bb02a6056c0a5436d84ee0ba41b5c37b06cb0c5c163434d87960b0c162831706f60d1617489f504ed0a461e58290838f06a40aa41258a8215d40e3816905ca11a40ca812486830d8c0ea865c86730f2c13b822b0b02278c2a081e5066b05b40ca815886670b2418b82c2822715cc2b885770af616c42ce858309f612641a5816909ba0f0c0ca8112866307f40ac430d813e07f40e74303845604a216fc19502a90b3e12180a303990a464fb8276851f0f2c11582e904f30704109857a84ef0f2c1a5425f8af20ba212ec3c3099d0136052804c81bb0ebc06e425b84461e4212cc4ed0961085e2cc8530842715642a941f38ab214620f7c58f0a4907762c7851683b3168429141c78b66167a0e1c5c10b5d05162ca8432825704ec09540998292026204bc149012d04760a2811c8273050c09c4135828604d2072c14701c906c627984da835f13d425a4133828604ca09bc143026d054627884e6803f051c00f413d84de1032097c03f05e904b605c87968253070408b816a824b11e418b847482470a44219859b0ab9047e148855f0ab9046e0e0816d022f27f42a74115865a0b1a031c02f0126018a089c4cb09a2119c23c847281d30aac22182a701d20352088c1e5038103e625182050bf9022e01b808a803b00dc00e40e788921f82070c71f070e1c1206fc1a102b1036e12280d789e613c426440c9806e0202047c4f309e2023a063c1d3029502e64e580b90eca005c3c340b9889a1dbc00b87ae8167163c285408d89e613c404640b189e613c41ef84c6815f16842e340ad855610ec14d8137013a04e2048c3e500ed023e1f284c6810f1f1404387e0811b0904264408787021f5a042c0850f8e1d72042c3cd07921d6202ec44108760fb405283e680af015c02a84f300ba015c25d868880db0f3c174406b80d61cec2f081ed0f0901ae2f081eb03de1cfa02dc4bb0972197a02cc78b0fb607ac3d3405789e6017433a84b90ced015625f84bd0035))) (q (q (ReplayFast.packedGroup 6 0x474222831109ee13c423982a9054e0a6c0c9804700a201e43be87630dfe022c0c381a50bee04dc077860880f30a841548193021e13cc1e784b90e9e18ec0c386ec80a313dc2798050808f0a841548193010e110421d802500460fb408e8445062213dc27884730df61d7c3ee83cf0c6e17fc0be8047034a025c2ee4023810e0a8415482a70536023c011877d001e1bfa011c02309a61ddc00786fa8047009422284410622043c15082a9032613dc278847308e213d427984e908760a9c356863b0d6206b40be81a50076025c0bb85df047e050419d81db0046199c2d685a5042a095c08f8a0f00f2137c12c83a90d4d023e3bc800f0df9022e27b84f108e6065423883170fba1e8437f81810431021e15482a705420a6c04383010dea0bec043c7b505fa1bea026c4f509e2110c21d82a70536029404e80a3073e081c251404987960d22012c2ab0162012427b84f1004a139c23980b9025a13bc06884490f3d00962738167009213dc27a84f1004a11cc27780d10f8601340438493091e193a043c7bf02fe1dba026c43b088601240b384f709e2009423984ef01a20e6c3df804d08821ebc1b787c10ede0d7c0bf863e804b13dc27884730092059c27780d101220094024816709de03440bf808e804b10ec221804902ce13bc068839b032a022c02684f709e211c4194831701ae17b41c0838306fe0df438f81690a7e151429e850703de16740398075010e0094234833701c1021e02485ed09e613c422f833b01c2043c17584c7010e134c3ef40e18daa13cc27884e904fa13842eb82170b2e04ac1fd83f709aa03d426d87e081af13c427b847109e6190c323809108be18d417584c70c8212e4073409188921f6a045c4f709e211cc27984f70122192427a864d0036059c02484f1088610ec0ca84ef01a20e6c322848b08e20ca438f83170115024627b84f108e61104221804906de059c02684f3087613bc04887b50fb20d7c068839b0bda1aea068c4f509e2110c21d80f88123059c2778441088601241b7804d09ee13cc27882a9054e0a8414d817f0ef22624238835f0d7e118c35182eb098e1af428b80550d2e09240f8808f88921dea026c04909ee13cc3e884e701721e6c02680b10122023c32440b185520a840c64091809a012427387bd09e213dc23883290e321f4405c879b08e6065418b808b011f05fc3ba408b803605a429f850700ea01cc224827d082e06cc19d80d10045013602487d300921f4427384f10f7a13cc26987d7098e013422487d4809f0f340274067804a117c00d404d89ea13c425181e509420dec1e1804909e6110c21d829b099202440478227009a0e7409a8067011a07c427787510e7602c4385832500720202033c43b053604d40f282a9054e0a8406b820700ce022c07089e30e3202c425740e18eaa02c4387408b864a022a058c12101ee147c06040678e8e278c39f404d8c5e013405c80d6809b13d4278820109450126155804914560424177804d01f60aa4150818d08820a8450f8064809328ac08482ef0786013407d83170a3202c4150829b01c20aac1268a1b032a01243d1806680930aa41508191088a01a404b8441023a0bb44ef875f0dda01243a942ed85520a840c887490e7a1bac024c1810091038607082ab89ce02e2070c04d01f628ac28c80b1088610ec15482a1053609340c882ab06520c8c383870d0e2a1c6c39086e7074608c407081810c650aae27b84f10a3613c427b847303e213d427884a303ca02c402680fb0a5e28ac0ca83290a521c32084c04d01f628ac18b8519016213d4278844308760a8414d82f3000200d401f8359049a0c8c50d83a3032a13bc251852f03e2079408485310a5504263ce87a10de6014c182879481f700f41f082f2809b28ac292832914560bac05282ed0a320aac21d829b0272013407d81088a4b28ac17583170a3202c427b84f509e613c421d82a1053604d427380b9049a149c25181e50a5e14b4511819509de07c429887a10ea61cf409085248a9f124403a45318a62046c39f453182da14fc28380750242046c3aa452f89ee13c403381f10a3514b629384e70a5713d427884a303ca02e4515832914361c340ca84ef03e214a608d870e8a4f139c28c843b14560bac221844107460de41a945258c26185c25c86188a4700fc0bb451d807e05e228cc5191455146e27784728a330284221844106f2000c17783568053009c22b80288a2f0aa415382a105361f743be817f0f4105f60be85170ece0604378451782fe061c379451386f60d2a288c4f309e2131c26483c30a1f089c32f40db8172274c220843b07ce036c1f4450d8f7611343c4450b8e7a07f44f4421984320b92282c57905d21dc400b87b08a0712dc150829b0496029c04240ff88820a8407f450189ea13cc36584bb0d3113fe221843b014e027c1cf44fd85420a6c519824889df13dc27882a9053606ac194847081af0a8414d80d7011e091a276c12100e9139e27b84f1064611c2272c0af0a85136e11384c884bf097c2a2427b807609140bc4275802e11b2068c5d30b4501e613a827d04f6186c33f807901a204e226cc3fd07d9135e3888713088d13460ca81ba899707940ab44bf832a079408d41b584d206d41564431899e13242008430895f1d743ad82ac824b12bc2b1857505ca0c5c09282c6897b) (ReplayFast.packedGroup 6 0x10d41f7424f833a0562125c20502b1092610081ca848b0e64162423f806a0bca10cc4e3099d085e1c88358842b0ca417a41238766048a107c1a302a9082624d81ae83c3138c0f041f189c607fc0f0c4a308aa055a0efc21b041d05460a888a683b7076c463836112b5076e1af83631179075e16c834c839310641ce413b827e04ec1c180bc836b06840aa41b3884a04d20d6c17f02d506ae0d2817883230b1419f82c6831f0eec1df8352831b153c0b6418782de0f3450240d385e60cf417a4091867a02441ac80d306ad06060518a2882fb08cc26441718446086c0ab416f879a0d2a0b3c2d9058505464408121116105261d284370741050e215813882830f341a44137877a0ed4162412d86520bc2095c383068d047e16182c7076e0e7a08ec28704fe1472088c42705120542025c2c3058e1064025410f832a05d2086c1a902b1042601f82f082030c4c21f830e81ff0f2407a40e781ce007207dc17904c605d207cc16502a9012e1db804a81eb0ba44fa834a81df068c13d40e9846a05da06dc15501b605e2073c15501b705d413f821d01b50386019819281b706dc131805c80f705240a181a100f5035e0d1815881ab109409940d3876a03462108066818b138c25040b987be0bca058c2fb05c9018e017809300c601841378a1e815b12741b9409788460a2424f815081230ffc2028356811f141c28a807506d60302046c16303f2055a00dc01b0369022e00d83d6810f006c22e40858036063a03bc01b07f1012e00d804a80e7006c12d406b80360992033c01b088d017600d82ac80b7093c149825080b3078414e81de80af05fc063405586f60d02029c24b02f101360ca8110804b0ba418b8513058d008e118816c804307a40de401b89ee13d427984f1088210ec153829b004a11c42398317032a008401184c900361f34251804d065a274c317871707ce04e43a280530f32272c10380550a12015c276875880af00ec051810c80ab009401080530f32272c3c484f100361f3402684f708e213d425082bf0946079423981950a7619840a740538042009427884f3004613243e7801b0f9a013427b8471065a13d425181e508e60654154829b02ce06ac0f887a500a308b408d404d804a008427b84f108e2111421d8051065d006e0128021009a272c3cc84f109e6008c26487cf0f9213d415482a10f961dc40c684d302fe006c244864c809b0094010844b0f11008e0128021009a008c3cc84f109e6131c1e1822709ee11cc0ca8471062e05b42828544809b009401084f709e211c40268717065a014633d850c809b008401287b1088a110418587c9009a0c1437c805b004a00843d887c9009a0c1437c82a10536093427e8a18809b01a40108025088a110418587c90f9e13dc278847309ea13cc15482a10536043c0268249035607c43e684890d62134c3e5404d888a13c427b802500421104185847309ea272c0b781710f12014402684a113990136026800280a3008401287cf0f92110421d83ed00a2140c001404787260d62010c047004213c427982a9054e0a8414d84c9010d011e012844508820c2c045402382ce091403b402180aa12dc0118047139613d427882a70536022c02e805309420084107805700d6034c0e44021808e02e416284f109ea128427b8473034a008c0198003015a272c22082a705420a6c04e809f143e082403080d5004203a2029c023008e00cc00184b700ba015404589cb004a0a9c14d804d00e613fc104805700b201ac050808500a61804033848d0a0101ce02389cb004600cc001804d09e213dc05c84b700ba01540458473034a009422082a113a602140298a1f00c2020c03984450886110421d871b05f6135a039c4f709e211cc0ca8471062e0ba42b9850700e5022e011804700b700cc27b84f108e605bc07f806480ab111401284410615011e012844508820c2c02384f109ee11c418b8473032a1444011805b04320b9428b857b09f605b402e805480b7011c27884f708e20c5c23981950a220aa415382a10536016c043c77d00261cd202dc4f109ee11c418b8473032a011c279844308820a9c15080870f6a1f6406283790e62078c1b3866d00b619ba043c4f109ee11c418b8473032a011c15082a9031a13cc15382fb00ce1dac3db805b02fe1cb40f181d70c5901e61e782310cbd0156113805500a5017601284410876017450c83ec808f0aa4150818d088a00942208023010e0c2c01880790006026c023879b0f4213f402e83c900a5021e03c8025088a110421d82a1053601dc3a987a107da09341e7830b00a713cc08786ab0976014a03cc79d05f61e52023c4f309e2131c264807700620404032402389ee13c4239819508e20c5c2798023099214440238077048a1bcc180829b09e213dc238831708e60654011851105420a9c15484f3099201dc12282430f06131c11383c3004a1114220831109ea043c171857713b207040f2849509461e7a03bc4f109e6132411384c7078613dc239819508e20c5c012844108760aa415382a1053601dc1f480790ea6091c3c0867b026e1c344ef850a80f3110427884f3098e009421d83e900ee132411383c309ee11cc0ca8471062e0a9c14d89cb034a023406d87510e1604dc10489df13d21cea023c79d139602341228a2d0f15008e04384410876009401183ed0542)) (q (ReplayFast.packedGroup 6 0x22f2152c0110052005c103c0151081081642c80111279047608e8221040d014e0008052837b0d84102417b802e003c00982a482ef06f411381e502ee055c0bd815b018d0a96014884683a3074c0e888dc8533220c03d88ce840b0d7c46e405f8346092a029c1a305de05d40aa81b7032500a602f802900a606860c780a701cd014e10281a1014a014c0148257037f08ac14c801303aa11b40df854d0a8211340b6892f032a03e214cc8bd13b6153447685410359095e48c80131165081601480a8834300a402f818e833703dc0f78550831f0dfc4ab40538052014c0a8c8d9002624f2014c029031e029c07e4069802e2542014c2b500d200a413a4069831e005c00a827500d2113445b406980a622e405288b1045601a405081510002018c2a881ef01ee0f0c17a831702ca0b7c0c6406380c607020c7c05f020b005400b88c281cf252c05bc01311c102a605b88ee80a7039c0548053089a104419740e781ce02a207ec0170521039e2268053002e10b2029c0a70142029410a81a300a60a6415281590336082a06fc017002a231a054c0a900be1ecc10a837c8153005c02f8773042a113449a404d809a05b2029c001042a068c177829900a501ee000807a80bf037c02f80a90892113404f809d016e0d8c009895d1232252c49781d503c2095c4af40c3932a24ac11589a0816f004c4ad40a98892113446788f1117a08140ab816508f1017e1a182b50002017c185818f01fa02a419482f5020a030c04080930352037c22681a080bf039c06f805f0026240a02fc44d01ce037c02f8013125d017e22480e701be017c05b801312ba07fc0e4c15702ca11b205bc0131295017e03480e700be1614095801303b5017e224838301ce037c1a182b500021544009895d00be09940ed895b055a07541a081c9077617a40f280b7086e0c14305432f8ed2085449742f183d2070210ac32f0346042a073c0e7056a063c226802901be0ca410a81a1881e24ba0a9c4610a95039e073844d089206840a942bd845e061a12dc22b13b6045c0d6415381be0d0c05488cf0e5223c445588b303e2054c1c1812111e6236411881868343112422680df014623b446788bd0e52238447881d3066e23640bf80090fea05940ab815503ca065425a40e791de037e00a801701be039c04f88a681cf005c12d80df802e000406f82f1062e08fc1c183c3069615fc2b382bd0562039a06fc2f70342027c00b801503b6229c1c1812b0afe15f428a85610566002c164844d01bd068600a80170342096e00582eb089a112412d87f1116e23241bcc1650259096e48088fd04b61fdc1bbc22b064f05940ab84bf02a90bae45382cb813a22c212dc8fd0e6e242c19b88fe8343005c17b80e7889a0e0c463835f068e160c2bf85650a2a0acc16482cb01bf22dc3f8816502ae116c0f280d9017d01ee03d81a101ce037a10ac1a908a2071a07ec0fd031f098c014888b028f00243f7412d840a055a07ec0010259018e0b284ca80530004014833d0126018c061821481c7276401040c380020bac082807c80c7000411f80fd00c100a6185833d0002024c03180c3015200a40a380e305ea0c9c0c7825a81c70bac1bb40c38002024c0318029028e030c071807d064e096a031c093000208fc1bc806286e7002400b882686170dcc19e428b851610d421c830b00c50e36120817687130e0c1a24381802e0dfe00988ea86ef00041bb437d889a25fa1bcc40300c10dde049828b083e01f2145c00105150dd61af836111ed0dce1b983750932005c1ba437386ea005c009844d0892233c1b988f08517024c03f807d026b0a2c09a437589060dd42268449125e0dcc4ae4375889a112400a88b711920dce0ff810c82a7068c0a9832e86a707fc06b433d867e098c19e433f84c6222a19ec01311050c1e1da837083930e740e4842105e90afe20d84d884d3059c0b2815502ae02b415f41e386f609ba0e2c2f505e210641ff83ea82c70b64016415382c607d40a9409982c6054a032c1ff02a5017e0b8803500b2078c0e2829f04d609a40ab806500be059418380988677134c26142db814e016204ac9e1068d006e143801a8057059404a82db00550cde046832f80020bbc0d1813f02b205e413f805c84b70c1c12d431f82ca055a189c27f06250b5e16b82c4826f0e2409b835481a30bd406980d086270a040ac430f861e0172188c4e3098d0c3e0fc821f82c2055a072c21f01c90c1609c81430516128c22a8152857f0afc1ec40e9806603a2177c1a301f50b4e05382d285db068c06d42e3840a055c22a84a485ab138c25142d383fe072a0f0c20503c10ae622a84a28313138c0c442ad83aa19ac0de82b903ca198c155c45309490aa616982c2854f22441af888e85430b541c682c485370ff420282f2851b00d418f830705e109f612080ca821f05ec08740b98896224a048c3df0172024417a427b87fa019a137c2d90589098e00b82628043074c010426586ee10f41ba4263802a22020cdc4e30335062601a818905e5062e0e084c503ca137425440e9831603a212dc30900cd09660e98257845e0f344f2419b806a0f7c05c81898612099a025c32305e2012c17a413f8312066c0ba4123827e048a06dc0db02b1011e050804680f700dc03d4249813e09220d5c0370355050e1468142815b0ee4056425187e2) (ReplayFast.packedGroup 6 0x42610981c103d2002c40c40f7801620ea027c343007e04bc08481c507860bdc160834905920ebc2be40398072043407b4039823a0c8c01c82c3058e115c1bd804e823b08bc1e680b503720abc0e48315028205bc0f4835f06f607044e389670a9a0a942e284c5132e1374254811d0941043612c822f028206cc2c085870a82084c0e081e5021a056406b847f113503de07b825986be005c4b740f7845e05042c382130382005c0f4893280730d0c0758039045e0f3412c82a702420af407b837b0a420c3c2a682f084b308bc0a081b30b0e084c0e081e9110e096444b42af86ea08bc0a081b30b0e084c0e081e5021a223412c88a4839302d42c085870b8a084c0e081e903920cec4c3403980720c940e282ae854f0d0c00b82a6862b24c412c8986836708bc1e681b2861f0d7c4c3826f0979013e265804e86171a5430180ed0c390c162248946836b06d441a4303802a23e20e4c1c9122d06d60b281b4830f04840c342eb8016203a16bc44b119102561c2835f012a119a168c3cb04560a3c1b589e28597048407b404d8aa2151402642bb903a040c40a42b7879208b432f425986be0962159c4fb03b90abe19282c6854b05fc1814283870a02540894269802a23420dbc015118106b611781c0834b0cb40b340c988160c52040c0c90101033e115822f1291014e0148053002a06da029c01500a6033c00b82ca80a7005c0298125802a229a067c01701be0054067812502562312092c01500a60cba081c22b07960ce41bd82c7062e0a3c268865e809b08ac02640cf819e005c0d640cf802a005c46040c9865a069408a80cf0191014e0298282811f005445c4053811e005c081801500a622da081c103002e0054236826f08960e444644103802e00544628125002e023c08180150652247c1348943054a002c40482fb03d202d4137816706f60c5c04082e5111e15cc0908460854b1dcc000804b118109a600b8125002a11d2047c0170052005445f82af002a005c0928329056622c411582a503d2112c04788c904d22202159c015002e0494461408f832e04842a3808f0a7d0abe00a8017024a27c445d42a5802e00a400a88bf0533005400b88b7001605ec3f8428b800e2012141c01700520e1a029c0531171040e141828a8103040c040428b824a12c2141c283024a005c4a14283802e0494000877305d909de0cb827182fe05a2134c391022908761b388da842b10041f4419b83360702092c015002e049446241dd8796161c2bd836c833f0e5c19582c6833306640cf41c983d226120cfc19f061d06fe13884c882f709a41374125802a05ec17d81bf05160d7c0924103835606941968103019106fe01481b7802e22fa0d9c121140d05ee00a817a835b0004191804b02ce002c36d417b802e2304014800102f50206000832d035604540d28081050606ca0bdc8bf0e4e012a0bbc38b05ad02de470809f115501c647080a711d501861e589d4805302dc030809f0052229c00a8902805302dc030802913e2029c00a8956805300a40bb838300c20ad4038417780c2028c05b81759162005448c4029816e00a40a9c8c1002a2552030c0b700c2052e45d8015129504ae17d8304816f01840958017016e027c0a2c013115504ae03080170342018400b8029027604ac05b413b802623a2095c0a3056a0e0c12b8071868a0c6c18540538e4e014a031c9570142240a030c12b00c2018c4ab80a500e22462095c06100c604ac041807180e224f40df895a8257018403188bd07061134497895b068207940e440839206027448c407180c2018c226876900a624ba030c0130106004c038806100c602ce45580a111d501c6009807100c611344674071842a018c09580b3002601c2095c21502ee15e42c280b30026018c01488e9079603ee13b82bb05d102ce0308063002622cc04e88aa80c3004c030808380c623b203dc153038101ae1c1827680c3004c10a806300c201ac038c25b11b101ae2268063028a233c031806b00121fd40bd888280d70184152821503a6018c18d88d900d615a42bc8585142e0ba409583ab078a0f1c09d406b82fe14dc2a28551029606b2030c063089a233c031807b028a0854152844d02ee02cc2bc829900020c6c09082e500e201d417b8083032a05d40bc80fb02b205540db8193043a01ac030414591660294475407b889a018c4678383054a0854031807b02ee1614095834b06ba0d6c1e3813b0e02014a09dc1dd027615e42b4831b0012285c17282f905a20abc3958144854b004c152417783a6000429b855102ee276a152c063005223a210ac0130549014e10a8052854b018c477416d855e1632031c01500c6005c4624063802a05b4031801700520a2c46082fb060a0cba145c017118d05b600a8063002e0baa031c01500c502c6116816c80c702d4152801700520acc075822b1182004400b827510820a2c0588577089a276403188b685670acc00b832911610ace00b80150052230417d88c706be04ac2c0857d0aea158405882b705650cbe45380a111850a2e014831706360a2c1314329814a230a152c015054a005c45c42a5802a004400b82a4860b0f2c4fb8048854b11343938841042a22da024c35f0091081e00b801110bd071e008820682f705940e34029854a00a40bd82f5855a216a16fc00f0026211a156c00f001a)))) (q (q (q (ReplayFast.packedGroup 6 0x5640ad8195018e015c05f40c780a614d42a08271017f002440d405582ae056422a8457094611bc161403780a6067c01b805501270024415405580a626e420685490a66152c29c8515136e00a44d2800102f609bc4bf837b017e03640b1815b00ae031c0a7810f131d00de0cf80530052024c0a4812900aa004c2068549038614cc2a885850af2152c28a81d300a600a400088e70e56059c137831706f619741a580bf01820d7420980d9009600dc0b188e91106056c1728127018e119417c81850306048c242414980a611ec0cf412980a604a2049c09308f504a600988ee8127024c09489bf00ab269c476805504dd024e0e8898b01260524137412982fe004c47788e703a610340bd826f0aa2084420a837b0896161409488f311e20d2c11383c304310b06417882d04b6206a0cfc05312ae067c158ca0b1005067e029895b0052254c137837b068222f201cc19f09c600e410c41918002012a0b0c2b1039d02860c8816110d208bc43640478142011a10ac3db0429022e050808a81bf029406f41e38142078a0d9c09f03650afe0f68982857b00040ef42b98026005417a404983d20122141c421050509f6266841d0991080e16981ff057105a60b4801b04f907e610181f900b9089611284b28577104449741bd848227bc00081cc8127024c0de89988573125c158c2610626093c0b8805c855f0b6440d427b865609ea156c1e908f903ee1e585790b0a03ea108c22d04210a9e15280150022002c3f142a5854a27cc3fa42a5801a001c3f342a1872207120d7c3c1035d0a6e01a8090851300fc04840df87c20d641f0803d01be0d5a0e2c1c506b108e611c84cf0512073a0b0c85102c2215a104c29d04110a06130828100b90a3601d81de8507108c238427b8642019a12fc1db12ae25cc1b388c28127024c4c7836311b106f60de899084b30b64122419182c221cc115885682c308c41168852808f289c023839301160a8420d825903220f4c033415d82ba058402e425986aa0afc1ac418d832e063210ec31b01fd085614683d500cd084e0e781cb0626098402e41e3808e0e4c0e2411b88de0ae2084c1090235037e08480de81a30424068401b8212006a0efc10905d90666084819881230424048412b821204aa025c1090095036e08480da8117042404540878212021a042c109010901de084807680e7042403940678212019a02ec10900b907261af89f8836b24f402981b4838b0424163841b03220d5409b827a83830e5417141b58022000c01a8858836708040e7409582120ff41b883910322025416341ad87920b9a084c1090e52004c3b441ab89a228420b7c241039d05a6120849682930dec32e414188b211da09fc39106c903d61e180f4827b097c0b44109802e0422012c5850af2009209ac285049904761dd83bf06a9046e1da840700cd020611981cc8037086c1c6801b13dd00de01b80810005045608a811b07960f344da411b937a0f3c4d64115925624a41e48926821b0434490891f07922472086ca09079e0f344b640df8536037a07bc1ff0951032e24b81df019503c60a4839f076e0b0a06fc3b501a102a61e484c0812b106c033409386be087203fc035007a213a03ec0df015101ee00882ac80d700cc09f4061812600bc08a832d00fa01fc21281348093065c08d4039842a1322013c31b071100760058017003a0124013880700d616042ba80611015009e0248017002200e400e838302ca055418f819503ca083c013806b08fa2502013c57f0b0e145410980c1017e070406c822b004e2164049812111110126029801d070600e400880170092002c23540498d020c7c00181e5007e00d442c883d0456048403d4039803a005c226842c803b02d402983430072012400880170016007400183b1101e02543f2803501e1025601987e4803b002c00b8049007225a400e8967012a24fa00ec38503da007409080c10a2a15fc1ba834681e307b41c280f106be0d04141822b0fe503c640f8103106d02561af822b05050076078835f012a0a0c113801d111903c60da88a481db084c0d64049807204741af80ed002e005400580f100920a0c115844b119901261af810d0092161c10980f7038208ac46f404986be01241a381e31071043646b81e911be08ac0e085510b0a0432095c035009503c61af88c9070a07b41418347044e15fc28a80c10242112c0d5888681db04741af81b9007202d4106801701da25a4141822b089625e2076c017068602d40a480eb12d20e140f68283068e1a0c113857f0a2a030407880ed0d0e17ec1fe836f086e0ef41f486790a460ac409e867c823b00e400a88fb0896235207bc1e9127500e608e814d0072014c0088017001603dc001817b101a04ac3f480330575047600b8039023a050449c812b126d050600580170022014c0f4814102562184001803305a225120a0c1d71019047600b803901ef259c0958964807300e407b811d002e05040bd800b100d050600b8053126607a4008885f0006273c0198263128204be0cb847c823b00e407b801712c103de07b832309d6113c1614109802a1c9a07bc053002e013e008861110b900e601c804f002e25c2027c3030646059c02782c70586115c2278157093e11c2027c04f06be03da027c32301d6013c0868587021208ac0058820821b0c8c1a3837b058d) (ReplayFast.packedGroup 6 0x2e00b800b125a05ec400405b8532016c20a40958236257202dc09500b625744e289931386003c11689db10fe154404d81ef025a0f3c165405b812a016c04d80ea80b707b4096805b0096030c09081130c1a152c04b80ad0a2a186430a848b018103ae0bd82a681c7112c485406d80ba06740784067879e01b4117857713b202bc0c540018002019a063c239018d0386085820481970ee410440bf802e071a052c22f04f201b204fc0a50541025615e82a101c1020e004883280f301b403c8577032a276405f401b806e006a023c01311c500ee22588ae8037004c00780170036273c423401b806e006a010c01703a5006e00d812d143200840078017107d00862268047003604b401d844b0012004c007801700420a94417882d017609dc04187f8804323c404a82d9048a2864426811d10fa008408b8276812b21d44d489a7017609dc488808381c6150a01dc01b025a020c01d800281072864085403980722632023c01b025a011c0078017143221ba023c01b025a004c00b80471429015627181bf01d5011e12182cf09c610c200dc0370026005c44183330026003c00b80550036113422580d1012a065c1568047115e020c4564047808e239a04ac8d91402211a02ac44d0036003c0098055012a000c0198845029a09040b7814903c6032c1498297050e064c0b9409591c605a4019884880ab129c068801b008e059c18b8013002e2364455805511d9019e09b80668107085c1c88177012a0d52033c1c5071e019a00dc01b0106005c45040838036020c00b81468107113400d80d1002e227c0eb889c80370e04226801b031a020c2538009001e005c088844b02ae0f2c04f81d70fce1fe4074812103d2070c0754157940221fa088ca0110dd03ae2718219099210040d84083831a006c06884a70796002400b80eb010607dc0cb820102ad020e00480170106075c40d81111061020e00b8082831b003c00b80d10072006c00b80d1131a005c4cd89b104b626ba01cca0110ed006e06881ab001e005c075818d00360904019803910e9063600b800f001206341e5801301d6129c0fb81970fea08060b38039062e143a0fbc2af0699063607589a310ee20a40af800302ce00e44898033062e089c090818d131906ae0fb8013001e005c0d588d9003600cc225887e8357005c0d5844b13820acc13b41f781a207ae00b813a80ff00f403f800d1161074e007887883a3005c4c541b3838e0bd2068c44d036500d601a89ed05aa0ee410a823f061203420e6c959002221820e5c95d002221920d9c1b303a2072c0d981cd03a304ac4a941cd83660044095885c8397014c30841c3844e066a0ddc029051106ce226812b094d06be007801710e906ae22589aa8217005c007886a81c3068c15180d70216082c149827f02f203840b941a183fa035a0cfc037000506460148162830b014c0b14183846a03c20b8c32704e901ce039817282db1ff400388b282d705ac272833a8037006c0b7415f84020e641558244825b095c00b8174813f0e6404f82448037090400d81cc824704b412582490366057c091416383fe049a069c91d002622d2033c06704f60aa2064c2f301a60322047c017011d008e118802313fe0b2a0b0c44b114505760e782610395030e061815d046208b4492415d8efe248a024c22d009104ae191812b02ce0a9a0adc01703ed055e1608822815b02b411081af058905564a7891d12da0074483412f806e071208ec861002e21ea016c037023a0b74016411183d604ba04bc09702220b1a0a7c03d014a02420a4c037054104ce01f81de825307f406a412782c2072a072c3bf044a12cc0728295053a072c123412384460a02078c15d02a903660ff80d5849e00dc10981710395031e0e784cd039a09b410d805c813b0f2401280718a8a1544031c1ab016101560cb8271092213b2025c0d5026610a4163403780aa012c1a18053006e004c031405580a601544ab8037002602ca01bc05500a600dc0d0405580e20154025801301390156025801300a600a402a8952818b08ac16540b78566008a04ec0530052254c02580c70699020e225899e80e3012c00980530106246401b80a31295012e02980290002239c038804b11d101c6029809d11c2028c45980710052239c1a682d9016d02fe0dd8a10813b014c01488e7013a23c405f8399006e22aa05fc0530052239c13780b788f622f204fc4530189027604f8053016e236401b88ed11de22f4455825b013a22ca05bc053057a112c467409f80a600a4473800111c201c405b809f0146029c1c288b3009623a42438345069a0c5c16380f1089e0a0a01bc037017e036402980290931036601b80bf00a6120406c411b802623c206cc037017e014c23d8037058a0d3c1a88391017e0b6c1a180b50372014c0bd820d01b204a400c80530052074c32c865b0caa004c1d583f506d205b416640d983d20afa05fc0530052254c05f892f01b20b141c8810f8896257206cc8bd018f0b640038802817f014c014805792a605ec23640558322255201bc05300aa00dc0f281e9125e0564014895302ae115c16181ed0236257202ac03703d2079402a831f0829015601b81ed03d20794029802900ae269c4c080551381015e01b81e900ae014c00482bd1025015e01b81e903ca014c02b8009105d015e207805302ae)) (q (ReplayFast.packedGroup 6 0xf0c1ee82730272041c018801910c604940e4403d80c6001201ac27502ca083c182401d863e0794002802102ca083c096801d006a0de40aa88ff06360a3a01ac8c1063603fa013c005004200944aa831b004e04b4077893d017602e41938379044e240c10c838301e9009e18d844912ba00d449e80ab004e06541258902806b068c02f80f9004e0eb2012c02500a61b8c02982e104ea005404481b506ee22c2012c025123202ec1f2803d031203241884025804a24f41158327054e112405681e1006a06241d681e507860332012c09f007e068c15382ef02f201ac11d8025089202b201dc3e300ee0862010c33d0026005c47080050666010c01081eb068601ec04d812d00760c6c009801711e6011c1e7822f140213e409080b2807700ec023c377001500ee06980628043010c00b8333000a00ec0238021137a029c078898e808f005c009804d063623cc10e83c907060ba42bb89d9008e029c18f81e5142203ec1bc890e809b005c4da8019014e03c44c6403b800a0ccc02181eb008e018c1c080170636004c034804d025a138c476817f01f202340ca803b04ba04f2034c0a70015018e224809480bb0c9c0704047802e0b7a021c00f002e001409980290c221b8c08e885501c2096c43e403b847a046a012c1f901320172006c311080e099a002c03b008600140068025129a25ac078893e804b00ec00280e2801b001401d88bf001a029c42e4005822e042c002803b00d204ac023803103be000407480e5004a15142a8806301cd011e01d812b025a011c00080e90222040c07340698076010c0494047814e00160858001007601a409580e9008e021c0618005004a01c442c40478256011c0614087900e02743ff40698076010c43380051021011e03480d7051a0794076812c807700ec02380eb020203c4043803b03a1040601d837281d7010c01d80ea810f029c0d7803b825600e4087803a8087021c02181171299021e0218047010e010c1708112810f010c095803900122092021c0870086120a043c043021204040828087063e03e40f2819508fa01f208dc23700d9040602181ae810f0dcc021c1010256010c02982b10256014c0218059010d0406000812b0086046c034810101d1046e082810f0235049617e82fb10c1046e0958043054e0444081807c822309d44aa410f8256010c0048059022104160878105021e045e0958113807200ea087c10f090604ac08940c38186201a087c10f022e0744021801300121fca08bc10f02560742087c10f0256043c089c0430171044600b8828821f043c1b9409f8346027c28e410f8346027c0bc8033035d042e09580388213014c24c4105808e253203bc23700ee07e410f4101802e021a07fc28f060903f60d480f9017103b607681dc81f711244c940e981d22542078c22d064d03ae00988f8809b03ec02640e980d225b2073c8b9000e1ffa072c961118200e4003880681c70a2c45f409381262042044ca010112081a069c03301d206640bc823b01e1030e002885e817711244ae40ab84560f2c32f4093800e232a02cc2e103720164199406985c206e4000803902b600044ab8001012600e601b80430092253c01c80d31432003c438404980860124034826f02ce0dec18b80ab0522006c00a80ff11c902ae4a5801b01fe2682034c00100d22672021c03900b2034c02180170155010e4aa8053008502ae02c813a80fb2864096405980b200e40968053143202fa02cc05900fa012403d80ab0176030c45e890304de07a41bd834112b5030e055826f02ce0dec18b80ff002623ca02cc049003601f401b8a190202256401b8a190002216c180895b117a097c02c826503aa1992024c17b009201f4008805314320054421407d807204b2024c17b057500961e48024807300e4061807d129d00e602480c301c606dc01c40498186038c00b803992aa00dc22589b30092003c01c4049809209644894049803626d4024889f139e0062071c0c302f609a44be40cd8242066a061c0c303ae000408240cb802a230a061c1d7015700040c740a78066077a04fc23b0346060a000c0b9034a0002045c95f0022219a043c009105101f600b899a8087286400c4001825600040a98001025607aa00cc20710ee003c4aa40018172000405382a1012a05ec219400b811e0542000c149000203f4073800180f602e404d80430032002c096808b0096019c01b819f025e00041c783f3087e0f44043810900fa102426684c7044e0a14072824704a60a74065820b012a020c089809f0a9a112c13188990a820cd407140838106005c092409f8242027a04ac095002e0054464409f83da17cc30785e7095612b405580cc8107051448140678066067a005c00b072209bc0058391010600ec04f80c3027e019a061c27502d9020e13a808281730ccc236400b83c6002a03dc07b057202fc42340838106257a005c00b0186038c05c801702c1030e0bd80c281c7221c00b88948187002c06187ed00261faa061c009000e220201dc27513d6208a005c00b0076240400988a88077030c07180130075030e06188fd0686240c1d6801500220cbc4258a01013623fc1bb812c8187002400b890d02f61fe2056c2eb12b9025e0ca805b879e008a005c00b00b6043c0098a1480b7002c00a801705ad002e02d800b12f6252c004817b1045) (ReplayFast.packedGroup 5 0xd0c0108005001a028c00880b5003a254c001803107620a9a00ec2750022120c05a83430761004602b82750686009a006c343001a00d40108005025a007c008801d005209d200ec95f120625544a9893d003a02da014c005004f0c7c0fe83b1120900460d081a31206036c01980111095007e0108035025a0034128810d016a0e14090834b0afe160428385150a42030405e82cb01e607940f3825501ae009c02581590c420654276806f062e01144fd811f01ba10d4183861e801b00d40108005025200dc0fd802d143a07d4006806d005201ea006c00d04ea24f44aa801f12b100b6002803703f604a401a8021025a04c4016812703ea01b414f82330102031c136826b04ca076c13e83e9087a0e7c1858385010500b609483ad025a0e1409080e301aa079413a80c1005a255201ac449025600844a98053009d009e48d893f004e25aa016c1f303b900ae06c89c8805300c4167811904da06040a1817c8043005c01040278462009a010c00500520644010402980c60086009802111cd009e1c28186804305ec199401d832a0cc200cc0a302c5003601b81fb0346090410780730379001600280210295001600282630042222c002c021001a0064014801d000a009c13a802b01e200ac0028021001a007400c8029004e022c04d812d019e05c2015c0050042003400e80190052023c013c95f12aa24f418d822d00f204b404d80268053007406f80050042006400681750052033c05c861100b900760068021003a09d400c802b12ea03c44a1402b8042003400c802b003a005413a8005063e03e40f28195005a0de401a88cb043a01441c188fe806b25c40288940805b0054460831b0892251c15b89768057008400e8275003206d4008800d00a61b8c30880a1064d00660068005004204cc06b828d014e0794096801901160c6c052401d80420034002895f12ae00744aa831b043a11241e4838312ba0ba4481824b0af6017c0ca84fb016224f200ec021001a257c099893d045a0c9c05c400d8042007401e803f04ea0594186820f001a026c01d801901c2073400f81ca801b00fc0028021003a00f413a80f9032a0c7c0f28165005a083c0148003025a01040158085001a11f401a403f807a0014010801d0052255418d844912ba0704481800d07860f8c174812d0ae615dc090850703b213e403a80c5044e065449e805502e50036271800d06ad00f60028021003a00a40a781bb0536024401e827501c20ddc03f403d923224f41158027864e0a9a00ec021003a00960658956803b00140108025004e014c13a801500220c7c07c830d034e007401e84e306f207e403b84cf0992))) (q (q (ReplayFast.packedGroup 4 0x544de8915025a0454011401180022282007c0050012001400c8017001e0044199400f834a003c3f34011802a00440304005803200840028053003d008615881a50009006600c8017003211341c3401f939e02fa00ec5790b0a02bc0d682ff07920d2c51283a70b2e16242eb84d302d602a411484e0803300642268498803311344a94007807209d44148275000e23a200ac0a31431004601789d0801b0b84024400381fa000a002c005004a000c20a800d090603440a981b3006e02e40eb807c801b11340018414800b0064226842f0007000c0028021002200340948014801b0084001801d12ae00340088963016a0ec413a401d8022008400cc00109050046031800d80060084002800d0406223a006c0050246000c0108011001a00564848001120900360088003004200141a9800d1286000449f400d800a00440018021001a080c0f881ff090e258c4ba891f025600ac04b81588023001401080030022080c4ab4011800a000c010800d04060ad4008801513e1003600c8004800700840028003001a0614445400d83220032008c1ff02ba073c1a981f1024604d412684a301ee069c1dc8065073a10840a0400d86a607c40ff800d030a254c4af893d025605640b18955032a028c02d812c801b048c0c289028007008419f80950892) (ReplayFast.packedGroup 2 0x1ec095844b0022000441889b303ae00540964001800226ea008c07b0256112c0af80110036000400f81970026005416c8115025a0d344da80231225004e0cb801b0dba20cc41486df105a0f240bf8277027a15142a18319063a004c00e401f8fde005416c889f069a2212008c15f0256006c00881970002)) (q (ReplayFast.packedGroup 1 0x1c0048004800f003409581b9000d003602c81b9001a11b2004c44d0005001625384828007000c20a40018002045c00c4001801e001400c8009002e) (ReplayFast.packedGroup 0 0x280030002002c033807a800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16508 : (runProg 6 (evenMask 217) (s16508,get4 s16508 0) p16508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h114 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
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
  have good : Claims4 f s16508 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6795 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1402,(R u112 Z2377 112),Z5164⟩,⟨⟨(R Z352 u67 67),(R (R Z7039 u74 74) u82 82),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1600 96),Z2959,Z5679⟩,⟨⟨Z654,(R Z7309 u82 82),Z654,Z654⟩,Z1934,Z3337,(R Z6102 u74 74)⟩,⟨⟨Z1105,(R (R Z7592 u98 98) u118 118),Z1105,Z1105⟩,Z2203,Z3701,Z6402⟩⟩,⟨⟨⟨Z185,Z6828,Z185,Z185⟩,(R u96 Z1446 96),(R u112 Z2432 112),Z5298⟩,⟨⟨(R u65 Z447 65),(R Z7130 u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1651 96),(R (R Z3046 u115 115) u121 121),Z5788⟩,⟨⟨Z735,(R Z7410 u82 82),Z735,Z735⟩,(R u119 Z2009 119),Z3445,Z6168⟩,⟨⟨Z1186,(R Z7696 u98 98),Z1186,Z1186⟩,Z2239,Z3823,Z6492⟩⟩,⟨⟨⟨Z244,(R (R Z6903 u74 74) u82 82),Z244,Z244⟩,Z1510,(R u112 Z2479 112),Z5494⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7207 u74 74) u82 82),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1812 u97 97) u115 115),(R (R Z3126 u53 53) u57 57),Z5849⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7504 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2067 112),Z3521,(R Z6256 u98 98)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7761 u98 98) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2285 112),Z3866,(R Z6592 u122 122)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z6954 u82 82) u118 118),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1546 96),Z2749,Z5597⟩,⟨⟨Z591,(R (R Z7238 u74 74) u98 98),Z591,Z591⟩,Z1871,(R Z3236 u55 55),Z6004⟩,⟨⟨Z1023,(R Z7531 u82 82),Z1023,Z1023⟩,Z2145,Z3632,Z6344⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),Z2339,Z4875,Z6712⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z6799 u82 82),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,Z1408,(R u112 Z2387 112),Z5213⟩,⟨⟨Z359,(R Z7083 u82 82),Z359,Z359⟩,(R u96 Z1605 96),(R u51 Z3004 51),Z5700⟩,⟨⟨Z666,(R Z7313 u82 82),Z666,Z666⟩,Z1959,Z3385,(R Z6116 u82 82)⟩,⟨⟨Z1124,(R Z7633 u98 98),Z1124,Z1124⟩,Z2217,Z3708,Z6420⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6840 u98 98),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1481,(R u112 Z2436 112),Z5414⟩,⟨⟨(R Z455 u74 74),(R Z7177 u74 74),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u96 Z1656 96),(R (R Z3051 u115 115) u121 121),Z5807⟩,⟨⟨Z742,(R Z7446 u98 98),Z742,Z742⟩,(R u119 Z2019 119),Z3452,(R (R Z6194 u74 74) u98 98)⟩,⟨⟨(R u119 Z1193 119),(R (R Z7738 u98 98) u122 122),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u48 Z2248 48),Z3830,(R Z6524 u122 122)⟩⟩,⟨⟨⟨Z262,(R Z6908 u74 74),Z262,Z262⟩,Z1514,(R u51 (R u49 Z2589 49) 51),Z5504⟩,⟨⟨Z545,(R (R Z7213 u74 74) u82 82),Z545,Z545⟩,Z1818,(R (R Z3153 u117 117) u121 121),Z5865⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7511 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3553,(R Z6276 u118 118)⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z7801,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2312,Z3873,(R Z6612 u118 118)⟩⟩,⟨⟨⟨Z300,Z6971,Z300,Z300⟩,(R u96 Z1556 96),(R (R Z2757 u50 50) u53 53),Z5624⟩,⟨⟨(R Z617 u74 74),(R (R Z7249 u74 74) u98 98),(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3264,(R Z6036 u74 74)⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7537 u82 82),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2158,Z3649,(R (R Z6362 u82 82) u98 98)⟩,⟨Z1374,Z2343,Z4984,(R Z6726 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6805 u82 82),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,Z1412,(R u48 Z2403 48),Z5257⟩,⟨⟨Z379,(R (R Z7092 u82 82) u122 122),Z379,Z379⟩,(R u32 Z1642 32),Z3009,Z5720⟩,⟨⟨Z676,(R Z7353 u98 98),Z676,Z676⟩,(R Z1974 u118 118),Z3397,(R Z6130 u98 98)⟩,⟨⟨(R Z1145 u118 118),(R (R Z7649 u98 98) u122 122),(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z2229,Z3759,Z6450⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6846 u98 98),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1486,(R u48 Z2465 48),Z5455⟩,⟨⟨Z475,(R (R Z7188 u74 74) u82 82),Z475,Z475⟩,(R u2 Z1725 2),(R Z3077 u52 52),Z5814⟩,⟨⟨Z771,(R Z7492 u82 82),Z771,Z771⟩,(R u48 Z2035 48),Z3465,(R (R Z6216 u74 74) u118 118)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7745 u98 98) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2259 48),Z3852,(R Z6540 u98 98)⟩⟩,⟨⟨⟨Z277,Z6934,Z277,Z277⟩,Z1518,(R u116 (R u114 Z2667 114) 116),Z5508⟩,⟨⟨Z557,(R Z7219 u74 74),Z557,Z557⟩,(R Z1844 u52 52),Z3158,Z5871⟩,⟨⟨Z967,(R Z7515 u82 82),Z967,Z967⟩,Z2122,Z3560,Z6300⟩,⟨Z1315,Z2327,Z3878,(R Z6636 u118 118)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6984,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1560 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5649⟩,⟨⟨Z634,(R (R Z7255 u74 74) u98 98),Z634,Z634⟩,(R (R Z1920 u97 97) u117 117),(R u112 (R u96 Z3300 96) 112),(R Z6048 u82 82)⟩,⟨⟨Z1082,(R Z7545 u82 82),Z1082,Z1082⟩,(R (R Z2184 u74 74) u98 98),Z3661,(R Z6372 u82 82)⟩,⟨Z1381,Z2347,Z5056,(R (R Z6750 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6817,Z141,Z141⟩,(R u32 Z1432 32),(R u112 Z2428 112),Z5267⟩,⟨⟨Z404,(R Z7108 u98 98),Z404,Z404⟩,(R u96 Z1646 96),(R Z3022 u57 57),Z5744⟩,⟨⟨Z705,(R (R Z7401 u82 82) u98 98),Z705,Z705⟩,Z1981,Z3430,Z6144⟩,⟨⟨Z1175,(R Z7670 u122 122),Z1175,Z1175⟩,Z2235,Z3763,Z6464⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6861,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1505,(R u112 Z2474 112),Z5478⟩,⟨⟨Z519,(R (R Z7203 u74 74) u82 82),Z519,Z519⟩,(R u51 Z1773 51),Z3108,Z5837⟩,⟨⟨Z775,(R (R Z7498 u82 82) u122 122),Z775,Z775⟩,(R u48 Z2047 48),Z3500,(R Z6240 u82 82)⟩,⟨⟨Z1254,(R (R Z7751 u98 98) u122 122),Z1254,Z1254⟩,(R u112 Z2274 112),Z3861,(R Z6564 u98 98)⟩⟩,⟨⟨⟨Z288,(R Z6947 u82 82),Z288,Z288⟩,(R u32 Z1531 32),(R u116 Z2672 116),Z5591⟩,⟨⟨Z565,(R (R Z7228 u74 74) u98 98),Z565,Z565⟩,(R u116 Z1854 116),Z3184,(R Z5964 u74 74)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z7526 u82 82) u98 98) u118 118),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R Z2135 u97 97) u121 121),Z3613,Z6320⟩,⟨(R (R Z1354 u74 74) u82 82),Z2333,Z4802,(R (R Z6680 u118 118) u122 122)⟩⟩,⟨⟨⟨Z346,(R Z6994 u98 98),Z346,Z346⟩,(R u32 Z1578 32),Z2840,Z5666⟩,⟨⟨Z645,(R Z7264 u74 74),Z645,Z645⟩,Z1927,Z3324,Z6072⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z7569,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,(R (R (R Z2188 u74 74) u98 98) u122 122),Z3668,(R (R Z6392 u82 82) u122 122)⟩,⟨Z1395,(R u48 Z2361 48),Z5126,(R Z6769 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R Z6796 u82 82) u98 98),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,Z1404,(R u112 Z2378 112),Z5172⟩,⟨⟨Z353,(R (R Z7043 u74 74) u98 98),Z353,Z353⟩,(R u96 Z1601 96),Z2962,Z5687⟩,⟨⟨Z656,(R (R Z7310 u82 82) u98 98),Z656,Z656⟩,Z1937,Z3339,(R Z6104 u74 74)⟩,⟨⟨Z1108,(R Z7595 u98 98),Z1108,Z1108⟩,Z2204,Z3703,Z6404⟩⟩,⟨⟨⟨Z186,(R Z6829 u98 98),Z186,Z186⟩,(R u96 Z1450 96),(R u112 Z2433 112),Z5309⟩,⟨⟨(R u65 Z449 65),(R Z7135 u98 98),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1652 96),(R (R Z3047 u115 115) u121 121),Z5800⟩,⟨⟨Z737,(R Z7424 u98 98),Z737,Z737⟩,(R u119 Z2015 119),Z3446,(R Z6172 u74 74)⟩,⟨⟨(R u119 Z1187 119),(R Z7733 u98 98),(R u119 Z1187 119),(R u119 Z1187 119)⟩,Z2240,Z3826,Z6500⟩⟩,⟨⟨⟨Z247,(R Z6904 u74 74),Z247,Z247⟩,Z1511,(R u112 Z2482 112),Z5495⟩,⟨⟨Z539,(R (R Z7208 u74 74) u82 82),Z539,Z539⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z3130 u53 53) u57 57),Z5852⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7505 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2083,Z3522,Z6260⟩,⟨⟨Z1281,(R (R Z7766 u98 98) u122 122),Z1281,Z1281⟩,Z2295,Z3868,Z6596⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z6956 u82 82) u122 122),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1547 96),Z2750,Z5610⟩,⟨⟨Z600,(R Z7239 u74 74),Z600,Z600⟩,(R (R Z1892 u33 33) u53 53),(R u119 Z3248 119),(R Z6012 u118 118)⟩,⟨⟨(R u116 Z1024 116),(R Z7532 u82 82),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2146,Z3635,Z6348⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),Z2340,Z4900,(R Z6714 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R (R Z6801 u82 82) u118 118),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,Z1409,(R u112 Z2388 112),Z5240⟩,⟨⟨Z366,(R (R Z7085 u82 82) u98 98),Z366,Z366⟩,(R u96 Z1606 96),Z3005,Z5704⟩,⟨⟨Z669,(R Z7318 u82 82),Z669,Z669⟩,(R (R Z1971 u98 98) u118 118),Z3388,Z6120⟩,⟨⟨Z1129,(R Z7643 u98 98),Z1129,Z1129⟩,Z2223,Z3710,(R Z6432 u118 118)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6841 u98 98),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1483,(R u112 Z2437 112),Z5417⟩,⟨⟨(R u2 Z470 2),(R (R Z7178 u74 74) u98 98),(R u2 Z470 2),(R u2 Z470 2)⟩,(R u96 Z1657 96),Z3055,Z5809⟩,⟨⟨Z747,(R Z7452 u98 98),Z747,Z747⟩,(R u119 Z2020 119),Z3456,(R (R Z6195 u74 74) u98 98)⟩,⟨⟨Z1195,(R Z7739 u98 98),Z1195,Z1195⟩,(R u48 Z2253 48),Z3831,Z6528⟩⟩,⟨⟨⟨Z263,(R Z6918 u82 82),Z263,Z263⟩,Z1515,(R u51 (R u49 Z2590 49) 51),Z5505⟩,⟨⟨Z548,(R (R Z7214 u74 74) u82 82),Z548,Z548⟩,Z1822,(R Z3155 u117 117),Z5866⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z7512 u82 82) u98 98),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3555,(R Z6284 u122 122)⟩,⟨(R (R Z1304 u81 81) u121 121),Z2313,Z3874,(R Z6620 u122 122)⟩⟩,⟨⟨⟨Z308,(R Z6972 u98 98),Z308,Z308⟩,(R u96 Z1557 96),(R (R Z2759 u50 50) u53 53),Z5632⟩,⟨⟨Z618,(R (R Z7250 u74 74) u98 98),Z618,Z618⟩,Z1899,(R u48 (R u32 Z3274 32) 48),Z6040⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7538 u82 82),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2159,Z3656,(R (R Z6364 u82 82) u98 98)⟩,⟨Z1375,Z2344,Z5001,(R Z6731 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6808 u98 98),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,(R u32 Z1420 32),(R u48 Z2405 48),Z5263⟩,⟨⟨Z380,(R Z7093 u82 82),Z380,Z380⟩,(R u96 Z1643 96),(R u51 Z3016 51),Z5723⟩,⟨⟨Z694,(R Z7354 u98 98),Z694,Z694⟩,(R (R Z1975 u98 98) u118 118),Z3399,(R Z6132 u98 98)⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z7650 u98 98),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2230,Z3760,Z6452⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6847 u98 98),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1499,(R u48 Z2471 48),Z5458⟩,⟨⟨Z478,(R (R Z7192 u74 74) u98 98),Z478,Z478⟩,(R (R Z1733 u33 33) u50 50),(R Z3078 u52 52),Z5815⟩,⟨⟨Z772,(R Z7493 u82 82),Z772,Z772⟩,(R u48 Z2039 48),Z3488,(R (R Z6224 u74 74) u122 122)⟩,⟨⟨(R u32 Z1221 32),(R Z7746 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2261 48),Z3854,(R Z6542 u98 98)⟩⟩,⟨⟨⟨Z281,Z6935,Z281,Z281⟩,Z1519,(R u116 (R u114 Z2668 114) 116),Z5583⟩,⟨⟨(R Z562 u67 67),(R Z7220 u74 74),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1851,Z3163,Z5872⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7522 u82 82) u98 98),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R (R Z2130 u97 97) u121 121),Z3561,Z6304⟩,⟨Z1316,Z2328,Z3880,(R Z6644 u122 122)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6991,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1561 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5652⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7256 u74 74) u98 98),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R (R Z1922 u97 97) u117 117),(R u112 (R u96 Z3306 96) 112),Z6056⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R Z7549 u82 82) u122 122),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,(R (R Z2185 u74 74) u122 122),Z3663,(R Z6374 u82 82)⟩,⟨Z1385,Z2348,Z5061,(R Z6752 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6819 u98 98),Z158,Z158⟩,(R u96 Z1440 96),(R u112 Z2429 112),Z5283⟩,⟨⟨Z405,Z7110,Z405,Z405⟩,(R u96 Z1647 96),Z3031,Z5749⟩,⟨⟨(R Z720 u74 74),(R Z7402 u82 82),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1990,Z3433,(R Z6152 u118 118)⟩,⟨⟨(R u119 Z1178 119),(R Z7689 u98 98),(R u119 Z1178 119),(R u119 Z1178 119)⟩,Z2236,Z3764,Z6468⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6882 u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1507,(R u112 Z2475 112),Z5479⟩,⟨⟨Z522,(R (R Z7204 u74 74) u82 82),Z522,Z522⟩,(R u51 Z1782 51),Z3109,Z5841⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7499 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2050 48),Z3501,Z6244⟩,⟨⟨Z1255,(R Z7752 u98 98),Z1255,Z1255⟩,(R u112 Z2275 112),Z3862,Z6572⟩⟩,⟨⟨⟨Z289,(R (R Z6949 u82 82) u98 98),Z289,Z289⟩,(R u32 Z1532 32),(R u116 Z2674 116),Z5593⟩,⟨⟨Z567,(R Z7231 u74 74),Z567,Z567⟩,(R u116 Z1863 116),(R (R Z3210 u118 118) u122 122),(R Z5974 u82 82)⟩,⟨⟨Z989,(R (R (R Z7528 u82 82) u98 98) u122 122),Z989,Z989⟩,Z2139,Z3615,Z6322⟩,⟨(R (R Z1355 u82 82) u122 122),Z2335,Z4848,(R Z6684 u118 118)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6996 u98 98) u118 118),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1579 32),(R (R Z2862 u52 52) u55 55),Z5671⟩,⟨⟨Z650,(R (R Z7290 u74 74) u122 122),Z650,Z650⟩,Z1930,Z3328,(R Z6084 u118 118)⟩,⟨⟨Z1095,(R Z7578 u98 98),Z1095,Z1095⟩,Z2189,Z3670,(R Z6396 u82 82)⟩,⟨Z1397,(R u48 Z2364 48),Z5132,(R Z6779 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6797 u82 82),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,Z1406,(R u112 Z2385 112),Z5189⟩,⟨⟨Z354,(R Z7072 u98 98),Z354,Z354⟩,(R u96 Z1602 96),(R (R Z2968 u50 50) u57 57),Z5692⟩,⟨⟨Z657,(R Z7311 u82 82),Z657,Z657⟩,Z1943,Z3341,Z6108⟩,⟨⟨Z1113,(R Z7600 u118 118),Z1113,Z1113⟩,Z2205,Z3704,Z6408⟩⟩,⟨⟨⟨Z187,Z6831,Z187,Z187⟩,(R u96 Z1451 96),(R u112 Z2434 112),Z5312⟩,⟨⟨(R u65 Z450 65),(R Z7142 u122 122),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1653 96),(R (R Z3049 u115 115) u121 121),Z5801⟩,⟨⟨Z739,(R Z7434 u98 98),Z739,Z739⟩,Z2016,Z3447,(R Z6176 u74 74)⟩,⟨⟨(R u119 Z1190 119),(R Z7734 u98 98),(R u119 Z1190 119),(R u119 Z1190 119)⟩,Z2241,Z3828,Z6504⟩⟩,⟨⟨⟨(R u2 Z258 2),(R Z6906 u74 74),(R u2 Z258 2),(R u2 Z258 2)⟩,Z1512,(R u112 Z2484 112),Z5497⟩,⟨⟨Z541,(R (R (R Z7210 u74 74) u82 82) u118 118),Z541,Z541⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z3131 u53 53) u57 57),Z5859⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7507 u82 82) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2084,Z3524,Z6264⟩,⟨⟨Z1283,(R Z7768 u98 98),Z1283,Z1283⟩,Z2300,Z3869,Z6600⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6957 u82 82),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1548 96),Z2754,Z5618⟩,⟨⟨(R Z614 u74 74),(R Z7247 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u119 Z3251 119),(R Z6020 u122 122)⟩,⟨⟨(R u116 Z1025 116),(R (R Z7534 u82 82) u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2155,Z3637,(R Z6352 u82 82)⟩,⟨Z1360,Z2341,Z4903,(R Z6717 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z6803 u82 82) u122 122),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,Z1410,(R u112 Z2389 112),Z5247⟩,⟨⟨Z377,(R Z7086 u82 82),Z377,Z377⟩,(R u96 Z1608 96),Z3006,Z5706⟩,⟨⟨Z670,(R Z7322 u98 98),Z670,Z670⟩,(R Z1972 u98 98),Z3392,Z6124⟩,⟨⟨(R (R Z1143 u82 82) u118 118),(R Z7644 u98 98),(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,Z2224,Z3712,(R Z6440 u122 122)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6843 u98 98) u118 118),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1484,(R u48 Z2457 48),Z5441⟩,⟨⟨Z471,(R Z7179 u74 74),Z471,Z471⟩,(R u96 Z1658 96),Z3056,Z5812⟩,⟨⟨Z748,(R Z7490 u82 82),Z748,Z748⟩,(R u119 Z2022 119),Z3460,(R (R Z6196 u74 74) u98 98)⟩,⟨⟨(R u32 Z1216 32),(R Z7741 u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2254 48),Z3832,Z6532⟩⟩,⟨⟨⟨Z267,(R Z6922 u98 98),Z267,Z267⟩,Z1516,(R u51 (R u49 Z2591 49) 51),Z5506⟩,⟨⟨Z550,(R Z7215 u74 74),Z550,Z550⟩,(R Z1842 u52 52),(R (R Z3156 u117 117) u121 121),Z5868⟩,⟨⟨Z936,(R Z7513 u82 82),Z936,Z936⟩,Z2110,Z3557,Z6288⟩,⟨(R (R Z1305 u81 81) u121 121),Z2314,Z3875,Z6624⟩⟩,⟨⟨⟨Z309,Z6981,Z309,Z309⟩,(R u96 Z1558 96),(R u119 Z2823 119),Z5636⟩,⟨⟨Z621,(R (R (R Z7252 u74 74) u98 98) u118 118),Z621,Z621⟩,Z1901,(R u48 (R u32 Z3283 32) 48),Z6044⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7539 u82 82),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2162,Z3658,(R Z6366 u82 82)⟩,⟨Z1376,Z2345,Z5028,(R Z6734 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z6813 u118 118),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,(R u32 Z1426 32),(R u48 Z2408 48),Z5265⟩,⟨⟨Z392,(R Z7097 u98 98),Z392,Z392⟩,(R u96 Z1644 96),(R u51 Z3017 51),Z5732⟩,⟨⟨Z695,(R Z7355 u98 98),Z695,Z695⟩,(R (R Z1976 u98 98) u118 118),Z3424,Z6136⟩,⟨⟨Z1148,(R Z7651 u98 98),Z1148,Z1148⟩,Z2231,Z3761,(R Z6456 u98 98)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6853 u122 122),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1501,(R u112 Z2472 112),Z5475⟩,⟨⟨Z512,(R Z7194 u74 74),Z512,Z512⟩,Z1765,(R Z3101 u122 122),Z5816⟩,⟨⟨Z773,(R Z7494 u82 82),Z773,Z773⟩,(R u48 Z2044 48),Z3491,(R Z6232 u74 74)⟩,⟨⟨(R u96 Z1229 96),(R Z7747 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2269 112),Z3859,(R (R Z6552 u98 98) u118 118)⟩⟩,⟨⟨⟨Z282,(R Z6936 u98 98),Z282,Z282⟩,(R u32 Z1522 32),(R u116 (R u114 Z2669 114) 116),Z5588⟩,⟨⟨(R Z563 u67 67),(R (R Z7224 u74 74) u122 122),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u116 Z1852 116),Z3166,Z5946⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7523 u82 82) u98 98),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R (R Z2133 u97 97) u121 121),Z3572,Z6308⟩,⟨Z1317,Z2329,Z3881,Z6648⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6992 u98 98),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1572,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5658⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7258 u74 74),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R Z1923 u97 97) u117 117),(R u112 (R u96 Z3309 96) 112),(R Z6062 u98 98)⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z7551 u82 82),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,(R (R (R Z2186 u74 74) u98 98) u122 122),Z3665,(R Z6376 u82 82)⟩,⟨Z1388,(R u48 Z2349 48),Z5091,(R (R Z6754 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6824 u118 118),Z159,Z159⟩,(R u96 Z1444 96),(R u112 Z2430 112),Z5292⟩,⟨⟨(R u65 Z443 65),(R Z7128 u98 98),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1648 96),Z3035,Z5752⟩,⟨⟨Z721,(R Z7403 u82 82),Z721,Z721⟩,Z1992,Z3437,(R Z6160 u122 122)⟩,⟨⟨(R u119 Z1181 119),(R Z7690 u98 98),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2237,Z3810,(R Z6476 u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6887 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1508,(R u112 Z2477 112),Z5480⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R Z1787 u3 3) u33 33),Z3115,Z5845⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7502 u82 82) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2058 112),Z3517,Z6248⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7753 u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2279 112),Z3863,Z6576⟩⟩,⟨⟨⟨Z293,(R Z6950 u82 82),Z293,Z293⟩,(R u32 Z1533 32),(R u116 (R Z2679 u115 115) 116),Z5594⟩,⟨⟨Z588,(R (R Z7235 u74 74) u122 122),Z588,Z588⟩,(R u116 Z1864 116),Z3211,(R Z5989 u98 98)⟩,⟨⟨Z1021,(R (R Z7529 u82 82) u98 98),Z1021,Z1021⟩,Z2142,Z3619,Z6324⟩,⟨(R (R Z1356 u74 74) u122 122),Z2337,Z4871,(R Z6688 u118 118)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z6998 u98 98) u122 122),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1582 32),(R (R Z2865 u52 52) u55 55),Z5674⟩,⟨⟨Z651,(R Z7307 u82 82),Z651,Z651⟩,Z1931,Z3331,(R Z6092 u122 122)⟩,⟨⟨Z1101,(R Z7589 u98 98),Z1101,Z1101⟩,Z2191,Z3697,(R Z6398 u82 82)⟩,⟨Z1400,(R u112 Z2375 112),Z5137,(R Z6783 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z6798 u82 82),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,Z1407,(R u112 Z2386 112),Z5192⟩,⟨⟨Z356,(R Z7082 u82 82),Z356,Z356⟩,(R u96 Z1603 96),Z2999,Z5693⟩,⟨⟨Z665,(R Z7312 u82 82),Z665,Z665⟩,Z1954,Z3384,Z6112⟩,⟨⟨Z1114,(R Z7602 u122 122),Z1114,Z1114⟩,Z2209,Z3706,(R Z6412 u98 98)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6839 u98 98),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1466,(R u112 Z2435 112),Z5362⟩,⟨⟨(R u65 Z452 65),(R (R Z7174 u74 74) u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1654 96),(R Z3050 u115 115),Z5805⟩,⟨⟨Z741,(R Z7445 u98 98),Z741,Z741⟩,Z2018,Z3451,(R (R Z6178 u74 74) u82 82)⟩,⟨⟨(R u119 Z1192 119),(R (R Z7736 u98 98) u118 118),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u48 Z2243 48),Z3829,(R Z6516 u118 118)⟩⟩,⟨⟨⟨Z261,(R (R Z6907 u74 74) u98 98),Z261,Z261⟩,Z1513,(R u112 Z2487 112),Z5498⟩,⟨⟨Z542,(R (R (R Z7212 u74 74) u82 82) u122 122),Z542,Z542⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z3152 u117 117) u121 121),Z5862⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7510 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3525,Z6268⟩,⟨⟨Z1292,(R (R Z7788 u118 118) u122 122),Z1292,Z1292⟩,Z2306,Z3870,Z6604⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6958 u82 82),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1549 96),(R (R Z2756 u50 50) u53 53),Z5623⟩,⟨⟨Z616,(R (R Z7248 u74 74) u98 98),Z616,Z616⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3260,Z6032⟩,⟨⟨Z1042,(R (R Z7536 u82 82) u122 122),Z1042,Z1042⟩,Z2156,Z3644,(R Z6356 u82 82)⟩,⟨Z1370,Z2342,Z4925,(R Z6721 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6804 u82 82),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,Z1411,(R u48 Z2402 48),Z5255⟩,⟨⟨Z378,(R Z7088 u82 82),Z378,Z378⟩,(R u32 Z1629 32),(R u51 Z3007 51),Z5707⟩,⟨⟨Z671,(R Z7333 u98 98),Z671,Z671⟩,(R (R Z1973 u98 98) u118 118),Z3394,Z6128⟩,⟨⟨(R (R Z1144 u82 82) u118 118),(R Z7645 u98 98),(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,Z2226,Z3756,Z6444⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6845 u98 98) u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1485,(R u48 Z2462 48),Z5453⟩,⟨⟨Z472,(R Z7186 u74 74),Z472,Z472⟩,Z1723,Z3075,Z5813⟩,⟨⟨Z749,(R (R Z7491 u82 82) u98 98),Z749,Z749⟩,Z2025,Z3462,(R Z6208 u74 74)⟩,⟨⟨(R u32 Z1218 32),(R (R Z7743 u98 98) u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2255 48),Z3842,(R Z6536 u98 98)⟩⟩,⟨⟨⟨Z276,(R Z6932 u82 82),Z276,Z276⟩,Z1517,(R u116 (R u114 Z2666 114) 116),Z5507⟩,⟨⟨Z551,(R (R Z7217 u74 74) u98 98),Z551,Z551⟩,(R Z1843 u52 52),(R (R Z3157 u117 117) u121 121),Z5870⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7514 u82 82),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2113,Z3559,(R Z6296 u82 82)⟩,⟨(R (R Z1306 u81 81) u121 121),Z2315,Z3876,Z6628⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6982 u98 98),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1559 96),(R u119 Z2833 119),Z5637⟩,⟨⟨Z622,(R (R (R Z7254 u74 74) u98 98) u122 122),Z622,Z622⟩,Z1912,(R u48 (R u32 Z3284 32) 48),(R Z6046 u82 82)⟩,⟨⟨Z1070,(R (R Z7543 u82 82) u122 122),Z1070,Z1070⟩,(R (R Z2183 u98 98) u122 122),Z3660,(R Z6368 u82 82)⟩,⟨Z1380,Z2346,Z5053,(R Z6738 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6815 u122 122),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R u32 Z1431 32),(R u48 Z2411 48),Z5266⟩,⟨⟨Z403,(R Z7104 u122 122),Z403,Z403⟩,(R u96 Z1645 96),(R u51 Z3019 51),Z5736⟩,⟨⟨Z697,(R Z7365 u118 118),Z697,Z697⟩,Z1977,Z3428,Z6140⟩,⟨⟨Z1160,(R Z7657 u122 122),Z1160,Z1160⟩,Z2232,Z3762,Z6460⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6860 u122 122),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1502,(R u112 Z2473 112),Z5476⟩,⟨⟨Z518,(R (R Z7202 u74 74) u82 82),Z518,Z518⟩,(R u51 Z1771 51),Z3105,Z5834⟩,⟨⟨Z774,(R (R Z7496 u82 82) u118 118),Z774,Z774⟩,(R u48 Z2045 48),Z3495,(R Z6238 u82 82)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7749 u98 98) u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2273 112),Z3860,(R (R Z6560 u98 98) u122 122)⟩⟩,⟨⟨⟨Z287,Z6945,Z287,Z287⟩,(R u32 Z1530 32),(R u116 (R u114 Z2670 114) 116),Z5589⟩,⟨⟨(R Z564 u67 67),(R Z7225 u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1853,Z3181,Z5956⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7524 u82 82) u98 98),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R (R Z2134 u97 97) u121 121),Z3579,Z6316⟩,⟨Z1327,Z2331,Z3885,Z6652⟩⟩,⟨⟨⟨Z342,(R Z6993 u98 98),Z342,Z342⟩,(R u32 Z1575 32),(R u119 (R Z2838 u115 115) 119),Z5661⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7262 u74 74) u122 122),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1924,(R u112 (R u96 Z3310 96) 112),(R Z6064 u98 98)⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z7566 u82 82),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,(R (R (R Z2187 u74 74) u98 98) u122 122),Z3666,(R (R Z6384 u82 82) u118 118)⟩,⟨Z1394,(R u48 Z2351 48),Z5093,(R Z6765 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6826 u122 122),Z184,Z184⟩,(R u96 Z1445 96),(R u112 Z2431 112),Z5293⟩,⟨⟨(R u65 Z446 65),(R Z7129 u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1649 96),Z3044,Z5785⟩,⟨⟨(R Z723 u74 74),(R Z7404 u82 82),(R Z723 u74 74),(R Z723 u74 74)⟩,(R u119 Z2006 119),Z3443,Z6164⟩,⟨⟨Z1185,(R Z7695 u98 98),Z1185,Z1185⟩,Z2238,Z3813,Z6488⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6891 u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1509,(R u112 Z2478 112),Z5488⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7206 u74 74) u82 82),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1796,Z3121,Z5848⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7503 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2061 112),Z3519,Z6252⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7760 u98 98) u118 118) u122 122),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2281 112),Z3864,(R Z6584 u118 118)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6951 u82 82),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1535 32),Z2748,Z5596⟩,⟨⟨Z590,(R Z7236 u74 74),Z590,Z590⟩,(R Z1866 u98 98),Z3224,(R Z5991 u98 98)⟩,⟨⟨(R u116 Z1022 116),(R (R Z7530 u82 82) u98 98),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2144,Z3620,(R Z6332 u118 118)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),Z2338,Z4874,(R Z6704 u122 122)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z6999 u98 98),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1599 96),Z2958,Z5678⟩,⟨⟨Z652,(R Z7308 u82 82),Z652,Z652⟩,Z1932,Z3333,Z6100⟩,⟨⟨Z1102,(R Z7590 u98 98),Z1102,Z1102⟩,Z2200,Z3699,(R Z6400 u82 82)⟩,⟨Z1401,(R u112 Z2376 112),Z5160,(R Z6794 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16508 ok16508)
