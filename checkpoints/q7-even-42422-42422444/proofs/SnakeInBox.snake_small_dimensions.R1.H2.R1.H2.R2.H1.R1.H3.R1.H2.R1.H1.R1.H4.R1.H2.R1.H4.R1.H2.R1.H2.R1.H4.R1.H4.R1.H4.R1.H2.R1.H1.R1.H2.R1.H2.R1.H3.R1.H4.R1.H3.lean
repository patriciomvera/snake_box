import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s36938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342715) (lf 57349) (lf 57349)) (node (lf 11363716799950966136882) (lf 9298239989218691383372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327403610181) (lf 1098953083653931016) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 7748515298953851863062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 82209907429036952849072136) (lf 9298077831044803428376) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33539064487963) (lf 141303082745868) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 134148203331596) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 135247849668634) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 7527055295275178770462) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 135250735710234) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 134148203823116) (lf 761945) (lf 761945)) (node (lf 3375385) (lf 9002893904764476096550) (lf 3375385) (lf 3375385))) (node (node (lf 101716168319113) (lf 9297996778346138517550) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360290627659) (lf 141303619682378) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132507057627309) (lf 107757106135054) (lf 132507057627309) (lf 132507057627309)) (node (lf 3490121) (lf 9076861041537218084932) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4764917767) (lf 7526974222785304559632) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796951) (lf 9372081032898448162936) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 747672309900558344) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 9224317875248083648534) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 116560313417880) (lf 9150296715071022415900) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124085) (lf 141300398063630) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051474) (lf 107756703137804) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14093889002893308837950) (lf 7748380198661611896868) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1318945) (lf 7379535385880762466334) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 1157532867514368038) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105561) (lf 801723200399654926) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 9076743931454231822374) (lf 3359007) (lf 3359007))) (node (node (lf 11068532865974057410572) (lf 9298140896832749518900) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1062970472298815684) (lf 1126034055449444385) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139654084542638) (lf 137447141359630) (lf 139654084542638) (lf 139654084542638)) (node (lf 3342675) (lf 9224434995226674561094) (lf 3342675) (lf 3342675)))) (node (node (node (lf 92369178460297) (lf 7896026197850478526480) (lf 92369178460297) (lf 92369178460297)) (node (lf 100617327796375) (lf 801729253485199368) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8707745983091911983112) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 882796790993436698) (lf 16712130777) (lf 16712130777))) (node (node (lf 118208171548823) (lf 9371765730346996776988) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992669) (lf 747680010172940310) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 1125990074983677964) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 9224254832549881741348) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 8855364983772758523934) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839118407) (lf 97867340005426) (lf 5839118407) (lf 5839118407)) (node (lf 15369543845) (lf 129749620047886) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 8707755013380910923826) (lf 3391789) (lf 3391789))) (node (node (lf 3288719377) (lf 9371900852629469298742) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 1107960283042775048) (lf 5436448841) (lf 5436448841)) (node (lf 16846348531) (lf 82468338352150) (lf 16846348531) (lf 16846348531)) (node (lf 3424615) (lf 9224435001823744327762) (lf 3424615) (lf 3424615)))) (node (node (node (lf 43432789811215) (lf 7526974227183351070744) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 141297310679052) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 9002956938666584981512) (lf 5973385289) (lf 5973385289)) (node (lf 140204578857147) (lf 891820483057057818) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7969822190145161576584) (lf 9371864809538799108124) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 91270269943834) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 1125997771565187084) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 9076861023945032040484) (lf 3211529) (lf 3211529))) (node (node (lf 12215238823) (lf 8043618178033072422952) (lf 12215238823) (lf 12215238823)) (node (lf 114912455614661) (lf 108856617779233) (lf 114912455614661) (lf 114912455614661)) (node (lf 131956697792680) (lf 891803990382395406) (lf 131956697792680) (lf 131956697792680)) (node (lf 3375425) (lf 891820483325509700) (lf 3375425) (lf 3375425))) (node (node (lf 168228903354419) (lf 8043735281518988918842) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 6051207670890045292552) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 7231871356900223533078) (lf 139104933028083) (lf 139104933028083)) (lf 3277173)))) (node (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 12685058227) (lf 9372081008709192351820) (lf 12685058227) (lf 12685058227)) (node (lf 119311307530437) (lf 6567779555349635563528) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 8707754997987748134934) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114359947894920) (lf 6198817663272125448220) (lf 114359947894920) (lf 114359947894920)) (node (lf 67624193450011) (lf 135250735710220) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398212635) (lf 738672804676943884) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180221) (lf 1108000964973576218) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 34636696870927) (lf 9150368773764572102686) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 882795697723179044) (lf 1548449) (lf 1548449)) (node (lf 1056849) (lf 1098993765584617484) (lf 1056849) (lf 1056849)) (node (lf 3490073) (lf 7748524314949199642662) (lf 3490073) (lf 3490073))) (node (node (lf 12416524425) (lf 9372080992216517935150) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 137447611514954) (lf 1679437) (lf 1679437)) (node (lf 1135039063399366860) (lf 1107993268392067086) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3244363) (lf 9224480030123436720196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 22541129293831) (lf 6420178585559972954128) (lf 22541129293831) (lf 22541129293831)) (node (lf 65424633258023) (lf 10805583946) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 9076545756577952743432) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371822294) (lf 9224480004834669281302) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47830836387863) (lf 8043537106642709839900) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 115459526115342) (lf 4094074909) (lf 4094074909)) (node (lf 137453719216338) (lf 129749620047884) (lf 137453719216338) (lf 137453719216338)) (node (lf 17114783935) (lf 9224119724561060380708) (lf 17114783935) (lf 17114783935))) (node (node (lf 270353) (lf 7896044219945569435678) (lf 270353) (lf 270353)) (node (lf 1459212463588810756) (lf 91270270238758) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9445732885817342951584) (lf 945838390622994446) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 9224434977634488516646) (lf 3195173) (lf 3195173))) (node (node (lf 15906349229) (lf 7896044233139708969014) (lf 15906349229) (lf 15906349229)) (node (lf 129757137707204) (lf 74767730311176) (lf 129757137707204) (lf 129757137707204)) (node (lf 13577380161132188794928) (lf 1126015363751493646) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3359063) (lf 1062964968028782666) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900812294652559497) (lf 8043618164838932889616) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135802505322663) (lf 1157540562082611208) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 891787497976676360) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979483) (lf 1062940778772611098) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117658348617879) (lf 7822257242551085383708) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341807) (lf 891801246972297238) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 91264431472652) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 9002902910864219226148) (lf 3260675) (lf 3260675))) (node (node (lf 125356406538405) (lf 8043744273325080887326) (lf 125356406538405) (lf 125356406538405)) (node (lf 12027664488512367419398) (lf 1157554858552557618) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 196820500791334) (lf 747687700647411726) (lf 196820500791334) (lf 196820500791334)) (node (lf 3162419) (lf 945853783786209330) (lf 3162419) (lf 3162419))) (node (node (lf 3288670225) (lf 9150566945342316298294) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 738665108095483912) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 1107967979624284182) (lf 16846315699) (lf 16846315699)) (node (lf 3309933) (lf 9224480052113669275756) (lf 3309933) (lf 3309933)))) (node (node (node (lf 9961448981879765196806) (lf 7526983234382605828120) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8120639513) (lf 141298250317836) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 9224434961141814099976) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 1098986069003108378) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 50031738740763) (lf 8855419025868775440412) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 108856349040666) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 1062957271447273484) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 9224480012531250675748) (lf 3293453) (lf 3293453))) (node (node (lf 10920724719606218145800) (lf 9371765739143089799212) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399367) (lf 945864784204152902) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1098969576328445966) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 9076689904751377694788) (lf 3506497) (lf 3506497))) (node (node (lf 133602945179827) (lf 9298140900131284402234) (lf 133602945179827) (lf 133602945179827)) (node (lf 185823505596499) (lf 675614715862499336) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 8707610882799672016918) (lf 139104933028053) (lf 139104933028053)) (lf 3375481)))) (node (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 16443154611) (lf 9372081013107238862932) (lf 16443154611) (lf 16443154611)) (node (lf 14832804051) (lf 7748371176069194350600) (lf 14832804051) (lf 14832804051)) (node (lf 8523800663) (lf 945838390623420438) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147990681) (lf 6862900449926877265948) (lf 12147990681) (lf 12147990681)) (node (lf 12685107379) (lf 141297310679054) (lf 12685107379) (lf 12685107379)) (node (lf 52232909840411) (lf 82468338319372) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513900345000124) (lf 1126029657402867738) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798358) (lf 7822230222052832739358) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 945846092506480676) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 1108015258624950284) (lf 1827025) (lf 1827025)) (node (lf 3277083) (lf 9224263840848648126502) (lf 3277083) (lf 3277083))) (node (node (lf 1532077) (lf 9371765743541136310324) (lf 1532077) (lf 1532077)) (node (lf 42336231399437) (lf 1157560358258262098) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413527748780) (lf 1062958370958917646) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3490125) (lf 1107994367903744070) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79790579942186610048679940) (lf 7895918111459421437968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957927) (lf 88519812939784) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 801715505429102600) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280234678) (lf 891802890870751258) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47830836371463) (lf 9297933718055750565916) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107741) (lf 141303619682318) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 747687700647411724) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 7748434241857140441124) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 9297996769550045495326) (lf 1319057) (lf 1319057)) (node (lf 116561924391109) (lf 1157554857747251238) (lf 116561924391109) (lf 116561924391109)) (node (lf 2007269) (lf 1125982378402168846) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 7305793456577180106802) (lf 3326245) (lf 3326245))) (node (node (lf 11879702695) (lf 7896107283534492270646) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 747672307484426248) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175177937) (lf 1108019656671526926) (lf 16175177937) (lf 16175177937)) (node (lf 3318163) (lf 1099008059235991626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217707533) (lf 9298077826646756917264) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925158) (lf 1157559253780561928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 9076689871766028861448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702429936701104218) (lf 882803388063301658) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 1062938032812687382) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1107976775717404684) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 1062939679261278244) (lf 3326211) (lf 3326211))) (node (node (lf 2751782919) (lf 9371927861033094037534) (lf 2751782919) (lf 2751782919)) (node (lf 14362935495) (lf 945863684692525124) (lf 14362935495) (lf 14362935495)) (node (lf 16711983273) (lf 90164919828494) (lf 16711983273) (lf 16711983273)) (node (lf 3309875) (lf 1125997771565383730) (lf 3309875) (lf 3309875))) (node (node (lf 11879702673) (lf 9372062982216054931510) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 891787497707782152) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 7231862349700968775702) (lf 68727597867093) (lf 68727597867093)) (lf 3408241))) (node (node (node (lf 1187857) (lf 8855148807692109463576) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 107762944606220) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 90162369511436) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 945864778902454298) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270064576834289691) (lf 9372026939125384740892) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 499761) (lf 17247584282) (lf 499761) (lf 499761)) (node (lf 17114587351) (lf 108856617779212) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 7748434242956652068902) (lf 3375377) (lf 3375377))) (node (node (lf 11342766245) (lf 9298077842039919706156) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 1098987169387544646) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 891810587452260366) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195205) (lf 1098986069003157572) (lf 3195205) (lf 3195205))) (node (node (lf 133053122248883) (lf 9372026963314640552008) (lf 133053122248883) (lf 133053122248883)) (node (lf 119861130461395) (lf 9224047651573859532808) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664461525) (lf 7231925400095752077334) (lf 139104664461525) (lf 139104664461525)) (lf 3473785)))) (node (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 16443220149) (lf 9372026973210245202010) (lf 16443220149) (lf 16443220149)) (node (lf 14564368581) (lf 9224110701968642834440) (lf 14564368581) (lf 14564368581)) (node (lf 136905775538391) (lf 1125982378402594838) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12080873624) (lf 7822131141761518780444) (lf 12080873624) (lf 12080873624)) (node (lf 138001528610995) (lf 91270269943822) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694811) (lf 1107967979624251404) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243728991) (lf 6567788577942053109796) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 122056529404054) (lf 7896026205547059920926) (lf 122056529404054) (lf 122056529404054)) (node (lf 9445588753034933305504) (lf 1157560355171254308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 1126035154961088524) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 1107976775717699622) (lf 3391773) (lf 3391773))) (node (node (lf 59926672416805) (lf 9150503893848021368884) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1157560360003092588) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114456239) (lf 115454224449550) (lf 17114456239) (lf 17114456239)) (node (lf 3195219) (lf 9076743949046417866822) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92919001391241) (lf 9297870661063897497616) (lf 92919001391241) (lf 92919001391241)) (node (lf 135802102669479) (lf 1157507576733286408) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9224173752363426136072) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 1098968476816801818) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10256777044239291973655) (lf 8043591149838238384156) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16980091067) (lf 88520752578582) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 90164919828492) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 7305793448880598712356) (lf 2105597) (lf 2105597))) (node (node (lf 1315079681447624741) (lf 8043699237328807100446) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 1125991177113255974) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 107756703137806) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 9076680887656518287410) (lf 3424553) (lf 3424553))) (node (node (lf 1433767) (lf 9371864823832450269238) (lf 1433767) (lf 1433767)) (node (lf 14966972615) (lf 74771756843016) (lf 14966972615) (lf 14966972615)) (node (lf 16577896691) (lf 747680004065935382) (lf 16577896691) (lf 16577896691)) (node (lf 3473761) (lf 1126034055449444426) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9887797121271134789636) (lf 9372026932528314974224) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076653868811560468630) (lf 1157562552315494408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 1098953083654324232) (lf 5973401685) (lf 5973401685)) (node (lf 1702429936633724986) (lf 1062947375842476058) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10330573028833030774792) (lf 7822338307344378200092) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 1125988427595989014) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 97861501337612) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 8707809048879858073636) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 9298275992726942973982) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 1157559257807093828) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174882985) (lf 1107975676205760526) (lf 16174882985) (lf 16174882985)) (node (lf 3359031) (lf 9003074055346641010738) (lf 3359031) (lf 3359031))) (node (node (lf 11879653521) (lf 8043699252721969889338) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 1098953083653832712) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 8707601875600417259542) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506545))) (node (node (node (lf 26939175854089) (lf 7527109335172172431384) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 17247584268) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 108856348885004) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 1126008766681628698) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020239958042) (lf 6862963501421172195358) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 129753177489434) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 1107994367903711244) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 7305793449980110340134) (lf 3490065) (lf 3490065))) (node (node (lf 12416524455) (lf 9372080991117006307372) (lf 12416524455) (lf 12416524455)) (node (lf 14564270217) (lf 141301337702474) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091621) (lf 1098976173398310926) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 9002956971651933814852) (lf 3342661) (lf 3342661))) (node (node (lf 31339638579237) (lf 9371900864724097204300) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 882780298318921736) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 9076599807470062682134) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3219847))))) (node (node (node (node (node (lf 17314136068) (lf 3375485) (lf 17314136068) (lf 17314136068)) (node (lf 11363716799950966136868) (lf 9372026965513663807564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327672045637) (lf 1107960283042889736) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040562678857908) (lf 9076680872263355498518) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849055752) (lf 8043744270026546003992) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67624059232283) (lf 134151224066060) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 135247849177100) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 137447141359642) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 17044242358287) (lf 7600842271570151194654) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105535) (lf 141303753916442) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 135247849668620) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 9076680881059448520742) (lf 3408153) (lf 3408153))) (node (node (lf 12416524453) (lf 9371783754641110941742) (lf 12416524453) (lf 12416524453)) (node (lf 181424653697099) (lf 141303753916490) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104127590605) (lf 945863679390810126) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539273) (lf 9224434994127162933316) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4765048839) (lf 8043483056850111528976) (lf 4765048839) (lf 4765048839)) (node (lf 34638307680295) (lf 10805583884) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470487) (lf 7748380183268449107976) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310421687) (lf 9003074039953478221846) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237015) (lf 9297870667660967264284) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 108862456250382) (lf 4094124077) (lf 4094124077)) (node (lf 122060556427474) (lf 108856348983308) (lf 122060556427474) (lf 122060556427474)) (node (lf 17114816759) (lf 8707610890496253411364) (lf 17114816759) (lf 17114816759))) (node (node (lf 270367) (lf 7527109338470707314718) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 891803990382395425) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 882787994900283406) (lf 1777825) (lf 1777825)) (node (lf 3408159) (lf 9224317884044176670758) (lf 3408159) (lf 3408159))) (node (node (lf 11879686309) (lf 9372026952319524274228) (lf 11879686309) (lf 11879686309)) (node (lf 120960239378628) (lf 1126034055919255668) (lf 120960239378628) (lf 120960239378628)) (node (lf 17047339182) (lf 1062964968028782606) (lf 17047339182) (lf 17047339182)) (node (lf 3391829) (lf 9076897071433748742214) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109961364504713) (lf 8043600150440423374864) (lf 109961364504713) (lf 109961364504713)) (node (lf 135801968418983) (lf 1157532865501102088) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9002893888271801679880) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114393) (lf 891803990382395418) (lf 16712114393) (lf 16712114393))) (node (node (lf 118209782161559) (lf 7379535384781250838556) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 1157516373765963798) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 801731996492808204) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 891802891139465252) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 9150512888952648220702) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834057990151) (lf 141299190153266) (lf 47834057990151) (lf 47834057990151)) (node (lf 974919) (lf 134148203429902) (lf 974919) (lf 974919)) (node (lf 3522861) (lf 9002902918560800620594) (lf 3522861) (lf 3522861))) (node (node (lf 3288703017) (lf 8043744286519220420662) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 1125974681820692488) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 945838390623027222) (lf 16577880275) (lf 16577880275)) (node (lf 3457383) (lf 9224471030620763357266) (lf 3457383) (lf 3457383)))) (node (node (node (lf 43433863553039) (lf 8043483061248158040088) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 10804740108) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 9076743914961557405704) (lf 8120901717) (lf 8120901717)) (node (lf 138005018534075) (lf 107757106135066) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 32437673631771) (lf 8043708243428550230044) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 141298384551962) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 891820483057057804) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 9224434976534976888868) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 9298077839840896450600) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 108862456283206) (lf 119310502125765) (lf 119310502125765)) (node (lf 136354744303784) (lf 91264431472654) (lf 136354744303784) (lf 136354744303784)) (node (lf 3408193) (lf 7748524331441874059332) (lf 3408193) (lf 3408193))) (node (node (lf 168229171789875) (lf 8043744288718243676218) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 6124994647185017716744) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 7305658333195195957270) (lf 139104664576213) (lf 139104664576213)) (lf 3309941)))) (node (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 134702859460787) (lf 9372081009808703979598) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368595) (lf 7231862342004387381256) (lf 14564368595) (lf 14564368595)) (node (lf 8121147479) (lf 9002902903167637831702) (lf 8121147479) (lf 8121147479))) (node (node (lf 114361021759633) (lf 6346391615862070296604) (lf 114361021759633) (lf 114361021759633)) (node (lf 67623924949019) (lf 137449758998540) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 747680004065902604) (lf 67626206978075) (lf 67626206978075)) (node (lf 139104664527069) (lf 1126015363751493658) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52228882915343) (lf 9297942726354516951070) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 891802890870751265) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 1108000964973576204) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 8707755006783841157158) (lf 3522841) (lf 3522841))) (node (node (lf 6789194545579406164104) (lf 7527091336166825705524) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388921925) (lf 141304022384714) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399366828) (lf 1126007667169984526) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3260747) (lf 945864778902487110) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13745036271621) (lf 6862900443329807499280) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258007) (lf 141303082745889) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9224119709167897591816) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371822262) (lf 747687700647411738) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 47830433718279) (lf 6862963500321660567580) (lf 47830433718279) (lf 47830433718279)) (node (lf 8389107765) (lf 141301337702414) (lf 8389107765) (lf 8389107765)) (node (lf 137453853434066) (lf 134148203429900) (lf 137453853434066) (lf 137453853434066)) (node (lf 9445881521099733975230) (lf 7231925407792333471780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319071) (lf 8043618172535514284062) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246212) (lf 141298384846886) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1990885) (lf 1062931982679457806) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 9076897053841562697766) (lf 3227941) (lf 3227941))) (node (node (lf 1062952877965025444) (lf 8043618185729653817398) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815684) (lf 675614712372756488) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1657395039200477232) (lf 1099008059235991566) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3424599) (lf 1098993765584617546) (lf 3424599) (lf 3424599)))) (node (node (node (lf 15944059559941) (lf 7822338300747308433424) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802505322647) (lf 1062938031873163272) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 7748524298456525225992) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 1098969576328445978) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117659959230615) (lf 7896044218846057807900) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341791) (lf 88520752971798) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 945847186716147724) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 9076689887159191650340) (lf 3285391) (lf 3285391))) (node (node (lf 125356406571173) (lf 8855419026968287068190) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393167559) (lf 1107983375673507890) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175112393) (lf 801730896981164046) (lf 16175112393) (lf 16175112393)) (node (lf 3195187) (lf 1062947375842672690) (lf 3195187) (lf 3195187))) (node (node (lf 7583703081) (lf 9298140897932261146678) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 747672307484442632) (lf 14027448525) (lf 14027448525)) (node (lf 16309182643) (lf 1125982378402201622) (lf 16309182643) (lf 16309182643)) (node (lf 3342701) (lf 9224480056511715786868) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9961593097067841052678) (lf 7600770210677578252312) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416639157) (lf 91270269943820) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 9224470989938833129480) (lf 8120901657) (lf 8120901657)) (node (lf 1135045111048782010) (lf 1107993268392067098) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1270046982769180699) (lf 9150566931048665137180) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 516153) (lf 108862456250394) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 1098986069003108364) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 7231925408891845099558) (lf 3326221) (lf 3326221))) (node (node (lf 10920724719606218129416) (lf 7527109346167288709164) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912455614601) (lf 945864782056669254) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 1107976775717404686) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 9224263857341322543172) (lf 3522881) (lf 3522881))) (node (node (lf 133603213631667) (lf 9371927876426256826426) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953392339) (lf 7748308125674411048968) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 9002758787979561713686) (lf 139104933028021) (lf 139104933028021)) (lf 3408249)))) (node (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 12416622757) (lf 9372026971011221946454) (lf 12416622757) (lf 12416622757)) (node (lf 134704470319301) (lf 8707601867903835865096) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523800631) (lf 1062931982679883798) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295474329) (lf 7379409283991684235292) (lf 14295474329) (lf 14295474329)) (node (lf 138001394393267) (lf 10804740110) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195803) (lf 945838390622994444) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513899808129212) (lf 1108019656671526938) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550798350) (lf 8043591150937750011934) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 1062939682818326564) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 1126029657402867724) (lf 2105567) (lf 2105567)) (node (lf 3293467) (lf 945847186716442662) (lf 3293467) (lf 3293467))) (node (node (lf 1532079) (lf 7527109350565335220276) (lf 1532079) (lf 1532079)) (node (lf 59928551710733) (lf 1126015366369067090) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114734799) (lf 1098987168514752526) (lf 17114734799) (lf 17114734799)) (node (lf 3359055) (lf 1126008766681661510) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760533807327459983364) (lf 8043492064049366286352) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107957911) (lf 141296371073032) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 7748434226463977652232) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 90164919828506) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 6715398554930970476572) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 135250735710222) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 801730896981164044) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 8707664933691781955620) (lf 1056889) (lf 1056889))) (node (node (lf 1351717) (lf 9371783745845017919518) (lf 1351717) (lf 1351717)) (node (lf 125358017413317) (lf 1157559255793827878) (lf 125358017413317) (lf 125358017413317)) (node (lf 1876165) (lf 90162369609742) (lf 1876165) (lf 1876165)) (node (lf 3211559) (lf 882803388466102322) (lf 3211559) (lf 3211559))) (node (node (lf 1450159) (lf 9371846809433940754486) (lf 1450159) (lf 1450159)) (node (lf 52232104534031) (lf 801715503818178568) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974481) (lf 1126034055449444366) (lf 1974481) (lf 1974481)) (node (lf 3375457) (lf 1108015258624950346) (lf 3375457) (lf 3375457)))) (node (node (node (lf 42334217805837) (lf 9371864802941729341456) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1107974028146950152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 9224263824355973709832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702429936701104186) (lf 891810587452260378) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10330428900450345598984) (lf 9297996768450533867548) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8523341871) (lf 1098966829831716886) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 1125991174495322124) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 1098968476817113124) (lf 3350935) (lf 3350935))) (node (node (lf 3691372583) (lf 9150666011339979096094) (lf 3691372583) (lf 3691372583)) (node (lf 14362984647) (lf 1157540566109143108) (lf 14362984647) (lf 14362984647)) (node (lf 15369576617) (lf 945846087204503566) (lf 15369576617) (lf 15369576617)) (node (lf 3326259) (lf 8707809056576439468082) (lf 3326259) (lf 3326259))) (node (node (lf 16174686383) (lf 9372080996614564446262) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 74771756859400) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 7305649325995941199894) (lf 68727597867061) (lf 68727597867061)) (lf 3441009))) (node (node (node (lf 9346855575561) (lf 9297870665461944008728) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 141300398063628) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 91262015356940) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084829) (lf 1062958370958917658) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1286173) (lf 9372080982320913285148) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 115459526115354) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 945864778902454284) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 8707664934791293583398) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824393) (lf 9371864818334892130348) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502109321) (lf 1107994370789785670) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441600868428) (lf 97861501337614) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3227973) (lf 1107993268392116292) (lf 3227973) (lf 3227973))) (node (node (lf 133053390684339) (lf 9372081006510169096264) (lf 133053390684339) (lf 133053390684339)) (node (lf 133055269994707) (lf 738665108095582216) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664461493) (lf 7305712376390724501526) (lf 139104664461493) (lf 139104664461493)) (lf 3506553)))) (node (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 16443154597) (lf 9298276025712291807322) (lf 16443154597) (lf 16443154597)) (node (lf 14832804037) (lf 6567788562548890320904) (lf 14832804037) (lf 14832804037)) (node (lf 136905775538359) (lf 8707809041183276679190) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14228357272) (lf 7895918118056491204636) (lf 14228357272) (lf 14228357272)) (node (lf 16845889723) (lf 141298384551950) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 90162369609740) (lf 67626072629275) (lf 67626072629275)) (node (lf 14093889002893577470014) (lf 7231871364596804927524) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 999903581619609750) (lf 8043600158137004769310) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1613893) (lf 1125990077601628196) (lf 1613893) (lf 1613893)) (node (lf 2105565) (lf 82465117093902) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 1125991174495617062) (lf 3440925) (lf 3440925))) (node (node (lf 59927477723173) (lf 9298077846437966217268) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 1126029660020228204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17047617742) (lf 129749620441102) (lf 17047617742) (lf 17047617742)) (node (lf 3227987) (lf 9224317901636362715206) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110511187435657) (lf 8043564121643404345360) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015642841255) (lf 88519813054472) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 7305793433487435923464) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710259286072) (lf 1107975676205760538) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10256777044238889312262) (lf 6863008536317934354460) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685058221) (lf 738678859641421846) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 945846087204503564) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 882795691884707876) (lf 2105593) (lf 2105593))) (node (node (lf 1315075283132653572) (lf 8855355976573503766558) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5302198343) (lf 1157562554328760358) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 108856348983310) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 9224254840246463135794) (lf 3457321) (lf 3457321))) (node (node (lf 1564847) (lf 8043708257722201391158) (lf 1564847) (lf 1564847)) (node (lf 122059751022790) (lf 945830694041518088) (lf 122059751022790) (lf 122059751022790)) (node (lf 16846332147) (lf 801723200399687702) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 1126035154961088586) (lf 3490145) (lf 3490145)))) (node (node (node (lf 17043571204103) (lf 9372080975723843518480) (lf 17043571204103) (lf 17043571204103)) (node (lf 3825655849) (lf 10804641804) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 1107960283043282952) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140467) (lf 1098976173398310938) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10268893321) (lf 8043699236229295472668) (lf 10268893321) (lf 10268893321)) (node (lf 12819325087) (lf 1157562553255018518) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 945853783786012684) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 9076743930354720194596) (lf 3514795) (lf 3514795))) (node (node (lf 100067236446375) (lf 9372062969021915398174) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101460473106039095364) (lf 1157560357318737988) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16711753897) (lf 1125990074983677966) (lf 16711753897) (lf 16711753897)) (node (lf 3359035) (lf 9076861031641613434930) (lf 3359035) (lf 3359035))) (node (node (lf 16174686377) (lf 9150503897146556252218) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 1107960283042791432) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 9076536757075279380502) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539313))) (node (node (node (lf 44531361898505) (lf 8043618169236979400728) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 115459526115340) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 4966170636) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 115454224449562) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164998020239958028) (lf 7527046288075924013086) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564861) (lf 141303082745882) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1126008766681628684) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 882796791396335654) (lf 3522833) (lf 3522833))) (node (node (lf 11342766217) (lf 8043591159733843034158) (lf 11342766217) (lf 11342766217)) (node (lf 7969930299079227113608) (lf 129753177489482) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823917) (lf 1107983372787269646) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342663) (lf 9076743947946906239044) (lf 3342663) (lf 3342663))) (node (node (lf 64325255864371) (lf 8855419052257054507084) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369477) (lf 891787497707880456) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618513076) (lf 9224173760060007530518) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3244411))))) (node (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 12416622771) (lf 9298276018015710412876) (lf 12416622771) (lf 12416622771)) (node (lf 12544308438262711230546) (lf 1125974681820807176) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 891795194558070806) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559497) (lf 9372026936926361485336) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638576115739) (lf 141303619682316) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398278219) (lf 137447140868108) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 1062964968028782618) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870935) (lf 8043564129339985739806) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 137449758998554) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 137447141359628) (lf 729169) (lf 729169)) (node (lf 3424537) (lf 9224254833649393369126) (lf 3424537) (lf 3424537))) (node (node (lf 11342749833) (lf 8043708253324154880046) (lf 11342749833) (lf 11342749833)) (node (lf 181425459003467) (lf 137447141359649) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104127590573) (lf 1062957271447273486) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162443) (lf 9076897070334237114436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 9371648630159615164432) (lf 1122313) (lf 1122313)) (node (lf 34638307680279) (lf 10805583886) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003847) (lf 8707610875103090622472) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 9076861016248450646038) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 17044108140551) (lf 9371657643955939688476) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094124061) (lf 10805133326) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967399051474) (lf 4966268940) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889919) (lf 9002758795676143108132) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270365) (lf 7600896314765679738910) (lf 270365) (lf 270365)) (node (lf 11953868503918762827780) (lf 891803996489564198) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2105553) (lf 891795194289242126) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 9003074048749571244070) (lf 3490079) (lf 3490079))) (node (node (lf 12684992677) (lf 9372062981116543303732) (lf 12684992677) (lf 12684992677)) (node (lf 129756332400836) (lf 1126035157578367094) (lf 129756332400836) (lf 129756332400836)) (node (lf 1974385) (lf 1098993765584617486) (lf 1974385) (lf 1974385)) (node (lf 3424597) (lf 9224471024023693590598) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109962438246537) (lf 9371765723749927010320) (lf 109962438246537) (lf 109962438246537)) (node (lf 135801968418967) (lf 891801246032773128) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164759) (lf 9076680864566774104072) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 91264431472666) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118209782210711) (lf 7527109337371195686940) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 801729254424723478) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 882796790993436684) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 7748524313849688014884) (lf 3227907) (lf 3227907))) (node (node (lf 125906229502117) (lf 9298086841542593069086) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302181895) (lf 945853789087875122) (lf 5302181895) (lf 5302181895)) (node (lf 974887) (lf 135247849275406) (lf 974887) (lf 974887)) (node (lf 3359023) (lf 9076689894855773044786) (lf 3359023) (lf 3359023))) (node (node (lf 3288702993) (lf 9150548930943806783542) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 675614712372772872) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 1062931982679490582) (lf 16577880243) (lf 16577880243)) (node (lf 3178861) (lf 9224480037820018114642) (lf 3178861) (lf 3178861)))) (node (node (node (lf 43432789794823) (lf 6420178589958019465240) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825541145) (lf 17247191052) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 9003074032256896827400) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513306) (lf 945863679390810138) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 50029859676187) (lf 8043735265026314502172) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325167) (lf 97867339808794) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 107757106135052) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 9076897052742051069988) (lf 3178765) (lf 3178765))) (node (node (lf 26940786663461) (lf 9372026945722454507560) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 108860308799558) (lf 13490512069) (lf 13490512069)) (node (lf 136355549610152) (lf 945847186716147726) (lf 136355549610152) (lf 136355549610152)) (node (lf 3440961) (lf 8707755023276515573828) (lf 3440961) (lf 3440961))) (node (node (lf 168229171806259) (lf 8855419042361449857082) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 7231799291609604079624) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 747680006481952790) (lf 139104664576181) (lf 139104664576181)) (lf 3342709)))) (node (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 12148170917) (lf 9298140914424935563348) (lf 12148170917) (lf 12148170917)) (node (lf 121510330785989) (lf 7305649318299359805448) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 9076689879462610255894) (lf 8121147447) (lf 8121147447))) (node (node (lf 936845490254913672) (lf 6420178592157042720796) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11585104751533025091634) (lf 141304022384652) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232909905995) (lf 882787994900283404) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513900345131228) (lf 1099008059235991578) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52231030431771) (lf 6862999530218191224862) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 891802894830452772) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 1126015363751493644) (lf 1827037) (lf 1827037)) (node (lf 3195163) (lf 9002902911963730853926) (lf 3195163) (lf 3195163))) (node (node (lf 12550791341) (lf 8855256909476329340980) (lf 12550791341) (lf 12550791341)) (node (lf 51132458688581) (lf 1157554860700041298) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080994217999302828) (lf 108856617779214) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3293515) (lf 1062958370958950470) (lf 3293515) (lf 3293515)))) (node (node (node (lf 22541666230281) (lf 7526983229984559317008) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633159703) (lf 134151224172660) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 7231925392399170682888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117028513516011702) (lf 801730896981164058) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 47832447000599) (lf 7527046286976412385308) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 129753177489422) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 135247849275404) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 8855274911780210950174) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 945847192018108454) (lf 117111747322053) (lf 117111747322053)) (node (lf 1982692) (lf 1098960780235292686) (lf 1982692) (lf 1982692)) (node (lf 3260709) (lf 9224471006431507546150) (lf 3260709) (lf 3260709))) (node (node (lf 1433647) (lf 9297996782744185028662) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 74768535617544) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 1108015258624950286) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3539287) (lf 1108000964973576266) (lf 3539287) (lf 3539287)))) (node (node (node (lf 24740957921293) (lf 7896125277042280857616) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 1157554855733985288) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8707754990291166740488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 1107976775717404698) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 8043618171436002656284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341883) (lf 141297311105046) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 1062940778772611084) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 9224263839749136498724) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 9150566932148176764958) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 1157560356110778418) (lf 117661570236615) (lf 117661570236615)) (node (lf 16175112361) (lf 882795691481792526) (lf 16175112361) (lf 16175112361)) (node (lf 3227955) (lf 1098976173398507570) (lf 3227955) (lf 3227955))) (node (node (lf 7583703057) (lf 9371927874227233570870) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 801715503818194952) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 6125057705276382412822) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3285391))) (node (node (node (lf 9961593105863934074886) (lf 7895918115857467949080) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416639145) (lf 97867339808780) (lf 12416639145) (lf 12416639145)) (node (lf 103972048106303450790821912) (lf 9224479997138087886856) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1144052310303523002) (lf 1126007667169984538) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1270064574955225115) (lf 9298140883638609985564) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 516145) (lf 108860308766746) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 1107993268392067084) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 7305712385186817523750) (lf 3211535) (lf 3211535))) (node (node (lf 97318121824421) (lf 8043618180232095678508) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 1157554859894734918) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 1125991174495322126) (lf 68727060930605) (lf 68727060930605)) (node (lf 3547567) (lf 945863679390859332) (lf 3547567) (lf 3547567))) (node (node (lf 102266796671155) (lf 9372026955618059157562) (lf 102266796671155) (lf 102266796671155)) (node (lf 133605361377491) (lf 9002686722688942260232) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205941) (lf 9076545764274534137878) (lf 136905641205941) (lf 136905641205941)) (lf 3424633)))) (node (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 16443187381) (lf 9372081014206750490710) (lf 16443187381) (lf 16443187381)) (node (lf 14295916741) (lf 9002749773083725561864) (lf 14295916741) (lf 14295916741)) (node (lf 7986667575) (lf 1098960780235718678) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295670937) (lf 7526983236581629083676) (lf 14295670937) (lf 14295670937)) (node (lf 16845873339) (lf 17247191054) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 1062931982679457804) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 1126034055449444378) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86441664369572614550765582) (lf 6863008537417445982238) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 1157554857613033508) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 1108019656671526924) (lf 1826977) (lf 1826977)) (node (lf 3326235) (lf 1062940778772906022) (lf 3326235) (lf 3326235))) (node (node (lf 12483674284) (lf 8043618184630142189620) (lf 12483674284) (lf 12483674284)) (node (lf 44535388872717) (lf 1099008062255956076) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734767) (lf 1107994367903711246) (lf 17114734767) (lf 17114734767)) (node (lf 3539279) (lf 8707809067571555745862) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605864921497911300) (lf 8855148803294062952464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669491) (lf 88519812956168) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 8707664918298619166728) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393817) (lf 945846087204503578) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10256632915856673923078) (lf 6862972507520915324956) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107373) (lf 137449758998542) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 882795691481792524) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 9076599815166644076580) (lf 1056881) (lf 1056881))) (node (node (lf 29140078370853) (lf 8043681222930297585694) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554284229) (lf 1107976778603741222) (lf 125358554284229) (lf 125358554284229)) (node (lf 1876133) (lf 91262015455246) (lf 1876133) (lf 1876133)) (node (lf 3227943) (lf 7748515314347014651954) (lf 3227943) (lf 3227943))) (node (node (lf 11879702695) (lf 8043699250522946633782) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720590862) (lf 882780298318807048) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974449) (lf 1126035154961088526) (lf 1974449) (lf 1974449)) (node (lf 3408225) (lf 1126029657402867786) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9887797112474236461060) (lf 8043708236831480463376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076626847213796245654) (lf 1157560353292206088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 945830694042025992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946306041455445753914) (lf 97861501337626) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 10330573028833030774806) (lf 9371783744745506291740) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341855) (lf 1157559254720086038) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 882803388063301644) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 1107975676206071844) (lf 3416479) (lf 3416479))) (node (node (lf 3691307015) (lf 9298239963929923944478) (lf 3691307015) (lf 3691307015)) (node (lf 1646665) (lf 1062957275004371012) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 1062939679260966926) (lf 16712081609) (lf 16712081609)) (node (lf 3391797) (lf 9076743938051301589042) (lf 3391797) (lf 3391797))) (node (node (lf 11879686313) (lf 8043681238323460374586) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 945830694041534472) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 738672807227195414) (lf 66528305913909) (lf 66528305913909)) (lf 3457393))) (node (node (node (lf 26939175854093) (lf 7896026202248525037592) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 108862456250380) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 97859890429964) (lf 14564384921) (lf 14564384921)) (node (lf 68727732019293) (lf 1098987168514752538) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537051025421) (lf 6862945487022662680606) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 141301337702426) (lf 1056825) (lf 1056825)) (node (lf 17114587343) (lf 1062958370958917644) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9002812839971183280166) (lf 3440913) (lf 3440913))) (node (node (lf 11879653543) (lf 9298140892434703007788) (lf 11879653543) (lf 11879653543)) (node (lf 13490495625) (lf 1126008769299300422) (lf 13490495625) (lf 13490495625)) (node (lf 1639371844329504812) (lf 945853783786012686) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3260741) (lf 1126007667170033732) (lf 3260741) (lf 3260741))) (node (node (lf 133053390700723) (lf 8043735291414593568844) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055538430163) (lf 747672307484540936) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664330421) (lf 801723202010497046) (lf 139104664330421) (lf 139104664330421)) (lf 3539321)))) (node (node (node (node (lf 4764852231) (lf 5829873768000938803216) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 9372063014101892137072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 7231871349203642138632) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672215) (lf 9002956946363166375958) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14228553880) (lf 8043492070646436053020) (lf 14228553880) (lf 14228553880)) (node (lf 16845856947) (lf 97867339808782) (lf 16845856947) (lf 16845856947)) (node (lf 138003542139091) (lf 91262015455244) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634616894) (lf 7305658340891777351716) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122058542678175) (lf 9297978755151535980574) (lf 122058542678175) (lf 122058542678175)) (node (lf 46734412161093) (lf 1157562554194542628) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810593) (lf 738672804676943886) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 8707809049979369701414) (lf 3473693) (lf 3473693))) (node (node (lf 59926403915789) (lf 9371864822732938641460) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1157562559026380908) (lf 130306155323589) (lf 130306155323589)) (node (lf 17047617710) (lf 134148203823118) (lf 17047617710) (lf 17047617710)) (node (lf 3277139) (lf 9003074066341757288518) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261177481) (lf 8043591143241168617488) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015642841239) (lf 738678858701897736) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068499) (lf 882780298721918984) (lf 135804653068499) (lf 135804653068499)) (node (lf 13872528070710125068344) (lf 1125990074983677978) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10256777044239291965446) (lf 7896026204447548293148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058205) (lf 747680004065992726) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 1062939679260966924) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 7748515306650433257508) (lf 2105585) (lf 2105585))) (node (node (lf 1315079681179164676) (lf 9298077834343338311710) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 5839069255) (lf 1157532868319674418) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 4966268942) (lf 16443547845) (lf 16443547845)) (node (lf 3506473) (lf 891810587720859698) (lf 3506473) (lf 3506473))) (node (node (lf 12819226791) (lf 7896161326730020814902) (lf 12819226791) (lf 12819226791)) (node (lf 7583965263) (lf 1062924286097981448) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 882787994900316182) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 9003074072938827055186) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43431850270727) (lf 5829873772398985314328) (lf 43431850270727) (lf 43431850270727)) (node (lf 3825655833) (lf 17247092748) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 1125974681821200392) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229403) (lf 1107983372787269658) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12416393353) (lf 9150503880653881835548) (lf 12416393353) (lf 12416393353)) (node (lf 12819292335) (lf 90170758299674) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1062947375842476044) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 9224317882944665042980) (lf 3547567) (lf 3547567))) (node (node (lf 11678318759) (lf 9372080983420424912926) (lf 11678318759) (lf 11678318759)) (node (lf 12101460473106039095304) (lf 1126007669787672644) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136355549839560) (lf 801731996492808206) (lf 136355549839560) (lf 136355549839560)) (node (lf 3506491) (lf 9076897060438632464434) (lf 3506491) (lf 3506491))) (node (node (lf 16174686353) (lf 9298077849736501100602) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 1125974681820708872) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 9224110709665224228886) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3178869))) (node (node (node (lf 44533509398537) (lf 7822338305145354944536) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622809) (lf 141301337702412) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 115454223958028) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419804) (lf 129749620441114) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832607389) (lf 8043555122140730982430) (lf 14832607389) (lf 14832607389)) (node (lf 1564857) (lf 134151224066074) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 115454224449548) (lf 778329) (lf 778329)) (node (lf 3211543) (lf 7748515307749944885286) (lf 3211543) (lf 3211543))) (node (node (lf 97318121808009) (lf 9371765740242601426990) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 141303082745930) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091597) (lf 1125997771565187086) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408201) (lf 9224317900536851087428) (lf 3408201) (lf 3408201))) (node (node (lf 33538661834789) (lf 9298140910026889052236) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 74771756957704) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618382004) (lf 7305793441184017317910) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3277179))))) (node (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 134702591025331) (lf 9372062994310682837068) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262711230532) (lf 6125057697579801018376) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8523817079) (lf 7748524306153106620438) (lf 8523817079) (lf 8523817079))) (node (node (lf 96767761850504) (lf 9372080980121890029592) (lf 96767761850504) (lf 96767761850504)) (node (lf 67624193450035) (lf 135247849332748) (lf 67624193450035) (lf 67624193450035)) (node (lf 51133398278171) (lf 82465117093900) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 1098993765584617498) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52228882915351) (lf 8855220868584682405918) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548465) (lf 141304022384666) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 1062964968028782604) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 891803990651093030) (lf 3473689) (lf 3473689))) (node (node (lf 11879653513) (lf 9372026949020989390894) (lf 11879653513) (lf 11879653513)) (node (lf 181425459019851) (lf 137449758998602) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104127393965) (lf 1098986069003108366) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195211) (lf 9224471022924181962820) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13745036271623) (lf 6346391609265000529936) (lf 13745036271623) (lf 13745036271623)) (node (lf 30239992635415) (lf 10805583898) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 9002758780282980319240) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 9076897045045469675542) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650343447) (lf 6862945485923151052828) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 17247584270) (lf 8389107771) (lf 8389107771)) (node (lf 137453853442267) (lf 115454224056332) (lf 137453853442267) (lf 137453853442267)) (node (lf 17114816703) (lf 9076545771971115532324) (lf 17114816703) (lf 17114816703))) (node (node (lf 270361) (lf 7822257243650597011486) (lf 270361) (lf 270361)) (node (lf 1459208065542299652) (lf 891803994342080550) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1712289) (lf 82468338319374) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 9076861025044543668262) (lf 3178789) (lf 3178789))) (node (node (lf 15906218149) (lf 9372080995515052818484) (lf 15906218149) (lf 15906218149)) (node (lf 129757137731789) (lf 1157562559697469558) (lf 129757137731789) (lf 129757137731789)) (node (lf 1657395039200706608) (lf 1108000964973576206) (lf 1657395039200706608) (lf 1657395039200706608)) (node (lf 3539285) (lf 9224480031222948347974) (lf 3539285) (lf 3539285)))) (node (node (node (lf 109962438312073) (lf 7527109330774125920272) (lf 109962438312073) (lf 109962438312073)) (node (lf 105015642742935) (lf 945844441561317384) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 9224254817156718952456) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056315) (lf 945847186716147738) (lf 2056315) (lf 2056315))) (node (node (lf 100066162573463) (lf 7600896313666168111132) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341815) (lf 882794047717539862) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 891803990382395404) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 8707755005684329529380) (lf 3252619) (lf 3252619))) (node (node (lf 125355869667493) (lf 8043735266125826129950) (lf 125355869667493) (lf 125355869667493)) (node (lf 5839052807) (lf 1157540564901183538) (lf 5839052807) (lf 5839052807)) (node (lf 581671) (lf 137447140966414) (lf 581671) (lf 581671)) (node (lf 3457327) (lf 9224263847445717893170) (lf 3457327) (lf 3457327))) (node (node (lf 7583703085) (lf 9371909859828724056118) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 74768535633928) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 1098960780235325462) (lf 16846315731) (lf 16846315731)) (node (lf 3244397) (lf 9076897092324469669996) (lf 3244397) (lf 3244397)))) (node (node (node (lf 43433863667727) (lf 6862900447727854010392) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 90170758299660) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 9076861008551869251592) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513274) (lf 1062957271447273498) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 50031738724379) (lf 8043744272225569259548) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 107762944606234) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 945863679390810124) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 9224471005331995918372) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 9372080988917983051816) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 945864778902454305) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664285675688) (lf 1062940778772611086) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3473729) (lf 9002902928456405270596) (lf 3473729) (lf 3473729))) (node (node (lf 102816619602099) (lf 9150566947541339553850) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505580115) (lf 7305586267904576503816) (lf 185823505580115) (lf 185823505580115)) (node (lf 134706483601589) (lf 7748380190965030502422) (lf 134706483601589) (lf 134706483601589)) (lf 3252619)))) (node (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573477) (lf 9372026969911710318676) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206611) (lf 738665110645800968) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 9224263832052555104278) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 936845490254913672) (lf 6641539521041959993372) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11585104751533025091610) (lf 88520752545806) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905947) (lf 891795194289242124) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445872513900345131196) (lf 1108015258624950298) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52231030431767) (lf 7527082316872943042590) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515681) (lf 90170758610980) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 1099008059235991564) (lf 1827033) (lf 1827033)) (node (lf 3244315) (lf 9076689888258703278118) (lf 3244315) (lf 3244315))) (node (node (lf 1433773) (lf 9297978767246163886132) (lf 1433773) (lf 1433773)) (node (lf 59928551710789) (lf 1108000967859552338) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399170220) (lf 945864778902454286) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342667) (lf 1098987168514785350) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852274697) (lf 7600770206279531741200) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407855638) (lf 137449759055994) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 7305712368694143107080) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371592886) (lf 882795691481792538) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 30238650327047) (lf 8043555121041219354652) (lf 30238650327047) (lf 30238650327047)) (node (lf 8389107757) (lf 134151224066062) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 137447140966412) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 801730898591891492) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 9150422816960100646942) (lf 1319065) (lf 1319065)) (node (lf 1026937276964864197) (lf 1157540564095877158) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1941733) (lf 1107967979624251406) (lf 1941733) (lf 1941733)) (node (lf 3309861) (lf 9224480013630762303526) (lf 3309861) (lf 3309861))) (node (node (lf 11142112670088899641358) (lf 9371783759039157452854) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535523139599) (lf 738665108095467528) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974509) (lf 1126029657402867726) (lf 1974509) (lf 1974509)) (node (lf 3178841) (lf 1126015363751493706) (lf 3178841) (lf 3178841)))) (node (node (node (lf 42333143965709) (lf 8043699229632225706000) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010591510958326464662) (lf 1098966828892192776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 9002902895471056437256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827243499579) (lf 1125991174495322138) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 117659959279767) (lf 8855274910680699322396) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228309023) (lf 945844442500841494) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 1098969576328445964) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 945846087204814884) (lf 3318163) (lf 3318163))) (node (node (lf 3691323431) (lf 9298140884738121613342) (lf 3691323431) (lf 3691323431)) (node (lf 13826064583) (lf 107762944655428) (lf 13826064583) (lf 13826064583)) (node (lf 16711983305) (lf 891802890870751246) (lf 16711983305) (lf 16711983305)) (node (lf 3277107) (lf 1107983372787466290) (lf 3277107) (lf 3277107))) (node (node (lf 11879702701) (lf 9372026953419035902006) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 882780298318823432) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 6567779563046216957974) (lf 2007157) (lf 2007157)) (lf 3375473))) (node (node (node (lf 9961593105864873598982) (lf 8043492068447412797464) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416639129) (lf 141299189956620) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 82464848592908) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 108856617779226) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834273307) (lf 9371927859933582409756) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 499769) (lf 10805133338) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 1126007667169984524) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 801731998103519270) (lf 3244303) (lf 3244303))) (node (node (lf 92919941079177) (lf 8043699245025388494892) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 1098987168514752545) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 882803388063301646) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178821) (lf 1062957271447322692) (lf 3178821) (lf 3178821))) (node (node (lf 1089973376620331187) (lf 9298276008120105762874) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1089990970954121427) (lf 9076473698983914684424) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641074869) (lf 9224119716864478986262) (lf 136905641074869) (lf 136905641074869)) (lf 3449251)))) (node (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 12685058213) (lf 9298239996915272777818) (lf 12685058213) (lf 12685058213)) (node (lf 16443416787) (lf 9076536749378697986056) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672243) (lf 1107967979624677398) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14295670941) (lf 7600770212876601507868) (lf 14295670941) (lf 14295670941)) (node (lf 12819325107) (lf 90170758299662) (lf 12819325107) (lf 12819325107)) (node (lf 50033349713947) (lf 1098960780235292684) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089087) (lf 1126035154961088538) (lf 2089087) (lf 2089087))) (node (node (lf 104464343359638) (lf 7527091324072197799966) (lf 104464343359638) (lf 104464343359638)) (node (lf 2105505) (lf 1098968479837356068) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 1126034055449444364) (lf 1810649) (lf 1810649)) (node (lf 3375389) (lf 1098969576328740902) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 7896125296833490157620) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1157559260491448428) (lf 51132458639373) (lf 51132458639373)) (node (lf 16174932143) (lf 1126008766681628686) (lf 16174932143) (lf 16174932143)) (node (lf 3162451) (lf 9002956972751445442630) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79791760605869319544422404) (lf 9150296708473952649232) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107859607) (lf 725162012505718792) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 9002812823478508863496) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 1062939679260966938) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10256777031044749778950) (lf 8043564128240474112028) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685107357) (lf 141304022384654) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 891802890870751244) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 9224173767756588924964) (lf 2105599) (lf 2105599))) (node (node (lf 10773132750418941878276) (lf 7822338308443889827870) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 125358554316997) (lf 1157560355305472038) (lf 125358554316997) (lf 125358554316997)) (node (lf 16443613413) (lf 97859890528270) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 8707746006181656166450) (lf 3309863) (lf 3309863))) (node (node (lf 12819226791) (lf 9298077847537477845046) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 891787497707765768) (lf 14027448519) (lf 14027448519)) (node (lf 16175177937) (lf 738672804676976662) (lf 16175177937) (lf 16175177937)) (node (lf 3440993) (lf 1108019656671526986) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9887797121270329483268) (lf 9298140877041540218896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9076653869361651826838) (lf 1125988426656464904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1062924286098489352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702428837122097210) (lf 945853783786012698) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 84628054252200188107210760) (lf 8043681221830785957916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325111) (lf 1157560354231730198) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 891810587452260364) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 1125990074983989284) (lf 3449251) (lf 3449251))) (node (node (lf 10846928735012546469894) (lf 9372026940224896368670) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933166964805) (lf 1157554859760517188) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081577) (lf 1098968476816801806) (lf 16712081577) (lf 16712081577)) (node (lf 3424565) (lf 9224317890641246437426) (lf 3424565) (lf 3424565))) (node (node (lf 11879686289) (lf 7822338323837052616762) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 1062924286097997832) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 7748371183765775745046) (lf 68727329169461) (lf 68727329169461)) (lf 3482023))) (node (node (node (lf 44531361898509) (lf 9371765728147973521432) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 10805133324) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 107756703039500) (lf 14564368585) (lf 14564368585)) (node (lf 68727732019261) (lf 1107994367903711258) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237069837) (lf 8043537107742221467678) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056817) (lf 129749620105242) (lf 1056817) (lf 1056817)) (node (lf 14966972575) (lf 1098987168514752524) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 9224173768856100552742) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335497) (lf 9372026947921477763116) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399305) (lf 115459526115402) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441399271468) (lf 1062947375842476046) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3293509) (lf 8707809066472044118084) (lf 3293509) (lf 3293509))) (node (node (lf 1482805) (lf 9150539935839179931724) (lf 1482805) (lf 1482805)) (node (lf 133055538446547) (lf 801715503818293256) (lf 133055538446547) (lf 133055538446547)) (node (lf 134705544077493) (lf 7748434234160559046678) (lf 134705544077493) (lf 134705544077493)) (lf 3187075)))) (node (node (node (node (lf 2617434119) (lf 6862891436130552741904) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 9372081028500401651824) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 7305658325498614562824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 9076743922658138800150) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14228553884) (lf 8855148809891132719132) (lf 14228553884) (lf 14228553884)) (node (lf 1126004373065261234) (lf 107762944606222) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003676356819) (lf 97859890528268) (lf 138003676356819) (lf 138003676356819)) (node (lf 14093889002893577273406) (lf 747687703063347236) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 999903581619609750) (lf 9371765731446508404766) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 42336097181701) (lf 801732003941990438) (lf 42336097181701) (lf 42336097181701)) (node (lf 1777873) (lf 747680004065902606) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 9002956955159259398182) (lf 3490077) (lf 3490077))) (node (node (lf 59927477723149) (lf 7896161325630509187124) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960629957) (lf 1157560360539963508) (lf 130306960629957) (lf 130306960629957)) (node (lf 16107815086) (lf 135247849668622) (lf 16107815086) (lf 16107815086)) (node (lf 3293523) (lf 9076861042636729712710) (lf 3293523) (lf 3293523)))) (node (node (node (lf 110512261243017) (lf 7527091316375616405520) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505322675) (lf 1157516372826439688) (lf 135802505322675) (lf 135802505322675)) (node (lf 122609976631447) (lf 7748515291257270468616) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130805) (lf 801731996492808218) (lf 16712130805) (lf 16712130805))) (node (node (lf 100615985504407) (lf 8043600157037493141532) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091061) (lf 747686058896179222) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 1107975676205760524) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 9076680879959936892964) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681447600132) (lf 8043708244528061857822) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 4899528711) (lf 891810593559330866) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 115454224056334) (lf 16443547813) (lf 16443547813)) (node (lf 3522857) (lf 7748524321546269409330) (lf 3522857) (lf 3522857))) (node (node (lf 3288719405) (lf 8043735279319965663286) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 1098953083653816328) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 891795194289274902) (lf 16443662515) (lf 16443662515)) (node (lf 3539297) (lf 9076861049233799479378) (lf 3539297) (lf 3539297)))) (node (node (node (lf 25840603766799) (lf 6862891440528599253016) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639543) (lf 88520752545804) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 8707809033486695284744) (lf 5973401625) (lf 5973401625)) (node (lf 139105067229371) (lf 1125997771565187098) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14563877001) (lf 9298077833243826683932) (lf 14563877001) (lf 14563877001)) (node (lf 12819292319) (lf 141298250317850) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1107983372787269644) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 9003074047650059616292) (lf 3178761) (lf 3178761))) (node (node (lf 12215189671) (lf 9371765736944066543656) (lf 12215189671) (lf 12215189671)) (node (lf 12101460473106039078920) (lf 1157562556342026308) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355549839528) (lf 882796790993436686) (lf 136355549839528) (lf 136355549839528)) (node (lf 3350935) (lf 9224480020227832070194) (lf 3350935) (lf 3350935))) (node (node (lf 1466419) (lf 8043708259921224646714) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 675614712641273864) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 6567788570245471715350) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3228021))) (node (node (node (lf 82209907429036952849072140) (lf 8043699234030272217112) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 129753177489420) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 129749619949580) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419772) (lf 134148203823130) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120958896832669) (lf 6862972508620426952734) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564849) (lf 141303619682330) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 129749620441100) (lf 778321) (lf 778321)) (node (lf 3277079) (lf 8707745999584586399782) (lf 3277079) (lf 3277079))) (node (node (lf 11879653541) (lf 8043618181331607306286) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360290627659) (lf 134151224066122) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091565) (lf 891820483057057806) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457353) (lf 9003074065242245660740) (lf 3457353) (lf 3457353))) (node (node (lf 64324987412517) (lf 9371927886321861476428) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 945830694041632776) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150688575524852891828) (lf 882787995303313430) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3309947))))))
set_option maxRecDepth 524288 in
private def p36938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25f42d387d30dae1fb44e6850513821744515c4630c79141635b86bb13a2024452689cd06de1af44e7897d0b4e1f4c36b873916da14142358877007e257c2a38168939b099c134895f007e21da282c091149a1adc35e89cf12fa169c3e986d70fda1c1451586bb13a21ae44e986ad0c7a18ec2e985051322035c04a88768b4f1adc35e89cf0d5a169a4bec1cb039a257c01e88448a0b028c30280910d6e1484289836f16da115421589c686b7024435b86bd139e1ae44e9832d137215ac1ba8a4c812314bc2b486b70d76274435e89cf0d72274c35685210a36144c2c4897d01221404282845d08c6119c23589c7138226cc43b832d083e173c0498095118217ec15885b90d0a114440280db0daa42b43e88845039a16b2048c97d0d7a1ae42c485690d6e1aec4e889d30d5a148428d85130122173c2e885d31382264420f8095012e0c6c1968877118226cc09384bf05620d6c36a8719100a03e434184a3139a12643bec49b16f10d6e35b86bd139e0f1435d89d104d2049c35685210a261c0c3be87eb01aa0d6c31d80a30856181422889c6812315a435b86bb13a21af44e786b913a61ab42928317062a024446084bf056242cc34282f304ce09a4402895f10ee1b543e885ad078a0f244d98845007e023a048c6bd0ad21adc35d89d1139e1ab485a863d0fd61fb43f986d50dae1b6c40287d30e12024443b812701b200948568845217307341e485ac81231ae435b89d30d5a024c04889c1132212dc85bc2ab0d0942d6134826310ee02444c850b3856212fc31e868521631fac857c807100942b62928317062a023a4bec97d215142ae00790a7065542a635d86bd0abd429e3bc90a58da604fa84bc72f0eef1ec43bb497d8d7a1ae42c586b70d7627444e9831115fe14b42e5904d1322174c4be4aff8b7a14b24d7c6dd0e1525f654286b70a4a146c18b831506162bfc07f88c11562425c045891f108a038c026805f135e25a40c6897c9fc714fc2df8fe2a1470fa43cec0030f3a1f3436450a18d7a1adc2cd46df8fee1b7a84fcb6d0a8e2cc284ec44306a5426e24a83e6a1331af435c8588916307540a0818a855f0abc15382a311610abe45582af11a542261e99088a0e341c407d50978606144c08e50958a660cda837c50b20de101a849c50b0d3a20443d947558eaa080a848c2dd02b241f483a5081a102128a847c5410291423629a8148a11716ec2965089865a0dea843ca7114e60c62842c32d09920e8a841c76305f142061f883f30b8e129a834d06905f141fe2dc862aa0fb095c83dc5c503e541e62e08628a0ef1b743df507582b2093a839c6d70fd941c62858719100e1ed23a0c8070e8141be3da906d900e1e8a3ddc6db0f76142a835c50f07751e463de8790a0d31d84408c81310211bf63fc86fca0cf3b7424b8ed6a0cb201c3aa42d985ae0b640b0506387ce4186078879b0e1f1f9c387505f8a660cd282ec41d043940e681c86fca0b70a6411d85c903e941660ea82bb028229a45338318a0af154c2965055865a107a58dcb1b163a0c62829c12f2076148418c50518b8214b2827c5310a5941360a0904b85760872824c52f0a59411e15d81d506314116353859ca0170fa480586fca08711ec81d5041841a026281fc5330a5940f629c852c88ff04bc23f80e0a07704bc070411782560b6c08b50398ff21e1a81bc3e7206b0e14819d0090f3540c607886570e261ec43ff50238562408a817c7e70ddd40b629a852ca0571724296475b90261d6a814c6a30c61409e351859aa04b0e241c246a18d5e1a82811c6b1097e0be407d87632043201c38c501f8d6a16ac80ec2f90faa1f5c3b3501b882a0fd2365c0f10e221b2c3c58386a0331e6c3fdc7e70ff5405e1b2834ca02b14fc29650138b8a14b2808c8130f511e4e3e788130f251e7e1f386cf8f3e177c36787e28f8b1fdc3e24b9f8a6a2e7a806c6c10f8a15ca5cfc21b02951bfe3e686fe8d8f1ae435b86c7163317244c7c29d0ccd26367f483868d8b1b14001498b9fce1c3a366c0030d9e1b32363c14d0d721adc28d85130d8e1704332898d09451b1e2a286c68e1b040c078806f0e1a1bb63fc86ec8d8f144c18183170d6e1af4363830b0d7214ac08e86650b36053418882510a4a146c5a685310a6a14bc2998b9f043a2c645cc83a1094607fc581898f13152c0e292851307761e2622180ce8d8f1af435b859b201a1af435c86b7075a4044334866504fe16ec2e3859d031a15145c88b03173e2e0c24b83870f121b1c3a681e31fe207dc0a58b18a023146c28984a3201f171c296500d8a8a2d32805c7f90f3140263f387888e63003c09f46d38da61cc2803cfdb0f2d3f4e0018fd3027d40160f18ffb07cd400e3d8879ea0031f343ce4fff86ca15727fec3e903ca3fee3cf87b10ea1263e1148ff8931b1aec35b8311060618a43158445049d262e35e86b9131626342b5898e9ff3089c56b4ff7845207927fac7491fe71fdc3934ff183fe078a372c7f70dc93fbe20a809e9fdb1aec35c84170bf11d3e3e6874e9fd70e147f4c0030f123f9e3f386c49fcb003c09d4fe38d761ae410785fa9fc33f74193478d8f621e327efc38f07093f763c28fdb8fee1dba7ecc6bb0d6e11043144fd7827a3f560018fd38e4e1fdc35f4fd188860fda7e7c54517051cce3fc87329f9b1af435b81b90b39) (ReplayFast.packedGroup 6 0x1ae429b858a8e43142c37bc7050fde1eda36cc6d90ded1b0640987208acf14e419b40978a62025a1adc0d90eaa03ea04bc35b0d721aec0a282110a0a025c35e85f90b7216243608567100d1b0635e86b906b61aec2c4814504361b04111435b8a0a025c1ad85310acd238635d86b90d6e16e4314862b0bf6108410f81f7108b0f947fd81e0904b149418b83150116010a3d1c6bb0d6e21121adc35b0e4f14c4470435b904a105c282809704461af435c851b062e0c2c4b4809106b614ac2dc85e70b12201c39380db01fe0262393c5210a261144393897286b720944b4899d06b61e8a4cec6bb0d72086c29f85fa8f47088c3d186c1100d25a635d86b706220c0c12782510b7221162258628904b141404b82230d761ae42988567104a16e42fd821b2132169c09b909e904b14c44708505012e159c20b82230a42144c1888303089a0944048876f12e61c9c3d188068edf036c06547278d7a1aec35b89b88d83169c09b409784461af435d86b906220c0c298855f0aba0d5484c88e1139e025c36085fb0b722d6c393887704a2211459047278e4e2d5a360c2230a621af435d855f0aba0d5484c89cf012e2d5c10d8726826f1af435c86b712d2267450f4097862a058c29882230d761ae435b8525062e1b042fd85f9012e07dc10d83f9011e1c9c58a8a81026e014c02888248d83058c11185bb0ede07dc10d86c10e4f0c5418581ab12d22642360ca4d173a2c54004813d0e4e1b043a481e305162bea3b7c5bd0b761aec35c814507f227445268b8d173a0024194876f0d821e5c1f3849915f527461118399071e29e24e7c8e104462d244e78b3c91c31aec35c88e0939f0e645374137801e04dc4e6d0970651201e5a48b9906220c0c40349c78a7e05224e0cb5b071e2e0a4dcc9b30ad628743078a1293671aec35c86b71442183c50a40978d761ae42fd80970bf126762b7897893231ae435b86bd143e149418b83150616023c0d5885b12f201442b78a8092d31af435b896892e72d347fc8b3692d315ac2b889768a0b1074282491f86220c2c82e48e18b7e08442fd485386ea0cca37dc32b0c07425c09e45678d7a1aec0bd855e8447088c30186b70d72282435e8a030a360c5c18a830b035625cc37d88530ace03fc47046fb862a149418b808a8dbb1b7437d48c188d60362111c6030d761adc50386b914121af45018223133a247c4b48141118225cc470856d172e025c2e889f892d314d4854491f8d6e088c10d899c91831adc111899d0c061ae450486bd1406149418b8315028206144b9808f0ace214a43bc5350d7a1aec0b8855e900f21dc59842238d761adc50382630d72282415581f70a6a1af45018525062e0c541888303100e3f8c2fd85b90abe06140b8808f04a2214c0488129039a0f243068b4d166e088c80f48078d6e1ae450486bb140e174c403487784a221161148090900f2a1429a86bd0d761adc2928317062a157c0c2808f14a2214c0398ab08fa70c9c84b813a8f4714dc84c47558e32201c38146038a5e42622fec6d90fa9169e18a830b0355159e2b6804d15010d6e35d86b70c550516301852b0bf9043e2e2862a81231adc35e89cf06b626cc1e286bb13a21ae44e9814512d215b435681c70b5a1f5436c87b90ece1f4c36b87050f4602445cb85d313221d5443b8269024e169c233809701aa043c46041458d6e1aec4e8835b01221ae44e98315061621142e9899103561af435d81450282159a422c6b70d7627443aa887704d21e8c35e89cf06b626cc23383c501221ae44e986ad0a4a146c5cb863d0ad61fc44dc86d90efe211448f835e908b1adc3aa887706b626cc012802f215a21123aac5a70d6e1aec4e8835b1366119c04886b913a61ab418a830b138e270404a89910556098c31e87eb03561b5409987549383169c35b86bb13a21ae44e089d2938f1e8c2d386b70d7a273c35d89d101221ae44e989690ada2e5c4e0c5d3012a26423d1c6bd0d760d6c3d145a786b6417c35c86b713a6270435e89cf06b626cc04885250a36169c1d089b892bf1af435d87a38a6215722d3c56b063a2d5a282c53d066d0d6e35b85a713720d6c0128525062e0c5404785051089169e04885250a361fb435b86bb13a2169c4af826701221ae44e986ad0a4a146c4e085d108c612dc31e87eb0daa1e8c203891f86360e822d3c5a70122247c5cb83890a4a146c2a987ed06b60d5404886b70d761ae429085130c0617e40fb85b90b7a16fc5cc8b8d169207843a486c10ede25f45ab836516da113421289c692fb0024193491f81221adc35d89d10d72274c292851b0ba227043f6c32d0741169e04885250a360e8435b86b913a61fb435d89d10d5a0c6c19689c10ba2118c25b863d0fd61b543d184068a0b1adc35e89cf0d72274c2b580910a360c5c1858a81009e03fc460410f81461ae435b89d30d5a144c18b8303097e0ac428582f9021e046c48f435b81221adc35e89cf0d72274c292851b0a0a15ac4dc85a706b60eaa3f6c6b70d7a273c35c89d30ada25a404886bb13a20c54185826704c6257c4c881410355169e35b86bb13a2270435c89d30ba21af44e785050ada25a404883150616169c52885310c0606ac0a0855e8b4f1adc35c89d30d7a273c282856b13720244292851b06ea0eaa282c0910d6e1aec4e886bd139e1ae44e986ad149a)) (q (ReplayFast.packedGroup 6 0x4a406c8b790e121ef43ec80390d6e1ae42928315062e00ec046885b079207344ab86ad0b5a25941b287d4807704cc35c86b70d762884012896503961cfc01e803b12ce221c1338973024e11ac85a80d88fab1ae435b85250a3615a403c83ab11e6013c504473f8d6e1ae442d812912ca23bc0e5802502661aec51080390d5a16ac3ea87db0fae1db4383873f12e6259c01f888704d223024b9c26702d5259635e86bb14dd257e2e18fd892af1adc29286bd0a260eec2cd491f8a5e0eac4c88a088f071db43c148f18d5a16aa477c6b90d6e00e418b8525062a0f24045885a839700e435c86b7039607344b3803d10b5168635b86bd0b411be63de86f891c307341e4807e8f4b1aec35b8628812f14c404b46d58b7a3fb204bc6d5012e1e94470841d06ea0cd2470c6d50d7a1aec18a8311173e157c46acfcd03151b5604b85250a361b5420e83a28dab1b5435d86b90d6e0c5c292851b0a260c5418583030bf216f40c8818f094603fc045811d0406262442d895d00be2a52452c5b9209d22163de87d90b551d5e25f89d10eae1a1242cc4430191118e35e86b908c6088a402c36706651e96292851b12e60eaa38cc6b90d6e26cc38c8a148ec716e447083f90bf11d5e406871f8f7a1c7a391c5b90a591c660568ad68db716fc29646d78a7a14b2101c20311de235407488a48407080c49980e513d51b5618a830b0cc714fc29b81aa8c4b16f47e8420381ce038c4a8408f85163ff203dc367008501e6185851b062e03fa01cc6b70d7a0c5c28d830b007203fc47840398d721adc35e8a1f0d7628742928317062a0c4418583030072028c03d808f20a6216444280790446013c519802f005a27c44b28097150a174c4d1820308c7163c09b8a8084070c5418581410aa642640d540798d6e1aec35e8a1d062a0c0c18583110072028c03d9053110a09a42358525062e023c42c86b9143e0ac425f82030ba2283c03c908513e202fe01780be8407149428d83a70ad21adc35d86bd143a0c54181830b062200e4051807b20a62214134846b0d72287c35690b280f71adc35e802508c6283c03d88850d72287c25f82b100f21aec50e846b0c4902fe092820280f701e435c86b70d7a287c15884bf024a1aec50e86ad0a4a146c18a830b149a02544d180f90e361c7c36b86db0eae203403d8685026615a40d580be80f300e405186bd0d6e149428d8513062e0c0c08d895701c603944f68a19094e128c3318079110a29345a68415150a2d645c083a30722088a231c03901461ae435b86bd143e0ac425f86bb143a1ab428d8513062e0c0c2e884630daa046c4ab80e51432129c251864707be1a04061c8090dae030a36ac6b70d761af450e84630d72287c2e882b1097e049435685250a3603e438d871f0dae1b6c3d2880d080e1a1418d83a30446025c1cc8a848c4b0494134820381b21d5407c40c38f4a101203cc6b70d7a0c0c289803901460c5c08d89570d72287c35d8a1d0d5a148428d846b04d202a40538a1301220fac22884a50c0a1894323852d00f2173c2e9841f134615040f3891e80f30ac425f8681216218e201cc6b90d6e1af450f82b1097e1ab401c86d5100a01e42b48683018625dc32386b90d6e1af450f851b0a26064410140c38d721adc35e8a1f097e049401c86d50e3227442928317062a013406140798a3614941d38078840727b4253905c80f3088c10180390daa1c6403c42038d7a1adc2928317062a013c061c08b10b103062a08334817f0e9c09b822280f7174c131820280f31adc35e86b9143e0ac425f8075824a03ea01cc6b70d7a049435d8a1d0e0600e4442846b04d2035201cc6b70d7a01d44d187eb0d76287418a831106160c0c01c9053149a025456a8a0f08c603041338965007e257a01cc6b70d761af42928317062a01e442c808f007200ec2b240798d6e1aec35e8a1d00f2284c22e87b50e461ae450f84bf024a1ab406182eb04be024405f80db12ae137c285811500f601dc51940c38fd61adc35e86bb143a01e4509845d01861d8c35c8a1f0562049435682f9149a18e43078091017e255c16882cb130e064c4f640c385e6030635b86bb0d7a28743568a4d0c7901e635b86bd00ea268c3f586bb143a1ab4061809104be293404a8a2b141d01d63b187230e061ae435b86bd143e0ac409286bb143a1ab42928317062a174c13190b7110a42ec27e845d08c6119c5098a0f13e2281c06080c312ae024416782f90116216403a8078940f2b5404b841d140d01d635e86b70a420c4417681c900ea259408a803f12ae030481d40798d6e1af435d8a1d2176119c4f8845d142613f438190b7110a098c3b187230d72287c15881250d5a298406080c312ae024416782f9022a072403c8965007e28ca85dc6b70d7a1aec50e82630d72287c2e987eb0d5a18f285bc263024a11ac06a410f8d761adc121810ea16b1c1c39dc7d70e750d6e093835aa0ff1aec35b907ea15b0be406b87650e0b1fbc382509f8eca0be282ec64d14313fe6299855c96f3049c06c808316db1c143f786f4969b149428d80971fda14dc53cc53d074129be29a855c949b1ae435b86bd143e1aec50e85d10ba6283c04a89a28eb3204c3ac4a078a4a146c1d14a038f7a1c224fcc0c32075274615880fa939f174c85b49b982c615924cec6db024e1c2406c49738d7a) (q (ReplayFast.packedGroup 6 0x1ec437445498fae15223a3c7d70e8d1ed63f787b48f571fbc3d547bf8f9a1f82388c7cd0e211ee63f387c68dcf1f9c37346e18ff21b82236c7f708d91ede3fb87dc8a931f0c2a447b58f821522285c7bf0a151ece3dc850a8f5f1edc28547698f6a142a3b3c7b30a1511b63d7846c85f31da417c46bf8ece0be2001c6bf00051b4636880028d871b0c001411182460442089c123022502060948080822b048c08a44678d72119a0ebc13103ad163e098858e91c304a4470419f8966067a460c6b5217122c623b9088910f09cc458488587a64212429c273209902260988088810f04c4043408b8262022a07fc12d01fd046e095811a8d2b1ae434a46458d76191208cc12b02310476095811c8d571adc35546938d721a4a348c6b90d211a3e35c868e8d1b1ae4346408d826202323b2c16905f21d9439cc7ef0e711dae17c850b20ee1daa3b0c76105f1204e17c876d0ed51d1640987448d931b24001483b8ce215ca036c07300d9209613f8ffc8efb040c3be47fd8d721adc58c47838f9a1ff23bec49912910246048877d15e9024624c849515e100e63c180390d7202443c1864b139506360c6858a8fab126c1c347a9965e08a45a347a596622e641148b488f071ae404889ab0c9226b201cc64f0c9a00e23bfc6b90446277432489d88e7f2a341c98b9c8e331c2c033c83300ce20ea385c06100c62412384c9fd13f615b44b746f782060064377c06f00063f9c37746e3824a099406c46ad81b20d743c1870a8be300bc0e2804d16f1178e2f185f10a59075e0eb808a8b5b037404e45ab847a07d416d80c6811b0f740ee808c8b4f0f4c26185288b431ad42d5458f87b6022a233c5f509961a42231c6b904ee17ac322445d8b8a0fda18bc2b10d05097e29988528397143428883a6833f049415280e701f104de2c3856681f704a402784bd01f5047e09282ad009a03ea087c003131603aa070c5bd082e0fd204bc26908d6142c37b80d481270cc419a8539074d00e64ab8039007b1af435d803b86ca3fe201cc9570d721adc18b8525062a00e442d808d004a0dbc09b40398072297435c86b7062e149428d830b01fe23cc02783a3141100e618b85130606047401d8957007a0dbc1b283110d6e1ae429283150a3600e40c5891f215100e635c86b712ba00f44ab8525062a0c5c1b7808d10b60184505834b142a137c35d8a2108ba00ec1b283110a42043c07080cf00be262401c83c90252025c356851b061609040ac821d2152269c295852f023e024c2d388f312f20aa40269071074212f4504411f92ae00f41b78365062e1adc35c8525062a023442d80970d76288450883f30baa097c0e5410f8d6e1ae42928315062e255c01e836f011a216c1b2803b012e148428d851306220c2c1818887033e072c20f802d08c6259c10e818b021e119c08f845112ba1c6402f89d302b22622233c03b06220c544ab803d06de1adc35c88870a4a0c5c046885b06ca067c0e5802d12ce062c04b830b0a36148420f8463043a144c1818241023a031a0cfc6b90d6e1aec510888708d609a44ab803d06de00e42928315062e023442d83c9039a04a435684670146067c06a44678d6e1ae42928315062e255c01e836f011a216c28983110606047c4ae805f00c22624505834b142a1cfc05487191472274c016825702b2259a231c6b70d72269c4ab803d06de149418a8317011a216c04b86bb144228442ea8a5104bf01cc542419f910a1c2201ec03d026f1aec35e89570aba14bc35c86b706a2159401c89f3078a2884233833906ba1dfc3eb87070f021ef43ec87690fe6025c18b85210a260c441818137023e257409184630882067c52880e114aa221c31b80d8833f1ae435b851306060c5c08f895d024600ec35d8a2100721ab4188817b0b4e095c4bc89d3038e097c16785ad05f2067c0cd8a6888c71ae435b86bb144200e435685210a261144302863b05e616aa09bc6bb0d7a255c2ae853306a2110c0e580db104900f635c86b713e6255c04b86bb0d7a0c5c29285210a360c541888025011a216c039802f110e03841a8855d088614cc20f8a1114e62a141ff8a7c807725943d280d10b4200f44ab80970d721adc35d8a210d7a0d5443b853506ca157c0b1803b15622a6c5508015001200dc371875f0ef20c9c19483890baa0ffc4d38aab041a0504221873f026e163c403403b8d7a14d435d89570abe0d941aa87a501a21ae435b803d0a4a0c5418b803b011a216c09980730022058c04b86b90d6e1aec5108311060629cc5428009006e1b8c3af8779064e0ca41c485d508c641644d347a58d721adc44386b70d72149418a83170076023442d81290b42028c35d8a2108d609a406a87090f7a1f6401c83c9039a23c22d0c03d0d6e1ae42928315062e00ec046885b0252255c19c85210a260c4418180e1023e221c4ae802f005a27cc4b387a50696282c2d080611522029c4e99075041a064c84847a58d721adc35d8a2108d609a41888303142a02a426f80d50e02204c3d4842f0c0a26cc4e9887704ad00f601d89570d721adc35d8a21062e148418887a501c2221c235826900791e9643b87a506ca25923d2c1cb0886072c51f873f0a8a295239fc5c30f49072e521809714a21ae435b85210a36292420f83ff142100f601c86b70d72149418a83170076023442d83c9039a) (ReplayFast.packedGroup 6 0x1af42ce81ad0b360eb418883031f9a1ff48b28ae315360474128870d16062b0a384c5352326146c28984a7061603fc8b38525074e0c54188830303562a043848a6516362c1c546819d115a047407288fa94cb459c18583150356088c35c849b0c922b7c4b8819d14c91c2635e86b90e112a068b3830b062a06ac8c9851b0a26129c07f8525074e2a0457d8b9d093625bc46d804d0116213a8c9c533210d46463e28784a10f0c54188830b060646441c99087071e46468b38b5707222a028c7c241018d46367f9813ca317125c1f35189801e0c9a8c3d0730f5d4616007918387fe0ca28c0c74f03c145fe7f9813e811f1264047517d8f7215d2386c0190e1945ee4948915015a219a8bcc649126545de33d876aa2eb06b42ce515f8b921ae435b851b0a26457a8b9c6050d3945c65c5838f16bd45be21083e8a2db003c195516b82de051a8b3d16722d300f44ab47d3801e1f4a8b3c6bd0d72149428d852f074616228b2c95712be146c28984a2a2c7003c7f051618a6e14b28afc4a30cc945767ed8328a28b45142d4515b820601ba853d0a7064d456600786faa2af058c7f25155843e454e3a881e4a2a314ec296514fa15e1da28a6c5fd0e39452e24a83e8a293112c317437f875a0dfa8a3c495216945162fe8816a28705bc0ae5141844619241c2513f82521ecc3d786d90e0a020417980d8a27b022c04481d9008d44ee07f82bd013944e626682b7856e03fa89bc4c1094d44d62e4820d03e50b8e171811ca26711dc237834ca2630d542b0512f835a282a896c6eb0f1d44ae8579082a25310a41f250a9843e42a2893c38f06560e14892c3f909060fd2891c21f02bd44860b8815ea23f156c2ff511d801a438288dc01921c14466364871101d9445e15d81cf063144561c790d58022438257ac66d0cce131486a4a7d94fa29ec18c4af395ea2bcc18c4793876a1e4c2d05045837a4112889c3ff0bbd444611481e0a21f1134064510d87260e3c66a510b87260e3c66250b787fe0c8e191877320120e0c1d690b706a544260018fdb21c9441e0c28148a20b35bc1ac8bcca20741cc31e5101879e0d3a834d0690d3d43fe8048384a1fb083c0f850fb8436423287cc3d703ad0c8e191835506a242de21090b6a1ef002485950f588420f92879c535030a0dbc2b050f187ca43be1aa842106a143b60b8815ca1d7002460350e986ea417a871c443213a0d441e690e2a1cf002400986c4a133005c84c50e5871e0caa871c35121760db424f50e18d8a42cc80490c4a1bf079486ec74f0d91436e2e383f507e610c424f50d98cda199415c8694a1af12b419550d5857e1a52869c5970ac909c61388644a1a30edc1b4834ea19f08ac0f2507782ba15642cf4259869e41dc1a8425584b20bf412a50cd875e1da2865c53306ca0cca864c48307ea0fe4863ca85065543164d38382a18709ec32250c18a863be20c4c1890c8942fe2a185451e11127e24e849f0a5142f620883f4a177171c1fb417982f2057285ccfdb064d42de1f2879b0f2e40247ed8383134e0c8a85ad03507d142ce5428326a16305e411b815ea15307dc0f050998022353a848c38720660f9a0adc2ff061a06d40ba825302b542263a781e4a10b06d40ba815ca0ef0ee422850758022348a838c5bb209d27ae24b89eaa0bb08ac54a50598f3a0f92829c35306a241361d68355208f3f841c1502386ce0cd27fcc2690ed53fd61b0834e9fdb0d941a74a0f82ce283a7f3c00713a13f6639282f8969b172481f4b478e4a1d7258cc36506a12b5e239864495ab004460e4ab181b6011a555cfdd07052a86007800718392a560ff81e0952315542ce4a859fb6000a539c27f043e07d2537c16302bd29a600886d094c3036c0204a5d80221b32526c22b14871b343a881e0947f1b443c78382947309b41294a338bfa1682515c54102952886240809c842f085c0a54a1f8cb614b23f5c7eb215e1a020b6c1b502da057250ec1e10bba1edc3a4497d871e25f250cc07300ad28560fb81e294272f840048dd0942310942148dd2941f001c09d4a0b843e0582503c7c713f70e1c4f9c42113e30eb41a949ed892e0d3c1a883ad084227ae1c390330f8d1fe624b87f893a70d3c3cd83ad20120e1a4e8c0130d99273e801872e93970d3c4d9c355064d26b60d68160934f0d544d1c3ad069d26460088073000a1b143738056931707fc4c4c1e1130f3fd409f4979848205824bbc5c9048207d24b3c7730f7215da4b2c00b02751b5e2dd86d6923f0ffc1f248f381b6026a478c7bb103123be33785a50ae51fe681a87c68fef0f94803832a8fdf16ec80a47e787260e0a3f0c1e50fbb1d4c3c747d789060eb41c347cd83ee04fa3e3c49707d11f0e2d487c18bfa1eca356c4690d59049609290708be30f1c2f84097824e025a3abc1250ead1ef609290228dc7119437143178d620c5a3d8c6b3139d1e0613990468edb09b483a463d8d6618f231dc6b30c7503e609280f88d3b1abc34e469f8d5e1a7a34dc6af0d3518e635986388cff1ac433f40838252020a03fc12900fd036609380d881ab049c06a40d3824e034a06bc12701ad1a0635886808d0b1ac4342467d8d6219f2341c6b10d0516a635a85a88e871db43a1475f8f7a1e02392c7bd0e491b463af86d08ea71d7c3a947158ebe1c52375c75f0dd51c4e3d887128dd3)))) (q (q (ReplayFast.packedGroup 6 0x22a55bc3ff12e92a9e334866d0b761a5254dc4f5151b0b84355452989ce14a2540c391064d29960d3853b0b21296624a909094ab453c3404a5185360652524c185028e011486881d6830306040a44a1788de1152506c07300690aee0b782ba8753132429042bb828e0aec0a443a5875214641d24a0184f2031a4e7c49509e5272627484ef07ed27060d881db02b926e60bd815c8a5311c429444f3870e40cc1f4411b84da0ad2062c2df018a13cc08d49b7837226dc43b82df023926de27b84f90b450ad60ea82b5063126960b8856293432aec51b8983826204bc4c1499f825604bc8c7498382de01024c0c12d025e41024bac32b200e0f9a4b4c547167d257e7ed918892af04b4097809a927b04c409780409277172c1f948fd8b16163415f88d5899e1a42443c0170046308243bc1b902c10dce29c8415066e0cd41f983f506e6139c294482589e60462403c6a30c511ff62e481f28f530e3c1c147a58b9207c23c0c2710c3641223bfc62104e11dc623783eb08a11d8e22285c307e51d563a081a08e7f13c4393c2e10c4e1aaa386c2c30b0e1a4a384c6930dab41c434a46c788960d4a35ec75501a901de39287bb00ee044a35dc5e50a591ae62d7859e8d6f130c26483f48c23027c04d8275207518262d7858c8c07006437686fd00de27cc05e45d59bee0ffc6f84037806e445a2d3c03721c515be01b90da893f00dc24f4529806e169a292c0370f01148601b8528863300dc18c44a18f46253a0c9c0e511a502464c089830c9225fa03cc32b0eee1f8a01ec9cf07cd00e60078603065100de4ab8193006e00f40c9803722d22d7c29084a1006e064c59d803900f22b6c04889570e121af435d86b70abe15741b7816314b225f400a87710e6615145d387fd043e45d40ab44a18a42064c01b916916be21dc2508193006e1c2435e86bb0abe21dc0b187d31639148638486bd0d760d542ae451b89ca0b54849451385aa1a7a05ac6ff0169128601c8037151a067458e43a187fe1fda18ac8110d3d00f601e877e8607236c49c80e313b101e603c8303062a064e38486b90d6e146c289852d0b8e128c0c98668862b459c292851b074e00e401b80910d7a1ae42898b07094e1cfc55b8103112a24e449d893d01ce15b4491819111f50c4644588fd01ce23e2181c0a30a260c0c08d430b901a088e38f80f88073459c01b8b9d0e1200e48078b8c807300e44ab916704462c541ef8037173a1c2435e86bb0a42146c188830b214214b48af85bb16922e5c10e81ff0aba00f41a58b57083e0ffc4cf4039a2ce00dc5ce87092116459c1118b1507be00e45cc8037173a1aec35b831106162e5c8af8b49043a07fc308860b1349088e8b38037173a21dc3638b30807300dc8b38727173900de4ab87090d7a1aec2ae855f06de0c5418888d50c1221dc01c80370942088c33885451665088e292851b22ce255c01e83a101220e3c11186bb0d7226e2250c957007a15145904037807221dc30485250a36459c4ab803d07421c2435e86bb0aba0dbc2af864701221ae42908513006e2d6c5ac895f0ce2128420f8b53092a27f450b8a1b141a15bc2ea8975110e268201bc09112ae00f438486bd0d7615742af816306aa149428d91670742182443b80390c8e1ae4289838f0e1a00dc59b8b3312be19c425086d5165d1c36292851b22ce255c01e83a10e121af435d855d06de191c04886b90a262954528895f0ce2128452486d5892a27f201bc38f001225f400a87710ee61b848048037006a450435e86bb0d722804502826908d60f240e6863b0b4217f43f840398c121c2436a895710ee3f8c4b4907f0a4a146c8b3803d0742191c04886b90a26128401c849514ca2e4411187a90c9226da01cc95710ee3f8c4b4907f0a4a146c8b3803d074202443b1870d00720e3c4e08b2104522cf23b1cfe30c8e0c2c181829e8c13191c4ab809122ce1aec28d8513150212845c68495153621dc5538fe3169225a43b18b990f4a201c4e480390c122092553c09122ce2e3424a851b0c8e144c2508957007a2d5c29283a10a422e5c20f83ff210e27d254dc9570e121af435d855d06de157c18a831111a92a068b3895712be2e647e6854516611d8e38486bb0d721d8a532d167171a0e3c5a949b98c0e281239ac22703c102467e680908e4f1c248284091965602443638b8a81232a9c04887271656006c35e86b70e6a1672456c44b04a11cd6384895716862cac35e86bb035a22b410f89b903ca1d2c399873493730a2c57848ad9f9e1ff635d86b722911c9e5a186471656006c38486bd0d761adc28d851306220c0c566824f044e1c9c250803904fe07943a587330b3a06b439ac15702c6157a393c95712be3f3a048c7090122172c29640918326146c3fe851309422e2c8b38b7d0d720c0c08e8af101221cd403c87a30ce21c9c5c047a393d2038c4764735a2ce2df435e86b90a4a146c4a5894f0ad60e9c49c47098d7a1adc295859b0b3a0eb40d68709115a2e0c4ab87a3154e2b3400c8735205e456c57847358e123f3459586b70a5622b45c189570d7a166c55387a3159a006435d8629069618ac10f859d035a1cd44dc8156915b3f3438485451655064e35b86bd032616723bfd16722e22e72386c6b9044627f4325877e8e131c2428d86b70d7214ac332851309461b1c333827f0906) (ReplayFast.packedGroup 6 0x4ac05680e3061214743a286b10e12253a3a2c0ad0256038c43781311066009c01586d10ef200bc49a81f7054a01f42918121025a147417c871f01f60c0c3a28947064a0cb45ae85530a5a41c42e3841e8e8b04b409783f901411a6e01681c916a60362056c12d015a10b447646778c0e1a72216c51d06121c221dac515060222946f840ad825604b444e82cb0262208c437866f054e02b4475826908d610b433483b50382073445b859511d10ed6337866904d21ac40968131104604ac44e812110261d843ca87db0e8a2e5480f88e90b26165447188b709c601841da8547035d10b6096812b00fa14541808b9b085a1aac101812b025a227427286b10262208c090867711d207341e488130ed61fd433c863c8cef04ac096889d09ca1ac4098882302421a7c40a8819103641cc409863d038219e445b87bb0b2e0efc471442d8d6204b4098882300fa04ac09086050c761fa43fa8811102607040e688b711d2165434d8202815b19bc43780ad0cd210b22f6c5ef11c910b603e812d0262208c2168a57005e00b446b855b115110b6098812f045e156c020422f826204bc02141ef809200b452b40ad8cde148c28a830f060202b435586450b7619aa056c12b025a2274437807d025e187c30e88bf019a029c3518ad880fb1454095812d06121474180812f0c8e1a4c85386ab045e185c30f861d019a01f4216828b10de02b407187a311ce22fc05981ee815b04ac09780cd0a3a0c243238693129e246c4a480ad03df2b44562867103de2b4c2f6852c885b04ac09780cd0a3a0c243238693125627a44f189ab01662b44338863f15a501f6323851506021aac302851d06121a4c0958121025e122c24c84930cea1fc40c986b100fa039442f917b1252117c3d787ab085901f6358812b025e03340988121025a224440f88bb1196029c12e82cf08be10b456887ad202219dc4d787610ece01f406b4675825604b4871422fa14e147418486470d2604ac096822f0cea438e07480e70c9a228a33ac6470a2a0c043558605026204b4459867510be039440f83c9077e233c2c988c68ceb19d43f850db826204ac41581cd125922ce095812d125e03944684193825604b40c9485f826204ac41583c9077e24b42c989248fe304ac096812f10be039443346758926122c09090e28c7304c4090812d025e233447688eb1046218c474828305121ac4134846b039a0f2440987f50fb618e433885a8845f191c28a8301214e1aac302851d06121a4c095812d21b60a2c14182890cea08bc3acc8eb01c62532117c86f0c0a04c4090812d0d6609a4235863b0fd21fc43fa87590bfa204c89f90e32282038c27184df020e208c47188e7045e07042cc862711654506098812b10662c840e0894b0b2a241289fc13102562e54071883316420efc4a58593127d2e56098812d10462c841df88e90b26238a33ac51d0612191c349812b025a445c47686730cea22945ca511781c612fc4a7486f825604b4097886f01c6218a871c6b304d211ac8c3863aa1b704c40958121025a04bc495884913d2233443d89e70d6212fc134846b0c761fc43f985fd164227942c989df09c60efc3dd50a78a3a0c243238693026204ac096812f04061abc8499087125621244f488cd10f6139425f86a1039a07240e089e512c202442ab85590b2e279c4ea89df08d600bc1e38061227d1a8609688cd0a3a0c24323869313d212fc158812b1256139416a812f10f604c442486af0242429c409881b0d42436c4f2860713ce15544ea83c708d21daa86dc12110261f6c0988b211091429e095892b09ca04bc43d813110921abc090826504d225844f3855713ca0f242ad85a113aa1f6423487baa143020436c86be9fb3029c12e8fd90229424e095812d0c9e192c2505087825604b43248193832624c283fc309062606aa830caef14c60e4c57c50418b8a07d280cc26b04ad401e1a7835306aa10845834fe386de27b27e7c29103e53f3626380fe9be341c435543cd86a20f341a94ba78b7245825cec5c10cd92e66597849920c12e5e2dd86870cd52e462a08415066d2e363c78386938f0fe404f44f989f21aaa08dc2d70296046c4e34b8b86c60cd25c1c44106a52e061f390190cad2d1e2dd916082270b2c1478b4702252df61b285330ac12db60ce8964915b0c3c0958301025e031c45680c896bf06e42cf4b358a8e150c59a4b5b8a4e147481f852d0a5e0eaa42cc12b025e21625acc63f0bf51b06596854716d1044607c81110d821c5a5abc00f214d2d4e382909e8d7b0ba417586bd00e92d261588680968716fc0f84b3d87f207dc0504b3b8dc21b0a59bc3d115752cce139826b02bd2cc6106908c965f12641f443db86de0d3a0ebc041008e0f6c0eb4b2b803a0ec451f4471808e010423883db0a412c860e683c90b41115e134846b01ae2db4040445388ae143c2294b1d87160e343d742db84d218e208bc01b0022307a062c5cb018a07d408b82db023a10fc58e40c58b960b7c062811d163b13b41fb4b1b89320f9a23bc47708de0d4258ac4a9094e13a421d8352960f0f94581d0070651119e15f8466826f04dc0a24247848e058257dc42707c92bc60b7853521da05248b5803782be0b74135803695c709bc0af4adf898a1a4a56dc1710a6a051c0c790ec959b069c29d858c958714d48284abb83a2)) (q (ReplayFast.packedGroup 6 0xeac098882b0ab623d401680830df20b3a203c12b026220ac09688910a4e147402787ed12450eae095813110560a361e483c7125a1554490416b815a04ac09681ef112212cc098882b0fe204843dd87690a16203439e902120da26bc0b5892d0aae155447a892104ca1eaa0b5c0ad025604b40f78891096604c441587f100fa0c24293851d0b4a073414685cf0d2a064c18b856b0ada248c188816b124e0b4448682610f561fb449042d18612149c28e831303560eac29a8141065a15820b5c12b026220ac18483130bae24340d58133028223d4016826502d50a360958131105604b444883090a3a2d2449886950bd217ac493890d04c20aa43d5840683df04c409680ad01ca207c0f788cf0792073409582d104060a3426d807d0dc71a7c51988168c6f0c2428e8aa683df04ac09682d104061abc1468131015a039440f84db0fe201f4097842d0d3e064c33488151032206c2588b9b20e618dc45985570aaa07bc4534637826204b440f812104d211ac31e87bb0cf60efc40988c70382165c45a42d1851a04c409680ad01ca207c26d807d0a460c3c09082d1119e16542c9842d116a231c37181930382017c1df8aad156a1ac435190711566191455788b30c6a18dc8bb42d1825a02b407287f100fa148c28a830f02560c0409782d11166138447588bb019a029c56c86a311950b46098812d01ca207c1e481cd0d6a136c3f8812108d60b44371c12d0612147425884ad11a623241dac5e30d290b463dd82cf8fb21682146c131025a02b4072881f0fe201f409582ed05aa042408282d1059e080c45a88bb0b2a138446788b30792115c013802d00561b3445387370f5a05640ab8b390d46217a056c12b025a02b449583b513ca0a3416a82d1040616544bf428d825a02b4466812b12560ed44f2842d0f460ac425f812f10f60a344f3846b04d21b8c098884900fa04843f4820309ca1a7c40c881b0f76204c1df81c10fd7277c2cb897e8fd304c4424812b125604842ca859312fe277c0e084e3077e1daa289c4e50a251ce63f5863c876b04bc056887b051a279c23582690dc604b44668131109204ac49581210612147428d87a30d261a542dd83b5021a0aa44ca85f30a590ed6095892b025a0b541da8202821b04341e481cd0ed60be407b86f91406238408180d4821b0734086451b839a11ac13482b10a360436086810705f2280c06a451b856212fc1e481cd08d609a43b58105012d0a3637180ad025e21ec09688cd02622124095892b00fa148c1878121061214743f4828d04ca09741308961135626542ab84e113ca080c1e484e50e721a54322855b0f4618144ea84bf08d2146a39cc12f10f604b4466812b125604842e785ef0bd627843d184b908ca2952371c0ad025624ac03e812d061214743588a2f0daa1e8a146c0ad144a1fa4146812f10f604b44668131109204ac495807d02420c2428e831305f2420c84f8a0312e642bc39c89d513c6258401686e313c223c434a87a30aaa12fc18b816b13ca04cc2b681ab12d9278e0568a250fd20a344f14a25825624ac09682d5059e080c27089aa8fd304b405688cd025624ac184851d05520ac44ca87e90f45278e097887b0262212409082f912e6156c4ea4973940611a43d548f18b9e17a43d184bf0d010a360988849039207344b0855713c902b603e813102560484096886f015a038c1528833051a13f4283850108ca117c234846b128e252449a894d0f2a23ac10185f511da204c0e481cd11ee15644a548ed825609942ad88f68beb148c187812b1036203c34e86050c8a173c2f485f491d7148c28a830f06021874465cdf10c891e56095812d058e0b3448d873b89c2080a146c12b015a038c0988833054a21bc090812d051a23dc01681c904ca1e5410188cb12961ad41e4869b058e246c270894d16f209940e4802d025604b41848313009a0c4406c81ab0e0e04cc39d89728d37099434d48cb826204ac41981210b26165449f8905077e1c2c1648a2521411e564378265026204ac0718833054a048435782cd0d350a3609580ad01c604c4419886f00fa048409683090a3a1e5414682eb04ba09a4130891b129a244c2ab894b0792138410187450c0a18844a484dd0d3a20643dd91170fd317ac34a47458256038c0988833054a148c2318271222e253c2e786810e8a202a270c5230a2a0c0430f8df104e10a3605680e3025621bc096828d05920b1c16689051236080c0ac859512961eb442f84e10fd224d242fc515061e0c0435582510b9219aa3f4c62320ad1eb6184851d0f4f0ed434a44e1826204ac41984e10e0e1d162fe8b2089c304c409587ab10650a3605680e30f2a04c4095883300fa048409683090a3a0a340e081cd120a252c2ac85970b2a24d449f8203154e0f1c27086930d3e445c478428d815a038c3ca8131025620cc152886f0242427c38287ab126a0a342ad894c8beb1a044a7428d815a038c0958745122621bc098883302421e54152909f0e0a0be43d589350ab2252c38f87610eb6204c3d3880f0612147414686950b9e17d44a384b9080d1d1609080ad01c61e54152909f0e0a21bc3a280d8880f036407d8407004e00ac859428d815a0a94071807d025604b488b894f062e1a042e9856d0b9e244c188885303be0a323d5c02f01b11e5609586b50d66252c2ab894c8e8b) (q (ReplayFast.packedGroup 6 0x4b40f788dd13b6012c08980610706016c7f441ef95fa289c1878121061218d42e980770a8a264c5708adb043901de165807682d72bf48308a270262048409685270a3a298c1d389dd11be281442882cb054a18d403bc0770eba0a3a048c07d1602418457c85230a2a0c3c18485270a3a0c043498b050d56024457e86450ce205ac1d38a0882d701f457c867102d6193c30389ee82d701f457c86710c0e286a048c51506021aac03e8b050a3a0c243498b0115de0c3c18985bd15e612540b5807d20c2149c28e80910c96067e1d389fc812301f409888490a8a1a8457081c1037202420b5c07d20c2149c28e83a713fd02b616787ad02d602b4167828703de01f457c8523061e1a8c580866b0a5617242e385bb0c8a2bf415285a5026204ac2af855d05a2067c4a6883709662c848a680f885a30c3c184821d02e21514570419f826204ac168894f10722c843ec871f033d0b46291812b0a3a15ac2e985d1121e415448840ad859e0a1c0f785a5025601f457c8523061e1a8c21689310cd615b429585c90b7623e43228afd125e174c056890c859f18dc14342c7858e19343258950858f45e44954287825601f45828af9050e19c457e81ef0ad61454293851d06020b3c326864b12720b1c4a842cf825601f45828af9050e19c457e81ef0ad61454293851d060224ac491864912660b1e35585b914f214b2143c12b00fa2c1428e83090d2607bc0b58515061e0c4c180894f1262193c152895d0d560b4416782c7050e2474572862708ba2bcc24a8aee859f04ac09882cf10710b46097812b10e60974134891d09c225620f7c07d025604c4184851d03de1a4c58282d10d76253c49888390c9e25742ca86d50756242a35dc12b03de01f45828af90a2a0c043388afd0dc624ac32486bb12651b8e28a812b0602193432589510d77229435542d1925a252c326895483df04ac168863703de16542cc894083df18dc168812b03de240c2c9890683df18dc168816b00fa04ac09683090a3a04bc35d86d512aa07bc34a46d58256164c21689448d771a8c0958a270a460c3c0988121025e19bc25f82b10cd616ec32286d50b262494435882f0d76250a36ac2b1097e04c40958121025e21c4496883512a61aee16481c104d2088c17c43b5870640343c242d180fa0ed431b813102560b442ca8a930d7620e4031890a8d770c2428e86d485a31474184812b05a225521dac66f0cd2191c03e8523061e1a8c33585bb0c8a2a4c095807d02d6289c09886bb076a20ac49680630b2a23fa35dc131025620cc4a585950e150ed615884bf0256048409784d7076a1aec1df87090b2a219437189088e130ac425f812b024204bc43889530dc711ac3b4902101f11aee098812b1052165441a43b585620b240cf87170eb60a3a0b5c07d025604b40988891113a20740b5889f085a228c3268b050cd216542c983b482d704b4095816b085a228a1dac88d112e0eae0318a9285a31a54096812f03df0eac2f180a082d71694095812d113a224403e8af90a460c3c337864d0ada2c1444586690d4619ac29585c90b76191457e88a10ba6223c056c8530abd01f6098812b025a01f4056816b01d2039c40e81ef113e07341e482d1076a080c16686e2876b0b4409680ad02d603a4098812b01ce20740f7889f07921ad409083090a3a101c59087d90f7612c425688a3076a2262203c12d025604bc42e845f08d6226c47588a085a304b4056816b01ce03a409583090a3a0b4415382a11146223c34a83ab8be61aea168c16b015a03a4073812b025a136410184d7112e166444682c9025e217426a889b11d622841348131103a07bc44f82cf87920734090901e83df02b40b580e701d204ac09681ef09b2135c1018593112d07be056816b01d2039c16781ef025604b421688a3054e12c43588131103a04bc42e807d0a460c3c09087bb0a1620344d786810b9e0b44449802f075622842ab86450092295c3518668875704ac097812d10ba09a406c42d1859e04ac0968131103a04bc42e85550ab222844448269005a0362167c12b025e04b442e846908d6224c2aa88a083df05ac09580ad01d2039c096842d11460a9c3588131103a04bc42e807d024213fc1df83c7112e224c2c985970aaa080c44688a1059a0704134906882d702b403e81310256048409683090a3a1fc40f7889110561e8c0b588b304d20b3c27f83c9077e24b449285930b2e1c2410188ff03260b4c0e082b120d10b3e05687f102d622cc23582690f4604ac09681ef112212cc098882b02420b4410184d90a1626bc16787ab0e722484016855911e90b463d180ad0fe205ac459846b025604b40f78891096604841d5850b135e1b743dd87f304d204c441582d1124a1e9c2ca842d11fe18f40c981c100c617443d5807f124e101c49047a7825607bc3d180ad0fe205ac459846b025a2244259812107561eec3ec892d21b6168239cc9af01b10eae0f7812b015a135c49282d18b260b3e0f7812b125a02b43f8816b116611ac134812d112212cc098882b00fa10b459081930fa20ac48578739062e17442e9856b0ada249c486892305a20c420b5c7a3025607bc056812d07560b3c0b584d509b224a447582028f4704ac0f7812d0612147435786b104061e9c49842cf825607bc05687f108ca11a44938921080e155486d812b125a) (ReplayFast.packedGroup 6 0x2754132897305f101d607a8131109204bc43d812b125601dc03e82a909421ac425f86a105e607240e6896113ca155c2c0863513b211ac1e1804f00ea049438d81070e0a0352350c2a9094204c4424812b125601f42f289e50b0227641e1804f0d421b6403f805f00c21faa350c131109201f415484a10bca27942c089d901ea1c7407d45e5897e1ac407a8131109204bc43d812b125601dc03e8569024204b428d83c90c6a289446087d90fb617f437c88130d4209744b085d10ab613844ea820308d213943d942a981ea04c4424807d0afe161c4f289d9009e12f4154871d00e90aa609888490792073403e8569027317f42d440f580ee04c4424812f10f601f4184851d05e20ab407a82a9056225b44ca89e90afe27942f2802d005e04e44b089d50b9e214c34885c920ad17960988849079201f42b480830df21f642d4413992da26540988849025e21ec016802f0056009c4b089d50d9a0504397813920ae179458b47178d0a0f0c8a74709825a04c441188cd00ee01f40e281cd115e15fc35d46e38a2a0c0439186aa8d9f15f4843467d80ee1c2403e8b970b9e15a4095812d025e19ec10186cf025604b444882d509b6064c84384b10dc619f2384c07d172e173c03b8569025604b407380e90cf6080c32784d9059a1b5445182a70cfe1b8e18a88028dab04bc09686cf8bd217ac0504201825604b403b807d172e19ec101889d059621bc2e781210506424c14585eb11720984841906504011aee095812d11d2038c4a546a1805a099404180f5102519ee28a8301174e1aaa31ac0770c6a279a250c077025604b42504679859a1a72326c1a7032918d6095812d0eb1174603b812b025a26ac48a80e511750eae0ff86cf07c901de03b8a62817f14bc2d7855c80ef01f41d585230a2a0c3c18485270a3a0c4c1808077074614e42e885c90b8e17045728af31602193433c80bf08a20cd4095812d025e0fe41f287a1018e02643a990a8817f04ac09780bf01922ae205fc12d00fa0eac5cb8afd00ee17442e48ae506020c2418783130b8e2bcc2e08b010a4619143268679026204bc051822b04a627144d488bd108221d44e189b104d218d415284b3017d19e6293851d0cf20e8a326c5270a3a0e8c210842516322baa03bc3ab0c9a14ac2e08b0100ee0ccc33cc3650adb150c5754077861e148c03e83ab172e04ac0968aef0c9a1704322830106120c4c2e38af315fa191c5138131024214740978ae7083e0e442b689d713ea212c46c893710fa27dc15284db090a11ac03b464da09201f231bc5990ad5174603e866b0cda160e2c18a1e8adb0c3c184831306020fe41ff8af30b8e0fd22b5c52f0b5e4124168865b0b1111763518b9c87570eac22e8ae0875701f428a830107561aac0dc82d088bb0eac2a28b00875701f458283ab15de0c3c1848313060211721d5c3ab03722b84549801b00fa298c184851d15de15ac5d38691209214ac2e285d1034e162c2cb86c70ad917465728afd061e04c4095812d06122b7410e800b03fe1b14489883d11724024030804f070515b655c8ae1061e04c4095830115ca093c11388431376018448d456b825a2bbc1d581b915c22a4c00d8a630a2a04c42938aeb07760ec442a88e3070e012c7f444df826204ac49f885500be26121d5cb0500fa2e9c0ca81a715262bbc187830906260c041d5845d892a2bcc216c5c320910eae0958afd15ba0c3c098830907562b9410e81ff122620f402f897a875705ac03e42d18b5e1672147c5c308820fda0f7c1cd079240740a1419f8b5e01f20b5c5c52091050e0e685a8822707341e487c2822311ac7fc40f98b7e08440f940ad826204bc0c28040812306140a3407d815a044c096807d20c20c2428e8a6301f2013446d88c50122191c326869311bd03e603e811302624184423884f012204c4184851d0c8e19343498850812301f457c8a63033a2b7404883090a3a0442056c113012204b403e8af915de4184056813101f22c14335866f0aee1f243c683850706050c410884709660b2c0f7414380c22a4a07cc07d20c20244089819f15ba03e428e83090c8e1a4c0b5897112c6050c296416b812201f457c8671202a2bf2088cb050cd61fbc34a40f980fa04b4098811320c202b428a83090a3a0b440b58821108e213c25982a501f20b2c26d871702221d6c05380a9051e20fc42686470c9e1934393869310b50b46089812d00fa4184056812f10f221fc43082cb09660b440f7c2a503dd0b46184851d025e191c3268693110105ae0b18131025e00b40b5419f8226024403e8af920c20c2428e8133033e1a5457e866b160a19c483f8970833f04cc089809100fa41840cf866b160a41fc4b789710c9a25aa167c5310c7e1572143c1b902b9088e298863f0abd067e096807d15f22bbc83083090a3a04bc33786930aee1f243e587770da61b5c573800f21ca2cf409f416b808228ea089c5270a3a0e9a048c07d20c22bbc57c830f0612149c28e8313060202442e085b90b861a4c5828afd15e619c424a819e812304b403e8aef20c202b4291830f0612149c28e831306022c040488647154e16ec2e485c70cb6191457983a70446044c0b589fd0966237a089cafd15f219e4089422389b6137c85a411395f22bf433d82230226298a111c131025a208442382cb03df0a3c111875c8227))))) (q (q (q (ReplayFast.packedGroup 6 0x18d2092c075025a04ac44e813110460184471805f116e01dc08f8203021a044407d88cd00fa15a42cb8513228a1aea08fc12d025601d444e81311046047c471812500be166445b412580ea04b408f88e30942043425b88e5025601dc25d830309f6233415386b101f62274165812f10c604c441181211fb222fc270863504d21afc17c86d90e4a020408a8025005e02a446b88e7069622c208fc12d00ea128408684b711ca04ac03b84bb060613ec46682a70d6203ec44e82cb025e218c0988823024201847ec88bf09c218d413486bf0db20204017888511ad0446250812b025a01d444e81311046233403b807d0a2a0c04323864b0ce6038c10188e30d5601845d38aae821b04b403a88cd09420a9c35880fb02562274165812f10c604c4411807702420434325820301c6238c03084e31fb2044445f84e10c69038e3238515060204ac0968077094201d4466864b04061aac302807d01c618e430b9048821b04b403a88cd054e1ac407d812b113a0b2c097886300ee01f42b48523061e04843418803101a203c408881304ba09a413088bf0c6a22e4270820309ca1a743dd860508ca17b432240fb825a01d4466812b113a0b2c09788630262208c03b807d0ad20484284850307860f241df83030d76238c2c0857d09420abc0718683101e204c1328269115203d62ab863481c701dc095812d0c9601fe2c9820280eb01dc03e8569025601d443780e301f6043407a82eb05121e5431a846b00fe128488b831710121c1406c807700ea038c0958131106621bc07d810d01ea0bac03e8569051201fc88b84a1062e20344b98935101617f401688f70ab2230435d407f80ee01d443780e301f6043407a87950c6a11ac095812d059a080c1648905026220cc152807d0ad204842ca86bb0792047c18885871272013c25e81250fb21be43c887bb00fe0e6c1d98599127d0496098812b118220ca08fc3c9009a06843a087d10b510436098812b00ee01d4071883300fa1ad435886bb129e15f449c804f144503ee098812b00ee01d407188330382073448286bb0b2a04c4095807700ea038c41981cd0d7601f409681c50622160449c857f222e12841528569058e0c5c406871f01f503d6095807700ea038c152886f024204b4184851d01ea13f4280845f08ca11ac2348949128e18d449a88eb11da080c40985f50c8e424c2f4869081eb04ac03b807501c621bc03e8569025a03d412e826904c2246c31a891309c2080c08484a1222e424c18b880d021a13744a48621033e1d1435d410d826204ac03b807501c620cc09087bb0792067c35d41098a460c2428e84630bd62e7434840f5826204ac03b807501c620cc152807d0ad2048409686bf1026420c2fe880f204203d4084810d0ed6445c25e83030afa07bc35d410d80ee01d4071812b026220cc152807d0ad213ec2d486bb021a128434182c70b261654385893e821b04c4095807700ea038c419807d025a15fc08f83108213048403a82a5210603d435f85fd0db204c4095807701c620cc03e8569025a01fc026804f06220c0c2c081430d7503d6098812b00ee01d40718833054a01f42b4812d07860f2418186bb0b020c44026875480eb01dc03e830f026204ac090812d060204bc495887b109203d409282f50c6a1acc23581090a6e2e5c371820305aa139408689e500ea277c2cb897f174e14b40e0805f0b7e1afc7ec87470ba206bc0a6825080eb048403b812b125604c4424812f10f60bd431a86b308d6049407a812d00fa042429b8b970dc6080c16a810d13ca139403a8569077e018415481c512da15fc25084bf0f76203434242a98d7e1dac36c80f700fd0426097887b05ea18d423586b3024a03d40988849025624ac03b8121025a0c2428e82a913ca146c0e683c9021a27a416a8109020a1a4410184570cb600b4017896120ae2752154c0750262212415486a112da013454142a9825e21ec17a863508d61acc03a80f502622124095892b00ee01f42b48121025a07140e0896d12fe0aa42c085950942276410184bf0d0a0f0c272914e85eb049403a80f502622124097887b00ee01f42b48121144a0bd451681ef13ca155c2aa8961009200b452742f580ee2894092807501ea04c4424812f10f604ac495807d0ad204840968537172e1b8c10186af033e27940e6810d10261404232880f13c21a142f489e8824b01d407a8131109204bc43d812b125601dc03e8569024204b417a825d04d209842e88635132a138410184e5024a17ac2f784a113c212fc23286850eae2034026804f0f7625b418183c90b022792092c12f10f609a431a825d0ba201f4291878080eb04bc43d807d0a46173c03a825d04d217443c0863480eb04c4424807512da071407a812f10f601dc09081250a0e1404235811f0c6a1c7c51282f8824b0c2428e85cf024a27a43488131109201d44b6804d038a04bc43d80770a4604ac09685f113aa179428184bd09722de418189e1005a0cb44b0841f0b8e415a2f2c131109204bc43d807512da17c44ea804d038a03d4095892b00ee048408f835b0e361c7c016870512c203542ad81050c6a1acc17c41258262212403a896d009a0714097887b025624ac03b84bf024a18d423582690f7a041435e41258262212403a896d038a17944f286b101ea04bc43d8077024228942ab855512c2) (ReplayFast.packedGroup 6 0xb4c895409780ee017c095812d0406034c26c88910966016c3f8846b0d6601f42b485230a2a0c3c09083090a3a0c0409787bb101a0c5c0c98691173a19b42e485c7012e028c129845122f5034e184851d0c8e1a448434075825604c441581210ab201d2066c02f078e020e39c850a80c3017c095812d112212cc098882b00b601dc3f8846b0d6601f42b4812100c216bc03ac1131259018603b805f00fa04ac27f856900c216a42d7892c80c304ac26b8925092604b444884b30ad20c2428e87d1215e0c5c0c986910b0618da02dc05f00ee01f42b4813102560484096812f00b6039425980e71056219c49780610ab6155c490828d125a11a435a88c10fb225cc3dd825d09b21cec2e8406180be01dc02d80e50256039c497812f10ce04c4415807d025a23d401680610a6e2e5c37186d50406421c49e8a5680c301dc02f805b01ce04bc09580e510ce04c4415802d039224bc03e85690a460c3c0968645051a0184041804d009e0c44491858716b6064c30b861b0c321704163917b019a2b62030c12b026220ac146812f10ce00b40e482650dea1be438287d90b5224b42aa80751241016e02f807700fa15a4098812d01c6016c03087f1103e034c07a83c9078e233c2aa88c281eb04c4096881f114e00b40e480f50101034e098812d103e229c0168265025622442b481030b5e233c46087d91406034a07dc44b06a103d6098812d103e229c01681c904ca1bd437c87050fb216a44678555118601d623480d880c3017c03a860500ee01f4095812d01d203d444480610b5e227a030c12b025e04b403b805f01d22174098881d005a01f42b488c10f9e1f644088061080e080c327867880c3280c13280d880b701dc02f80e300fa15a4030855b01f604c40958121025a1fc440f8891119e230c26d86b5039a0f244608469005e1f6437c875f0f760204041835f095e12b402d8109801a431a07dc05f00ee01f42b4813102560484096812f01d2207442e889f11261ad40e683c9118211a401787d90bfa1be43af808101060d741af801d001a1b443bc80f50f6612bc86b40f580be01dc095812d09b2135410188eb1135038e095812d116603a4450407580be148c187867d0c89018609680610aae2342030c05f00ee04ac09680e90aae228202fc077026204b403a88cd1046017c0e481cd11521aec07a807d00ea017c03b812d119a04c441181cd0d76018438484a1038a22bc2c088db09760f0c2bd81c91152070445b82f305ee04ac44e812f10c615a4090830108d6038c06b80a3014e041c45f87bb0eda20343d8811f1171038e03a805f0e121284096813110460714457807d00ee23340e686bb0b02236c25d83c305e20bdc095889d0ad204843818705215e1ebc34184e301c6238a054c10302161c8406b4061825a04c441181c9115204bc431802f0ab2235a02fc12b025a01d444e812f10c604c441188cd00ee0434054810300be018445b88e30b3203ec17782a11172042431a846b01aa04b403a80a902562274098882300be22dc03088e30b32233403b8203022a042c16583150e0103ee095812d00ee01d408680a9113a04c4411805f116e0184471859904061abc08a810b02062334165812f10c6148c187812101f6049431a81110ec2427c40887050d3a035c30284650c8a17a4472412588d609a485640fb822a04b403a812b113a04c441180a900ee042c08688cd059604bc4318121005a00bc45488d70ab618d435982690ec2427c408907301f61a7c0928202822b04b403a812b113a01dc08688cd059604bc431807d02420c2428e8114815304340968075119a01dc095889d059604bc431807d02420c2428e80a9022b191c14186910b9e14dc37182030d5e080431a846b04d2440c84f40a9825a01d4466812f10c604c441180a9005a00ac01388a90d9a1cbc08a82a3054222bc09d88b902822a5a08ac12f025a01d4431810d0262208c054802d115200bc46b855b0c6a09a435988cd02562274165812105f2427c392907301f60454092c65b20ad04560968075119a04ac44e82cb025e218c03b830f02420c041018b9d0cda13942e481151fb2028c12988be81f704bc096807510c622a446b855b0c6a09a423583090a3a1a442e7863c8153043407d812d00ea2334095889d059604c4411807d0a460c3c09080810df202a409286350c8a04442318b97117228bc15082f8824b04b40988075104603ec04086f9021a2334095889d059604bc431807d061e048418086b304d2115c17c80a3014e0a8c15088bf115e22e41298585023f07a429640a9825a04c403a882301f6020437888110df22334095889d059604bc43180770c0a047c31a8457014e02a408388bf11ce1a743138202823f04340968075119a04ac44e82cb00fa0484088811f05f20a8c15088af1172161408486170a59047e0968075119a01dc03e812b0d6a1abc51786bb0406196c2bc852c822304bc096807510c6097413088bf11721384084410d81f604b403a88cd00ee04ac44e82cb0262208c250810d09f612ec25b830311ca044408f82030cd204940f780810de2067c408917283df04bc09688630262208c017802b004e235c85981af865a2d720cfc10d022204b403a88cd09420a9c358812b113a0b2c097886300fa15a4291830f02421bcc37c90af05f219fc13485cf0c8a)) (q (ReplayFast.packedGroup 6 0x49609386ac823714fc08d412185621d5a08fc0051431045e25f8b48822b14f420e83348227172c1fb4111803a045a086c4e70ee1042e29a89a4820b170481440f58b82201a073c1b90b45039617384f881c7260c57840d988e61dfa06bc4cf0e19034e2e581f48153150419940978b9607ca041c3d10115020616184cb0d2501fe2d7855e80fb12ac28684a880ef06d40b04061849a058202fc5c5048a07c202dc4c50d2100b68248694804f04ac096807d0ad201dc02f802701ce03a4030820300fe00b427d84ff09ae225c02d88a3054e1a0c40585fd025a04c4095881d0b26050c44f405b825604b403b80610406017c01380e901ce01f403f802d092204c440e805b0cb6160c29688950b0a0c440288a7680b70c2428e805a80ff0c2428e86470cea016e33d8690805b04ac096807700c2080c02d805f004e039c09780e910ba11ac098881d0d6601f42b4812100fe0ba4164888d010200b44518683101a1eec1e48595113d00b603e805b0d6601dc02f802701ce03a4095812f025a2174235807f05d201841018081012e1d0c1768131103a15a4090802d0f6617f4054889501a6020c18840d380a20682054c02d0ad204ac09680a8810304ac09683090a3a12c425784ad1146225444c85830bc61a4203fc12b025a01dc02d805f004e039c09780e910ba11ac098881d0d6601f42b4807f0fb6020418882a3038a025c28184b1095e228c44a80a98afa16a444f4097901e15a40958121025a142c341802d1145020609681310256207409080810a160f0c1e488950b02227a040c12b025a025a03fc05b00ee017c01380e7025604bc09680e910ba09a4098881d0d6601f40908081062201fc04bc4b1095e228c2c3889480ff01dc096812b00be009c074812100b61acc0738131103a04bc42e826901020c44235807d0ad201fc45180838afe044c44f408185460714409407f80b601dc02f802701ce04ac097812d01d22174134846b02622074359807d0ad204841538683102620340e681c50f76227c18883c30b022252030c05b00ee017c01380e7025604bc09680e910ba09a42358131103a1acc03e85690242193c26c82cd00c2228c25882a70d06203440787bb10260f0c1e481c5112a227c2c0831080c3009c166805f09b2193c02d807701ce04ac097812d01d221741348131103a1acc03e812100c212bc44a857d0b0e227c18881cd054641a2030c07d00ee017c01380e701d200b416684d90c9e016c095812f025a217423586b302421d9c4088676805b04b4098812b103a0f0c1e488950afa227a013c05b0d66017c03b807d026204ac090812d0fe211ac13480610a6e2e5c01380e5096620ac371820309b2033402f812b025a01dc03e80610a6e2e5c01380e50dc6080c26c8131105612cc2e7805b0fe211ac3598121005a0f0c3dd87f3012d00b602f8077004e0394095812d00fa018429b8b970dc6080c26c8131105612cc02d87f104d211ac3598569124600b403f858106220ab4026835a80ff04ac098882b024224b41e4808280eb41b4381402d82562484098882b08d61acc016807511e9009e03e8061172e01dc02f87f1026204b440f807f005e00ac01388c3010212bc256848b118a42cc0d788c88103017c03b812b025a2244098881f0fe201f40308537172e1b8c10182d509b6173c02d826908d61acc090808101521fcc3fa87bb10260f0c1e488c5119e16042be82ae815311ac04bc60705b502060968131103e01dc02f87f100fe00bc461802d114e07342ac88ce80ff04ac096807700fa018429b8b970dc6080c02f889109b604c440f85cf00b61fc4134846b0d6615a4090807f0102233c04b82f1038a22ac2c0857f118a1c5c0c94097825a04843f88131103e04ac44884db0102233c16a80a90786025c36788c4810307341e480a880ff01dc03e8061172e017c245848701c22e4a030c131025a017c03b806101ca207c3f883090a3a034c25884af095a121c0c988c90d2201fc01680d9114d01fe03e807700be0184072812d0262207c03f88cf0792073402d87f104d211ac2b480810206035c09c870681b304b44628131103e00bc0158027118642cc82b832d0b8e2d42040c131025a207c1e481cd01021be43ec88c081a704c4096805f00ee0184072881f00fe233c26d805b0fe211ac359807d0ad20484089407f825a017c03b806101ca136c02d87f108d61acc03e812101ea01fc45380d30a1626bc098812d103e1fc4134846b01b200bc2ac88c281a7017c03b806101ca04b4098881f00b61fc413486b300fa04ac1e183bf118a231c2c088ab0b26071410182d501a6025a03fc07d00ee017c07280f5026204b440f84db00b61fc4134846b0d6604ac09080e307860efc46288c70afa064c082864900fd0416072812d0262207c09087f109b603d407183c3118a15f40c98581055e00b40e48569012e1a0c08288090e0a035a07ac12d096212bc0c9857d1189038e01681c9015302a428586dd0101025e098812d103e15a40908503078623142c0857d055e064c409880f0d0501860958131105601dc03e812d00c2436c0e281c1062223fc2c089230786165404b406180be04ac0968891096604c4415805b00ee1fc413486b300fa15a409080610406034c04b83c307920efc491892d124a16042be85970622064c47f82ad0d06) (q (ReplayFast.packedGroup 6 0x1ea2411c22b104521c60fb8fd6816302c4078486f8032040c42fc85f0d91190e1b686430ab921ae00f8227106d219e337865690cb126414587958032040c3ca86c88c6b07dc31a4863801a1b32430c3fd07f61daa42fc6ff0179085e0d2821690bb006442dc4292145215621484d9219d073e4c181ce90a73a9c2dc8ea4909b16e4424484b85160792424c63f0bfd211e1ff8685801a1a12421d0b71c710dfe1bf8352907f16e431f8628907b126c1c2483986de292241bc28b21bd20d600d90e0905f0d5433c40818c7e052c2ff80810bf50aee00f8500839f0aec8a1816f22d6057c0a481cf05ba2ccc18c482b8a8a3bba01bd0ed02e2052401b8146901b03c405781e48f531ea41c7880c90530e3c82948239b92089c7264821872245b240fc01b0d091d6629a87589037006c280481980361b4240bc227148520560068cba9027089c86f48118a5e3b1a407c35507f20ca2406c3ad1395202e2978e4890131b4c3a983be900f14bc67a480382c64632400c52f0a6236aa3facaab23111fce1c7845e8fe30e248c447af8a5e1eba3f6c38f22351fae00c86cc8fd30d544f647db803e1d7a3ecc4c50945196e32d81e485070a0c19547cf892e1f3a3e8c4970da21f3e3d0878f140d1f0e29087bb888e1ee61dc835281b30ab429880d88f670ffc3af40b783ee03cc1f080a101a202da3d8c1ff1f391ebe2988f9c8f5b14bc7c645f38be6199a3d5c01f218d1e9e16186668f230e3c3c847a381b20ab23cec0f1016607923cac71101e11e461b589ed0f0a1e061aa90b88eff27b4009836f184d1dc67f18bd88edb0dac4f6878506aa257a3b0c10320c51d7e368875d8f421de4284475b8a623e3a3acc5311d911d5e07e80a08eab0064368474787321d1221bc36d086e0d423a2c19d13211d0e24b8fde8e830e3c37a473b87621ce62f58b8c8e6b14c470a472b884e0e82393c5311e2d1c9629590d88e430ec41c3471f8f8e0d041c345fd8a6617f238ec3b10ded1c6e1d889ea8b0314c42c047098a5e1c2236ac5350da91c5e29a85311c711c36297870c86870d0c3e347098a6a1c22386c5311e491c262988ede8e0f14bc29a8ed08d3f14bc34f47058a5e37120a0c3ff02811c0e29785311c451c062978e128df714bc73e46f98a5e14c47d846f5892e40d4379c3ff23151bc62a38e9e8dc7003c0068cb88dbb1ba439746d981e603b236ac5311da51b3e2988e7e8d7b14bc68346bb8a5e14c47ac46b58a62371a357c19d21491ab629885331ef11a8629785311d191a7e2988fbc8d3b0e640ce80588d3718c402b468d87fe2bea342c399218d19fe1a3833f160d19f60ec80828cf701042c780468cf30e6485946778a5e333233ac163050d19ce10f88768cd31bb4035465b81e21c4c3a8464f801e1b32325c35917fd192600e863d8d9a0d7a31cc5471d3118de2a38ea08c6b19bc26e463182c6185e03880448c0f00740118d5e807b0fe401e45fd8a6214bc7bf45f5803a1b322f8c22703c917be21385ed8042428a2f5c01d0da104e61ff81388bd30ffc86345e582f616522f1c1f70279174600b835921ed0cf61ff833c8b630d540b187d28b531a5c0734597800e109c8514595849a057a2c9c7531001161e010842705d9160e1ac83ff06b516062998f7086b70d6c194457f87fe15f624b81388af3125c4c64571884e27aa2afd17d0ee5155e2148b2e8aa3090c25543e3892e1e741f1454b848621da28dc4e9226d144e397845f8eee1e34862918881b30f6c0bd815d02be036422f450b8eee400c284d0f10651141e22183508a0710841564501871e438227fc21d057a026a27ec27508ea40ea27dc0f301dd13e60dc806089cb125c81b44e395f600241ac8b0289c319c432b44dd827e136e2bb87b90e5513667fd83e4897b1a8c57a44bb86b200e225cc5471b2912ce2a38d4e896343740f144af85ae0c62256c16114720572255c17b02bd12a6295843108ee0fca11bc2371402057a252c1bd02c20b842d144a18d461992235c3b70b62167a231c12f025a02620f7c7790eea1d4c3df81e103de177222fc34b21a5115e218836d06a110e609e91810e59101e262868c87931a5c315432d83fe0cb21e3c6d30ea60d721e1c49713da0f9c1aa8b02865b003c872838f0ef20cb437d43bf83fe0d721cdc24d02be1544316432d8ea60cb21b5c49707090d7e397875106bb0cb409e435b8eea400457d433d83fe003c1f283ab0f2e3fcc7ed813f0ae245b2196c1632246078218bc24303e10c562a7862c86231e843bc83e5067a0ca2181c1b913710be61b5834e85ef07fc6c942f586da10e41a842f38ea62a52178c6710516195a176c6d10f421f1a175c497070d0ba62a28d9485cf07fc88842db86da152c29084eb0b350b5621a83f285a70a7404b42cd8a8635aa165c5451ab10b262608520839307241a942c79fe61d247f842af86aa03ea101c20303c10ab61b78350855311041f942a7892e3faa152c78f07090a8e00f86d0854307fc39a428d8a8e35a2144c49521ca0e3c141d0ff0ee509a686e8ff08407087c3164201884207be10f86330c5907360f28659043e1a5c31841c98b3218c20e2c4a5004d07060ff81af8516126480241a1a07611fc23a834c833f0264821809e83271ee43b941438da21e8458d41418042109c82c41398f3a0f9a093c1290d35) (ReplayFast.packedGroup 6 0x42ca083c49705161f3c38a8753101a1b42059c0b104b606bc0838009063e02cc1908123064216e429884970f8e0f9c21083f9055a212410d8c1882471e6c804849702450c86298849712450c7e12d80b1020e125c30286f30f3640240538122840714d42978ee2824700240068387075a0f6c5e140a78de61e843a9828b0be2029a059c00d1a2e003424b828b01660c841b5878b0e221d3c80080f111b60792059c0b3011e089c6674107835e125c3f481070a6216e418f83f91092243c0fb881704363aa2083c0a3020e048c1fc8f2d1dce007c40b853505da07dc10b809d013e10840a48279055a06fe81d851701fd06be24b800f037e06bc29885b90c7e0c7c1fc8849121e07dc40b83c91856004c454820305d90f26156836f0842158c40187c6863f14c41e4857d003e004c7f18c2a837f003c3f441af801e041c1fe83fb02462e8c5d08f2d003e089c409881705da1b34142828103f21084211872f0e6e0ab46358167141e055c0df876b054d048e24b828b10261e747f18c26820f125c1f3857d0f361e8400f870f0ea6242c79640b184b6125c30289150c2e05340588009121a0a2c05387590caa1d7a053c49705160ffc37986f5170202cc0d790630f2e0c7c35885d3011e048c08380a708da1ed458e40b18c2e125c4738759016216e449083f91092243c10d8ecc92430f242be80131219239e24b83ff0de615f43cd87a100261c3c3a9890b1219185e24b86170012248429888e712470f241fc890e91cf14c44738ecc924300343af83ff0de61e843a9892103ca0a2c67d4921844e2484788475f801a33da30bc4970ebe185c1ff86f30afa1e6c3d0801f0e1e1d4c4858f10921f14c4487491584b6125c007891512462294058420388421d441014923801e0ffc0e0857d0032365a058cfa505161e74627817b02be087c04781e50ea21c4c05886cc922b003c48a86170ebf14c42dc84970ebe0fe442481f7102e3c44487c28b121d1d7e1e4875e922b003c1ff81c10ebf15f400f8f108c2f3e944358f0c84b7096c48a86171246414429a85310f461b5460783ff0012004c3af49238c2e414429a86d507fe1c1c74f801f0f871a1465c4727a1a21f0a30bc6171012414437c85310f4631646ce87471a01185e8288531001e185c1ff875d0ea61d541508d628c2f1c9c00f86f9001e3404431819d07321b143978a0f1fca42cc3738c5902c60d5430b8056922b096c2e089150a6a1d6c761800f1b1a00643aa86c90f421f943a78200922b414412d420187fe07fc2ee83e504020782488c66f0f3d1d8600c8d9084b718143b089150a6a14c42978f93170a2e2476b8fb91f6a003c0ff83ff12221cbc3a8813f027a0a840f0819b0332096c3da8225213d24563b08f93122a1c8c7dc491b830a423248ac3ff12221d4448a8f1b037221dc876821f152a3b5a48ac2270542078476b81f7211a052c0c281a71b4231746828fb50012207a488d00307ca108415688a918b91d8624c828b0ec214d429889151222246a3b0c28b09321d8432ac923079318fc2dc828b09322c6c0d7879b0f4207dc3fd875312120794337821f07921952491c3f9121d1d861458499124a1d84488c92307fe2442491c28b16361e843a9889e8ec30a2c3b083ff1e2e089c04781e508421d4415688a918b11d861458b1b0ec21e843a981e5044e358a48dc28b12460ffc78b891b1da524961458f8f122a0ffc58d81af0f4207dc3a981e5211a089c0b88f0692470a2c58d87610f421d4c0f282271a9207046b449218516126458d879b0f421c3c3a981e5044e331c48ec80d11c5246e0078812922b3b0c0e08f8e9227040c113865a8ec30a2c24c876092233404006879d18b2232e1ed836f02f6232a487c5b91092237c0fb866f0b27078c2c98656921b3b340718c52816712641458b1b0f421d4c0f280b320c5242e145880c921316e45ac49078d0e1642482c42511fd240e00d8d2491ff003c58348b58b7622d247cc021117123de00988b891eb15147c841cf839e295c01b48f1868a1b42476c5471c8923ae01086d0865b0ffc19648e98a863d7a473c21b220e314a472c00f0da1238e00686d091c312642f748df8b7218fc2fc48dd8a8a3d1246dc0b3165d236670687951b29235e115842910dd231e46381e491a716bc2c448d189323e4a467ce770afa3e42466c5451c5520d61c888349197057459b80449007200c3cb48c9872201622b0c5af0ac1231e309865888bf0e2422f48c58a8a3efa461d08b1f8123064548750917f09b412848bb8012305a26cc42907fe136482e48b9885208ac36490a30dfe1d3c05e80e9219d22de00c88929013003c1ff88090eb922d6343860091670e4468746038206180a458c5451f6522be1c88ccc91570e248704817803e205a454c00913a1229e08180f091471b34450c751113f19cc0f2489d8722438244dc01f0032359a43ec3ff10f9204e00f88128f3b004c87386c921461c3c3a7879c90fb21f4803489987fe1d7244bc3910645224e24a88918da2428c3c789fa8ed70e2c3b5450987fe1422217d011085d07061ff81c08fd31fa41ff8b030de50716180851d06120a7c0e2488f834e052a446c4971e3522261aa915c910b0e4464a488191fa052a43ec495075a424243dc5451f6d21e62a28f1690eb0a2c439d0cf003243723d4c7790f1e)))) (q (q (ReplayFast.packedGroup 6 0x6be3ec866682830d543f84107834e2e7a05bc0190d921d3c37f83f9020602da074c18506de158a059c3b10ae1029e2a18ed4806f029c004800d006e02cc2138bb90e362ea2053c0a7006e161c47c80e91f6e14c42c388f90042109c851849921163eea074c141006d029e0538037035e03a4058810681d3161c21380e91b4106be4708036820f02cc01b80a70282161c010842718b236741ac85eb10ca1dec7dc8349075a1a8c07340e98ce621ba059c303014f00dc2a380a7020e003400481af0a6a03a405941cf8a8630a20d7c00f024b150c7534107814e00dc2c3854711f23c62053c037014e151c004800f001a02cc2988cb101d304940d740b38a8e0024007800d19622ec429a8185028e069c6648ccf0e823332053c8a5014d02be0fb80d10139029e01b81410b0e151c78b403781460f7c01b80a7015e00340078009016602e456d8bae8173036407440b3815e00240078001014e00dc05c80b30a620c0c10140b3885208ac0598103017a1bf43cc83e50f8e0ffc7c740b99d96038c62840af817210a4115808f10de029c057803701460f7c0838531211603a447b8bdc820f029c05780b9085208ac43787a311ee2f644048adb179103a61ed82ad06de05ec277856308e6114205bc795021e02dc0f140b9806e028c05381df015e056c1ef80b90a62422c074807d020e040c4328fbb18da125c0438d19136e01cc41941079b3e041c6da40e9855a12ac210821f039d02e601b80af017203a43aa878f0eba0ffc7db849705da3454210839106fd03a66cf857f1b6102e605380370032004c6d88bdb1012038c6ac40af814e02bc214822b10de02e4214822b011e14c48458d96817310a4115886f0166004c1768d8c8167364c26c8bd101c6353a057c037014602bc7d185311f22125c8458fa705162362057c037015e0ffc46740af80323652053c037015e02cc00680b90012003c0068531211603a4214822b011e029a074ccbf043603a205cc0b919f102ce0578037016614c484581fb085208ac047886f0a8a35b20fdc531211607ec797849905161e546b541fb8a62422c00f81fb10260a2c7748fbb0da21e3c3a18b9f04b7069c7e441fb83f6089c00f816710d63eec24b86d10d861e3c399874302ae0e1c7e481ad075a1ae20fdc01f10d631b47dd82ad08420bb20fccfd5141d073e047886f1b6903b63a9884a816702bc05980b9885208ac04785450a62422c78840b3815e14c401b8f0f003e02cc7c883f90da2205c409878f03ee0a2c3a18fa7116a3e7a057c037015e02e4000800d001e00241ff80ed085208ac1f287990f421bf43a980bd03c2040c0fb85451a9214d40a48125830a2ec2076ccbf1a061bcc3d0875301d207dc0f0822719a103a629a8149030a2f0205cc0ed015e0ffc0ef8037014609541ef81cf085208ac42a83e50fee1e643cb87a10dfa3f6c3a9832903c20f040fd88b906aa028c0098351069e049427780b908a203a428b846f094626fa0e7c3ff039e007c00c8d6a839f15f468188e30eb903b605783ff03be00dc051825501da003400083df0146114c18d8cf9085208ac42a83e5137a1e6437e80bd01d2270c260841f0a1e128a076c0af07fe00dc0598429045621bc0e78d6081673c3c00f88ce815f00dc05780b3001a34542a28cce816703b405988b91e563edc77286d10a6a205c3c781f70e86223c7e341cf803e22e2076c00f01da10a405982ed10f102ce00f80b31e2d03b60078f2b1f6e007c3e840af806e3e8c2a28f0c814f330429a883918da15146154037806e41c40534037815e029c2e0825b039e0034007800903f241243d180370e822ef201bca4f182a03b401b41f982ca07e2101ca45006e30320e7c0af014e096c0e7820300261f42101c5c120921e8c101874110122b0c60942038f2231920fcc1f90e823b240718c4e83f33b1c0718c4c839f029c12d8165039e0e3c3a082a70032364a0e7cf9d07fe1d842be40af814e02bc058c53120a102be05780a704b602c4004800f001a414429a852f01da1d0465e40ed8a6a3f8c60a40b1815e003c12d80b10a6a14bc3ac87411d8d02c682880a6815f029c12d80a3015e14c407680b107860fe446f86870f22226a058c0a304b6029c05780b101d906be10d814881db18fc29885c103be0bb42be842107f241e431688490d4a09ac12740b1803e00646b040af814e096c05880af0fd202cc368878f0e861c2482840af892e06bc1ff86f303fe15f43cd87970f4240143cf870f1fe63f6c3db8753050a04f409f916d0bba078413381c3072202bc3de80ec835f02cc3e841658a5e4142059c01f0efd02c6053825b016202cc1ff86f30afa1e5c00f8fdb0656048e1c88cc681671d6482840b1892e02c41ff86f303fe15f43cb9005102e004c7f987b7050a0a045918b27027a04fc2ee826703861d92058cf0d16de2dc400f82271026205c176857d0d8a09fc142828103ee07e421183f90dce02c40d68195032e027c67b80f3119102c636687370afa055c0b282a707162182053c25b016202cc09181af001a002405385310642073a053c0b10166096c0d78009001a048c0538d170e82080c0e7c1cf1981029e12d80b1035e00240068605014e27b41b78bbe835f041c4f687cf06de1b443aa801317b9048e452800f020e202468b8391119631ac00982ed21de) (ReplayFast.packedGroup 6 0x7c40fb89288157145428e84a7001a01ec187830906260c0406680ab15de2c145498af3092a0a92055c12f04ba2a9455a80ab093621fa12ec07b04ba2ddc4a58b9284bb01ec3ca83fb092e2e1a055c07b154a2aa43fc80ab054d033628a851d094e003403d8131025604bc2e583f70e6610841fc894314522e1c5778aa502061e543aa886f10d220b4249848b0ef2097419284690199250e28a851d094e1ccc1fc800d00f604ac0978943128e2a4c24d893910fe02947f54947801a251a4a5c49b0f29250e006807b12862ad24a3c07b12870064863490fa09206aa47dc5e7121a29c44a18ae716ba2d3c24d890e9117125442d4827826204ac09688fb1116013c41349438016250a4a2c98114cd250e4c08b08928307dc8bf87848bcf09fc2f38026927f00640819118927b1d543c7492f875a2632036c06d0d89243628a83090a3a0c0414f84a7004d198e18483130cc523fe1fc8282854b1d54152407b87d6297c1f58a8f121a24dc23181f707d601ec563893d125e0fac00888fe927b0fac098812f127a004451b80410086058c1aa8038927b0fac497c92f218d01ee486893707d601ec4228acf157215f4565490d87d604c4097800d000a002c486493787f2255a499c67110a124364868ac6925f0e44565492d8016065c7e9492980163f4a03dc3eb026204bc008801d146e01ec56448ff934223fa486ca37134201ec4868abe921f0fac5738a9f0f2a2b1a425c1a71095242e11381ff087122b61f585230a2a14cc58c9051201e114242cc5c9053a07d226fcb3b00690fae26f83eb133e2164592890b12592166097812b07d6031c42c85150a3a128c499802689bf0fac497890b07d70fac28a851d094604ac097892887d70fac5a0812b025e2b944568b1f01922a74210890f10b22d1424b87c70f3640240dc84df126b0eb4175490f825e04ac1f588ad163e031c126890e915b0fac0a688ac9267079c231422f86ea08ba456c8ad12d124c600286cc925f267c59a492d8a8a2dca495c00f027924a606483eb10b21114487c90f167d249e1c490b292430c2418981b916be403c0ca857b0355179e28a851d094d0fae2f38921025604b409783eb013524862f381df06120c04013829f0b8e0c3c184852d20e214d410e846287d70fac0644845825a04bc20a809a8e33001c0b38fd689770ffc25d41c5a0a20712360c543171d179e2f38339108a04ac09780c7049a145428e84a3004e09fc097812b01921084063821f0bce1b042a387191ff921162918515025604bc88745e78bce04b4097809b08c60fe40fb812b025e031c064821f084221122fbc36520bd179e5b4812d025e2484493809b08c617dc2f3852c924f148c28e841f12ad2486493892103be148c187812d061204bc231809b083a191410e854106ca26920e2c5150389249e0ef88ac924b0d9407d46c1825604bc06380c9049a112c360492384864482485c12b025e242a490c12b025e112c0644915884e10ac5c7490f8a862d2a486c5471591242e12280c69213171c824471996522cb424b8ae089bf04c4095871909bd23de187830906260c0447b48ff8036006455f48f9801e04c409790b300060d547f99157009107e600a81f88943170425048f79552264453e48e78436118a470c48304fe009a46fc5c503e1236e2df90fc91b30e44141447d88fa09c2468c68f0d2a12742658732919f06d40ae81db0b3d174e3478adf0ba61a4a464c59d07721aaa23dc47508f60fca18bc5c5062d05c60b8908c812314d404848b988de132c29048b585be032c08c48a9857e1a4244dc2930ff9223643c8e6f11a23e2a43cc8611f36126c7384861892e125473c484b8a76051a424d07d049d159616b825687bb1464045420f8aca07761ee81dc82fb068c0be8146823716fc107811a90730b7c45f480d80361b323dec0db0131174e20785d284df09bc3de44af84d612ba343c687172e199c27584c10945200e11a820503e1091e0de824683af036c0eb47f782e21652074c535055a03a430c852c8a1f14c420b85d30b7a0fcc42684e70a1e11523f8c099013a133407f47e98b7e07ca3ecc5cb07e60f0c598820d013a060c30b87bd88ea27e23dac4c109d614823cfc22714390216042818706ee01223cecd3f1b32126c6d441b3837606ca3c8c7910f3a125c24c8f748f3b3df424d8f6c8f2339b473284951cc51dfe4e0859c8ed71dac71e8e35092a38ca3b5d0670936126476747659422109c76547619e2a3bec1cc8cc88ebf14ac0f947598eb23c8c723849b1e251d663ac8499092a39123acc88d1c9d1cce2e583f48e4f14ec2c5471b888a0914067471581a6406404b46a58852402c05e46559c6e19c471c46178b9607c2269c4d301fd17fe160819483bb077404545f1852e0a74355411b823607ca2e9c5bd07e9074e16e81d3063115fe29785af0b1a162416184cb0d2115c629990508a53130423784e70a4111ce23983348a1f28842ff44d987220e12239c3370a520fd2236c3ff11fd108e0b1843887530cd4199846f07510ff61b491010ab90fee24c879480db40bc03643c98a621b6a1e1c18516610dfe0fb9004864310dc39341218d62048218fc53112110a0629888de8253170c18b407f8a5e01fa066c1290199099e2a28eca8407151467c40af817602bc0f041fb835a19320d9c1b30631)) (q (ReplayFast.packedGroup 6 0xb6016865d00b5062e18382bf0586052c0c5457b8e9e40043c181e307ce175c32b456f8b5e166a2b6d0d108ae04c421d87b88ac300240068bae8aaf14bc2b044f189e2166a2aace151baa07fc6fa45299bf2376c0ff8e268a4f13bc27885a28a4b378c6f684251bcd148e2a38f9886db0db40984521876e04c228ec00f139a04fa28dc8b50239145600790e4895f0dbc07d449f9e6e0e447a544939cfe3a1c24a8e948633105418c448b81b6026416087f088e74274221824f08a111c6126844b06a60d440b0815f0ab61664317446981b603220b9c17302ee04ba1b8c3cb06e20cca231c4ef06660f2c189445187e6146c1fb444f8b7a104c18c444d86de01121f7c30504e61fc21f5c46f08990f4627b83d1023a0bfc04543e39c8a0ea62a28e80873739042a28e6a86fb3b6c2a28ea086e73efc2a28f1c864b0ec44e7431986320fca190c1f503e20b64159812e823714ac7e884430219009e013811a8633009c23941b3804e06ca189c02707510c3e01388b883a7009c0e94309804e14a2180c027095d0b6e01383208593009c16d42b5804e11c2152c02706e5097601382b4849f009c2d3422f804e15ba0e2c027093d063e01385248263009c290412f804e0c62096c3ff050504ae1ff9036821f009c26085210f6a13a4314854f06990436013835309d20f341f984a905910336222839a816f00242c140ad848a4102052c6dd023d01ee29e872280d31b443c78720809b170c296402f8b8e40fa015c4211631009e017884500d201ec0668b731602009c5d2802b171e1264026407b805e009c066802b00f602942a18b75015a1b443d088450aae2da2056c02f045e02b2052c0cd0ad901ae1d88382804f00bc422802707f20334034852307d6145422a802b00f604ac28e812f094601ac5b98b6915d62d8c21483e3092e220c052894880d701a403d8915004200ac364900107ca1b02013c0cd00d2148c1f5851508aa149c035802704fe043408785c90cc20eec05b85a303722cd205bc07b019a01a40158b73167e2da45758aa3016e2152086c5c707dd01ae28a806b005d0336066802f06120c040868027115a0a7a086c069005e0fac58c810d0bed0336034851507d6148c0968451019904b62e5810fa07e00ba075c5c5207d01a603480eb2025042e24a838481d714cc017406980d200ba066cb19005d02b603d802100262912055d039017901ae28e88450945012e2208b18805700bc015804b001600141178a3c809700ac0178a67000e08bc518402b805e14cc4228981009600ac08a81c50a460c3c54486450a8a042c535402b805e2114025807b06ca00ac531810314b5012e0568981005e21140358005148e290403d83eb0a461454187830104a6114452984290456012a035c02f130201a642285330389012e098812d117a012c420402b86020c3c184831314fa01ec1f585230a2a113c53a8427026601ec1f5830f026204ac180812f106221b40158a31128a260c536824f14d6089c48c40638b5e162a029c6f7225e21ba028c5370db500be28e8527074600ba027c5cb082e0844300404d8bde01ea017c04d005e0644013402f805e2b9c03d804d153e04c4081812b009e20b4538812d112a012c3aa878f169e120c1c08063031e2402027c07b005e02ac0268a9f15ce040c00c8b4f14e21454098812b0a3a0e4c5aa81a71612002c36186ed00a2013c034806b035a0eb41be88330946167c2e3857b0a59014603d80190d921c44029404d805e29c4026802f00f62a7c0818ae6805f01ec1f5830f02560c04017800f001a00240878a7714ce28c4536898314d6093c1138091034e29fc52d838f122e040c531402f805e298c03d802f152600640288aee809b01344134053820603ac470893e805f033412e802f00a30e44028402f8156033412e802f00f6148c096851d025e2dfc5528103009a209c028839916f6069c5878fd303ee07fc0508b4105a6107a028c937218d0136098812b025a014444a804d10590146098812b025a014c028881c805f01ec0178aa502060c941528b9f104e2dec0ce8b0e864b239c0cb85bb00f604b41848313025e06ac5878fd303ee028420b8b770d0e00dc14e8b40805f0e4401781970cc6239c807807b0a2a1474251802704fe0a741928037092e1e5454e4325962223dc47c8a46805f0e442dd88630e5e238c3bc878f025a04bc1528b9f218e42cc1fc80a103ee00bc5898743224e2c42017c35500f604c4095812f1fa604f40ce8163155a01240818a4b10d200bc41642a58a6e241a12ec25d019a01ec0558a7714b61b443ca878f0ef2125c53d85c720920a9212ec0cd015609fc12e8a5b064a009c28a851d0946171c184831314ee29ac23181ad121e0652231c5c700f6151438e86f7151229d41d68441204e1a8c1a685550c510c96535854515862a2212ec27f004e1b443bc878f0a2a147425185c704ba29dc8a882a5a24e29fa12ec27f004e1b443c785150a3a128c2418a77070e0eb449040cd80f60064009801f026204bc54c8a35154a260c54b80410086058c1aa8a5b072246243bc84630da6178a055c90d0bce23ec05580cd00f62a2c53b849b021e1e5452d410f801e2512066ca63015724342f388fb0a2a1474253800d00f602ac1c88aef154a0064081825d021e172c1fb8053084221bc4c0821f161e) (q (ReplayFast.packedGroup 6 0x14ac34f86bb04623f3c097469f8e1217f4007864f0e5e04f40fb86f910021a7c37c88010e1217f400786a1092e238401b89750f1e1c0c1fc8a69013a036c4d449af8df217f41c884bf135e1eba25fc6f910021c2425f85fc935f1be42fe839110021c2400789af0d3f1a7c08d89b1a2361c0a4d7c6f90bfa0e440b1815d035a057c10f88010e12003c35088e10f0e1e143c786031fb61b44381832700220d5455889a891c3125c1c088e1075a1dd41a9900122dd193e37c87090bfa003c29587770f1a45b41fc864f0f5e238424183f50d3e125c350464f90020074384864f0bf926ae04e9139013126a6298852f18c9269e29789a58a62343a4d0c24100ed267e2958995801e264e36286d12012261e3bc9126930b10a41d0482d905a07c2139c26d04e6185a4c1c3d7011126061cc819d014a2db2304c52f0c1105ce0b9815c92ff14fc57f4811832a063c0f947a58a6a204214bc297100604ba190c24300ef01dc2958321166607c20e4c1c902c108ce2e481f50cd607cc15f826b025d0816480812f040a08cc3d2497b86aa0eb41a64187830e04ba2c9c28b0ce2126c2c94973800e002c5d9496992d2258e00f896292d325a468f8015178925a600d801912d1209600f801b1a4d0466412811909ee0d4a4b8c27915c525be4b68f5709363d224b6c49709323d424b5c0110c791a9600c86a492d300445f149638032004c5e54423843e108a4b0c22b10dd1a9608186a492bf10844f5495d8a8a3ce24acc29d035f14ac0d749578a9e03d24aac5451d7d253610f8a4291f7067449448ef8032290a3ddc38909c906be3dd86a3035e1172105c20b013d237e295817b095626e416e81b10cf6036c06e8253025e08247e74869871e439419383f906aa23ba416c8e703e90f6629a820d06d322b459888df06d2052a1bdc63f0a62088c2b183d906f516b620a905e842b08542d6402d898a00b2087c52b021d119e233894c88cb002c47d407588ca01d2411c00d105919a6002866883170c140c5476581461d92233c0a310450ac62338a2a822f0ac408b461d8b9218722d3c52f0b4d213620e88688bf714c42fd477f801e0ca2321c1b10efd17fe14885fe8bf314c432145998a6221321b4c26d0b310b261b482c88bc318fc2dc85310bf20afc42645918a5a17842c444678a82159c233859081970904065495382c62db24a8c5431e05253e0ce8a0e8a4b0e4c278c4951fd5022e0458042897f003c59542b589de13c2045c13108ea022c04481d905690c2e2a38cf4822f045c25f830a885714942158f0f084e3c82215c42908563c224a6cdb9045237223b3c1c5217510be2178766896f359469a8d5d1a3e00dc6af40c3896e030a477c28111de0b3a486c4410699220e0ff819d1fe2002c4c3404986ea43a448d8185009104a609482431219115627384550a2e129a27ec6d10ef61e3c4418310856f092411c812e841713f41f94207840e082c09740a184221fa420b80e10142131c15b49478eee400c28440958b860fda024c095009125160068c8a8cff0ffc33f86d10621250e1c8812c9263005c49849378b920a740f9492181b6010a227c53d089d24660038a5c84c31b947ed8059065603cc4e340d5833a0e4c08f407584c2101403a80d48d231a4434985e122c1245e2e58241121a07c248ac535201d244689a820d04ba1e92487c617121b034c473c2b305b201dc47349078a660c62480c209113523fe29a825c91f70e640ce8967065510361fb83f50876103409848f9871e458c1c248f78a82083412e81f091cf2ccc09748e1864e269c1c048db843e21ba231c53308c522f61ea8312882714f4209833486930d64004801706920e1c210848306520fe41f840c781b6031a290c1ff14850ee61dc8520917300243d944cd899a107a45ac211168522b6106907a912b2b6c2b0c00f0ac11c7e24b878d20061c7a442c51f20d521fe0bd887e8d4b08ac3524669802201cc33486c2819f040421080ce91070d241f08386900b1104340c3f70c1f0fcc1a983cd09d2130423b81308187030c340430185660c02237c53306e30ab4874880507b611bc26484ef06e204c2236c3ff001e11b40ff83290eba1dd43a987bf03c2183c2ee40af8dfe1d3c05745fb8c7e16e442684cb0bf5097616b814b029209b412e487f82ba0dd412f804507ae2aea3fac3910fe921b629d814b0b2207dc488446396323fb41b2846285ab102c16a48698b7e14f430087e910ab027c15c84d2847b09ac12882fb043907b611e829703d9211610b8149029607540974449869e0d4c1b184490261210603980309067036c1fb846909da146a418c72f125513fe27f809c905b0e64413c19d09b920761c788848b37167c172859a8f6b44942ef47938a5e344238dc48305051bde1f9848311fd1b76183830d04391b6e1cc819d16ad1b0676281ff1f2d033629580cc8d5706c4097468b8d16385c2218f908d1711042228e048be744ec04d44fd89fa026a086c52b021a0fda0f3c52b03ce17ca343c0050d91198e062871a816b02d436441db83b609b4097465d8d4616721dec3bd0f25187614c866d05c207d2172c2e50d55179e2a38e728bc708a4521427b8a663ffc5be827b15ae2c622d3c68b11a5166616b825c804f009c46d45838b7a105c1f9448189da047213ec48104fa191202dc61d15ad) (ReplayFast.packedGroup 6 0x5c62e585c71caa3a0c2a28e450c8e01f458a84c1100a3a041f68bfd112a05c469e801109010fb632383ed00f920162e1880482e305c422089711d0105c60fb83f30b7a39fc0ff81711c6525c644a8443137a37021f6c2ad0f460fb482744818a8639bc323807d08ae12042a18e6f0c8e2c5426384c1013512062a18e6f0a8a391403e89712076091c240894d0f1127061fc89bf89060fc24dec9bd0d9a1cbc2a28e45194a2b6c14389531c6526f600c8d3c9377150c7374181842606024d8c5cf0e2d26be006867885f304c41dc82f893532fcc44a90d491cf239c0f849a79c9e36e414e80ac934b134407f43f188860fc24d0cbbd18820e4462b49879a8a0ec474049678a8e3cf23c0c4950936395a28dc51b01911bde0018fd303ee0982311c4f50c451a4e2e186f68b272f142a38be30a862fbc24a83b1003a0e1c3c5878f0da222545f285330a5a12542dc8bed0af60a2c5ef4333892a0d9419985f709a70e241fc83852066426a206c1ff0b250d9e58c8fed08420eb44e74361892a22541c79147070a10843c2878106a10ac60d382b0858b0b14269432f8cde16220f1c28b03c5068620a840906620d9c19784150876110c198833706c20d2c295840d0262131c0d04409882a0cdc29583f286c7172c340432f88120d8c254832e8987259c20a84c309d2420215fc4c309920fc206bc0d70d260afc5154967882a0fc2049c41506ce24148118331012614ac35b43cb86c20f2c197490586c20cc41e5c3cb1fe913ee27d809e88270d9420948e18b7a458238dc3f9066d10fe0d38a2a87ef171c09881c5087e0fda050c0db014102563b1844507f21c6c04a433b8f1e1de41c1833b064d23463c789868def110437b828e87bb170c18c404381b62ac44798043227607641ee436d879a0db41a841f9800e07e2467c3670229232600680091755226e2a28e029117151462248899b7a006469c46238c462a32426c5451b11068604f81a10135205600680091751204600c801f1a69157e1cc855e856707d415981f0900f003c40a48018a8a369a2afc55f064d1f6e116886e8faf151468a47938f26002c0028c0a8f2732d40038bb48ed3151472047578a8a391a13ac00f001230420d0c27503411c360b3892a8c6b166431a82808d570e3c2bb45539c160ffc70344a38aa60d3a14cc09f01fa128a0f3c5c90532034c04b82e103ce2bd234fceaf1c663b3c01b8dd488f714ac4e4427388f609ca2f8c52b151a17c40fa42738d1a0dbc35582730d1a046c34f85350a660e2c3868545003e32fc681899f19d91c361c58cb11992331463986bd8032267a355c68d0d56151464e89ed19911aae65689ed1a051a36346854704051a7e645854519311a366688543198d09ce66585451a15061e139818688f711ec4dc44cd8a560a44408447b80ee08c411d852b08f607cc0d88291025d11ee03b82310476082435544778a560a740f9866b03ee10063379112871702dc200435781b611da154d0f10efd07460fb809e816f14bc67f852f099a074405b83571a220aa423d43578a8a07461c583570a5e13340db85cf001e02dc66687a300ee08ec11881d112024214097467787fe10a482c41d183a232545de801307160d5c6668077046208ec19087931a261a7c33b888b0d7919de03b823108ae15b481d830b841210443ab41d1899a0e2c1ab80a31342074433b40b786161a3435e88070a5e06dc266838b06ae268464a80b7177a12ac12185430f25133629784cc8e130ffc482468d8d1a1e4c297854319e91a36185812907160d5a185c6770a5e0c2a1c5c52f0715163e1ff87da871710041c58bbd0b1e1c2466689a503fe059c21c82270d191c264d2840103fe18f41c58bbd002231fa327c3ff0c9d1c0e0af81631fad163e1c58bbd000e10021c5c38b0e0633321c5c4010a6633a4007858f102e0e2a381c4010a6633a4007858f071626942e787a3095633d410f802114850e2e4d28703192a173c3d1817b19ea16541c54703999a1a360e884cd8a6633a223bc09d013211dc266458f880207fc0db447b88f61af40e8801f0802003c368878f0ef20ca41aa85451a22151c67a890d0fae0a3a23dc1d1003e1004007858f1a1e1b443d087790d1a142467a41d183a2006c63f41d18b1e343c0e88d0707fe1004007854719ea11ec2c78d0f03a2341c1ff8401001e0d54542877e88f70d44210905883a3151c0e843798a5611ec1bc80468553163c687852b07f20ffc1548d068b1f173c0db440f881e04c20e8cc95023633d2020c047008207442c746bb8a2a0e3c4b346b38036008c63c429385f60c1c14982328d63234415f889a8d43084442646838e7e1a0a34fc12f119e06d40ae81db11911a0e54d83528c9f0f9c3cb888913a518ee0818427017917f6220810c880314d42978cbc8717150c68843578a5e3372177c40106ae0ca2131c4bf07162c743b49073215e17f431d82ef04c61a0c2ef45fd8bba17641558682897f1ac435985d8862313f418e8310836f269c37c85fd07222004384800f036e1c3400d84bf21c21eba25fc6f90bfa0e4425f41b78df217f41c881b7097e1eba0dbc5fd0df226bc1c887090bfa193c3978fe5032e1d4440086f9001e06dc0b08195043e09fc0f286bb134226c20dbc1b700ee1a7c35d41b7836206dc38485fd001e193c397813d03ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c23688cd0a8a39247258859071e0ffc71f916d067a1de430a82f288db41242e488cd0a8a38fc72583bf88da0fb40b183be831b16bc29786610cbe0634168410987220422185c039061638ec7268e6b1d12003c2e38909049e3a3c6e48465803e264a185d0710ed20c2c01c88cd001e0c5c42c85451c8e38fc72585c7049e119c219ca950ea6234218bc5451c910c2e484875683df06e40ac407780ee40aa0acc2d10c461ae209bc4f50775026606d848b0132027489c81948177086c5cf841d026d02be1fc80ae807302ec56d8038817707bc0ac8e33007202ec43f853317fa0c2c73f84631cde0c5c73e90511d0619c42198e550372018469e8dc1084e0eac1fc909507121d1465244338072090c21943179c6605640f7830b1cfe00e443f8bfd000e14cc809852d1caa07fc219821f0c3610e40b1807e8617056403d81ef9d0226ec23181599c6600e4731815903de39f44528e7f06163704126843286170c2c73780bb07fe00e421384e3067a2ff42a88e5486170c2c0b1846483df00e405d81ef02c62e9c73f84651cde05ec5fe84bb03ee07fc18b8e5488cb00e405d83ed0a9639520f7c039001e02ec2ca8dc103de39fc1ff830b1cde0d6c1dfc3550aad0c2e05d8039001e057c4a382430e5e1d441df8e5483df16bc11141599c66056474081ef137600e405d83df06162ff40bd836f156202e20f7c163050e00e20acce811c6639f40ac81ef17fa26ec01c83fd82f60dbc2ab41ef817639fc1ff83fd1cfa3a0400781ef1cde1bec2d789470e5e1f8c7f281970c12162c1c4866f0742182c2ec440f832e18221f6c3ff001e07fc285883082b338cc73e800f02b22ff401c817b081d05667408e7d0a8639bc01c8e33168e003c69e801107da10cc0ac868305a110ce43b803887fb39f401c816307fa10ca21ac55708fa01fa219c55700fe11f40af43fd82c6003c1fe840f17f9081e10387e8881f34f42ab83ed06de007473743fd82c6003c69e801107db155c1aa807f0b5e14dc493859087c70fe4319879e87a310fc42581a70ab223f21bdc5c511ee22b215ec53d01b6107419b88f3013a0af44d242ef83fe234a01cce4507da118c01c41ed84220272074c20d03da211201cce4500720f8c17780e907d90bbe71982ef07d90c3e1aa8ab085df398c1878e7f05de395405d830f1cfe003c2578dc1003e205c36881f705be1d72187c00f017612bc2c78dc085df173c10886cf0c7e0ab42cc831f07fa111c18742db830a43cc0ee844c855f031c1e889208073398c72280391cfe2ff4004801507da1ecc05d403980720f8c29f872284cb0fe410d8598807302ec13283e317fa398c7228e3302ce0b6c73f83ff03fe12ec46980391cde0abc6e042db9cc638cc722826507c62ff40b3800905de10e40fb83ed0bf60b6a177c63f0b72087c113862d1b82112c1f642df87f21662132c3e31cc62ff47228e5504ca39fc16f83d91c650b7e2e290491cfa0b7c83d80bb07fe0a74741867108ca329216fc16700120054438426587c6395412ec5c5209d094610885988473069c8688acd0e4e081626783a283df0d6438440bb81762b6c10241e18b8603342964131841a097205dce3303c239ec05d848103de229473f81ff0b8604c473789071cc6003c4198dc1004208e4722894d095507be2408bfd1cf6170c05d83f307f212040f08e7b0b8638cc05d81311cde160c4838e7f1cc607fc0f78168847304c41f641e1890239542a5820483a706a40ca417588d2036c3b782df04a20c3433d416986b21dfa05dc20515b638cc73d84810b8602ec4838e628177183c10282431caa39ec2228dc1026239bc01082390c4210f42198435029a10840078175004a05ec4dc81d31cfe07fc4c581e10872070c3a587510dfa1ddc05d82ef04ca05a44ce873c83a714c4111856303a60ddc20785e082eb003c18d860f040a090c72a8e7b088a37040988e6f004210d40ba85211cfd05d61028e7b086604c41bd8175056e105c2f0448182621204737460f840a10d430784ab1caa2ff400386251cfe07fc53784388c4b39ec2de85310c4a0c647314435886a081410f9120886b1c0c7318e7b0a6610d41ee8e8091db170c81f47039c66087c3078e55040a189473f81ff026239bc2558bfd002e003c3814625840a12ac18d81311cde39ec2a18e8108660dec0b1862503ee105c2cc462589562ff400b800f1fad183e73d890f0409143e26384a6886b04c44dd4205826223b47374085886a0fdc10280db0109028605082110a1d0ea62de860f0c490c2e65289811a7909be2e5847282e3172c48341319cf605c472a83a91c8a243c118823b06c610ec22b89710b9e4214868812f0f4604c4137830a92e30f2473f43a99cf605c472a83a904fb11041b1417182e238cc13e8adb1c8909f673d827d02e240b4719427d8b860ea20b8ce7b02e209f4731867586ca16b213ec4411d02110c6e0822b001e1514722827d0a5a16f473f81ff0cea10e213ec4411d02151472285310d9e1e8c0ff827d17f905c673d8171100a3a02469c00702ce089c21c41719cf625c41568bfd03fe2c6473180070ada34f40088171149a37020b8c10d0a5a0afc20883f102e213144698e7c92e339ec73f85bd0d0112062a18e8087db151c737425d8c2e097404b427d8012110c6e080131499011e023827d0ac5) (ReplayFast.packedGroup 6 0x16541ff909b0f2e3f6c8c1835513a5165601c8dc7003e1b1480484d9195513d6363844b01f60eb415683550fea327c65583ed175912ee25d8e951cbe07fc30d8015003e13d460243ed82ce0fb227ac4af1b950a26246800f007205ac12e85950bb613d41ff82890bcd176e007825d0b2a12542e283150a5a176c1c7812d0d6a007c2928caa8bb71714296864f036d16567488e9509760e3c1ff83150f56372a27ac5471ce912361ef80390ed612342dc8e3902560e4464d448da09238dc1c7812b0e2e14b21b6c23501a60db47328e2f091a394421985c308e611046de82ad17f2234c0ff85831cd112362b7843286db00e411a848d01a60db471a84f51d163a142ca8e570bf616e42ed45fba09e176e74381ff0ce2208c65345959d163a1412e8e870ce21fcc3e485950d55136e0ce84db12c90c562e28245089603ec18a901286db123411a80d306da0aec01c85e7071e003c2e185db132515be22085c3097b044c49d8451226e44cc288810f0a590db61b682bb8b86110415d448d891a034a25dc5471cf112362978ba70a5a404c2e18e571c6a3a1c0ff8d3f090b006c30d42bb88a22e0a11ac0d3097617ec15d81651cce170411a84331ca2413c73481ff090a005400f8bf9095e36f2242c71917f20ab42258dbd102e08fe0058ca0846b0a740568dbd003e0a740568859046a08fc42481f711f63282100c7bf04010aee06984bb0bf6003c2e0803902ca0aec83885471ce639d41c783ff025a145424187790eea11743a990010f7e0a7430742bb81a605942e086470072123482890710ade0aec1ff800f0c0a12141c785150ef21dd43a990010f7e08043d58dba857700e40078e8d0576371a246c0d302ca170425e448587fe2bdc6e2801f0c9e1eac00186d1091a12147ed87b70f42098c8c1845b07c912f614e9071097a41ea310c15102aa10e230dc00f0c2f3f5c0a78a428c1f394c1008e748bf738bc01c85fb06d9182e1ff8b471c7117ee2e090491c6e0e3c240c4811085176e04a801f004636fa25dc0d320e212ec7328e351d0e13d4007905112b2395c0ff856f102e370a2b7c44b12ae03ea25dd07101a600e448484bb0ade179c21980390a8e0e3c0078e750bb6394c0ff8095102e36fa2edc5c10d46130a2b7c0d30aa317f480744bb897638ba261c6b1131d12ee4848e3706da0e3c22082ad0d2600245f94477871e003c31a83f90d7642ac233c66f03ee0c7a21ac531201d10ce2a38e6086db151c71840d386da034c726846309750db62a2836d01a50e6e213914a86db118c2a8430ba0be02fc2ab8419218506860d0844309864272172c5cb0342105480d86b7127610ec25341898aae062405f40d387360c2c01c80d305ca38ec7268551001e3a5c24a8e4d0866300c00a836d1d1e14946564433855a0f6c21083ad09e50db60078495002a07e436881970f1e409430442e58616034c1ef8039119a15143ac85431c86393c0078d35112200445fa82ad06de10844e9914a856b15bc35c8353056a0b92179c6b915360b4212ac2ad0842452a072c0db227a2482069c30b01a638ec7268e890aa2003c01c8e971c9a0394747836d1cba09542de8e930ce207fc4118cac84ab00e4239904f04aa119c1798e9286db3a3c2e5852d08ee267a12ac00f11a103967268435209216f42e58e931cba07fc40b80e51b91034e2a28e470616034c25d8e2b007210d4724838f06da095471f847305ea427422185bd04e20ee4725823d057e07fc4cc860b132d0db671584351c92003c01c85cb04de36e4408899285fb067464e40d38a8a391c25d830b1c5617ec7248e4f01a60bf471f836d0b7a392c338821d83fe08721b6c00f0072413c2198e4a85fb17ec7248e4f0c2e07dc1e48e4b0ce208764118c9c81a738ac2fd8e4900720e3c72780d31c7e119c239909d0f12110c2de84f7023a392c1b682fb05fa19c40ff82bf0ba608744cd40d38c2e034c0fb827f0c2618341e48e4b0ce2176c32987fb0fbd17ee82485bd0b96392c71f85fb01ca12ea2fdc1ff001e36e4233905d0ea210e44c5877705c7058c0cb81418aae050430440e5a13a1e2427b82e301c917861c7806a8b2b0674653459184fe163e0cb819481cb1e2407282d08ac7150c7184435a09205642de85cb05ba22fc21a45378b96412227ac5471ce1138e22183a888fb005485944778046007c73b811b1b9111ae2a18e70862f0a7480785c708e612a438a81bb0c3a11ac0e2430b861613d41cd821f00720c5c71d800f08fa3a3c1c790711d260ffc09690e509061de43ba87530f7e11dc54a8e5c88fb39345a38e9308fa154218bc21f007223340078317071e41c42a28e4b07fe04b487284830ef21dd43a987bf08ee2a5471f447788ee40aa18bc8cd0ac6138c18b90490b9215147258e3f0a6e0fb22b1cb47062d14861aa84aa89eb0c2c2908e4d1d12242427a824f0aa3151c73b452186161484271453782c610d2290c52104aa093c3ab45218b9241242a28e47049e079a27ac25503cf403c14e81e70e290c2e18584f51cee151c72644f58616138e2a284bb8a86390a255c163156112064d8908a867b10843b7430b807241c4185833d1c7639347358e93001e0ffc23e8e8f071e43943bc875310b239740ff8a95029e456223ec3ff001e14bc8158e5d08db0fb43ae815111c90cf63b4803920e2)) (q (ReplayFast.packedGroup 6 0x39aa21ec0391a8a261c39c417b801e034c01c817b0a8610f4747417b8a86003c01c89870a2a300c0bd85571a8a0d5400e84fc8a2b005c1ac84fc85770aec02341b1852a05ca023c04703621454730460b93721ae45fd83ad0022263228ac51501a50d8643b8287043e058c21c8b4706c1145601c8d3b0a2a39cc1c781b913722fec3a28ca28a2b00e469d800f0372328c4dc86b907222fec1d68011147d0d860ff8e74836304b41ef80d300720d8473581b10f22232c5fc80071a7213d60088890836334e40d88e5120e2232c7348bf9046707fc1fe41b18c1e172403b829d1b7a22240f9823b03ee32840058fd710b6058c241815d036208ca1fec00712d50d8609683fd01a600e427a88cb037221dc143868301ce16741d6855906a210844e78d471d2230141b08cae89eb0ff427a45138852004c85143fd825a0ff40694481837202621fec00f20e206343d183fd086a202472c8d3717ee0a1c0b18981193d10d601c8e8d1a86445460043fda0e2003c01c860f053a40ac3fe81f707fa0ffc21a84810a26442474744818cee2614009838f134110d6382881d190e067485543fd9d1a350c6008cab06c30e3c3a2418d831a4122023c12d1c5e38c40698039008e38dc1c784811c7a06e44dc8360808f034c82481ef0a5e2d1c1fe889502f60dbc02343fd8c161d7436883fd1a6600445f9435f8b924122096c0d3025a10d47328e3500720d7c7388d3f076206e465389b90c961fd21afc00f08e2370c2a58e570a2a2e9c743835f1a7d10d601c8653086a39b4069812d03c236f471788051cc2152c7288021085a399c2e1852d037214c44dc8d391cd22fe41d8891903fe19c4003898d0fc61ed2312c391165510d609680d30a96201401c842d03c2170c3128655001e197c0108993086a14b232fcdc50c92264a32ac00f1ce636fc4c980191a751896402842d0c4a38da329c12d01a618d682888050c69193e0ff863c8c93008400e8d1a8c6b1a8c0dc80e70b3a11ee23d85b3077510d67398e59036e10d46a0462d86062252312ce310c470e3c18185d117e5183e2e4824111ce25da2fdc6830b39179e24e90bc8bb700644c9446b83fe108e143842310ed10d60ff864886bf07fc0d4c7eb06bd063e0c78194825b11ac09684351cd504b623581a9025a034c2ed80391cee034c0dc8987195a26e43fa83591805176e19985431ce606e44dc8bfb1a760a1c0b18981194511ae0d4812d01a611ac73283330a2b3a140dc82871372058c69f8ca713022ffa289c0191a8911ae06981a9025a00e42358e6d09ea399c1008e690ce20a1c0b18ca10a1f0e4c26d44f58666034a235c0d3035204b401c846b040212ec27a838f10ee1a0c0dc82870fe616740b1872f0f9216945b68573195e19c465544f5801e3a3472c81ff050e058c654813d0722144a25dc5cb121e1a0c246c1b9050e16742a6852c88d7034c0d4833288af08ac47743b5871218221b6c77f13820e1a0d4c1a906da06a4096803912120ed47358e8f1cee003c21ec38f165635121dac12d03520ed421ac5431cc10ed648485c701a600e400783b5037226e42a18d3b17f600444c943b58a8639ca1b6c46b1d1106a609680d3007241c417e8e6506da1e8c7428bff1a7e0a1c0b18981194d06362d79085037206348228179032a06a4097436d9d0e41242e48e5703fe3a241fe8bff06da370c460905c86db16bc82290850a5e42c417a8645025e01fc34481630b1224ac1c4851285fb43442b68411045d071622b905b121e08c48689085038a0a4e149812e825b38ec71a82fd0ac638bc01c812d1c7a034c1b686551c6e0e3c43b81b90d06039c2ce83ad0b4a0ed21b6c0d3025a0cce82481ef83de21da17ec2011c690aee2a18e3a840316f4827412d9c76034c01c84350ac624246998e2f1c6e0e3c3d189a881a700e411a8201025a034c7278e2b06ce390c72782bb0016327215dc49505760fe4874909517ea0e2400b8fea8577426c52c88f10f4108761c483f92129034e096823501a623b4723412d846a38ac720800f0072080472780d3043a125415d8e4b025a0e4464e42bb9c5639042dc90491c920bf423b421d846a38ac72082011c9e034c723842d1c920aec72188a51c9619c4199821d1c7d0cce01c86631b7200842e189948403034c11a8333046a034c2e08e2b0072003c1b690711c960ffc21e8e3f02ca392428a87790eea1d4c8008200887b191c81589a710160e3c40890c686db08d4715800f01a600e472389091c920e3c82885fd1c862cac69a43338ae23902105c5c3082a406c3b183f3041610f42874289833a07e211ac23501a600e41448547097615c41b6833310c239e4729807b1cea07fc24684d3802a1c62199c92508de01ec2698533066600e2269ce5f1b9630141778e9486db14cc1b644bb846a14cc80980d2891b2fec219d0e909a6097a1b6ce3d066638c2144c2350a66034c2a388ed1c6a39c4492846f1b862ffc03d8e8720260bbc72b425586ea2ac211ac23506da034c01c82891c5e39b42468e51114a39a421981ff097636f415088d304aa1d4225dc44b055a34e45fc801b0e3112367368e2f0866171418a90491b7a399c00f8ca10016149212ad00304aa2fe2144c23506da034c01c848d001e0a2445284bb092a13d42a38e75025a16561c88ca289eb00e4007849509ea) (q (ReplayFast.packedGroup 6 0x12bc62a44898036000c372880d0e5e06744a783990cf22db402b8c55090f0d5431842a984ae0aa400d8015104a2f4c25784058a8a367a154c25700061b243728fdb20020aa42848d9d168e123a154c0030dca0aa40ce8489103d0aa6364900100063f6c1549071090d0aa6364900100063f6c15483ff168e21ec2e08404891f366c0ce868509131a747e983f903a303cc0e844878a123ec2202c5690df214b2191c0b720550b16368832284af095c00d8015003e1acc6c68d8f17a234941c8849701b62adc6c9897507f217cc5a385191b2223e41aa80e484af1b443c78257058a33cc26c8f8a858b1b24368878f20020b1467886f30e8633dc200cb4719e90b16368878f09b21b2480086cd0fc61cbc2028f3d058a1002202c0371c0a0f9c29083ff1f1a0f065a38f8e858b1b2480089011f9a0f9c1fc83ff1f1e084404f42578da21e3c366875109060f046798d8f1f160e442488489218e42cc1fc835508c2095c79f82c51f2e1b0415087191fae381c2558c4a858b2d9c5b585cf168e10147ca906d219a1f9a12bc61d0b92053414e885903e619ac22e826b03ee0b1412b871911e6312a1e0c4830d9240040018fdb0d9a1f8c3a8872f092e123c2438b6516c233c42008f3d006e38142908f8d168e3e3c1ff891f05ce460c8b683c108b610ba290c94f16da19e42908c488803172414e81f301f219ac0fb84011f1d15768388d008a93089c4374515833a02944a7450f9d7200dc6e944fb9d7e003465f44f3800a32fa249cf79114a3dea21ec54520a2318a21acc61114a318a1f0c3f907c213ea1fec5431e710e6e37087290e19083e107804486c3005400d8bce864331d401b8c6e85af007c00d8d22858f151464142bb83fe134a15cc01517a10ade163813e84ef006c6ca4249803e37f211fc5451f4508be00d90c6844b07fc47d42218a8a3e620d7c00b1319066e0ff892c820b163c09d40d387221f4a034c905045d011e0d78605020a011c069803910fe14cc11f80690492118c0dc872304ee066c3248221044a0ec415b8495064a263421380070b250ade60282331d2908963248d471a362f1c24a859684432ffc74380070c9d070e0f7903e833705345768ae917f639d443c8dbf1a76001c0ff80130c16290c7e98fd70a9239cc11082250386066c35f42779c7a38d46db8e3106c234ca034c04701a621fc0d781050072092413b82b70a962fdc72f8e531a6e001c00b878100d10ade58c8fed0a9610841d68e5f139e395a13bc54b1c59092602388ed035d08fe06984f9035f041402380d3007221fc03081af047e092401c8e771d2e3a246018495000e10f2124c87f207e07bc2a18e7917f639c469d8e731946001c0088524835f011c0698105007206bc1248e97207e07bc14385bd1d1e058c74986710a1e32b20adc1b902b621dc0bc825305f60b5c0d581948493041412481af00c2011c069887f007240fc0f785bd0a8639e45fd8e751ce6328c00381ff0ce20e4c4134249808e118c124804701a621fc082803904ee08fc15b82950a863a5c6018dc91d12001c21384950bd90ade73b887917f639c469d80070022216c6df8295848221da13bc171008d09c6322827104ee07c211fc5631c7504160828571008d0416030823f008e034c14a86d710fe04140ff82b71a8a0ff460142b783fe0adc2a183fd17f50ade2a18d3a820b04147494295969a092672985431cb908fe0238571035f011c71d84630ac505ee21290a2825b16bc13d41058a8639d2030c463008f034c01c812d07be011c03081050f2239b40bd8e6109f236f421383251a7105ee0bd847111122242082c061008e04b406980391a7206bc73083b109f236f421384f309061a8c0dc845d01ce190c32e8295079e0eec15b84ef020906be2e08e2f08e214b444483211ca205ec31e81ff114a39a20bdc23f1c5d0186023812d01a600e40d7817b001e0ae415d81b900c2192436486d120020924748839b1b890aee096817b001e06bc02380d3007206e403082bb10ed0d86213832486770074196c49513190aee29782d10b5e1ae44dc861f0aba0eb41aa851509fa00845ef42b9835e0ce402380d30b821a8c0dc80e70c8619741e783bb09de13a4082866508ba0ae415b4249871e0cea0bdc1af025a011c1ef80d3007205ec71e876b1a660ec400e8325131a109c44a85e51b6d05ee0d780d3007205ec3118e36835f04b402380d300720aec00781af065a09247398861071e34ec1c2878f0da2006427c8dbe849300e40d7832d01a604b402383df0576003c238854b049220244528360865b034c0968047035e0aec01c832d10c210d45d38e74886b1654095432d801e0f7c01c8471174e152c196880906c3371c2498d4300322242196ce5f10fa396a191c78f09b106be15d812d008e034c01c81af0a960c8c2a58e531ce60d841968e7486c334ec739800f09f236fc00c86d10ef21f2c434432388e200e4124800f1012232c83884348493003c6dd8e590fda34da0d7c0470576003c069854b035e0d8472941af81a6011c2e0812d07be14b435181b910ee06bc321817904920a5409742bb825a011c1ef80391c620aec3b583231c6e0e3c0958e3913621c8a191ce3d174e38e443e800d19350aee0968047007205ec71b838f06460ffc71c89b120a105ee0b28047825a011c15d817b0a86) (ReplayFast.packedGroup 6 0x241c00d86cd0e5e20643bc820303be11cc06d82d51ec217cc1fb8cf107f2105c290916d01863e3c3d683890b6e066c2c642a580361b243a782a10a921084156875b201d046e40b8e048127151c04940a1884211a2049c02b0142003c00582a50236024c66a411b8b8e053414e885904fa046c38a82fb05fe0b7417081950cce06ac2c2831901f90a960a68cd70b8e338c2278415054a080c2f984c301b61a8c0f34069882a01a2107c52d0952171c107852c8237046c8154307860e1b743f842c7858e40aa187c44308d10b1e254820f821a10ec17c40a1805600bc01582e900560b1c00d85c70142061e798899320923d02050c5c7029a0314169829d10b20284480808512122bd41708715030e404c30f862706f2083c1bb876685d30f6c156843105cf080c1dc40858406171c04242c7858e171c0a6847312120ab4210844103ce37d43ed8f4e858f006c79e82d303ee33c447d87ad2055021606d85ab010a11a2101c5c70bcd00ae0158007001e080c1638c3f0a6610f2163c20300560aac2a3853308de414411042ab8016003c67342a988de0dd408a8f968407151c015820305520c2c003800b001e3f8c5da42a9840600ac0038289207e170411f854518a108fe12f823f21d10a26005800f19c5095635185c108ba089633384c50d29080e015800b001e33942318cf081fb151467640b78a8a3dca015c547005501c62a18f4e80b7125c39d40358afa0fe419b8389054d00ae02d8035005601c46c78da3016e11bc5ea40b7851231f2038c02b006a016c038853308de40ac05b80fd19b62eec26981ff20e2342207ec01b033a03f41c9851518663f4c0ff908b18c103f60fc8c54816f4144462407199e63e547c583930a2a312c0ce801b0a660dd48158f3f1fa60454360402b806a016c07e807108de0d945a6802b002a27b45e9402b8d92400405b802b18f502de36490010d9a1d4439780b680e3363463c8d910726067412b81f9003e0dac5e88d250f0a1b947f9805716da01c40b18a6081fb00d402d80fd00361b2480086cd0ea21cbc2998b4d016e00ac82882a8816f11bc29990710056414405b894f116103f601a805b00361b343a8814d0a6640ac36b80c301fa414434640fd84ae41447a08f9f05ce3e72061ccf11f1a3cf41128f8e806b016c01a80c303b22002061c03500b603f400d8b4d1e7e1b343a88b471f2e1b041508fd709a6381c0b18255189500d602d80350186076416340c380361b2480082030056076400d86cd0ea214e4681902b19b20b9c06142038a724144101403580b600d415582e906170d944f642e983b21012155c03500b614e482882e8847f0fe43dd403580b603f401a402b80561f1a0ecc5c1207903f629c907120a204b205bcc3118b20b9c62d40358a7202dc00d80030dbe20343a8853920a22d342be83f921d22d1c11f803505ce07fc2698c50806b006c617816700e60c2c1aa8034816f20343a890511f2240ac79e82e70781016e02d80b701fa3d8c6738f6d1b063ddc1c98515187e067400d880d00061cbc3728b6d00ae058c038844c81fb03f46728ce318ee006c3e840fd81fa36046c28393033a095c1b581f9003e1e145e78d230dca3fcc02c813f01e607dc3de40fd80361b2436890010f1e03f40ec849704ae0c3c79b9071055607fc7bf430f8d9240042e4829d03e607dc155c3e908420ab42698c4084af0e4c15341d980363dbc0ce8fd303ee41c47b881ff126e3cca07ecf611eca125c1c98384816f016c05b8d8300362d1c7bc835f1e6a07fc521822902ca3dea05bc05b016e14bc828884c816f016c00d80b70fa220343a8801b06be3ccc5a38f7103fe0a8417387191bfe3dcc2578c3c816f006c40687511ec2125c1af8f31214610845a38f6703fe0a8454a87191bfa087c3b78c3a80b7095c02d80fd016e31f467e881b1a0d02de05b8c7b18fe1d048388c80816f006c36486d120021e3c0ec86f30e8602dc8458d0e83b3006c0ec42a98a8a340a0ecc6c92002000c7ed85090ab903f62b480fd18fa006c191880d19b61d445a38d0903fe0a8454a8719192608a45dd84af1a1503f607e8569016e125c0ec902b18ea0c84154857d07ce00543d08ba90ea612bc641907105ce3202154c3ff168e32020ecc569016e006c5a386c920021bcc82887d681fb33f463d801b00061b247ed90010a12030e5a38d0080b7095c154839101fa0c3c02d8da3033a07e45ea86f7003e34a4257880080b70c3c02d83910c8e006c406822f21661cbc3a887c906aa41c406181d9033a1aac2eb88fa83b33d4c0ff82a10e3224ac70d84ab18bd030e7de8391216611840ce86ab1fa60aac061405b8b92240402d8da3033a07e45ea829d10b207cc07c8af504d607dc170812f12521b6c00f83551a5224840ec8ab080b717241c8801b0da242cc1aa829d10b207cc07c8af504d607dc3d483510e323f5c02d8c5f02c6083a187c391092e2adc153801b002a41c43b840fd872203f41af88351aea438400a801f17aa34a42578da720e208a46d28a9503fe1d4421c877702c60c3c8c440fd829a125c55b835f09120a9c00a801f12ea0fe45a38d7917b234b425780db11e636c404e85f301fa3f344d28229047a26d2244c01b054d0aa612b82a91b32006c406875109123ea41af8f49168e3eac54a81ff054208a438c8e111f5a)))) (q (q (ReplayFast.packedGroup 6 0x117c36887790f1e069c24484911bde334c2838391136512461da883c88bf37a47948e49213a0eb43ea43d58c120afc1dc428384f613241ea83a683f707ec2318f051abe0a0c72041fb83f60e3c0cc82db12c643820fdc0a30332117c0d3809112d210b4364874f0da21e3c3618199091207ec6b68c73091f0e4441e41fb83f60a0c79741fb8456433c301827f03f5122644e8c9c88bf3ca46b382831c91066617e81988527416c118856d210a1274149444d86c6243c21088da86ef0ddc36644458b8e1a02040c5b901010fbe006869c861300342af429785220a5a13cc27907dd043e184810e887b003440f42fb85f6133206bc4cf01ad100e2b08792809f14c402743f78b8a200a1f6c133030d09860068260810314d404043e390ee1a0c07343c590ee011c10f83a985161f843ea432386ca14cc45e90ca833319d40cc404b8096104c13d431386ca14cc2d98b1908760c4a15bc3ad04e7126c4c641998332110c1a8835506a60eb413983c5056e357c6a487f518e50ade0cc844306a60eb415683a904e60f1415b8eeb183600444c68323137d0ade0cc844306a60eb415683a904e60f1402382b71e0a3aa47968c2b105207fc00882d31e510ade24d828b0faa26343c580110e9e301c7f88c26833309cc1e281991abe352415b84410b8614b421682ad1ace25a44cf42b784e60f146ae8d49040235a40ff8d1f1ad608ac82e898b08721d440cb81630eee05043f98d66833309cc1e281991dee37bc75480190d9208043a78f2d20ba2014797419984e60f140cc8441055a25a4023849b088227c44c6419984e60f141f180470516252c6e68de1040206646f582b71fe2065c3a8845f0c110f8e13983c51bbe3bac023849b0eaa1e3c26c8cc28647000c7ed83f9218e43941c48322878b056c221835108e20f060dc828710ee15642fd415b837221dc402868305a2056a1c6c2331f0d0a0e145894a84e7172c48383790b960e341418273088212f2141c5cb209211cc6a48dcd0bb63a8a139c38d0b9641241bc8473008e0a0c6b68d6711a20e3c36882010a5a20f44b48d690f0a19c413987c5033a1aaa141c5cb209211cc10081990032264c1648ccc83332b046f78abd1bda37a46f5849b071e19c447c8385050611843c2878b08061f143c186ab0ae619440cc83c50b421a643e0438d8b9641241bc84731bc23c146af8eff008e1d543c7910b10790de640284ba86ef41d45f243238afe3bca190cc11000a32ea18cc5451bf10bfe2a28e2485c7414479c42dd87fe42aa169c6d10ef23f4c1718fd685931b443c7839121921362163c1ff0c410ade0ff82b6854b151c46e4263829e3f5a12ac01517a9083e2a38f8a83cf0f6c1b789210cfa2ac208bc3ed1771016600186e50da21f2c1c9819d0aee3f4c02c81ff022d02961c880a51fc9061e01580468163170435187a704a9024e1c68262810b24bc1ed402b8a8e00ac0498085030e001c00a85c7005e242423981e7041e0a943688fe70e5e1d442a282c71ade362415080b11b0d0b1e00385c711a21c346bb8dad03fe02c46d542a59a46264c695420f8056024c042818703ce35cc269854503fe367c0588d9c83cf171c2398909029a030a0c3cd8d000e00542e38187132636442a2852f20a23652042c093010a002c5d4809300560ba40058c78830f241c6bf4085812600ac0428bd1029a2f4c2e3802f121211cc5e78bd712d2264a042c0850056080c049820f0b8e241c6b88d8d1afe061c692801f0d9a264c3a88d9105422d1c6c941878b8e241c6bf8d8d0406036c16a85f307ee31e41fc841706ee0e446c98ab103fe058c8ac40858056080c04982c7018a02142e389071afe3634692801f132624246c84093830e024c015800f0b8e241c3c9419b859224320c3c547030e006c049802b0b8e241c0f3854503360a94807904f09a607fc0db89930bfa3e12152c01b0b8e403c83884d303fe0b720cdc01b03ce1514366872f0d921d3c2e382a508e6403c827819b054217f47db42a58b8e241c7c88f6101621c340ff8f8e83cf171c483801b0d921d3c10181e705fe24248078545054a110407a86410a9e0ee448642a598ce264c62241e7989211cc5f48549054210842c18c58830f151c01580930036171c48382a503ce0b4c0c38909201e17f418c899312b90c662a28f5a83cf171c48382a50036079c6168909132630d20f3c5c7120e0a940a681e705ff006c2e38c3b1326412462642a580361b3439782a505fe24247a5894f19b10bfe15282d389a607dc16942a58b8e05346248c3103cf242423980c38aa2079a049c02b0126030c2a3800b001e080c2a282a5041e171c483801b063237f47b4874b0206089c05886fd1ece02f435181ff084218a41f183f2854b171c483847319c5030e01580930186151c2a285c7120e006c364874f10321de417f82a513260c6415684210882152470143198b8e241c6fe8f69054202c47b342a58b8e241c101820f00361b243a785c7201e24243d782a105490bfe2e38907040611cc06d82d50be60fdc1fc85110a3611147b4882119f10b86210868085bb3d9c4c981b6854b37f44c98e08818700ac061800f0016171c4838ce4841f171c10740c3812600ac2a380c28337077c2aa870111f63242061c01b0d921d3c0ef82a50186381415682010d16155488840c38b8e) (ReplayFast.packedGroup 6 0xbe485e8411098e026c04f80dd041214b40d985f10b3a168c0ee834b0a9a011213dc00711150686205827a81fb0bf440280fd0922068416d849115b6012c1db84ba897b0db40028ca08977012c24ec2e1183a00146624491893a12420bac44302e9127607e8443055905d6187876f107205d2248c0fd0342100c025448f891e003c0048c08891f3aac0038c2c82a72a840a9447d902a31dc0028bce88e735240078d5e88cb11945e4800f179d119600380091a99117e22f800700162ea222fcbc9000a31c2222c9451bc1104e4648c8d000a2f92205c009001a2eca13dcc2d000a335207ec0fd05b609ea1dec3bd188e00345e143bd800a0024677427b809609ec23183b78a8a0bfa1b6cbf9001a2eb217fc2ff188a00345e0436398560014669427b88c609ea1a6cbf5000a3272170c00905c109ee07e82db04f50c66781800d19a109ee13d80fc85ff00140048cec84f709ec02582e115b63072170c00d112a2ec213dc04b0012001456d8cc4847322ec75f4153a1d63a6a07ec0fd082609ea07ec04b02a608e44aa800b01f908e60a9804b001e151427d423582060666145819882a7054c0ad804b045b3a6c0058cc482a7054c02541c7919622520ccc49b0cb5054e0ad80c3801a003c658404b900a012c0a980c30332071c29d852d201e16f42a2802d1a5d071e100827b0096054c06181990a8a34bc6d68d8905b6110c1a8838f17b60d5423e404b900a030c48a81c7018616bc0258238838f066400f8153067215146da8dad040236c43388c8307261b443c787cb07060e141b6857709ae071c1de4153818624540a983d50185054e402822d0332054c2de91610826138c11a889a82a70664061822d02a6066400d854505c242741d681a1131a3e2424d8e6a85c3151413d8e0282a7054c00d85af11562b320a9c01b0da21e3c36687c90a8a054c1c7838308be0eb421d84431c52389c248859a82a7151400d86d11c4a110c0a9845e845b030c116828f8b8640b2116c22d0186066414782e10332030c116828f08262572170c54504f63ce2147c545102625fc13d8e6b05163e22116c805045a066414787550f1e15147af848f19bd0a3e11681990a8a397212dc213211908b60cc80c3045a14d440b81f710260a2c00d86d10a8a052c3d4825a845b066400d8545113a32b20fdc38f02a70e4468840c382a606641f680c3201e15142fe8d5883370fb40238445084215243ed8eb48187054c1278199029a242406181fa821f403c220828f033624ec1db840b021d07ee0a9802f201e06641f685fd12aa054c48481990036093c1f685c703f606640a9890907da171c2228421008e1d542a488d11d65054e40281990a8a054c2e5903f209209bc11681991a5e36b42328d88859711441a642c38b96011c170886e845b054c2e5903f02a6172c2398199045a226c0a985cb209211cc0cc82358036264c17f422d82a606641b1822d0a8a10842e5814d1f1208d424d879514e621ba116c5cb003612ac4c985450b96412468841fb932637620a9c20103f610b40a941fb82a607ec016d09d05ea110c29785af07720afc304857f0b120b0c01683f083f707ec0cc822d0a8a34ba116c15303f6066400d85450b5e012c6ed852905a6380a0fdc1fb0332007c0a985af0096151479c889d19bd07ee0cc8813029a151411681fb1dd108b60cc85451026205c0a681ff1f9607ee145823482a720140a9822d03320c642218507213a2c641aa83ad0a8a3d6c2448f3882a72014116819903f608a40a984bb1ab1054e0cc81fb045208b424e819903f6087c165909d0f120eb4080801b02a61bba165c199003607ec114822d0a52098a0fdc22d03f6066416581990a8a12ee6978db11b5a110c28381ff055a2c641aa8bdb1b1225f484b870c83f7066411681fb0a8a12766ed8ee10886141c84e8b1906aa0eb42448ebe83f706642a28199003608b40fd84430a52290a0fdc01b1632290c368852903fe1e3c3bc81fb1f0908b6402822c83370a3c2e1844107e613040cd422d893a066423784bb044e08b475a8f5d1ebe3d6c66f8671221a053c26d44bb893a066415684210a8a12ec6bd8db11ab236b4641819d131512ee0a6886f046912760cc849d044e08b47ad827b0332007c2808f38893b12ec0cc84bd008e21bc3f584210ea212747e58ee905423d7a24ec19906a60eb402382a309390c4e33886aa84f70c4c13d44bd9af636c45ed82ef1ab112ee2a28198836b04bc0da8172862f0c5c061434d9276203c1a644ab8b960b2208ec4f7048e04720e6c49b0faa0a2c3c5874f0f0607321b6c671072615ca0fdc44306a242741aa83ad06d906660cc8adb03f5117e3c78779070625ec19341fb833214d480781fb07aa06620fdc45f03f6118c775445f8332117c1ea819903f60b6c6ae8c1b1dee377c008909d0da20eb471f849d8f1e1f5222fc1990a6a04c40fd8cc303320b6c4b1889c87ab14d409841fb83322b6c0cc8535201e06641ea81fb05b6118c56a8d5e83f707ec1ea86d10f1e117a248c5a51075117e22f8507213a0d941d68e410faa3c1222fc4631bc10f560cc82db08be25a4283909d06aa0eb41ea8489871e411a1eac19905b6117c4b4909d075a141c1aa82f508860f540088d6d1a6a1f546398785072242e21eac2db184a069c1ea445f8a021b443c781fb0332)) (q (ReplayFast.packedGroup 6 0x77407780370056079c39a41dd87fe11b20d8c1b105b63aea0d8c3ed1eea0a2c672800b1b0220343a88ff10b0104862578dfe81b300ac09080d905b63a7a090c133005603bc01680d91df600dc6f284af06de0f6c29882af047a0d5a077c46f005a00ac7a48f6d11963c4c07782db1d9d03be016800f07da3ebc2a28fad10d612bc708402b88de00aa042c00d150100ae16d802a808714ec447402b805a00ac0d8804312de232c7f1802d1d623bc46ba800f0109010e0d8802b1196010a034c5451dd1010e7f1802d00863a846a98edd0172375c03484af1db501a6016880703b9010e00782050086126c145822f0d8e03ec22583ad06aa20a41c380690f161c443a7878301de3fc40908656845f0a2c007802d045e35944098d28845f126c007802d1296379c042c01b0109010e007802d1b523c8c40688190ea21de43d48fc11a1a2e9c1c88fc3045e462415083f906aa010c7104205805a081413688011ac909b6145849b001e00b41ed83ad070e26343c5801b0e9e1e0c4638f20840b00b479185451f8906c601588cb1fc600b47be8d831e6a3bf42a28f7b017212bc70040b9844e08d2055c29b036100ae7f180b90b8200b415683db2092108422583ad119608140158eb11aa63b646eb8ea1071e040c00c822701560e0a015c02d040a00ac0078f1d1bce1fb425b41b1837206c205ccfe3005a02e4465837c81730dbc05c82f5005a00ac4659071040a3bc478f81ff03123c743f9872f0e6206746654269801a250a131c2790cf5094e4a98286817300b405c82ad08420f6c1d68fe304a60df4015800f1bce3c8425b89611de1094e4f58204849f058c0e442059dfa0fb475e41c780120db20e2d10b115d066e24d81ae82b70034034411d801a264a087c00d0591031600688d8811313643c5878f0e221d3c48e406987223f8426c4041a28605bc020404b993a26445fa402d809600b403488051b3d01a6016804b00d22b6c062402d8cea0714016801b05fa01a416d853500960ce4087852d030e170c2de810d074a071c0ad868b0336340c7d98c5b1f6e0bd41e6909d00e60e643388089023a0ee20eec28b076d071e70c8d051f6a20bc283419b8096066a0e2c0690a6a04c401682fd00d20b6c025810f100a04340ad8fbb1e9e21ac01c41878a6a16bc0d38acd21a205d6102858a82b71514016410f805a01a429a804b0a5a170c05b402d85fa01a456d82db0096308478d810f1bca110c17a84e3079a427478b8cc9011201cc1dc802d057e3c543b08671023b214420384cb07e1043e03485350262012c0348adb1df60b6c610800905fa3c6c29a8eef0a5a170c78c887500710436004800d177103162a28d6280d3118c034409b9d820034660406980d2012c04d8d51018a09f476a40c5818a0de40c340c584de3754062810f03b9031602382f90899026e034804b013603141bc8d630a8a15bc6cf40c58096026c03485cb021a03f204dc04b00d204740ad809b018a05d400d800f0b9609bc2b78e170586087c0f881f704c505d6025856f1e3103162b78f728137056c0258069023a05d402580c50a8a003c02385cb0c0a09bc6f281030eaa1de404d852d079210c421d82c304e217c4309860d12b505d62a28efa82b7012c0348379023b0fb40e2811d021e3c6208ec26f0c0a0c5a086c2931059026e2e582ca80d301a404d804b1dde15144028f4e8137012c03488051ae6011c04d824f05d1026e6fa8eaf1e66003c0ad900f021a10844378053043e0eb4251815e80d3012c04d80691ac620142024069808e012c04d8d5100d204741278174823b012c04d8d5100d204740bacda1051609b208ed00f095217f443b81b902f2094c17384a48137012c04d81751baa012c4028ed5030e012c1278ed7008e0a2c22187b90a3642740e3811d0f12087c0f287510d9a004406d8c0e8337201470b41758136012c19c804703360b9414582d9061e138c40281751e323edc00d826882eb20141db8f171fe21d4448c817518410ede00d90dd1fed0c3e6f2801b0d9a1d447fb8ff10d16160c70a42d9808e0b9414586470136066c136c87703720a1c402821f04da058c0f287491fe604ec0cb819505b2094c174c44307820d42172c09b0336012c17482e5061e3c6c0ff801b100a178c7dd42e5849e0b92174c04b10ee06e4143821f02c610e40e481ff12320ba4187ce1909c63ee2174c24f05d22fa20e4c72f0ea204ec2c881e48337012c00780071bfe30f4257909d02ea0474187409b8096011c04d81c91d3e066c76b82f910d5066e025809b008e072474f880505f2066a0e4cebb00320edc76b828b038e1b3443a87511daa079422085c3043e07220e3c1c71d750ede807810d0bfa108476a822b10de0ba444a409b808e012c04d83b710d6003c0058ce4876f0fb400c804b076e1b342a4875108420a842c18fb88137011c208804b100a0a2c00c809b0d9a102c8a9409b8136003c00388cb1879104602583b7100a102c00c86cd0ea221bc54a8421021a1a0480785bd1f71102e10f822b10ee3c621dbc00f000e3dd41748c3c869707fc338882285f31b8c672800b1d750b966ea83ed1bc9077676a81878a8a3a7a07ecd63030e354204dce9f001e3bea034cd81001e3542025c06901fa0b94025406980d2012e07e83d501fa172c0258403100a0ba434084310876) (q (ReplayFast.packedGroup 6 0xf6e4dc8be6879b0f341ed8d7f1ec6011c00c800b04ae05947b243db8016011c1c885c1006e363c08187550f1e1a8c07383ad0cd20e046258483015619b21e6c3cd09f237f21e6c04709f2381c24b8269114a382a1dfc5c7120e0efc1e6802d19e10f361df8635005a36347b0802d201e0f347c6819d0732264446f8c48879b00b42b487ac877f171c48383bf0c6a403c1e680a3037200b4256904508f612921e6c1b90016171c0168877050e087c0b18909084607240fb87770f1a022c6bf91271b21022e00586cd0f1a1ba448c83cd0726067404543cd989a026470443c78032004c5e843bf8b8e0efc483900f005a06e443b8287191e338c63c838b043e058c007899f087200440fb8099176d0efe017900f005a338c63c86bd07150ede2e1899286fb150c7b943799eda00c479a43738016001c5db436d937230ba1abc3410af103b607687ce80eb3dd403a8f3a869f3ebc0188f568687150c7bd433d8722451a164c2c91d610cce2a18f5486630e442e8431780260162187c78d20061b341a187d485fb150c7d642e98a86387a173c5431f890b9618a8eda85b310a44e742cb9d8e2d1c76442c980623b3a036c01100d90b1600686248587030c74d41d38522074a15fced71dc61f9c66042af800a32e2149c005131909f63bd878f0ef20d2213dc28b114d09d63998a17022509be2a38e9a84db0fe41c4856684a713cc60b422f803a005c5e440cf843e033a036c00500d908162a18eda82eb1b443d0878f06ca2c647f68421075a0f941c183f907120cc20b7c46302de0fb4018854502ea003c10280151126151400a800f07da07e4870819707120e3c3048fc8840b077c0158c6d01b22f020bac16f0a8a0fb401881df005609ec6228f89002a224a0b7c20503be00ac03a815302de00c4129817501ee08bc27a425383be00ac61580d9176108be1c8849519a505be10281df005601d40a9803102de41c41178d69047b089c639422f802203dc36883910f421de42848cce82df41c401881df0056309c0b782298e82011a113c3ff112d081603a81df005630740a9803103bb357c27a81c1892e011a0bacd6d01b231ca0b7cc29184e0efc6124075806201d400781b9050e21dc0238163043e27b40e490770f1a24d207bc00f21a901d601880f720e201d40038423031a07fc7bf8ceb1b0e057e1c9874480eb077c0158c4300ea11aa0abc49509e903de1e089ed008d01d60ef802b080500c6231802d00ea077c0158c111d7a09d4018801521c20e4465d407581ee01d40ef802b005a055c5ea800702ce2004492807b1a52242c6d2415781ee01d4016801b02be001c0b38919057605bc492807b1c3a089c0ab416f81ee40fc1b2807507da077c01681150b99057e0ef802b005a15146318435124a07fc5f5881700162eea07bc07503be00ac01680f717aa15146d388a50576369207bc14d03be00ac016801b02be1cbc0b7800702ce0aec2a281751fca065c01690e101ee0e241c7852d0c120dcc2dc8fbc82af1cdc0ab81ad039105d6016849282df006c0ef802b005a30fc2a281dd0c35057e4068919001e30fa0aac5af02ea182208fc391199503de01686ad0a0206da03ac4630063077c018405382aa03ea018c02d0056057c13a80470062308c665816f1ac900c6016802b04ea00c46088cbb1aa60e440168a690f1e1ea441e8ed9031a3b72018c02d04ea00c402980f7040a01d207bc02d0f520e3c87086eb0da631f40ce8b6d0052015a03ac02d1b45014e0168bd4806300b413a81c1046624640088a690e5e1d4436180030f1e1de43d4835d0dc21b9411481b70a5a08bc1c88073010a047c863805506aa04d407b8351069e00c403a8421075a014a117c02d1a122d1c0f74229805a341c7de8391107a06dc46141c1805a09d45dd81c118be0816824818d03dd07760ff843483830e4401687a90fe6067487086eb0da60f1c3e480570aea04ec0ff805d0b4a058c63087f50a6244c20b7c39121a9057e015802d187e3bf475e8ce71b0600b400380110466000c7bc86ad0dca422c06a83331eed055682686c6815f08ac21480190d9202bc82c41218036007c69440ef801a0b12020c02d055a0dbc1ed81e709de096428f8040805700ac16d804681b312541c8815b21de451a045c05700ba1f9a020c4750a2e022a015c46f005603bc06c8f33024201047778cd91ae6003400d88e30f421de42848f4d174e3d2c4d7835506a210845978f5107da1fbc7574041824200ac06c8f3308e237d466c800d02aa3abc0b780411ae6057c06880190206087c05a4155805603646b9802b01b23ccc0778cd9001a04842388df500321d5443187a10ef21cbc2848f4d174e094c7a54121805603647a788cb1055036601580ef01b204840aa822f20a20ab42258723006e38640e08e148363087c19e41558242077401580ef02aa06c415682db040a108476b8229011d06c601580ef03ba04840aa82db20e206c4769415587da003c15684210a8a3eec24c808f02aa428a090c1dd01b203bc015823d20a23dd409082270a06023a11ec02b016e07760ee80ef005600dc46581e71bc908be16d802b005a12bc34f420585b63b520eec02b11963bea0d8c3ff05f21d7440c8d5081b3077401580ef01b206c401b8545040a0b6c2578ed4840b0b6c6ea41dd805603bc06c81b1001e) (ReplayFast.packedGroup 6 0x381409a80db08d2027429383ea82e700f402c8173046e0dcc02381b9050e21dc0b1821f075207240cc80650d9908de01e805902e63e2c6248011000e2974397875106ba011c0fb828b043105ce629800702e5057e7c58cf31896057c7ca42198d8a1c3c24c814307c2428a0bac19d0732015a0abc3890a09016602c815718ea01640ab803d1afa35cc01681751ade03646ba417580b2055c01e8d73005a35d41b38d7c82af055c015802d00b230cc00880071e92336c231889d06f1055e0ba815700b200f410c8011001e00ac36887a10f1e06e40238179163608dc45283f908e210dc81d84fe846f0a1c0b1887703720f8c17983ad0faa33644c08f4a82af05d4015805912e6118c0ab4219805630c406c8bb282af3ccc0ab8c2c82eb016401e802b1872001c00881751e7633840158c390022001c44e8f5082eb3d4401681751ead016601e80590056093c1238219001e21dc11b8423008e087c389850b03ee0a2c1f0808e849f093c0b784710372118c43b828708ca2f3c691821f02c63f9c0e4424f88c63602123c2191012003c6d08bdd1b6605bc2388ba7190a34c46d78037062d086601680311b3101d680080ce80b300f42318075043201620b9c1b910ee05cc14340cf8516126459780cf03c908de007808b837221dc143821f049d0166007802b00b2022c018816f092a11c406c889100322eaa045c02d0116315429888770e46011c1e0821f06a208ae210808e80b300b4007802b069e3174404816f18d611c45d38bf1178631a400c803700b101d60158463007a08ac003801100ea21dc023821f106d01d6015822b00ea22941c6422b987a311c0b7887708e2011c10f823517c905de00881768433004400781fd837221dc143821f02c608aa067c0cf01e106ae8288f4483530e2419785d8831b07fc7e9417780e6137a079c389132103268708391071e32f201ec03d01e603240bb8f3f1ae23ab4798818d060630ba0c6cf3d19ae171c00789091e82234437580d482ef3ab47988e5302ee3cf466b800f07222d1c7a0819d0e861e147f987cd04c105de79e8f431ca6125c09ec26919ad032601e80f3019200bc79f41278a72403a064c03d01e63ab443f8c2f000e394c6b880111e7a125c36190a30dc210844db81b90ae23d1442d8df30192057406881631082335a079c03d08c600b40798d751ade35cc8388d79031a011c3a08d7681e700ac01680f31e6a0b246198287031a058c7a9898119b503ce838802b031a011c0798011186230b461b8741186903ce838802b091e1b443d0878f0ef202ac210835306a20eb41aa82eb1d5e3d348c28f3281571f1c1f28f4d07fe3cca01ec03d01e6049c75c8ec301563b1418185c7181a225409e900e815703cc0938eb902ee38c4055850e82ef3b0c606889521321b443d0878f1c621bcc3a182ca827b42644c987a4824f03cc093802f1d89049e0798ec31a9e049c71880ab092e15c46e986a51d95049e7618c0d2132303465b8e31000a095c0c68ec681e7118c0798c711aa200b46a98d4d008e125c13490711aad03ce231802d059200ac20181b910ee0a1c023821f01e6004453486cd14861d440fb81e504fe06540ea818d03560b0404f83f90afa1d7475d40f3981e2ebc605849704d241c460a40af855e303a045c02d187a31544048c5880c3002c35788d0807b0184231803d00c221fc1b9846b0dae33da01ec06108c601841df808b007a02bc6c68c4904661b5c7c740af80c20efc005846b01e6011c045803d001641c4627801104ae06347ce403d801600f46c681271f1e0af403d8e05015e3e42093cd8d001607fc09381a91c09049e0ff85cf0016036c183867b02c605dc09e843909fe1cbc10f83f9200643d43b7403d801600f423580f38dae364a01ec047092e002c07b803d024e006449f857d01e60fe404f81f70c7900f624b80db057a00f40fb8480824f1b5c70540f7801611aa01ec00b060e19ec0b18177027a00f427f408b801611ac36b8f9680c30efc0458060816b0e3c07b4061824e07f403080b519c9018610c803700c10866404821908e205bc2ae422b8d9a072210cd071192d07f60188cfc824f049c6798ce3001e33c463c8bb700221b14804823319ee011c3a18400824f338c67981270156323a045c3bf011607f401582191b0230f411990711ee1086610c8d99101241c46ce421980160864115801100e6246436286c30da21cbc3a886e70dc208dc3ae835d03ee01561fc809f013a03cc0688055063a00ca11bd0711f5508ae8388c58843320241198c5483fb07f47b081271f1507f66c681fd189208cc8388f8e83fb02ac70241358bca3812045c08b016b05bc2e086a30919022e1df800b079a022c05a8d7f1ec602bc7b440b5816a363c093c037008d02d61c8800b0fd6011c00580192166431c23086c50dce00dc0818b6b1f3208ac22b88730372072405a81fd050a04d409380568117022c6bf8dfd001606e40558877050e30ec0b9c21f02c629740e4408b808e0e441e6800b0116363c6ca849704d2364c5a38d910e8606743c287f90c2a26240fb82608117002c0dc83f102ba02ac43b842302c605cc10f81f70b76458404581c882e721dc10f81b9084607240ff8919189d02ae0dc89b7046e091c05581730132065410c904a87e30e44703849704d2382c5a38e090e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x7475d83b10a863afc0668dd1015e120c1c380470f0e040c37686cb00de09fc0d680b1032902be35185c701ee0fd2042c05900da021475e8807010a00a402c806d1d9e3af400e86d10f1e178476c854302ca3b6a042c0af0c5a011c057802900b2007401b86d10f4204dc2e086a302e602142f282331ba905ce31f883f0c56108412687c71ba9021600e8233181e021476941378466029a057c02900b201b475d80af008e150c75f81b909f226e40598a12815f091c75d406d90fe02bc0e1802900b202bc03680f1041604da078c02900b217d42f587510f1e03c46608ed703fa3b8a057c02f00d9028677481731bb501b6014805900da0c8405080af046e001466083250a86109c12984f9191108de60c83250a86109c12984f917c10286050806c826f150c12940a1805201642a1857104a501b602c8237026e093c6088cbb00520ec400e80590d8a01b480481ad03fa3b64050903c849f00a41d8801d00b2093c1968cc1183201b481e81ad0141093e3629009065a0afa09bc029046e0ec400e805906721b14804824f182232ec03681fd035a3b642b586b905a20e7409b424f846e00a4123c05b008d08de0148059046e3b5c65c8c0f126204d211bc02900b2150c2b88ed4846b109c59742338762087600e86d106222caa0fec3b10fcd0166181805883930a1c7d4895319f9064e2bb8193231106661d8833a82e7109c4e74169914a36d20acc63f017d03de25084cb0e4903b63649001092a452c1a0898c81570ec419640718a8636c202cc05912e601c204cc3b106b21222042c35901d901c60238071005201645e68d73010a44146b7801721660e4463a408580b200a45e680171ae602146ba854311da35ea042c4970b0e05ec69084f91af501c602c802900e20214100801d067217ac364878f0dfe026404680ab01ee13e40ac8dfb1eae25bc2f7415983721a8c32e80e7079e0eec293883e81ef0ec400e83fd06b213f419940ab80b630ca04ccf490a863d3c27c8df50ce600f2042c44f0bd61e3c042808d0dae016c7ab40858a7a150c3918f4e80e300a402c8085015617ac3c780710762023407b809904fa3cea04cc3b10bd61de43c7877b0692242479b809919a903de6168b2b07222eca038c01d0bd61de46188f3302d20fe403881e10b8637d41f98103084219cc42f40ab810a016401485eb0f1e02ac04688ed207e171c47440ab91da01c2042c059005205642f587a10ef205cc0558f351e920d640428cda815717ac3d0801d01ee02ac2128427033213e42ea857d1be9066679c86f31e9d05ce6188c3718661bcc616415980b200a42f5878f02b23d240468f570a6641441994159805201642f5878f02b213e42b8896d0bde37d40468dfa82b317ac2a1878f003a3d3c1d884970afa08741c040f78bd61e3c7a683b105d503b6542918281c3150c6d3408b83fe078a02cc0590016001c5d4840300520164023800700162ee41d888770a86087c5e083a90ae22f0a02cc04700520164145808b01da228c00b820101c103b614580ed002e228a076c28b17aa2f4c43b830f22a9022e14585f511410166014808b01da01646d086c90e9e03dc6d488770402087c54a8db281ef161c24b8d3102f613e46da40ed811600a483880e1002e07f2070c46b17b1022e01485f5011502361d887d480b3007400b8bdc807b007431d402980520164756803d1d9a38c41458877043e3b0c0f283a909361d341d687fb011902860ac8160811b16a432c4089800a2192033d0d102a90166014802d00b23ac401e8eb71d5e12546a5802b181213d40028cb280b300ac014806710ee016410f80471aa232e4607828b002242243434067805a00a401e8d5b1dba330460c8ed7002200141438163008e01960bb90ef05d901660188877043e03b4023402980b200a479e803d00ca35c466b800b03720db47a38e530936004414986d1075a1e3c43b80e7107a136439f838908123cc2032c059005200f479f8d711e7a019443f8f311e8e335c0078495067a1364210878f0eaa26dc2348df280cb3cf479f8f47185e001c729807d093235c461780110af20eb44db81b916be1c2c04680668053028402c803d00ca365c6c6802918f2011c145849b01ee364c22780e1082e160c6bf84e70112129c69284c711e500a602c8065014200f40238d8d1b2e2f440038c790052364421188e105ed00a614580070726220c41e8d930f0a1e3c22786e51fe61b446bf817500522db2050c059007a01946cb8d8d008e31e46c78495001602846bf84d9006e1e2c69280758e221d3c03a40a18372108c43b81ff043e364c1d48115075a41da032c30300c902663f3912d01a90196032805901320dcc0508a5d026b1d44078c0470516227a050c373084608040ff8c4e813302640328059007a314c67d80070022000c37280d51f4223841198fa48133019402c8c49046608047c7408fa13609b41c2406580b205cc0328cf3001606e4211828710ee07dc0b1821f013207243f58e0680cb066402c8173026a01940058047136e21dc10f8235011e0284647406580b205cc09a8199092a06e4143887702c6087c0e480470e261b3414580f100ca0ea20ccc03d00b205cc67d800b0372108c143887703ee058c10f81c901321fac707413599e2002c4db81b908460a1c43b81f702c6087c0e486cd0032) (ReplayFast.packedGroup 6 0x21bc4f98578817b3ba427d88b6815f0f7c02c8033005202f414a8ddd015e37546e880d9191102f6019804700b21dac00c842902060fa43cc86fd0ce602f2050c0330142356423180cb8a86353a050c03308c602841028ec4814300cc23180cb1d9600a476a83b1169a0a5405040cb88c600cc01480cb052a02ba065c0290a6640ac231803301461d9422980470ed601f408189b7129102be2a18dd2811b172c81e406f805e01ba019c029006604a4014803300b201be48b85cb005a06e4046845500de24ea046c02d0226149c13a406f88a2130425384eb01cd01b60168f690cc637f2019c06f006600a403682951a5101b6019806f005201b42a1854b1b4d01b6014854b006601bc02c8d8f00da003c3ce808d075a0f8a046cd99131a004c4658bd480df00cc01480af019602bc037803300da003c014808d01a2090c02389ad0e3903460148033015e0164036806f011a0ec400e800f1f8a09cc02340af8a8601be019802900de02bc2a58f98815f0164019806f005202bc065c54b052a387a057c54b003202347e283e3075a011c0cd8d0a811b152c7d6406f806600a403780af052a381a037c059006601b4007806f011a22343aa878f09b233ca046c06f00b200cc03680470032181400787550f1e43841c883e3075a1f54686406f80320164302803300da00a47c581b910ee05e467e823b0d06218c321872f025e074c0e4403380de00a4019808d019601bc019806d001e00a401084270a86016436887a12296152c6da40cb806600a4065854b1b3d032e2a1806f8066032c014806f052a3492065c06d0052152c019806f00b2032c00780af1a5e36d4120882d0b7e21f46d840af815e00a2065c2951a4d01be014854b00de00cc0368059019636546da80cd81b2320a065c06d006601bc02c80b18852011c4f587f9075a0e441f18c7880df00cc036800f005236342a58d9f085200bc6d081b9050e21dc0bc804702c608ec3418b2f0c861e5c0978ff305220412019c06d001e01bc119809900de00cc014805901620a5470b40b19f760ce4051842708a626dc023807d0ef901be058803300da00a4017806f0a960a547068e2901b23262037c00f0a9600bc00c86c520121b2480080470de61d0c03788b71f3e01447d140b1806601b40078029005e02c42a582951c2e00642a581b91f220584023823b0d060fec3d9864304fe081c7db40b1805e152c7dd40ab801e0b4a019c54300da003c01489b7037200bc14a804700fa02ac0578e05111a0f6c00886c30af215f415386e10e160fe42a9831d006603440f640af852a00bc0dc860502ba058434181790476190c09782fb0bfe14b446580ae815710a4505886e811b150c14a854b1a5d01b6014806d011a0334046806d005202c4014854b00da0234055800706fa0ec40708029008e150c4f58c450196380a070c0b3008d02ae036801d011a01642a18f7301563e22066c54b068502c62a1854b1b110236036808d10fe001c01480b10a86152c63140b1800e00a405885430a962f6a058c0290a9600a40038295008e150c62d80b317dd023603680b10052152c02380e1052a00bc2a582e90eaa1e3c17e808d05cd02c6014854b00da00a414a80470a8602c46cf85871a5d02c60dc85f50e5e40fc43b828703d6058c082406f9f9201447e5406d80da01bc05882888197108406d80ca816321fc1b940a78b92416c480882d046206d2037c46300da232c201406d805201b40378d7f0a9600a46c78b4d1b2e365414a8d251a7610a459787a10da221fc1e3406f8052152c03684631b0600a40178d8b1b1236041f18295075a0b64691406d80b201b403780a71ec502be11881e9033d029e43f903f03de057a037c06f0133152c014406f80da0164014806f052a3da46fe842910ee236c730406f80520a540374085806a011a037c02910fe0264299887f050e011c446816300de02145f38011006902667d38e0f18a6223428940858032252c7eb803504fe07dc3af406f9f222174702406d80b200a42a581b9050e21dc4bc804702c6087c11d86830b3a076c1488195032e1564465846306a2108409d886f06ee1cba02cc029005f416c0dc829d050e063c49b402980b200bc0378029001a32ca014c059005e3abc037806d1a9600a40dc89b9181202642a18eb3085a3ad2037c059005e3aac03680290a8623b475a406d80b200bc758802900b200bc6a58eaf008e150c75a84f90166373a017c05900da06e463889b9005e01640368d51072200a42e88bc8805f01640368d4d10fe00bc036845e805f01b402c8d4d10fe01640368d4d00de354c0368059179200a4638802f126204d46ad406f90fe0164014822f00b201b46a88029008e161c24b8d1d02f613e46ac406d80da0214053806f085a03c2053c1b900de21dc17980f0810b0214036c06f00da00a402c8877043e011c17c809b07620ea2042c02900b201bc0428edd1d9e0ec41e24085814e13e4042806f00b200a4023869f006e06646ee40a780de00a400e8059008e1dac368817b0f1e3b540468ee8810b0164037806d00523b0475e8ebb064a150c2138ebf09f23742037c02900b20214037862d008e0804484900f0b8e0074368878f014e033405784830e4237543ca827f016206e40ca40a7803a029c4c985431dc101be0148059010a0804484900f00da)) (q (ReplayFast.packedGroup 6 0x2c04240a7825a029a0bbc5332026118c07285450a8e3e446ca8c51003605d6003808481cb0dd412f80e507ae24820b9c54711e905be0f8856503e501de27680768177045487d855b017505162a285471f3d04de1068144820b041409b8032828b23dc0f94137826e151c2318d8e826f051408e84630a8a151c6ca8d8d026e35c20a2c463028905ae2a28db482c31514291415f80460ae20aec545097105162a38d96824b05342a2802f1d950416019856901fa041408e85cd207d04762a08217009201a410680e9033e1fc44d2847f015104160198105023a118c0a2820f006615a42a0821706f601a40d9803909320a2c09281a3025e1aa42d1859d079e0eec0e580a9066e15641fc837f029105161bd8966823b04142b480fd06f601242a0801b0a8e047423181371f2e312c10b86710d1e33cc1c9807300fa223442b898313f904de2b481358a82085c24a837b00d206cc09281a3025e1aa42ce85a30b660eb41dd8a5903961c6a092c5410296051c0ca81f704fe0a7c80286a907f216742ac8334823b01242318c2f1e7e335c089c0050a49041608284630a8e3e4a082c0490a82006c2a384631f36314c0828cfa8093097c04890f90091041600280351cf103f620e811521f6141410d80d78ab6035c0a240f78a8a3e9a078c00b02e9039e016837881c30c6c0e240d1805a201a065c02d04b103260028176818700a423940af897a028618d81c68137030c11640998b8a0a5a047c13302dd01be0148ea080d3060c12d4033806600a46a480691aa600b4259406980de01a203bc4e708d101a60198d57005201a407e80771a9a023c1148d54811f00cc0148d4900d215140b28d5880ef01a401480331a9215142b88d5880d301a4037c029006635242a288a51ab101a60198d510066356c24a8d5700d235341ff80c518e101a601980291a9212cc01983671ab500ce019806f00d23b140148ea1003601dc1648ecf06be2d3475e8807019101de01980691d9e01a4019806f011e3af40148ea11d8a0b24403876b197613643c7854505460b9403b408f806601bc03484631d8901a60479071005201a474f806900523a9404d8e9b008e125c04c409b80d200a4047806f1d3a2d3474c802b180e00440238cb1000a095c2be8ea307f2076429c80af17160f2c75383b90892235c6e6408f805201a474f802900d2023c754806f1d3a125404d82c3014200ac6038011214627cc19640a180de01a404780f9008e09fc10880291d52125404d8e9b19620e4419e84d909ca1e2c38883e081373a7428288cf0712301c1c280110f1e1b440028cb0811f00a40348e9f00d200a47528ea9092a023c74d809984d232c2047c06f005201a474e83671d5101a60378069011e026c00d86d71d72026476186c520122d1c763838f03820e1204dcecd1d86173c04d80cb00f6099a04dc49516162c3400d86c50da2428c19690090f420ecc1d78385213612d422c906f09b232da034c08f20e2023c03485cf0a8a3b5436a872280d3023c1e4802b00d2026c2a288a5047101a600d88a511221254034409b811e0d9408a408f814201bc04d808f0197026475c40a180de026c7618ec900361b443d0808f1d720ffc0e083e6811f01bc047809b0ae2099a04dc46301363b4c75d801b05f21eca04dc4630036011c3e88fe30805023e03780a101363b247668495011e3ae41ff80c5196d023e050806f01363b3400d80b3181a32dc002808e81671254219408f8da214940478ec681370284231801b013602cc05ec4031fc6011a04dcee71d82330404d83910bd102ce24a801b112102c62d782b4815f0e7c20d8336814f432c14185f6811f12543d0878f011d028605085450036029c7698ebb1d5e3b541ff90130f861c1a053c5451d5e03ac76a40a18142006c0378ec31da63aec0ef802b1172303a050c06f08c63b0a037c033005218dc03790710a8e01bc0148ea901420ec42a184951d4e0e1c3c58783014e3a6407c821104fe219c18f40a781420ec401485470a863a9c03785cf10a60c9421081cd1c55028601486f080df00cc014863700de00a42a38e9f1d360ec4161821c80df00a4017857100de00a40508547014e3aa474f849507620e1c3c5857b051638aa050c033005218da037c03300520284037863704de029c2a38e9f1d461d04715406f80de00a42a380eb1d31029e2a38ea4814300a4019806f0c6e028413780a70762151c7548ea507fe2962053c16b1d5d028629c90130c7100ce01680a1006600a474e854511da3b2a050c029006623b40174099801a32da019c033013200b476180291d3a006c75c842d1d8e170c016811d196d00ce04c802d005200ca04cc02904de026403780290de2170c00e85471d46030c4c94099885a01be014802e80b3040c818403384ce3a72017c547024900a6014802f00de152c050402f8066016404c802f1ab2354c01680ca805f01640148033014e00bc14a8076805f029c04c8059006600a400c806f1d8a3af4767802f07c638d440382b71db901be04c806f0051029e04c802900de00cc04c8059040901de6eb802d1ba50166014854b00b200cc03b8d590a8601dc0198d4d014e34746ac80b11aa1029e14a802880ef00cc01480af00ee38ec14a8ddb01663b5203bcebf1d963b5402382951bb602f403b821f01a2029c44a40d18032) (q (ReplayFast.packedGroup 6 0x6843c886a9010b26341d680848113019401d80a10f2205344b48089014e104c44840a7829a25a4032803b112202bc23e80b90779022661e8f7519ca360401c80891bfd02862a3806500763dac6fe8d7f1cc20a2c24c8912810703a410b803b010203fc10d80830142069c0aa40a181d2028401d81a1008a085c04080ff0436019405340a181d2028410b808101fe086c0fb814d12d20194086852d034606cc2e686a90b460eb42bc8817065a372a050c0a1006e2322086c10d0072205c258828b1c3103a62a280650076051c1b0811b02ea03a479b8f330342394412b8cd481d3044c1de80af05fe03a4363878b075a0bac61e800519c9046e2a38065007630ec7988f6b1afe398467180050235051e10b854500ca00ec022808102fa051c0bac1a7020e212c021852d11fa17342ac80fa828f15140328175014e071466f8f5b028e3d3c12b8e5c814f05fc05387b31e9905d62a2806502ea086c0e2814702121b2401c8075038505d60bf817482fb05f40d1417f82fe063c00ac01b002a2f720bfc0d9092a224443e8015177d05f617f81b3026105d6053810d00721b44364875d00ea0ffc7dc41498a1a146a089c6c901d23e0c7368cef04ae3dd2074c07517f2328473381130071037e01181748197151c703403f841a07341b48217029203a43f880df007e032a0afc535027b083410b808101d203fa098c0fb08961aa41258a910c5d0116032814d008a15142a38fa71e8a1a3473b800d1b2a046e145801b101a08643a88a1481ff04c43f840838a32147c07f81be8103084c13c8148808b14d4040891b0a8e06040bd817d042e019401d821b039606cc35480850b3a020c1e785a5111a0eec28688a9074629940c28091008a065c1aa811b02fe0c240c18c8e82373cf4051c13d1e85020610b854700ca057c08d814902961fc40e381d504f2069c09780810d5202141d6888d110a263481d8f8f014633c208dc54702be085c03281f70436084c0d186a9010a071c1d6888d131a3e3c79e8cf10146046a0e6c30501ba1fc20e5c18501f9068e0d9829f025e068c0ca41c987fe050a0e3c00d00122eda0e2c21b0101070e7dd8ba7010106fe20f86108377103c24f41b5892a03120d5c01b014e00ac6c640a3814600341ff90c70da20e541cb87a10ef21f942a2891f07ce460c25f842109aa0d5422d835116c210ba0cfc391223904c60df819e80cb14d480781ad0a6a04c4032854520a23d52098c1ad0a6a151c2a28065007606ac01587ef026241440d08f5d1e9e0ffc0da81470af906d68288e5c835b14d448841318a6a0b8a032c03b0262019456185451ef60b6c0a38fad0126227468540b780360952049c00d00122eea032c131016e2b0c03281df0056191c01d85450fde051c17f81ad0ad2024a0d6c1df00ca2b0c015803b0a8a0bfc0a387ef031d066e1c783910715019656181df005600ec0cd884b02c60d842a28c4505fe33b473580651b11066e56181df005600ec2a28c451f020bfc676801504ae39aa049d0e10a8a0e440498d14821343842a281fa81271b443f287790f420ffc8c1891f02120cac1f384d508b62a1c049418f8da21de43d090e10a120e3c45940b7826200ec29a82db1586422c05380b7021a000c3648fdb2002142443d4183806e328a0bfce09006e39ca0bdc21702fa060409741758036363a0b0c24b0edd04d6112866c826314d4098403b807604d41f6853308c641440924147803600545ed413588c600ec2a0813180d2085c096812f053604c40d9864c82630a6c35381bb0b3a02142d983bb0a1a13a455340c98b76032207ec1d7028d03262a0841d022a43ec10d911e813f058c06440858366168a01dc03b082a02140608b9107a60e242a0813107ba113c01680fd074e134404f81f70a8a151c0b98e771e8a3e9c08ec83d0fba078a07ec54107a1021601d8171007600b401984150a660f74874844f0a8a151c6288fa305763d1201dc0850076041c07e403b810a150401d843f034e04162d788fc807704d40428049023a04cc0828fa91b46317c7e0903f1a0e173474280050076126c39d8f94826b02142a0821700d20474096812f0266041481f81b30b9a00ec35482d10a8e3e347d081351e8104b60d1817f028d03de011801f1205029e00d801517a502160538085083a01ec2fb8160814f0214053807b083a17dc0b940a78a8e02142828389083a43a42fb807b006603dc24a815f0a8a31440038fea810b151c042803302ea029c1ba90e908de0aa41fc8f9b1c0e04b479f86c105421e7c3a486330f6e02fc2ef86711f2904b6299812c814f05d4042903f0066029c2e6803b1c0e312c79f86c111a5029e0428533025a14cc80980a682eb0214299803308c603947cb8c4b025a0aec79f412da0260882042d03f006604b42e6803b010a151c0968f3d1f1e3e4c0ff81751c0a234c1508c490e920dd487487b707f217742ef86330ce202fc7c641759e7a3e3c07282bb189102162a3903f006604b42e6803b010a05d411f804682eb04b40bd8175185e2f9c5e880b9008d05ee7a38fa51c1e0bbc629403b8bee106420d83b9202e111c30c832300750216019853308c603940af83730109057e00d815e82ef0a2c02341758a6600540ba412d8a8e14cc8098545025a029c7c8412d82ee15142999013029a029c706868d003e) (ReplayFast.packedGroup 6 0x26ac07c40f1801e1b1437386cd0e5e33244d780f1090e2db20e5c00f07be00842138531214640ac3ac41c7830e3bec0ac81871df6003c0df8898830f03ac78c8463031d027e66484631df60b6c610802d1e26068c0c38f15013e211c78b419388c63c1a0abc11518423c5466487470e8a055c77d409f9842086c5cf81071992065c04f81148293118c77d409f813e264206bcf0701ae3c1c6108e9f1992052477d83590a863c645d38f150db6119c0c9414980f6051a06bcc210a7e041c0a480c98192035a0a4cefb0ec2174201ecf07007a03962a185711e3100f608a80391e263c6c3ac81490f321e6c37e870f01ca3794453827b007a09fc777821f03ea07162e28146829300e411a8b1b165e37941fc842101b605242f941599e0e04540ac801d0a863c641fc83ff1e2e33242cc828103ee086c3378e9f104602ac78a4159822a332400e85431e320034342835b0cfe3c541aa81591e2d070e1e18e9e837f1d5408a41939df615a46648761033a064a0dec535005a3c1c2a1804d1e3105760ae88ed1e310576016818e828f150c78c40198032007c08a41298a76069c44040cd819a367a08ac1290a6204546af8c73001a358c0df8d6500e205740e2412998e604546af8d63025235b408a8d5f1ac641448388d6b02ba070a08ac463022a173c6b081bd059904560a3807081af43ec10d841d066e035c08a41c58cfe35820dec07b00e1051e23181bd1ac2358c0e28d5d038e051c0df8d65084e14cc02490e906ea00cc1fc81ff15f60eac3cb87b720a217746b686330ce202fc6b341c79a3e03946b181479796118c0a381bf1aca14cc6398005006a34d20e2c46301d606f20aec071037e08f46b24129837e359424a810d01b2358207bc8a500e1030e2e580c3209e01c2061c15d025206fc061802d085a151c6c840c38b9640fc0ae8129037e01140198663005a03dc06185471b2e35fc33880b918f1057607181bf005a0572038c1c500e200a401d8d68838b011456d8d6880e332040718d6900e2364c6ce81ab1b6600b46d280d91b0d038e56d802880e3361c0718da500e2151c6b48029038a1fdc69641c58052248c6bc80371a85038e0e281c71a5a361c0228d690042038c5ec88950a8636c42e1835900063f6c8a88d9d12fa36aa0e3c1c5008a35a40f08070838b00a414641bf805a358416681bf051e00ca0dfc8ed1abe030c6b6802d1ac210b46b381bf0042347c6398663114a35741a58d68837f23b46af842d1ace003c1db8d62818700b40d580c3122a00a46b081bf0c0e07142b88d6a838b245401481ab038906fe48a80290356358c48a80290356030c0168d610042347c00081c7012a0e3c0df41c7805a06ac48a80290379030e06189150051030e0d585c70186241c6af40c38356030c6b141bf82ca359a061c1ab037e05946b3831b0b8e030c4c941c5805a070e2a18d60818706ac48a80c2837f00b40d581bd859a35820d5c04507da00ca0d1c0111ac505ae297816a828f005c0a341a19e32063e2a18f06815306f4876409f87121d84054908f06aa027a04bc2910412025a011c0230355060e669800d1e09021e1c5808682ff008c13b417d9e16067466340dd861a03741314175a1d20dd405f8479031105ae03188d50c11005600d80150056007c698831502d5053601d8f7c828f00446b04131803a3592096c0451d720fb47b5412585163c6a08dc01d0032378a089c1ff05b904360ad833f01dd04264528f2c820b3c345a38f1081ff254477c40fd8a863c32074c5431e5d032e2a383ed01963e2c4468cf10b8a40fc7b0800f20261eb43ad8399156d032e2a385c5207e3d841f68f930cc6013470287ad0eb6007c3388cf10173218c1cc819d0f9215da05bc0ef19ed013e07c8211009e105c42a4065892a0192057d0491f7d029e01d8082814301140924093820a28aa044c04d0105021e0268d10810b33cc18a8c92810715142a38f688103008c00d8d9680d3008c1244065893200e2022c04507aa14d42a38545008a01cc2a38545008a00b40328069051e05cc73b8e0d1b2a02e47d34069839601a202ac02d00a901a629a806880e700b40268f4480d301144bf808100d201ca040c065034e04140a540738a8e1514022802d051e3652034c04500ca085c2e9897f0a8e1514016803b025a021c034828f1ed101a601d83a50a8e1514022802d00ca053414781730d1a05147d38fa318a20e44039893280ab01347d3404580aa0f0c022405582be011629a85470076011402a806905b63d8a034c05500560154022854700ca3e6c79f818519e639c407e800d10d6032a02ac045042e1514032803b016e01547bd8c3f00d23db40d18ce70f221aa4002808480ab011410b854500ca00ec02a8c331eae35d47aa806919b63d240d981a3025a01cc1c8878100fa1aa4043884f05a20e9202ac045016e085c032809300aa020407f81f7102e12c4710828b1b850156022809300aa02dc10b854500ca05d404080830366068c098810881073eb40d981310345015602280b7042e151c2a280651b1e3e6c6258f3f1f3200240348cf3036601cc73881a305161aa4361800309620b4437086e503ee3e5402a8684808b020c0158083008a151c01d8f31014206140eb8090808b00ac0224083842e1514032803b029a03a44b4808301123ce40348f330346)))) (q (q (ReplayFast.packedGroup 6 0x594781808f218104fe77c80370253045404d805a824b357c24e84f4821b0434013809a821b043477e801d013608340d68e411e0a1264338812505221d7c10b4125835a15a4347803700fa0e9488589fc821b026c1ec802d01fd02d608680b503be00ac550813303b902d605a8114821b023c0ef802b154230741c7805312d24382083c02d00623bc2082c5af0251014678480511e0e01d60da80d480a33c241ff8f0d00a23c2429783ff1e1a041401b849500ea14b206ac391001a3c4406a810d0f0a3f6c195810507fe041a086ce4306d6041e4848f0881ab015c00683910f0a3f6c19586e50f1e3c2c78883f9001a41c47218d61003a1d043aa8f091bc6403c10185f30a6a036c74e80d5183d015e01b839100ae041c7844057806e0e4402b85c71e22017641e8e4280af00dc824852d1e16015c0ce85351d39015e1c8800d07063c2c0838f0911a21bac02b8d6100ba1b42083c36b1c8501d67768cc70b9e04141ef85b9006e136419e878b085601d472140fd801e0e3c27840f380de00b474e40f1844e00da072c011000a283203cc3ff00f2444a06bceed023a390a067c11f006d031e2a18f2081630124611854119961b343a880b1029607dc0f18f2315863c8423190be816300dc0d38f1d032e0e4c4c88114813f3bf401b864719961d64086403d867242fc0758f20803b027c78f802d1e1a00f4295809f1e3e007401b81b70a6a40fc752899f1e01027e00e809f0da202c47868e4b0f9e00da058c037022a027c02d8e4a813f027c780800d199d027e05880c70092309a00ec115013e00740088f0d0056309a063c005199d02c66678ea5013e00dc08a80b1184e00ac786801d076207040d740b19d4a002c0588f2d006e045400886c50dce035479280c70b82070481e80ef1e01031e04f8ef5006e3cac04780fc81633a9404f8037022a12540588f0d0056309c00384f4816300dc24a8115003a0ec40d78cce807b013401e409f9c9602c4752809f1e0200dc0678deb018e3c34010800f0b0e3c7c2558cce819f031c786809f1e0200dc66780cf1e3e125c08640cf813e3c0401b8ccf0722031c78680b11d4a003c04a803c818f027c7808037005a3c7c24b8ccf0722056c87790b4813f333c0b880b11d4a002c78f80c71e1a027c08a40c7806e0c2c78f40b18786057a04fc01d006e0ec42bc8e4a807b150c795403983c6390a01bc037013e3bec01c8f13007a3bbc0168f07009e04fa04fc03902ba3c4a01ec0391e26051c0ef803700723c4c0d481cc807300e404f8efb007a40fa01bc0371d3d027e04f80b1019e031c78b40cf8792027a058c0371d3e3c1c09f809f0162050c01c40b1806e072c74f409f806e3a7c04f8f17027e03c204fc0371d3e06a406b8f070a62308418d8157168e1c8c2d781150bf2332405880670772065c07985a6806f06f47898cc9006e3bec0928f17020e039404f8f06806f064c6648049184200140de8f130a6a0394443803912621b4436485430ea21e843888f1902ca404c01b8f1b1dde033c6f2414782ba3bea078c0f11e0d02460d38090824b04cc0928f13005a06fc78341258b9e03c40c48f0681cb04cc0728efb038e00340c290fb0cfe3c5a072cf1501923c5c02480e51841032629a80c881cb061c77783df12621ffc07281a1024a00e201bc5350a5a404c01b8eee81e3031c1ff802b184200243ae8a690229031e0638e9f041a00e401e81f111fe07ca063c1871df6003c01c80f11842068c3d9403d818e00f478d40c7818e308432381471dde00dc6f2807502921a1c6644149818e068c61041479e36031c61085bf030e3c5c77d8009022a00440e440c78a56031c783802b06e23bec07881c2818f0f7c0a38f1b0eb207147778037051637940a48101018e11a410f822a82932e640d8865a828f17040a3403d8b9216ec1ef8149184200ac783803d03123bea0a4c5bb1e2e170478c81a319921a1c00290010da21de40c78509029100de01b81590325068678d875909c100de77d80370071056619c81a102b23bea0d0c33903ae07540d041d786723a7c0c78f190b823c6c66481150016219401c41d5809230842e083df199200143ac85ee835300ac0d48f0683a7007408a41cd805a3c1c0e5c1cb027d06a609f8543114a3c6209fc13f1e2e003c33f8f131992067478a8543085a3c6209fc13f03523bba09fcf1703fe04fa0d4c1d31bca3c5c0d481cd1e29074e09f81f70a86017c78c41cd8042332447d86850bae02e20d4cf1703520ffc789813f03fe14dc77741a99e2e003c0d4851d03ee07fc2a18eef1e32017c6f2835b0a6e3c4a0d4c00f06aa14bc2d78557017e058c319813b0e5e1cb43bb87bf035245b209fc00f027e1cbc2fa81148397150c78c853101ae013478940d79842002419c867f01ae3c5a0e3ce9f038e06fc0c48f12838f072c3bc81c68397308400488870da1071e61085431e320d640048265065106fe74f828f028d062678b867f001a33220a1c143039a37920a1c0f103963c1a078c02b0312003c0df8f19062a37940e3801901e2050c78a8b471e35071e0df8f1907f20624128802a837f06240e98605031200ac6f281bf07f203e445a82150ac906fe0079129037e1e820c4cf170056003c18d82ad08420e840c481c71bc906261b7802b062a0bd40c4876083a700ac0e6c0db0422) (q (ReplayFast.packedGroup 6 0xdc13f829d0d963fc40808c1b08d2377a01cc03700120ec408a40138266002401b8047092e00444f58345214500461a38356801300dc01c80110012011c028801300ba04544f6836f001e125c3b684f507222ec202ec0090065004601c84630021015e49e883c809f01e46654011804200e401b8013023e008408a8039001200dc00980d1223600446f340198042033a008c021022a00dc01c800900260344870801103ce308a004c03900a2008400981330032045416d8c2300220024027405188c600e2027c0210026033c8708036807300dc0278ef9024600dc7218021009e3be401c8cc71e120dac3c28497018a0fe402880571d3a086c5cf819704c1015e7f986e51e1605f41f781d10e61013e0108f0900721a847768505071200dc72186d709ca1fe41b580270f16035c145871103ee0f8201cc0211e12390c01b8057003a331c01c80c9009e0e4c7858539071200d408a825f0221015e01b80211e12007466380390192013c1c98f0b0a720e24002800b183e3a740c0817b0562069c10b81b314a1013e01b80211e12007466380390192015c01b80211e12013c1fc8e43092e0a9c3fc836b08421e2c38881150222037423488f302021b62027c0211e1200dc2728e4280730ffc03a4021805a0084663804f004200b401c8057800a002c04e8c1e8073013c01c85cb026e00e42e58037009e008401683df01e6015c785817d0726406c04b84831f9a0e144a08fee80af013c0468039805a008477680570b8e009c03086d10f1e00e402e8e9c80731b343a8804f089e0074010802d03fe00e202ec021005a013c013844f006e0414785839300b90186010802d00ae170c2e380271dda00dc027844f022a04447218061013b012474e4061803a10340ba8f0a80af40fc027c037022a00b40108ef9198e015c2e5804f01ba043a027c02d00423be402b804f003a172c663800d006e0f7c33182d504e2041c1fc87330fb2120c079815b06aa035405f8f0b02fa018202bc02d00423be4663800d006e0e4408a8eed020e0fe472180ef013a307c534878f00ad027647980db2276027410181f7023a009a077ce43006e03bc24d80d4820f003401b8391004200b41958fdd00ad03be06e80ee80c30e3c01683130ce21f2426e87770f1a07fc89385cb1dd900be01b8cb1034e0382010c021005e00b401b81070d1a0e440304107804200bc01b842d01c2018659581148043008408385431dd63c0c100842d051e007477f8e9b03fe181c47d8cc4805f041c2a1802f1e060a3c04d402f801a003c019802d051e1a32010c5cb2092041c2a1802d006e14b41008535003a011c04d80210cc63c0c793802f071e0434089868c8043172c2968535008e080400e9049020e00b401b80611dfe3a6c6f08cc52216008447588fb0f1e07dc41e8937021101862e5803701c201846f4838b0042043a030c0370b9623444758dcd19160184089c19d03ee24dc013883d23220c4a086c543005a3c0c793802f00c21a32083c54311da00b42998415066e0e242d68375185200dc3468115000a2caa078c013027e3902064c0131df101e601481ab022a00cc01b80790e5e1ddc3c6918900d60e0c1aa89a31e1101e601481ab022a00cc03c8107058a3c2203cc859126e0a7413581f70e62065c0ca89010365012e006869b1fc9010e08a81270a8605947908e4d19a230a4002805a807f0d3424b8c23000a332a013c027005a3c4401f810c804f012c7828f23006e010c7548cd3072203247888079003a04540138b9f0056065c4c88c2a819303c4615818521f60322078c0370662334a021c0f119a600fc01b83911dee04cc7888043011d04360258f0481e303c479140c981920072084cf11007e3c1203ccf11005a01e2078c0c9003a16fc064904f003903261ef831b030619fc03c40bb81760322031c52f00c503a60168f6c8003000416340dd8036046a040c1ab010102d62978154812b003425540938002188203ccf111e4603c4669403f86723c442a1803f1e5d01562a0809280970154788804b1e4600dc1858e4e80ab0154615801700963c8c72780370a660d8c01a4055806e43a402a84151e45015611f8e4e809700b478888ed01d1010e754802d1e463bdc18d8037008602d47944043801e00b479180430a5e042403181ff0cde01e2021c605032e14bc02585af00aa010c7919013003a044c77b404b801e14bc02685af1e46010c00e83ff0e5642ac6f781f703fe017c77b4043844616c4167403f9e2200dc021801d007e334a021c5cf021100fe00683910cfe3c8c2e18095021e00846f74019802600cc00c804302be083401f80dd0916064429588ad02dd010e08a8197034e00ac01b80e100960b8407082a706d61bd40088785003a2ec410d8260803300cc08a80190012004401b8b9f003a0ffc2be810c803300dc0218018821b089c64e4043805a057c0d68b9f007e1d6400e819b025500660158bb1044e2e7c00e4013806e00b477e80131bc200640158043005a3bf40928c1c803300b418a810d0032010424e410d806e3bf4021c4971c81006601b8315008230740168efd09ea357a009c013006e00647208159021a026c77f820d0085056601687d11df9004e0158c1d002600b477e8037093a1f4472041579d8a01147844149808a00ca0a3c04917e9050e74d835f1dd6) (ReplayFast.packedGroup 6 0x1c00c80211e623d1c7a18d71001e006c0e48e528043003400283ed0a8e00640108f6b1f4a020400e4021801a002400280070042151c24a8025004e01c400d80b6804f003c0008138804b151c00c8f67000207fc671800b0c2d00862a380191ec23e3c011801d83fe186a006c0050032003400788a5010500360028545114a05fc0b98009000a151c2a283ed1f4e0064010800d032e1b1407e90091f3e0ed4085400d800a151c0038019001a3cc4041801d114a3d9a00ec54700320004144818c801b00141f680090a8e001c00682a51e8e3cf424a80a308ee18fc7a080bf06aa056c66b400d80120014003800d001200141f685450a8e3e447d3849503f23144346839109b2056c3c283550dca3fcc025400d801a003c1f68547008a3f4c36681ff0e5e1d4409d8163029e079400e8f8f0eb61c8a00ec1771f4a18fc23b807f1f4100361f685470002006c0a880931fca07dc39790031b2e008c03882df2135002600880050a8a151c00380191e7e055c7cc8cf300223d8c0228009032e06747ca80df0b5e182400682cf07a602d2006c0110d8202aa004c01107da3e6c02280091f2a16bc0068f970d821cc4396874f011639c2006c011059e088c7c5835502c6034a004c01106963e5c23b8f8a800f0014003801d004a06ac00881df0a8e006402285c5008e0024446800d1ec604b475c800b004e01a429290491ec9009e008854700323d8c0228eb907ee171412280ad00be0acc04c81f7036616d4269859f18760eb44af876e801b0044006854707ee171406284d90f161e3c3c182a30aa6091405682b304fe02640d985b50b3a1a5c32c8f9b04d23e92012c25d000d00762a380070b8a00942e7801c804b00442a380450032338c6788cb7051233cc67b804707fe1acc2be40078032008400285470a8a02840b983ed1f4e1a340088f99092a09a40da84d91f460fe43c585bf042203e429886010f0609fc33780068043020c07f401da09e33da00cc03b0009005e75d83ed1ee9004600285470022005c00c4009800a151c02280091d85006601680c31ae1005e00280450066006400b8019000a00040ff861b007600140168088803300141f680110a8e00b4299852f0a62365c0388d7f1b220d2c63c4017800a151c2a2802d009a08047d140118032170c00b8011000a006c02280330a8e00b4216801d0a5a08040108f67025a3d9420680468043151c016861b133e1ec200ec8ed0033001401680a7000a011401980170a8a00b42a382011f4607fc24240178022001400d80450066151c2a2802d002e3d1429b85cb0a5a40fc0a2899f0105005e2e1903f085a005c00880050036151c2a2802d040200647b28095010d006600280450022170c023852d003600cc2a38545005a267c0368f67025a19c424d805904fe41ec0fb88fb19c5005e2e18011000a006c02280330a8e151401680730a6614bc79889951e81004600880050a8e00b40b98e050b861d8c296853307f21eb47b0843d19e1004600281ab008a00cc2a3802d002205cc7c980090b8614b4299886b001e3d82009c671017100460028045008d0026002854702e6032c79e400780ca195a002c011000a001c0b681b910ee00240a583010329002600281b902f2001c0b681a50011004629a8006801304bc00380a90009001e0148005800a002400387ef004d00260038027002200140048037008e1b5c09440078022002401b800703320452003c005000e02ec00280070a7e00242a187230631001e0038011000a002401b80130166026a009c15300f6073a003c009004a005c00980070066001405d849c8027004401b80ed0011004600280210022004c665800d01763bf2009c011004201bc0058cca8023008400480371996045459583911dfa0014004802100f6031a002c0110042002401b80131dfa04c4665811507620044010800500de002419c8037217e3c8429981af20a21d62009c31b002200840028009013e009c00c804e800b00440048021000a3bf40678ccb001a004c3b98327067e1b12009c0110042001477e80cf001200dc804806b0229001601080110012074c6658e470092308c00280b1007a3bc2008c0130066004c00e8035007e14d40088e41193a003401c4011806e125c00883ff0dea09a41c4802f10da0382008cc1d0022024477f4011983a00dc004910b0ff2150c0308421084e00440bd8161088900fe0048025006a007401b849d0072016c08a4039801219fc7204035803a002401b854103a600fc012804300a2001401a8e490a86149401c8e4c80a300942a08009006e32746668051027a330a021c009006e069c021805480a3125c19c868d0e3e41443ff82f1004d00fe01f8009063600dc42581150762051c2a189eb05d610843c5900123160fe4060855b00c203d4082403f8012074c2a08037007e00d40a3403f822a00740248009006e150c1d8854100420d346148c25007e0bac09e90510f16306c013878305e100e682880268027004c003800f003a04cc0238039004e002409980470a8600dc38f80610ea2022c02e80eb01e100e600480370026007424b8007001e00e42a189eb05d61084213878b0e9e40048c583f900a201842e08013000e003c0998021006e15c4351845d183a37840a18af5026a01dc14c4061985208fc781405d983608fc0784051800e))) (q (ReplayFast.packedGroup 4 0x4e00888a51f563664002801b07da3ebc0078045008e21ac7a490130a5e004c7d4400380220024007800507da01140188391000635d47ab80531bee003602b80468007001418a819f00220482000c0070012001400c800d005600040118003002a007c011801d1861007e1ff800f0576431c0fc8389073206ea00ac02b022e3362001c0050a8a000c68188a51a01000e0028545002a002400783ed0da2000c3bc86df003e31640fc8747032e06dc7d8814102d6062c031401f800a151400a800907da00644528c5b0a62059c0fc874701ca065c7d98355028202d403180bf03161464348401581ee367a000c007001a001400483ed0a8a000400a801f00e203640b4401f800a006c0cf40158056003c1f6801501ee006c3629009114a2efc68b81f901fa042c0cb83b51a1d0006007800507da089c000887d19c100560478cde801b001c008800500120fb403e8045008e008400780190232003480985c5002a1ecc36881b70f9e15a41d2801f209e3ee46808e1500ca0e640818938803f0f246ce4015803e006c00a882501b231ba006c545001a007c00d8d2e80430024007800507da15140228315008e003400d80cd002900362a287b30da21f3c1e48fb6801305240024007800a011400380328003000400e4007801a00141f680090a8e) (q (ReplayFast.packedGroup 3 0xc548098e01008e339c155852f00ae0e4c7bb40038012006400680030016001402280bd19c90036002836103ce0b5a001c009000a151400c80031ee622947b8800d00563ccc15d8c3c801b36040028045002e0c548098dff008e339429783fb1ede09fc47d81f720f5000e008800500120fb400c87911121000600880070012003c00283ed0a8a011419c80010006342c6868cfd18fa00c466d80852026066c00640038022001c00080050012151400c80031f5a369c020839118c614540b380af1f7e0294295819700cd000e0088009000a000c6cc88a51f56004c708831501f6079c7a4835518aa07fc0b3839b01c9) (ReplayFast.packedGroup 0 0x38c008800700320014022854500120fb4000800301d23dec0a680e71b06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36938 : (runProg 6 (evenMask 217) (s36938,get4 s36938 0) p36938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h69 h74 h85 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s36938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3872,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1330 u10 10),Z5812,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2150,(R Z6790 u77 77),Z2150,Z2150⟩,⟨Z2997,Z7355,Z2997,Z2997⟩⟩,⟨⟨Z378,Z5027,Z378,Z378⟩,⟨Z1472,(R Z6084 u70 70),Z1472,Z1472⟩,⟨(R u112 Z2287 112),(R (R Z6898 u70 70) u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R (R Z7466 u77 77) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z724,Z5226,Z724,Z724⟩,⟨(R u96 Z1646 96),(R Z6342 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),(R (R Z7013 u70 70) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3432,Z7594,Z3432,Z3432⟩⟩,⟨⟨Z1029,Z5540,Z1029,Z1029⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6620 u101 101),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2776,(R (R Z7129 u71 71) u101 101),Z2776,Z2776⟩,⟨Z3658,Z7761,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1363,Z5872,Z1363,Z1363⟩,⟨Z2189,(R Z6810 u101 101),Z2189,Z2189⟩,⟨Z3035,Z7382,Z3035,Z3035⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5070,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1520 32),(R Z6132 u71 71),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2342 u101 101),(R (R Z6936 u70 70) u77 77),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R Z3236 u55 55),Z7494,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z777,Z5258,Z777,Z777⟩,⟨Z1730,Z6412,Z1730,Z1730⟩,⟨(R u112 Z2482 112),(R Z7057 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,Z7616,Z3460,Z3460⟩⟩,⟨⟨(R Z1119 u21 21),Z5645,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1971 u101 101),Z6705,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7151 u71 71) u101 101),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3706,Z7790,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4843,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1400,Z5986,Z1400,Z1400⟩,⟨Z2229,Z6843,Z2229,Z2229⟩,⟨(R u116 Z3086 116),(R Z7413 u77 77),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z545,Z5137,Z545,Z545⟩,⟨(R u96 Z1559 96),Z6243,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R Z6958 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7530,Z3318,Z3318⟩⟩,⟨⟨Z920,Z5288,Z920,Z920⟩,⟨(R u51 Z1782 51),(R Z6502 u101 101),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2558 113),(R (R Z7077 u71 71) u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3528,Z7700,Z3528,Z3528⟩⟩,⟨⟨(R u32 Z1209 32),Z5692,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),(R Z6729 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2930 113),(R (R Z7299 u77 77) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3787,Z7826,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z309,Z4912,Z309,Z309⟩,⟨(R u32 Z1425 32),(R Z6040 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z6866,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3144,(R Z7444 u77 77),Z3144,Z3144⟩⟩,⟨⟨Z616,Z5164,Z616,Z616⟩,⟨(R u96 Z1605 96),(R Z6298 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z6991 u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z7559,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5368,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1845,(R Z6569 u101 101),Z1845,Z1845⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7098 u71 71),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3614,(R Z7733 u101 101),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5733,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6765,Z2084,Z2084⟩,⟨Z2973,Z7322,Z2973,Z2973⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u74 Z1339 74),Z5816,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2164,Z6795,Z2164,Z2164⟩,⟨Z3005,Z7365,Z3005,Z3005⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z5057,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1482,(R Z6094 u70 70),Z1482,Z1482⟩,⟨Z2304,(R Z6918 u70 70),Z2304,Z2304⟩,⟨Z3193,(R Z7472 u77 77),Z3193,Z3193⟩⟩,⟨⟨Z738,Z5232,Z738,Z738⟩,⟨(R u96 Z1650 96),Z6362,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2468 48),(R Z7019 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3437,Z7598,Z3437,Z3437⟩⟩,⟨⟨(R u116 Z1035 116),Z5586,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1924,(R Z6627 u101 101),Z1924,Z1924⟩,⟨(R Z2781 u117 117),(R Z7135 u71 71),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3665,Z7768,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z147,Z4770,Z147,Z147⟩,⟨Z1375,(R Z5923 u101 101),Z1375,Z1375⟩,⟨Z2205,Z6816,Z2205,Z2205⟩,⟨(R Z3046 u115 115),Z7397,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z519,Z5083,Z519,Z519⟩,⟨(R u32 Z1531 32),(R Z6142 u71 71),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6941 u70 70) u77 77),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u119 Z3255 119),Z7500,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5262,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6418 u101 101),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R Z7061 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,Z7626,Z3489,Z3489⟩⟩,⟨⟨(R u85 Z1130 85),Z5657,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z6713 u70 70) u71 71),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R Z2864 u55 55),(R Z7157 u71 71),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3716,(R Z7798 u101 101),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4854,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1404,Z6004,Z1404,Z1404⟩,⟨Z2233,(R Z6848 u101 101),Z2233,Z2233⟩,⟨Z3108,(R Z7418 u77 77),Z3108,Z3108⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5141,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z6258,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R Z6963 u70 70) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,Z7536,Z3323,Z3323⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5298,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1787 u33 33),Z6516,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R Z7082 u71 71),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,⟨Z3553,(R Z7705 u101 101),Z3553,Z3553⟩⟩,⟨⟨(R u32 Z1218 32),Z5699,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R Z6734 u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2937 113),(R Z7305 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3816,Z7848,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z4928,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1432 32),(R Z6048 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z6877,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),(R Z7450 u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z634,Z5183,Z634,Z634⟩,⟨(R u32 Z1627 32),(R Z6313 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),(R Z6996 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,Z7566,Z3378,Z3378⟩⟩,⟨⟨(R Z1014 u52 52),Z5453,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1850 116),Z6574,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2734,(R Z7104 u71 71),Z2734,Z2734⟩,⟨Z3618,Z7739,Z3618,Z3618⟩⟩,⟨⟨Z1284,Z5745,Z1284,Z1284⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6771 u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7327,Z2984,Z2984⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u74 Z1343 74),Z5852,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2169 74),Z6799,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u51 Z3016 51),(R Z7370 u101 101),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z497 74),Z5062,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1497 85),(R Z6108 u71 71),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2310,(R (R Z6924 u70 70) u101 101),Z2310,Z2310⟩,⟨Z3207,(R Z7482 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z747,Z5240,Z747,Z747⟩,⟨(R u96 Z1654 96),Z6374,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),(R Z7029 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3446,Z7604,Z3446,Z3446⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5597,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1931,Z6648,Z1931,Z1931⟩,⟨(R Z2785 u117 117),(R Z7140 u71 71),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3677,(R Z7774 u101 101),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z162,Z4778,Z162,Z162⟩,⟨Z1388,(R Z5954 u70 70),Z1388,Z1388⟩,⟨Z2217,(R Z6831 u101 101),Z2217,Z2217⟩,⟨(R Z3051 u115 115),(R Z7402 u77 77),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z530,Z5100,Z530,Z530⟩,⟨(R u32 Z1535 32),(R Z6160 u71 71),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R Z6946 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7515,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5266,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6432,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7067 u71 71),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3496,Z7688,Z3496,Z3496⟩⟩,⟨⟨(R u85 Z1175 85),Z5666,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1990,(R Z6718 u70 70),Z1990,Z1990⟩,⟨(R u119 Z2869 119),(R Z7170 u71 71),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3756,(R Z7809 u101 101),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z263,Z4874,Z263,Z263⟩,⟨Z1408,Z6020,Z1408,Z1408⟩,⟨Z2238,Z6854,Z2238,Z2238⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7434 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z5145,Z565,Z565⟩,⟨(R u32 Z1580 32),Z6274,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2389 112),(R Z6969 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,(R Z7541 u101 101),Z3327,Z3327⟩⟩,⟨⟨(R u51 Z946 51),Z5306,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6542,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2669 116),(R (R Z7087 u71 71) u101 101),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3560,(R Z7711 u101 101),Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1235 96),Z5706,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R Z6739 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z7310,Z2958,Z2958⟩,Z3827⟩⟩,⟨⟨⟨Z353,Z4933,Z353,Z353⟩,⟨(R u96 Z1446 96),(R Z6062 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R (R Z6887 u70 70) u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,(R Z7454 u77 77),Z3163,Z3163⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5189,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),(R (R Z6320 u77 77) u101 101),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2433 112),(R (R Z7001 u70 70) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,Z7581,Z3392,Z3392⟩⟩,⟨⟨(R u116 Z1019 116),Z5479,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1856 116),Z6591,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2754,(R Z7119 u71 71),Z2754,Z2754⟩,⟨Z3633,(R Z7745 u101 101),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5785,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6778,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2989,Z7343,Z2989,Z2989⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u74 Z1352 74),Z5865,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2177 74),Z6805,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3028,(R Z7376 u101 101),Z3028,Z3028⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5066,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1505,(R Z6118 u71 71),Z1505,Z1505⟩,⟨Z2314,(R Z6930 u70 70),Z2314,Z2314⟩,⟨Z3223,Z7490,Z3223,Z3223⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5252,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1658 96),Z6396,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),(R Z7036 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,(R Z7610 u101 101),Z3452,Z3452⟩⟩,⟨⟨Z1108,Z5622,Z1108,Z1108⟩,⟨Z1943,Z6684,Z1943,Z1943⟩,⟨(R u119 Z2833 119),(R (R Z7145 u71 71) u101 101),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3699,Z7780,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z184,Z4782,Z184,Z184⟩,⟨Z1395,Z5968,Z1395,Z1395⟩,⟨Z2224,Z6838,Z2224,Z2224⟩,⟨Z3075,(R Z7408 u77 77),Z3075,Z3075⟩⟩,⟨⟨(R Z535 u9 9),Z5122,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1549 96),(R Z6234 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z6951 u70 70) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7522,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5280,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z6446,Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R (R Z7072 u71 71) u77 77),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3510,Z7695,Z3510,Z3510⟩⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5679,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2020 119),(R (R Z6723 u70 70) u101 101),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2921 113),(R Z7294 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3761,(R Z7816 u101 101),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4900,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1412,Z6028,Z1412,Z1412⟩,⟨(R u48 Z2243 48),(R Z6860 u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7439 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z5158,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1600 96),Z6290,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z6984 u70 70) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7547,Z3335,Z3335⟩⟩,⟨⟨Z967,Z5310,Z967,Z967⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,⟨(R u116 Z2673 116),(R Z7093 u71 71),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3572,Z7724,Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1244 96),Z5720,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R Z6745 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7315,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3831⟩⟩,⟨⟨⟨Z359,Z5003,Z359,Z359⟩,⟨(R u96 Z1456 96),(R (R Z6072 u70 70) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R (R Z6892 u70 70) u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,(R Z7460 u77 77),Z3175,Z3175⟩⟩,⟨⟨(R Z694 u10 10),Z5211,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),(R Z6330 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R Z7007 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7588,Z3397,Z3397⟩⟩,⟨⟨(R u116 Z1024 116),Z5508,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1864 116),(R Z6604 u101 101),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2771,(R Z7125 u71 71),Z2771,Z2771⟩,⟨Z3641,Z7751,Z3641,Z3641⟩⟩,⟨⟨Z1309,Z5801,Z1309,Z1309⟩,⟨Z2136,(R Z6783 u77 77),Z2136,Z2136⟩,⟨Z2993,Z7351,Z2993,Z2993⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3873,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1333 u10 10),Z5813,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2153,(R Z6791 u77 77),Z2153,Z2153⟩,⟨Z2998,Z7360,Z2998,Z2998⟩⟩,⟨⟨Z379,Z5042,Z379,Z379⟩,⟨Z1476,(R Z6090 u70 70),Z1476,Z1476⟩,⟨Z2295,(R (R Z6899 u70 70) u71 71),Z2295,Z2295⟩,⟨Z3182,(R (R Z7467 u77 77) u101 101),Z3182,Z3182⟩⟩,⟨⟨Z735,Z5227,Z735,Z735⟩,⟨(R u96 Z1647 96),(R Z6344 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R (R Z7014 u70 70) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z7595,Z3433,Z3433⟩⟩,⟨⟨(R u116 Z1030 116),Z5541,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6624 u101 101),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2777,(R Z7130 u71 71),Z2777,Z2777⟩,⟨Z3660,Z7762,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R Z5879 u70 70),Z1371,Z1371⟩,⟨Z2202,Z6811,Z2202,Z2202⟩,⟨Z3038,Z7389,Z3038,Z3038⟩⟩,⟨⟨Z512,Z5071,Z512,Z512⟩,⟨(R u32 Z1521 32),(R Z6134 u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z6937 u70 70) u77 77),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u119 Z3248 119),Z7496,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5259,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6413,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z7058 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3462,Z7617,Z3462,Z3462⟩⟩,⟨⟨(R u85 Z1122 85),Z5649,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6707,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7153 u71 71),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3708,Z7794,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4844,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1401,Z5992,Z1401,Z1401⟩,⟨Z2230,Z6845,Z2230,Z2230⟩,⟨(R u116 Z3092 116),(R Z7414 u77 77),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z548,Z5138,Z548,Z548⟩,⟨(R u96 Z1560 96),Z6244,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R Z6960 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,(R Z7531 u101 101),Z3319,Z3319⟩⟩,⟨⟨Z922,Z5289,Z922,Z922⟩,⟨Z1783,(R Z6504 u101 101),Z1783,Z1783⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7079 u71 71) u77 77),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3534,Z7702,Z3534,Z3534⟩⟩,⟨⟨(R u32 Z1212 32),Z5693,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),(R Z6730 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2933 113),(R Z7300 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3789,Z7831,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z310,Z4916,Z310,Z310⟩,⟨(R u32 Z1426 32),(R (R Z6042 u70 70) u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z6867,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3150,(R (R Z7445 u77 77) u101 101),Z3150,Z3150⟩⟩,⟨⟨Z621,Z5167,Z621,Z621⟩,⟨(R u96 Z1606 96),(R Z6300 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R Z6992 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3359,Z7560,Z3359,Z3359⟩⟩,⟨⟨Z989,Z5388,Z989,Z989⟩,⟨Z1846,(R Z6570 u101 101),Z1846,Z1846⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z7099 u71 71) u101 101),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3615,Z7734,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5738,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6766,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,Z7323,Z2978,Z2978⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1340,Z5837,Z1340,Z1340⟩,⟨(R u74 Z2166 74),Z6796,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u51 Z3007 51),Z7367,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z5058,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1485,(R Z6098 u70 70),Z1485,Z1485⟩,⟨Z2305,(R Z6919 u70 70),Z2305,Z2305⟩,⟨Z3201,(R Z7473 u77 77),Z3201,Z3201⟩⟩,⟨⟨Z739,Z5233,Z739,Z739⟩,⟨(R u96 Z1651 96),Z6365,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),(R Z7020 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,Z7600,Z3439,Z3439⟩⟩,⟨⟨Z1036,Z5589,Z1036,Z1036⟩,⟨Z1925,(R Z6628 u101 101),Z1925,Z1925⟩,⟨(R Z2782 u117 117),(R Z7136 u71 71),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3666,(R Z7769 u101 101),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z152,Z4773,Z152,Z152⟩,⟨Z1376,Z5934,Z1376,Z1376⟩,⟨Z2209,Z6817,Z2209,Z2209⟩,⟨(R Z3047 u115 115),(R Z7398 u77 77),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z521,Z5091,Z521,Z521⟩,⟨(R u32 Z1532 32),(R Z6144 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z6943 u70 70) u77 77),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3260,Z7512,Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5263,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6420 u101 101),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2508 113),(R Z7063 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,Z7630,Z3491,Z3491⟩⟩,⟨⟨(R Z1147 u70 70),Z5658,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1976 u70 70),(R Z6715 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7164 u71 71),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,⟨Z3719,(R Z7800 u101 101),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z258,Z4869,Z258,Z258⟩,⟨Z1405,Z6010,Z1405,Z1405⟩,⟨Z2235,Z6849,Z2235,Z2235⟩,⟨Z3109,(R Z7420 u77 77),Z3109,Z3109⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5142,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),(R Z6262 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R Z6964 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z7537,Z3324,Z3324⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5303,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1796,Z6526,Z1796,Z1796⟩,⟨(R u116 Z2666 116),(R Z7084 u71 71),(R u116 Z2666 116),(R u116 Z2666 116)⟩,⟨Z3555,(R Z7707 u101 101),Z3555,Z3555⟩⟩,⟨⟨(R u32 Z1219 32),Z5700,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R Z6735 u71 71),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2939 113),(R Z7306 u77 77),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3817,Z7852,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4929,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1440 96),(R Z6050 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6882,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u117 117),(R Z7451 u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5184,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6314 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R Z6998 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3380,Z7578,Z3380,Z3380⟩⟩,⟨⟨(R Z1015 u52 52),Z5455,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1851,Z6575,Z1851,Z1851⟩,⟨Z2748,(R Z7105 u71 71),Z2748,Z2748⟩,⟨Z3619,Z7740,Z3619,Z3619⟩⟩,⟨⟨Z1293,Z5746,Z1293,Z1293⟩,⟨Z2110,Z6772,Z2110,Z2110⟩,⟨Z2985,Z7329,Z2985,Z2985⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u74 Z1347 74),Z5859,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2170,Z6801,Z2170,Z2170⟩,⟨(R u51 Z3017 51),(R Z7372 u101 101),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u74 Z498 74),Z5063,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1499,(R (R Z6110 u71 71) u77 77),Z1499,Z1499⟩,⟨Z2311,(R Z6925 u70 70),Z2311,Z2311⟩,⟨Z3208,(R Z7486 u77 77),Z3208,Z3208⟩⟩,⟨⟨Z748,Z5242,Z748,Z748⟩,⟨(R u96 Z1655 96),Z6382,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),(R Z7030 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3447,(R Z7605 u101 101),Z3447,Z3447⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5599,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1934,Z6650,Z1934,Z1934⟩,⟨(R u119 Z2821 119),(R Z7142 u71 71),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3680,(R Z7775 u101 101),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z163,Z4779,Z163,Z163⟩,⟨Z1389,(R Z5956 u70 70),Z1389,Z1389⟩,⟨Z2218,Z6832,Z2218,Z2218⟩,⟨Z3052,(R (R Z7403 u77 77) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z531,Z5103,Z531,Z531⟩,⟨(R u96 Z1546 96),(R Z6162 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R Z6948 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7517,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z883,Z5267,Z883,Z883⟩,⟨(R (R Z1761 u66 66) u97 97),Z6440,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7068 u71 71) u77 77),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3500,(R Z7689 u101 101),Z3500,Z3500⟩⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5671,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1992,(R Z6720 u70 70),Z1992,Z1992⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7171 u71 71),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,⟨Z3758,(R Z7810 u101 101),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z267,Z4875,Z267,Z267⟩,⟨Z1409,Z6022,Z1409,Z1409⟩,⟨Z2239,Z6855,Z2239,Z2239⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7435 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z5146,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1581 32),Z6282,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2390 112),(R Z6970 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,(R Z7543 u101 101),Z3328,Z3328⟩⟩,⟨⟨(R u51 Z954 51),Z5307,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6544,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2670 116),(R Z7088 u71 71),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3561,Z7713,Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1236 96),Z5707,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R (R Z6740 u71 71) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,Z7311,Z2959,Z2959⟩,Z3828⟩⟩,⟨⟨⟨Z354,Z4935,Z354,Z354⟩,⟨(R u96 Z1450 96),(R Z6064 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R (R Z6888 u70 70) u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3164,(R Z7456 u77 77),Z3164,Z3164⟩⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨(R u32 Z1636 32),(R Z6322 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),(R Z7002 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7583,Z3393,Z3393⟩⟩,⟨⟨Z1021,Z5480,Z1021,Z1021⟩,⟨Z1859,Z6594,Z1859,Z1859⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7120 u71 71) u101 101),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3635,(R Z7746 u101 101),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5788,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6779 u77 77),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2990,Z7344,Z2990,Z2990⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u74 Z1353 74),Z5866,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2180 74),Z6807,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3029,Z7378,Z3029,Z3029⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5067,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u85 Z1507 85),(R Z6120 u71 71),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2315,(R (R Z6932 u70 70) u77 77),Z2315,Z2315⟩,⟨(R Z3233 u55 55),Z7491,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z773 u77 77),Z5253,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1712,Z6398,Z1712,Z1712⟩,⟨(R u112 Z2479 112),(R (R Z7053 u71 71) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,(R Z7611 u101 101),Z3454,Z3454⟩⟩,⟨⟨Z1113,Z5623,Z1113,Z1113⟩,⟨Z1948,Z6686,Z1948,Z1948⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z7147 u71 71) u101 101),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3701,Z7781,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z185,Z4821,Z185,Z185⟩,⟨Z1397,(R Z5970 u77 77),Z1397,Z1397⟩,⟨Z2226,Z6839,Z2226,Z2226⟩,⟨(R Z3077 u52 52),(R Z7409 u77 77),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z536 u9 9),Z5127,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1556 96),Z6238,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R Z6952 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7523 u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5281,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u51 Z1771 51),Z6448,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2555 113),(R (R Z7073 u71 71) u77 77),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,Z7696,Z3512,Z3512⟩⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5682,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z6724 u70 70),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u113 Z2924 113),(R Z7296 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3762,(R Z7817 u101 101),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z305,Z4903,Z305,Z305⟩,⟨(R u32 Z1418 32),(R (R Z6030 u70 70) u71 71),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),(R Z6861 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3132,(R Z7441 u77 77),Z3132,Z3132⟩⟩,⟨⟨(R u74 Z593 74),Z5160,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1601 96),Z6292,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z6985 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7550,Z3337,Z3337⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5311,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1839 u52 52),Z6564,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2674 116),(R Z7094 u71 71),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3589,Z7725,Z3589,Z3589⟩⟩,⟨⟨(R u96 Z1245 96),Z5722,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R Z6746 u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7318,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3832⟩⟩,⟨⟨⟨Z360,Z5007,Z360,Z360⟩,⟨(R u96 Z1457 96),(R Z6074 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z6893 u70 70) u71 71) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3176,(R (R Z7461 u77 77) u101 101),Z3176,Z3176⟩⟩,⟨⟨(R Z697 u10 10),Z5213,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1643 96),(R Z6332 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),(R Z7008 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,(R Z7589 u101 101),Z3399,Z3399⟩⟩,⟨⟨(R u116 Z1025 116),Z5516,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1866,(R Z6610 u101 101),Z1866,Z1866⟩,⟨Z2773,(R Z7126 u71 71),Z2773,Z2773⟩,⟨Z3651,Z7752,Z3651,Z3651⟩⟩,⟨⟨Z1311,Z5807,Z1311,Z1311⟩,⟨Z2138,(R Z6784 u77 77),Z2138,Z2138⟩,⟨Z2994,Z7352,Z2994,Z2994⟩,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u74 Z1336 74),Z5814,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2159 u10 10),(R Z6792 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2999,(R Z7362 u101 101),Z2999,Z2999⟩⟩,⟨⟨Z398,Z5053,Z398,Z398⟩,⟨Z1478,(R Z6092 u70 70),Z1478,Z1478⟩,⟨Z2300,(R (R Z6900 u70 70) u71 71),Z2300,Z2300⟩,⟨Z3184,(R Z7469 u77 77),Z3184,Z3184⟩⟩,⟨⟨Z736,Z5230,Z736,Z736⟩,⟨(R u96 Z1648 96),(R Z6346 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),(R (R Z7015 u70 70) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3434,Z7596,Z3434,Z3434⟩⟩,⟨⟨(R u116 Z1031 116),Z5561,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6625 u101 101),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2778,(R Z7132 u71 71),Z2778,Z2778⟩,⟨Z3661,Z7766,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z4767,Z141,Z141⟩,⟨Z1372,(R Z5883 u71 71),Z1372,Z1372⟩,⟨Z2203,Z6813,Z2203,Z2203⟩,⟨Z3041,Z7390,Z3041,Z3041⟩⟩,⟨⟨Z517,Z5072,Z517,Z517⟩,⟨(R u32 Z1522 32),(R (R Z6138 u71 71) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2344 u77 77),(R (R (R Z6938 u70 70) u77 77) u101 101),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3250,Z7498,Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5260,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1734 u33 33),Z6414,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2484 112),(R Z7059 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,Z7624,Z3465,Z3465⟩⟩,⟨⟨(R u85 Z1126 85),Z5651,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1973 u70 70) u101 101),Z6710,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2840,(R Z7155 u71 71),Z2840,Z2840⟩,⟨Z3710,Z7795,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4848,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1402,Z5994,Z1402,Z1402⟩,⟨Z2231,Z6846,Z2231,Z2231⟩,⟨Z3101,(R (R Z7415 u77 77) u101 101),Z3101,Z3101⟩⟩,⟨⟨Z557,Z5139,Z557,Z557⟩,⟨(R u96 Z1561 96),Z6250,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z6961 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,Z7532,Z3321,Z3321⟩⟩,⟨⟨Z927,Z5290,Z927,Z927⟩,⟨(R u51 Z1784 51),Z6506,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7080 u71 71) u77 77),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3536,Z7703,Z3536,Z3536⟩⟩,⟨⟨(R u32 Z1215 32),Z5695,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),(R Z6732 u71 71),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2934 113),(R Z7302 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3810,Z7832,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z318,Z4923,Z318,Z318⟩,⟨(R u32 Z1430 32),(R (R Z6044 u70 70) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z6875,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u117 117),(R Z7446 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z622,Z5173,Z622,Z622⟩,⟨(R u96 Z1607 96),(R Z6306 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R (R Z6993 u70 70) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3372,Z7564,Z3372,Z3372⟩⟩,⟨⟨Z990,Z5414,Z990,Z990⟩,⟨(R u116 Z1847 116),(R Z6571 u101 101),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7100 u71 71),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3616,Z7736,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5743,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6769,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z7324 u101 101),Z2979,Z2979⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u74 Z1341 74),Z5845,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2167,Z6797,Z2167,Z2167⟩,⟨(R u51 Z3008 51),Z7368,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z404 u71 71),Z5059,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R Z1488 u21 21),(R Z6100 u70 70),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2306,(R Z6922 u70 70),Z2306,Z2306⟩,⟨Z3205,(R Z7480 u77 77),Z3205,Z3205⟩⟩,⟨⟨Z740,Z5236,Z740,Z740⟩,⟨(R u96 Z1652 96),Z6367,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R Z7021 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3443,Z7602,Z3443,Z3443⟩⟩,⟨⟨(R u85 Z1070 85),Z5594,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1929,Z6636,Z1929,Z1929⟩,⟨(R Z2783 u117 117),(R (R Z7137 u71 71) u101 101),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3668,(R Z7771 u101 101),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z158,Z4775,Z158,Z158⟩,⟨Z1380,Z5943,Z1380,Z1380⟩,⟨Z2212,Z6829,Z2212,Z2212⟩,⟨(R Z3049 u115 115),(R Z7400 u77 77),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z522,Z5093,Z522,Z522⟩,⟨(R u32 Z1533 32),(R Z6150 u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),(R (R Z6944 u70 70) u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7513,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5264,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z6422,Z1749,Z1749⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7065 u71 71),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3493,Z7631,Z3493,Z3493⟩⟩,⟨⟨Z1148,Z5661,Z1148,Z1148⟩,⟨Z1977,(R (R Z6716 u70 70) u77 77),Z1977,Z1977⟩,⟨(R Z2866 u52 52),(R Z7165 u71 71),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3724,(R Z7801 u101 101),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z261,Z4870,Z261,Z261⟩,⟨Z1406,Z6012,Z1406,Z1406⟩,⟨Z2236,Z6851,Z2236,Z2236⟩,⟨Z3115,(R Z7421 u77 77),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z5143,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1576 32),(R Z6264 u101 101),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),(R Z6966 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,Z7538,Z3325,Z3325⟩⟩,⟨⟨Z936,Z5304,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),Z6528,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 Z2667 116),(R Z7085 u71 71),(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3557,(R Z7709 u101 101),Z3557,Z3557⟩⟩,⟨⟨(R u32 Z1221 32),Z5701,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R Z6737 u71 71),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2942,Z7307,Z2942,Z2942⟩,Z3823⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4931,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1444 96),(R Z6058 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2266,Z6883,Z2266,Z2266⟩,⟨(R Z3157 u117 117),(R Z7452 u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5185,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),(R Z6315 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),(R Z6999 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,Z7579,Z3384,Z3384⟩⟩,⟨⟨Z1016,Z5459,Z1016,Z1016⟩,⟨(R u116 Z1852 116),Z6584,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2749,(R Z7106 u71 71),Z2749,Z2749⟩,⟨Z3620,(R Z7741 u101 101),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5749,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2121,Z6776,Z2121,Z2121⟩,⟨Z2987,Z7330,Z2987,Z2987⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u74 Z1349 74),Z5862,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2171 74),Z6803,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u51 Z3019 51),(R Z7374 u101 101),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u74 Z501 74),Z5064,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1501 85),(R (R Z6112 u71 71) u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2312,(R Z6927 u70 70),Z2312,Z2312⟩,⟨Z3210,(R Z7487 u77 77),Z3210,Z3210⟩⟩,⟨⟨Z749,Z5247,Z749,Z749⟩,⟨(R u96 Z1656 96),Z6384,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),(R Z7034 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3449,(R Z7607 u101 101),Z3449,Z3449⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5603,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1937,Z6678,Z1937,Z1937⟩,⟨(R u119 Z2822 119),(R Z7143 u71 71),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3688,Z7777,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z164,Z4780,Z164,Z164⟩,⟨Z1390,(R Z5958 u71 71),Z1390,Z1390⟩,⟨Z2219,Z6834,Z2219,Z2219⟩,⟨Z3055,(R Z7404 u77 77),Z3055,Z3055⟩⟩,⟨⟨(R Z533 u9 9),Z5104,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1547 96),(R Z6166 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),(R Z6949 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7520,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z894,Z5272,Z894,Z894⟩,⟨(R (R Z1762 u66 66) u97 97),Z6442,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7069 u71 71) u77 77),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3501,Z7690,Z3501,Z3501⟩⟩,⟨⟨(R u119 Z1181 119),Z5675,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2002 u55 55),(R Z6721 u70 70),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7172 u71 71),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,⟨Z3759,(R Z7811 u101 101),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4878,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1410,Z6024,Z1410,Z1410⟩,⟨Z2240,(R Z6856 u101 101),Z2240,Z2240⟩,⟨(R Z3128 u57 57),(R (R Z7436 u77 77) u101 101),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z5147,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1582 32),Z6284,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z6982 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7544 u101 101),Z3331,Z3331⟩⟩,⟨⟨(R u51 Z956 51),Z5308,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1818,Z6550,Z1818,Z1818⟩,⟨(R u116 Z2671 116),(R Z7090 u71 71),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3564,Z7716,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1238 96),Z5712,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R Z6741 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R Z7312 u101 101),Z2962,Z2962⟩,Z3829⟩⟩,⟨⟨⟨Z356,Z4996,Z356,Z356⟩,⟨(R u96 Z1451 96),(R Z6066 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R (R Z6890 u70 70) u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3166,(R Z7458 u77 77),Z3166,Z3166⟩⟩,⟨⟨Z679,Z5197,Z679,Z679⟩,⟨(R u32 Z1638 32),(R Z6324 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2435 112),(R Z7004 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7585,Z3394,Z3394⟩⟩,⟨⟨(R u116 Z1022 116),Z5501,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1860 116),Z6598,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7121 u71 71),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3637,(R Z7747 u101 101),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5797,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6780 u77 77),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2991,(R Z7345 u101 101),Z2991,Z2991⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4751,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,Z5870,Z1355,Z1355⟩,⟨(R u74 Z2182 74),Z6808,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3031,Z7380,Z3031,Z3031⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5068,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u85 Z1510 85),(R Z6126 u71 71),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2327,(R (R Z6933 u70 70) u77 77),Z2327,Z2327⟩,⟨Z3234,Z7492,Z3234,Z3234⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5256,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1723,Z6400,Z1723,Z1723⟩,⟨(R u112 Z2480 112),(R Z7054 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,Z7613,Z3455,Z3455⟩⟩,⟨⟨Z1114,Z5624,Z1114,Z1114⟩,⟨Z1962,Z6688,Z1962,Z1962⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7149 u71 71) u101 101),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3703,Z7788,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z186,Z4833,Z186,Z186⟩,⟨Z1398,Z5974,Z1398,Z1398⟩,⟨Z2227,(R Z6840 u101 101),Z2227,Z2227⟩,⟨(R Z3078 u52 52),(R Z7410 u77 77),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z538 u9 9),Z5132,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1557 96),Z6241,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R Z6954 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7524,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5283,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1773 51),Z6496,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2556 113),(R (R (R Z7074 u71 71) u77 77) u101 101),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3514,(R Z7697 u101 101),Z3514,Z3514⟩⟩,⟨⟨(R u119 Z1192 119),Z5687,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2038 48),(R Z6726 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),(R Z7297 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3763,Z7824,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z307,Z4904,Z307,Z307⟩,⟨(R u32 Z1419 32),(R (R Z6032 u70 70) u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R Z6862 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3137,(R Z7442 u77 77),Z3137,Z3137⟩⟩,⟨⟨(R u74 Z605 74),Z5162,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1603 96),(R Z6294 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R Z6987 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3339,Z7551,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5312,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1843 u52 52),Z6566,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7096 u71 71),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3595,Z7730,Z3595,Z3595⟩⟩,⟨⟨(R u96 Z1247 96),Z5723,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R Z6747 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7319,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3842⟩⟩,⟨⟨⟨Z372,Z5022,Z372,Z372⟩,⟨(R u96 Z1458 96),(R Z6076 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R (R Z6894 u70 70) u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3179,(R (R Z7463 u77 77) u101 101),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z716 74),Z5217,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1644 96),(R Z6338 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R (R Z7009 u70 70) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3424,Z7590,Z3424,Z3424⟩⟩,⟨⟨Z1027,Z5531,Z1027,Z1027⟩,⟨Z1873,(R Z6612 u101 101),Z1873,Z1873⟩,⟨Z2774,(R Z7127 u71 71),Z2774,Z2774⟩,⟨Z3653,Z7753,Z3653,Z3653⟩⟩,⟨⟨Z1312,Z5809,Z1312,Z1312⟩,⟨Z2141,(R (R Z6785 u77 77) u101 101),Z2141,Z2141⟩,⟨Z2995,Z7353,Z2995,Z2995⟩,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1337,Z5815,Z1337,Z1337⟩,⟨(R Z2162 u10 10),Z6793,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u51 Z3004 51),Z7363,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z5056,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1479,(R Z6093 u70 70),Z1479,Z1479⟩,⟨Z2302,(R (R Z6917 u70 70) u77 77),Z2302,Z2302⟩,⟨Z3189,(R Z7471 u77 77),Z3189,Z3189⟩⟩,⟨⟨Z737,Z5231,Z737,Z737⟩,⟨(R u96 Z1649 96),(R Z6348 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),(R Z7017 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,(R Z7597 u101 101),Z3436,Z3436⟩⟩,⟨⟨(R u116 Z1034 116),Z5583,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6626 u101 101),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2780,(R Z7134 u71 71),Z2780,Z2780⟩,⟨Z3663,Z7767,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z146,Z4769,Z146,Z146⟩,⟨Z1374,(R Z5895 u77 77),Z1374,Z1374⟩,⟨Z2204,Z6815,Z2204,Z2204⟩,⟨Z3044,Z7395,Z3044,Z3044⟩⟩,⟨⟨Z518,Z5077,Z518,Z518⟩,⟨(R u32 Z1523 32),(R (R Z6140 u71 71) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z6939 u70 70) u77 77),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u119 Z3252 119),Z7499,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5261,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6415,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R (R Z7060 u71 71) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,Z7625,Z3488,Z3488⟩⟩,⟨⟨(R u85 Z1128 85),Z5652,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1974 u70 70) u101 101),Z6712,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7156 u71 71),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,⟨Z3715,Z7796,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4850,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1403,Z6002,Z1403,Z1403⟩,⟨Z2232,Z6847,Z2232,Z2232⟩,⟨Z3105,(R Z7416 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5140,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),Z6254,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R Z6962 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,Z7534,Z3322,Z3322⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5293,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u51 Z1785 51),Z6508,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7081 u71 71) u77 77),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3540,Z7704,Z3540,Z3540⟩⟩,⟨⟨(R u32 Z1216 32),Z5697,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R (R Z6733 u71 71) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R Z7304 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3813,Z7846,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z320,Z4926,Z320,Z320⟩,⟨(R u32 Z1431 32),(R Z6046 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6876,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u117 117),(R Z7448 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z628,Z5178,Z628,Z628⟩,⟨(R u96 Z1608 96),(R Z6310 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z6994 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,Z7565,Z3375,Z3375⟩⟩,⟨⟨Z992,Z5417,Z992,Z992⟩,⟨Z1848,Z6573,Z1848,Z1848⟩,⟨(R u116 Z2680 116),(R Z7102 u71 71),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3617,Z7738,Z3617,Z3617⟩⟩,⟨⟨Z1281,Z5744,Z1281,Z1281⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6770,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z7325,Z2982,Z2982⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1342,Z5849,Z1342,Z1342⟩,⟨Z2168,(R Z6798 u101 101),Z2168,Z2168⟩,⟨Z3009,Z7369,Z3009,Z3009⟩⟩,⟨⟨(R Z405 u70 70),Z5060,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1490 u21 21),(R Z6106 u71 71),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2308,(R Z6923 u70 70),Z2308,Z2308⟩,⟨Z3206,(R Z7481 u77 77),Z3206,Z3206⟩⟩,⟨⟨Z743,Z5238,Z743,Z743⟩,⟨(R u96 Z1653 96),(R Z6370 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),(R Z7028 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3445,Z7603,Z3445,Z3445⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5596,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1930,Z6646,Z1930,Z1930⟩,⟨(R Z2784 u117 117),(R Z7138 u71 71),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3670,(R Z7773 u101 101),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z159,Z4776,Z159,Z159⟩,⟨Z1383,Z5951,Z1383,Z1383⟩,⟨Z2214,Z6830,Z2214,Z2214⟩,⟨(R Z3050 u115 115),(R Z7401 u77 77),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z529,Z5097,Z529,Z529⟩,⟨(R u32 Z1534 32),(R Z6158 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R (R Z6945 u70 70) u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7514 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5265,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u97 97),Z6424,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7066 u71 71),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3495,Z7632,Z3495,Z3495⟩⟩,⟨⟨(R Z1173 u55 55),Z5662,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1981,(R Z6717 u70 70),Z1981,Z1981⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7166 u71 71),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,⟨Z3725,(R Z7802 u101 101),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z262,Z4871,Z262,Z262⟩,⟨Z1407,Z6018,Z1407,Z1407⟩,⟨Z2237,Z6853,Z2237,Z2237⟩,⟨Z3121,(R Z7422 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5144,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z6266,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R Z6968 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,(R Z7539 u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u51 Z945 51),Z5305,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6538 u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2668 116),(R Z7086 u71 71),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3559,(R Z7710 u101 101),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1229 96),Z5704,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z6738 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z7309,Z2946,Z2946⟩,Z3826⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4932,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1445 96),(R Z6060 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R (R Z6885 u70 70) u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R (R Z7453 u77 77) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5186,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),(R (R Z6318 u77 77) u101 101),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),(R Z7000 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,(R Z7580 u101 101),Z3385,Z3385⟩⟩,⟨⟨Z1018,Z5476,Z1018,Z1018⟩,⟨(R u116 Z1854 116),Z6589,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2750,(R Z7118 u71 71),Z2750,Z2750⟩,⟨Z3632,(R Z7743 u101 101),Z3632,Z3632⟩⟩,⟨⟨(R Z1302 u81 81),Z5750,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z2130 u97 97),Z6777,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2988,Z7331,Z2988,Z2988⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u74 Z1350 74),Z5864,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2172 74),Z6804,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3026,(R Z7375 u101 101),Z3026,Z3026⟩⟩,⟨⟨(R u74 Z504 74),Z5065,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1503 85),(R Z6114 u71 71),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2313,(R Z6929 u70 70),Z2313,Z2313⟩,⟨Z3211,(R Z7488 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5249,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1657 96),Z6390,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),(R Z7035 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3451,(R Z7609 u101 101),Z3451,Z3451⟩⟩,⟨⟨Z1095,Z5619,Z1095,Z1095⟩,⟨Z1942,Z6680,Z1942,Z1942⟩,⟨(R u119 Z2823 119),(R Z7144 u71 71),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3697,Z7779,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z165,Z4781,Z165,Z165⟩,⟨Z1394,Z5966,Z1394,Z1394⟩,⟨Z2223,Z6836,Z2223,Z2223⟩,⟨Z3056,(R Z7406 u77 77),Z3056,Z3056⟩⟩,⟨⟨(R Z534 u9 9),Z5110,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1548 96),(R Z6168 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R Z6950 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7521,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z904 u17 17),Z5278,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6444,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2553 113),(R (R Z7071 u71 71) u77 77),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,Z7692,Z3505,Z3505⟩⟩,⟨⟨(R u85 Z1185 85),Z5678,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2009 119),(R Z6722 u70 70),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u116 Z2878 116),(R Z7293 u77 77),(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3760,(R Z7815 u101 101),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4896,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1411,Z6026,Z1411,Z1411⟩,⟨Z2241,(R Z6858 u101 101),Z2241,Z2241⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7437 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z590,Z5152,Z590,Z590⟩,⟨(R u96 Z1599 96),Z6288,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R Z6983 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R Z7545 u101 101),Z3333,Z3333⟩⟩,⟨⟨(R Z957 u17 17),Z5309,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1820,Z6552,Z1820,Z1820⟩,⟨(R u116 Z2672 116),(R Z7092 u71 71),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3566,Z7717,Z3566,Z3566⟩⟩,⟨⟨(R u96 Z1241 96),Z5718,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R Z6743 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,Z7313,Z2965,Z2965⟩,Z3830⟩⟩,⟨⟨⟨Z357,Z5001,Z357,Z357⟩,⟨(R u96 Z1452 96),(R (R Z6070 u70 70) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R (R Z6891 u70 70) u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3167,(R Z7459 u77 77),Z3167,Z3167⟩⟩,⟨⟨Z680,Z5203,Z680,Z680⟩,⟨(R u32 Z1640 32),(R Z6329 u77 77),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2436 112),(R Z7006 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,Z7587,Z3395,Z3395⟩⟩,⟨⟨Z1023,Z5505,Z1023,Z1023⟩,⟨(R u116 Z1863 116),(R Z6602 u101 101),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7123 u71 71),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3639,Z7749,Z3639,Z3639⟩⟩,⟨⟨Z1307,Z5799,Z1307,Z1307⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6782 u77 77),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2992,Z7346,Z2992,Z2992⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4757,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,Z5871,Z1360,Z1360⟩,⟨Z2183,Z6809,Z2183,Z2183⟩,⟨Z3032,Z7381,Z3032,Z3032⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5069,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1515 u77 77),(R Z6130 u71 71),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2333,(R (R Z6935 u70 70) u77 77),Z2333,Z2333⟩,⟨(R Z3235 u55 55),(R Z7493 u101 101),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z775 u71 71),Z5257,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1725,Z6406,Z1725,Z1725⟩,⟨(R u112 Z2481 112),(R Z7055 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z7615,Z3456,Z3456⟩⟩,⟨⟨Z1115,Z5632,Z1115,Z1115⟩,⟨Z1967,Z6704,Z1967,Z1967⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R (R Z7150 u71 71) u101 101),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3704,Z7789,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z187,Z4840,Z187,Z187⟩,⟨Z1399,Z5980,Z1399,Z1399⟩,⟨Z2228,Z6841,Z2228,Z2228⟩,⟨(R u116 Z3080 116),(R Z7412 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z544,Z5133,Z544,Z544⟩,⟨(R u96 Z1558 96),Z6242,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),(R Z6957 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7529,Z3317,Z3317⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5287,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u51 Z1775 51),Z6498,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2557 113),(R (R Z7075 u71 71) u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3515,Z7698,Z3515,Z3515⟩⟩,⟨⟨(R u32 Z1203 32),Z5688,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),(R Z6728 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2928 113),(R Z7298 u77 77),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3764,Z7825,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z308,Z4910,Z308,Z308⟩,⟨(R u32 Z1420 32),(R Z6038 u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),Z6864,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3138,(R Z7443 u77 77),Z3138,Z3138⟩⟩,⟨⟨(R u74 Z606 74),Z5163,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1604 96),(R Z6296 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R Z6990 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,Z7558,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5362,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1844 u52 52),Z6568,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7097 u71 71),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3613,Z7732,Z3613,Z3613⟩⟩,⟨⟨Z1254,Z5727,Z1254,Z1254⟩,⟨Z2083,(R Z6764 u77 77),Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),Z7321,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3845⟩⟩,⟨⟨⟨Z377,Z5024,Z377,Z377⟩,⟨Z1466,(R Z6082 u70 70),Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R (R Z6896 u70 70) u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3180,(R (R Z7465 u77 77) u101 101),Z3180,Z3180⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5224,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1645 96),(R Z6340 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),(R (R Z7011 u70 70) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3427,Z7592,Z3427,Z3427⟩⟩,⟨⟨(R u116 Z1028 116),Z5537,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6618 u101 101),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2775,(R Z7128 u71 71),Z2775,Z2775⟩,⟨Z3656,Z7760,Z3656,Z3656⟩⟩,⟨⟨Z1316,Z5810,Z1316,Z1316⟩,⟨Z2144,(R Z6786 u77 77),Z2144,Z2144⟩,⟨Z2996,(R Z7354 u101 101),Z2996,Z2996⟩,Z3871⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36938 ok36938)
