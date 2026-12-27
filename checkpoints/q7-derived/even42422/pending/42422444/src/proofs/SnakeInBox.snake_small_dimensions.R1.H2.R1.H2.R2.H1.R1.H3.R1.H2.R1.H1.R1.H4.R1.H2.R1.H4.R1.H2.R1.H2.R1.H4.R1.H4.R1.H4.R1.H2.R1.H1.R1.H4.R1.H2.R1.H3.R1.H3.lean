import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s41246 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 69827109511223) (lf 1071945231933227028) (lf 1106053)) (node (lf 86441664369572614550798358) (lf 1135014318682636312) (lf 7231871351402665394188) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 9150296715071022415900) (lf 4228341815) (lf 4228341815)) (node (lf 118211661586583) (lf 9371900848231422787630) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 614443) (lf 3211529) (lf 1157552658589745188) (lf 614443)) (node (lf 31338833158153) (lf 6420169578360718196752) (lf 7305586274501646270484) (lf 31338833158153)) (node (lf 117111747289221) (lf 8855419025868775440412) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 9150512912042392404040) (lf 14832853149) (lf 14832853149))) (node (node (lf 79724190736521) (lf 3522871) (lf 1157536168196784198) (lf 79724190736521)) (node (lf 1433647) (lf 8043681215233716191248) (lf 7453232287984164061210) (lf 1433647)) (node (lf 981897982156300482) (lf 9298122870339612098590) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15638241477) (lf 9372081028500401651824) (lf 15638241477) (lf 15638241477))) (node (node (lf 119307280507017) (lf 3195245) (lf 7453160220494521352200) (lf 119307280507017)) (node (lf 93696104730989123407757334) (lf 7527046284777389129752) (lf 8560172046994641551398) (lf 93696104730989123407757334)) (node (lf 1712209) (lf 7600842279266732589100) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 945844441829752844) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 10134560903) (lf 17114833115) (lf 1157536164975558678) (lf 10134560903)) (node (lf 270365) (lf 900827138461597726) (lf 8560199054298754662412) (lf 270365)) (node (lf 17114325175) (lf 8043555121041219354652) (lf 17114325175) (lf 17114325175)) (node (lf 8120901705) (lf 9298239976024551850036) (lf 8120901705) (lf 8120901705))) (node (node (lf 95118293049477) (lf 3211543) (lf 945847192018108454) (lf 95118293049477)) (node (lf 6789194545579406164104) (lf 6641539514444890226704) (lf 8560054943508725055508) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 9297915704756752678942) (lf 127008023060679) (lf 127008023060679)) (node (lf 6375989279) (lf 8855365009061525962828) (lf 6375989279) (lf 6375989279))) (node (node (lf 1243022086335823893) (lf 3293509) (lf 1157540566511796298) (lf 1243022086335823893)) (node (lf 7010555477762724118670) (lf 9298239956233342550032) (lf 7748524308352129875994) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 7822203205952626606120) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642281) (lf 725162012505718792) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6107389979) (lf 3252619) (lf 7305649318299359805448) (lf 6107389979)) (node (lf 12416639157) (lf 7379508360984463310872) (lf 882798993372381226) (lf 12416639157)) (node (lf 16174948553) (lf 7896125292435443646508) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058063) (lf 738678859104550926) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 1188989886728962057) (lf 14020102025498287898684) (lf 765700457674129434) (lf 1188989886728962057)) (node (lf 125905692598437) (lf 1135017070347386952) (lf 6272586617472006963214) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 8043600157037493141532) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 12765570287955625001034) (lf 9298086854736732602422) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 43433863553039) (lf 3359007) (lf 1157536166317735978) (lf 43433863553039)) (node (lf 1053944579064430763) (lf 7822176171160722800656) (lf 693636813906198550) (lf 1053944579064430763)) (node (lf 57729259986953) (lf 9371729702649489375262) (lf 57729259986953) (lf 57729259986953)) (node (lf 761945) (lf 9372081008709192351820) (lf 761945) (lf 761945))) (node (node (lf 954862087250813060) (lf 3391821) (lf 1071986461069115425) (lf 954862087250813060)) (node (lf 11879702701) (lf 8043483061248158040088) (lf 7231871364596804927524) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 7822257249148155150376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 1044909887320236040) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 33537050976269) (lf 3539325) (lf 8707628889501600137224) (lf 33537050976269)) (node (lf 103916399583387) (lf 8043681219631762702360) (lf 1062942978467528746) (lf 103916399583387)) (node (lf 12544200349672429731860) (lf 9298140892434703007788) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856946257) (lf 1044923633766301710) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 110512261243017) (lf 1056881) (lf 747687700647411745) (lf 110512261243017)) (node (lf 100617059377319) (lf 6420151563962208682000) (lf 8560054940210190172174) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 8855355975473992138780) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14698569883) (lf 8855337977568157040698) (lf 14698569883) (lf 14698569883))) (node (node (lf 927828394321764486) (lf 3457321) (lf 1157536168062566468) (lf 927828394321764486)) (node (lf 95119232770189) (lf 9297942718657935556624) (lf 882787998256103446) (lf 95119232770189)) (node (lf 128106595131529) (lf 7600959365160463040542) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810593) (lf 9298239993616737894484) (lf 1810593) (lf 1810593))) (node (node (lf 118209782161559) (lf 3473755) (lf 7748272096877392019464) (lf 118209782161559)) (node (lf 1387141674337476628) (lf 8855148807692109463576) (lf 7748542328248197529636) (lf 1387141674337476628)) (node (lf 131405666967695) (lf 9298086847040151207976) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930605) (lf 1157509776025010188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6936696433977169445004) (lf 954870333050617872) (lf 7453124193896525578252) (lf 6936696433977169445004)) (node (lf 8389107771) (lf 9298239960631389061144) (lf 1071967769908330570) (lf 8389107771)) (node (lf 1761367) (lf 8855337970971087274030) (lf 1761367) (lf 1761367)) (node (lf 16980582581) (lf 747686058761961492) (lf 16980582581) (lf 16980582581))))) (node (node (node (node (lf 9463472261) (lf 7986667575) (lf 1157515274254319638) (lf 9463472261)) (node (lf 105014032031887) (lf 900827138327379996) (lf 7231889365801174908940) (lf 105014032031887)) (node (lf 4228309039) (lf 6420223628153316507676) (lf 4228309039) (lf 4228309039)) (node (lf 999917878962176150) (lf 9371909855430677545006) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 5167620109) (lf 3375377) (lf 1071946882073083940) (lf 5167620109)) (node (lf 89464347826477860678565896) (lf 7526974222785304559632) (lf 675621315885056020) (lf 89464347826477860678565896)) (node (lf 8412634141899923931268) (lf 9298239962830412316700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 8855392028460266979400) (lf 16980353229) (lf 16980353229))) (node (node (lf 114908697059465) (lf 3522875) (lf 1044943976006484038) (lf 114908697059465)) (node (lf 61026049777679) (lf 9371846788543219826704) (lf 7305676349792728727578) (lf 61026049777679)) (node (lf 1679437) (lf 9372026940224896368670) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 88520082333708) (lf 15906676901) (lf 15906676901))) (node (node (lf 7969822190145161576584) (lf 3162479) (lf 6051225685288554807304) (lf 7969822190145161576584)) (node (lf 12819292327) (lf 8043555118842196099096) (lf 8781541983078813581350) (lf 12819292327)) (node (lf 7583965261) (lf 9371729710346070769708) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 1157552656979132428) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 11208351879) (lf 17114554555) (lf 1157552657650221078) (lf 11208351879)) (node (lf 1319069) (lf 1080971123556745246) (lf 1062926485793112076) (lf 1319069)) (node (lf 516157) (lf 7600842270470639566876) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 7896107283534492270646) (lf 14564384969) (lf 14564384969))) (node (node (lf 774704907479523460) (lf 3375385) (lf 1062940778772611105) (lf 774704907479523460)) (node (lf 8560118009301034123400) (lf 7600770206279531741200) (lf 7453376399873705295892) (lf 8560118009301034123400)) (node (lf 118211393151111) (lf 7822194193255813709854) (lf 118211393151111) (lf 118211393151111)) (node (lf 17114587355) (lf 9298113888429124780108) (lf 17114587355) (lf 17114587355))) (node (node (lf 99516339658901) (lf 3227975) (lf 1157554860163170378) (lf 99516339658901)) (node (lf 8781505959783715618958) (lf 9372080975723843518480) (lf 8560199061995336056858) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 9297942731852075089960) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551554600) (lf 747672307484598280) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 120409073901723) (lf 3449251) (lf 738665113598590984) (lf 120409073901723)) (node (lf 12416622761) (lf 8855256894083166552088) (lf 8707755008982864412714) (lf 12416622761)) (node (lf 50033618231379) (lf 9298077842039919706156) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773452495) (lf 765700456868823054) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 92919001325703) (lf 2089087) (lf 909815645750247450) (lf 92919001325703)) (node (lf 810742502202318980) (lf 981897981551394894) (lf 8707556835206096961550) (lf 810742502202318980)) (node (lf 1564833) (lf 7379535384781250838556) (lf 1564833) (lf 1564833)) (node (lf 121510733439179) (lf 9298113876334496874550) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 43433863667727) (lf 3522847) (lf 1044928582843695146) (lf 43433863667727)) (node (lf 1417261) (lf 9297915697060171284496) (lf 738672810179985430) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 7600878300367170224158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 729121) (lf 9150548944137946316878) (lf 729121) (lf 729121))) (node (node (lf 47830836387863) (lf 3162451) (lf 141303217045614) (lf 47830836387863)) (node (lf 11879686313) (lf 9371648634557661675544) (lf 7231889378995314442276) (lf 11879686313)) (node (lf 44535523106831) (lf 7822320299542938452008) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 1157554855733985288) (lf 16040960235) (lf 16040960235))) (node (node (lf 85837127663781805736280084) (lf 3441023) (lf 8560172030501967134728) (lf 85837127663781805736280084)) (node (lf 12819325083) (lf 9371864807339775852568) (lf 8707809066472044118084) (lf 12819325083)) (node (lf 119311307530389) (lf 9298276000423524368428) (lf 119311307530389) (lf 119311307530389)) (node (lf 111225898279995991730552880) (lf 1157554856136638478) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 7379454317793297612932) (lf 2105585) (lf 882795691481792545) (lf 7379454317793297612932)) (node (lf 127004935774343) (lf 7526956208386795044880) (lf 891790799464349710) (lf 127004935774343)) (node (lf 1728707) (lf 7822347314543632957468) (lf 1728707) (lf 1728707)) (node (lf 6241869909) (lf 8043735281518988918842) (lf 6241869909) (lf 6241869909))) (node (node (lf 1187857) (lf 3391789) (lf 1044942872669356065) (lf 1187857)) (node (lf 130303739125901) (lf 7822239221555506102288) (lf 7748542320551616135190) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 9150485867354883948574) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105553) (lf 9150666042126304673878) (lf 2105553) (lf 2105553))) (node (node (lf 819742003801809030) (lf 3375457) (lf 6051198663690790535176) (lf 819742003801809030)) (node (lf 12685058213) (lf 6420223625954293252120) (lf 909817292601770020) (lf 12685058213)) (node (lf 122609439694991) (lf 9298113868637915480104) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639378441600868396) (lf 747686058225090572) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 8117414157133615890572) (lf 878287699444989976) (lf 666609718583787532) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 6198817663272125448220) (lf 4094009373) (lf 4094009373)) (node (lf 65426781003847) (lf 8855355985369596788782) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980287669) (lf 1157518572655034388) (lf 16980287669) (lf 16980287669))))) (node (node (node (node (lf 10000375941) (lf 13872528070710259417144) (lf 765700457405693974) (lf 10000375941)) (node (lf 122608365592719) (lf 981891931620196380) (lf 8560054939110678544396) (lf 122608365592719)) (node (lf 8523341871) (lf 7822176177757792567324) (lf 8523341871) (lf 8523341871)) (node (lf 1777753) (lf 9298276001523035996206) (lf 1777753) (lf 1777753))) (node (node (lf 42334217707533) (lf 3490065) (lf 1157518573862993958) (lf 42334217707533)) (node (lf 97318121824393) (lf 8043483056850111528976) (lf 6272631656766815633428) (lf 97318121824393)) (node (lf 47834058006599) (lf 6346436652957855711262) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 9150548940839411433544) (lf 6376087639) (lf 6376087639))) (node (node (lf 7674638256168252850316) (lf 3440961) (lf 1157554859894734918) (lf 7674638256168252850316)) (node (lf 97318524477583) (lf 7822347307946563190800) (lf 8707628899397204787226) (lf 97318524477583)) (node (lf 59928820162629) (lf 7527046293573482151976) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 141302814277665) (lf 16040927463) (lf 16040927463))) (node (node (lf 32437673631771) (lf 3342703) (lf 7305604282303086018568) (lf 32437673631771)) (node (lf 3825655849) (lf 7527055291976643887128) (lf 8781559997477323096102) (lf 3825655849)) (node (lf 7583965201) (lf 7527109346167288709164) (lf 7583965201) (lf 7583965201)) (node (lf 62129856700463) (lf 1157555955514064908) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 13356032135) (lf 139654889947322) (lf 88520753332246) (lf 13356032135)) (node (lf 29140078370853) (lf 1080971124630487086) (lf 5682272792713718054926) (lf 29140078370853)) (node (lf 499769) (lf 8855220867485170778140) (lf 499769) (lf 499769)) (node (lf 16711885013) (lf 9371846809433940754486) (lf 16711885013) (lf 16711885013))) (node (node (lf 918828892453707908) (lf 3490073) (lf 141298385207334) (lf 918828892453707908)) (node (lf 3154485291) (lf 8855148803294062952464) (lf 8560235087493820203028) (lf 3154485291)) (node (lf 8486430125394151096454) (lf 9150359766565317345310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038111) (lf 9371909871923351961676) (lf 14967038111) (lf 14967038111))) (node (node (lf 117110136316053) (lf 3375433) (lf 1157552661676752978) (lf 117110136316053)) (node (lf 3288719401) (lf 6420169582758764707864) (lf 8560235090792355086362) (lf 3288719401)) (node (lf 130306155323589) (lf 7600878305864728363048) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 882794046778015752) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 119859250954395) (lf 3187075) (lf 7453232278088559411208) (lf 119859250954395)) (node (lf 1531963) (lf 7600896311467144855576) (lf 8560199070791429079082) (lf 1531963)) (node (lf 120410953392339) (lf 9371873825534146887724) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372026984762366017742) (lf 1157532865903755278) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 92918464454789) (lf 17114718431) (lf 1044923634571608090) (lf 92918464454789)) (node (lf 1026919682631049348) (lf 1144031966183538774) (lf 8781388847497343172622) (lf 1026919682631049348)) (node (lf 1548449) (lf 7527172387765978988572) (lf 1548449) (lf 1548449)) (node (lf 14832853147) (lf 9298122883533751631926) (lf 14832853147) (lf 14832853147))) (node (node (lf 96217938927759) (lf 3309861) (lf 1071950180607967274) (lf 96217938927759)) (node (lf 59926403915789) (lf 7527046280379342618640) (lf 747680009434742806) (lf 59926403915789)) (node (lf 128106595147973) (lf 9150404802561591132190) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827037) (lf 9372026966613175435342) (lf 1827037) (lf 1827037))) (node (node (lf 10256777044239291973655) (lf 3391829) (lf 6272523563778688778248) (lf 10256777044239291973655)) (node (lf 16174686377) (lf 6641539518842936737816) (lf 8560054952304818077732) (lf 16174686377)) (node (lf 61029271330887) (lf 9371846801737359360040) (lf 61029271330887) (lf 61029271330887)) (node (lf 1958123) (lf 141296371941384) (lf 1958123) (lf 1958123))) (node (node (lf 121506572230805) (lf 878285499884830736) (lf 8781559980984648679432) (lf 121506572230805)) (node (lf 12550758555) (lf 7896161310237346398232) (lf 909835984299442246) (lf 12550758555)) (node (lf 117112149942421) (lf 7600878309163263246382) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 141296774594574) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 221197) (lf 3350935) (lf 891802896977936420) (lf 221197)) (node (lf 1035927981531660455) (lf 8043465042451602014224) (lf 8707809036785230168078) (lf 1035927981531660455)) (node (lf 1459212463857270853) (lf 7896161312436369653788) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369941) (lf 9371927876426256826426) (lf 8389369941) (lf 8389369941))) (node (node (lf 26939175854089) (lf 3359023) (lf 1157554859760517188) (lf 26939175854089)) (node (lf 130303739076749) (lf 9371765723749927010320) (lf 8781596017478249103382) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 9371864810638310735902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925349) (lf 9372062999808240975958) (lf 1925349) (lf 1925349))) (node (node (lf 963870386419851398) (lf 3490145) (lf 7748299118475156291592) (lf 963870386419851398)) (node (lf 1482917) (lf 7527028270378879615000) (lf 7305676356389798494246) (lf 1482917)) (node (lf 131405532684431) (lf 9298122875837170237480) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 1157518572118163468) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 52228882915351) (lf 878297595049787416) (lf 7453178237092054122508) (lf 52228882915351)) (node (lf 12685107373) (lf 6715326497336932417564) (lf 12685107373) (lf 12685107373)) (node (lf 65427317907479) (lf 7896134300734210031662) (lf 65427317907479) (lf 65427317907479)) (node (lf 138555109834932) (lf 1157533965818052628) (lf 138555109834932) (lf 138555109834932))))) (node (node (node (node (lf 13221666949) (lf 16712016089) (lf 1157532866440626198) (lf 13221666949)) (node (lf 8191210140627843104910) (lf 878296495940796446) (lf 7453376395475658784780) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9371702679952213475356) (lf 12819325087) (lf 12819325087)) (node (lf 5973401625) (lf 8043618184630142189620) (lf 5973401625) (lf 5973401625))) (node (node (lf 112709673787525) (lf 3277077) (lf 891803990382395425) (lf 112709673787525)) (node (lf 101716168319113) (lf 9371648630159615164432) (lf 8560036929110215540756) (lf 101716168319113)) (node (lf 179226167328839) (lf 7600815249972386922526) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376054863) (lf 9372026963314640552008) (lf 6376054863) (lf 6376054863))) (node (node (lf 29139004497941) (lf 3547567) (lf 108862456643654) (lf 29139004497941)) (node (lf 131403384971431) (lf 9298113855443775946768) (lf 7748515301152875118618) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 9297933724652820332584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 725157614459142152) (lf 16040911015) (lf 16040911015))) (node (node (lf 50031738724379) (lf 3457393) (lf 8707556831907562078216) (lf 50031738724379)) (node (lf 8120639541) (lf 8043564126041450856472) (lf 7305793452179133595690) (lf 8120639541)) (node (lf 14027448465) (lf 8855337969871575646252) (lf 14027448465) (lf 14027448465)) (node (lf 1648379043718479918) (lf 725162012908371982) (lf 1648379043718479918) (lf 1648379043718479918)))) (node (node (node (lf 40134926016521) (lf 1711438235534458972) (lf 1157515274522755098) (lf 40134926016521)) (node (lf 160532187643941) (lf 981891933633462330) (lf 7748308128972945932302) (lf 160532187643941)) (node (lf 466977) (lf 8043591149838238384156) (lf 466977) (lf 466977)) (node (lf 16711884953) (lf 7822347328837284118582) (lf 16711884953) (lf 16711884953))) (node (node (lf 3154255887) (lf 3440925) (lf 1157533967294447658) (lf 3154255887)) (node (lf 129204361732267) (lf 6420223621556246741008) (lf 7453178242589612261398) (lf 129204361732267)) (node (lf 44535120453701) (lf 7527055295275178770462) (lf 44535120453701) (lf 44535120453701)) (node (lf 778333) (lf 9298239989218691383372) (lf 778333) (lf 778333))) (node (node (lf 117110136283269) (lf 3539273) (lf 141301337997394) (lf 117110136283269)) (node (lf 7583703085) (lf 7526974227183351070744) (lf 1044919783864991770) (lf 7583703085)) (node (lf 130306960629901) (lf 9150404808059149271080) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789159081) (lf 909815644542287880) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 33537051025429) (lf 3416479) (lf 7305676339897124077576) (lf 33537051025429)) (node (lf 11584834534455803985946) (lf 7527172385566955733016) (lf 8707809052178392956970) (lf 11584834534455803985946)) (node (lf 119861130453186) (lf 8855401020266358947884) (lf 119861130453186) (lf 119861130453186)) (node (lf 9372026984762097385646) (lf 909815644944941070) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 110512261111941) (lf 2105473) (lf 1071945232335880218) (lf 110512261111941)) (node (lf 1324087980348211239) (lf 5756068777307456864272) (lf 8781397854696597929998) (lf 1324087980348211239)) (node (lf 2105529) (lf 8043681221830785957916) (lf 2105529) (lf 2105529)) (node (lf 14967070923) (lf 9372026953419035902006) (lf 14967070923) (lf 14967070923))) (node (node (lf 113810124955783) (lf 3260711) (lf 141298653642794) (lf 113810124955783)) (node (lf 90673421238059478307602444) (lf 9371720687753653223440) (lf 765694407944257558) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 7527109338470707314718) (lf 128107668906183) (lf 128107668906183)) (node (lf 1826977) (lf 8855401042256591503444) (lf 1826977) (lf 1826977))) (node (node (lf 100615985504407) (lf 3539285) (lf 8559919828922833928200) (lf 100615985504407)) (node (lf 1491124) (lf 7600770210677578252312) (lf 8707745998485074772004) (lf 1491124)) (node (lf 114912858300615) (lf 7822347321140702724136) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925291) (lf 1157506477490077708) (lf 1925291) (lf 1925291))) (node (node (lf 103914386137229) (lf 878296495001272336) (lf 1044909888260341768) (lf 103914386137229)) (node (lf 1548349) (lf 8855401009271242670104) (lf 8781596046065551425610) (lf 1548349)) (node (lf 14832804037) (lf 9150404811357684154414) (lf 14832804037) (lf 14832804037)) (node (lf 9445818464106941382832) (lf 1157509776561881108) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 352271) (lf 3514795) (lf 1157536165915082788) (lf 352271)) (node (lf 1384489) (lf 9371630615761105649680) (lf 1071934784559497230) (lf 1384489)) (node (lf 117111747322053) (lf 8043744272225569259548) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 9150503904843137646664) (lf 8389369885) (lf 8389369885))) (node (node (lf 82208726765350394861289480) (lf 3506485) (lf 107762945015876) (lf 82208726765350394861289480)) (node (lf 8707655931444491223180) (lf 7527172381168909221904) (lf 7453223280784909303834) (lf 8707655931444491223180)) (node (lf 120410416455883) (lf 7896161313535881281566) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 9372026973210245202010) (lf 1925315) (lf 1925315))) (node (node (lf 84628054252200188107210760) (lf 3211625) (lf 6051207670890045292552) (lf 84628054252200188107210760)) (node (lf 31339772698647) (lf 9297915701458217795608) (lf 8707628905994274553894) (lf 31339772698647)) (node (lf 8781587041621250719886) (lf 9298275998224501112872) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104127590605) (lf 891789696731193356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636696838159) (lf 918841536568459288) (lf 6272631652368769122316) (lf 34636696838159)) (node (lf 16980091061) (lf 7822131141761518780444) (lf 16980091061) (lf 16980091061)) (node (lf 119311441748119) (lf 9371873826633658515502) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 1044916484390002708) (lf 8523817079) (lf 8523817079)))))) (node (node (node (node (node (lf 1597573) (lf 66528440148023) (lf 725164212468531222) (lf 1597573)) (node (lf 86441664369572614550798350) (lf 878288799225069596) (lf 7453232280287582666764) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 9297870667660967264284) (lf 4228341807) (lf 4228341807)) (node (lf 122609976533143) (lf 8855401021365870575662) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1155085) (lf 3260681) (lf 1062939679260966945) (lf 1155085)) (node (lf 57727112224777) (lf 6641530507245635469328) (lf 7453160227091591118868) (lf 57727112224777)) (node (lf 125907840311429) (lf 9150566931048665137180) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 9298086864632337252424) (lf 14832804045) (lf 14832804045))) (node (node (lf 97316511015053) (lf 3359035) (lf 945864784204152902) (lf 97316511015053)) (node (lf 25841409253391) (lf 8855337954478412857360) (lf 7748380193164053757978) (lf 25841409253391)) (node (lf 1053955576194228418) (lf 8855419026968287068190) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15638241445) (lf 9372081032898448162936) (lf 15638241445) (lf 15638241445))) (node (node (lf 6789122479188201341064) (lf 3244397) (lf 7748308125674411048968) (lf 6789122479188201341064)) (node (lf 12416639143) (lf 7600833261072361553944) (lf 8707745999584586399782) (lf 12416639143)) (node (lf 5436465225) (lf 7895990184446622285868) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 1157540562351046668) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 11208302727) (lf 16980467931) (lf 1157540563022135318) (lf 11208302727)) (node (lf 270361) (lf 918841536971112478) (lf 909804098462236684) (lf 270361)) (node (lf 12819226783) (lf 8855211860285916020764) (lf 12819226783) (lf 12819226783)) (node (lf 5973286937) (lf 9372026952319524274228) (lf 5973286937) (lf 5973286937))) (node (node (lf 112710479093893) (lf 3277079) (lf 1157540564095877158) (lf 112710479093893)) (node (lf 8560118009301034123428) (lf 6862900443329807499280) (lf 765693308432629780) (lf 8560118009301034123428)) (node (lf 118210990497927) (lf 6420241643651337650206) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523603999) (lf 9298086866831360507980) (lf 8523603999) (lf 8523603999))) (node (node (lf 1243039678521868309) (lf 3342661) (lf 1044946175029739594) (lf 1243039678521868309)) (node (lf 8781505959783715651750) (lf 9372026932528314974224) (lf 8560181047596826542106) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 7895990182247599030312) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129453998121) (lf 1157507576733286408) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 102815008792731) (lf 3375481) (lf 7453223270889304653832) (lf 102815008792731)) (node (lf 12416639145) (lf 7379517368183718068248) (lf 7453376411968333201450) (lf 12416639145)) (node (lf 14027399313) (lf 8043699245025388494892) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735759) (lf 747686058359308302) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 84122371432583) (lf 2072813) (lf 1157518573057687578) (lf 84122371432583)) (node (lf 99517145063557) (lf 1117004870861127756) (lf 7305604285601620901902) (lf 99517145063557)) (node (lf 1564861) (lf 8855256896282189807644) (lf 1564861) (lf 1564861)) (node (lf 104575551798932480008470554) (lf 9371873831031705026614) (lf 104575551798932480008470554) (lf 104575551798932480008470554))) (node (node (lf 3154370575) (lf 3408159) (lf 945849385739436065) (lf 3154370575)) (node (lf 128654538801323) (lf 7895963147455695224848) (lf 6272631657866327261206) (lf 128654538801323)) (node (lf 57729259970569) (lf 7379508364282998194206) (lf 57729259970569) (lf 57729259970569)) (node (lf 761937) (lf 7896161339924160348238) (lf 761937) (lf 761937))) (node (node (lf 954862087519248516) (lf 3457357) (lf 1071986464491683948) (lf 954862087519248516)) (node (lf 11879702697) (lf 8855139800492854706200) (lf 7453232293481722200100) (lf 11879702697)) (node (lf 8707854107422429315212) (lf 8043618178033072422952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 1044923633363648520) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 51129237020685) (lf 3359103) (lf 8781415865796572561416) (lf 51129237020685)) (node (lf 12685107371) (lf 8855337958876459368472) (lf 1071950177722286122) (lf 12685107371)) (node (lf 12544200349672429617172) (lf 9150666019036560490540) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 111225898279995991999184976) (lf 1157552657113350158) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 6198790635083801870468) (lf 2105599) (lf 1157516374705487908) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 6641512492847125954576) (lf 765690009897746446) (lf 96218610196615)) (node (lf 1614019) (lf 9150503880653881835548) (lf 1614019) (lf 1614019)) (node (lf 14698504347) (lf 8855355991966666555450) (lf 14698504347) (lf 14698504347))) (node (node (lf 927837190414786694) (lf 3522857) (lf 945863679390810145) (lf 927837190414786694)) (node (lf 130303739125925) (lf 6862999522521609830416) (lf 7453376400973216923670) (lf 130303739125925)) (node (lf 128107132035209) (lf 7896107270340352737310) (lf 128107132035209) (lf 128107132035209)) (node (lf 1777873) (lf 9372026969911710318676) (lf 1777873) (lf 1777873))) (node (node (lf 100615985488007) (lf 3490139) (lf 8559928836122088685576) (lf 100615985488007)) (node (lf 11363464596172608667668) (lf 9150296712871999160344) (lf 8560199067492894195748) (lf 11363464596172608667668)) (node (lf 122609439695047) (lf 9371873823335123632168) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129722466349) (lf 738667307118895116) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 8117288054694580748428) (lf 963877532305375248) (lf 639588120819515404) (lf 8117288054694580748428)) (node (lf 4094074925) (lf 9372026936926361485336) (lf 8781713144053909782610) (lf 4094074925)) (node (lf 48934106587159) (lf 9150485876150976970798) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711852213) (lf 1157516373631746068) (lf 16711852213) (lf 16711852213))))) (node (node (node (node (lf 10000343173) (lf 69826975031351) (lf 747686058896179222) (lf 10000343173)) (node (lf 122606218076303) (lf 927848736091652124) (lf 7305676342096147333132) (lf 122606218076303)) (node (lf 4228309023) (lf 6715371533333206204444) (lf 4228309023) (lf 4228309023)) (node (lf 972895731106496662) (lf 9150666020136072118318) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 5167751181) (lf 3408145) (lf 1157555957124677668) (lf 5167751181)) (node (lf 97318121824421) (lf 7600761199080276983824) (lf 7453178241490100633620) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 9372026939125384740892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 9298113886230101524552) (lf 14832738461) (lf 14832738461))) (node (node (lf 114910844559503) (lf 3350935) (lf 1157552660871446598) (lf 114910844559503)) (node (lf 91277957943850287122137102) (lf 8043699229632225706000) (lf 7453250302382673575962) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 9372062969021915398174) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876165) (lf 88520619204628) (lf 1876165) (lf 1876165))) (node (node (lf 7969822190145161560200) (lf 3211631) (lf 6125012661583527231496) (lf 7969822190145161560200)) (node (lf 12819292311) (lf 8855211858086892765208) (lf 7748542329347709157414) (lf 12819292311)) (node (lf 5436448785) (lf 7379508371979579588652) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 1062926485121409036) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13355835527) (lf 15772377275) (lf 1157554856673509398) (lf 13355835527)) (node (lf 1319065) (lf 963877533915988008) (lf 1071933685047869452) (lf 1319065)) (node (lf 516153) (lf 7822203199355556839452) (lf 516153) (lf 516153)) (node (lf 16711885015) (lf 8855337975369133785142) (lf 16711885015) (lf 16711885015))) (node (node (lf 918820095555379332) (lf 3408153) (lf 1157554857747251238) (lf 918820095555379332)) (node (lf 8560118009301034107016) (lf 7822131135164449013776) (lf 891794097999233044) (lf 8560118009301034107016)) (node (lf 127008023044231) (lf 7895981169550786134046) (lf 127008023044231) (lf 127008023044231)) (node (lf 14967070879) (lf 8855401037858544992332) (lf 14967070879) (lf 14967070879))) (node (node (lf 117108525703317) (lf 3260743) (lf 1157555959674814538) (lf 117108525703317)) (node (lf 8781505959233624260750) (lf 5829873772398985314328) (lf 8707773014585280905242) (lf 8781505959233624260750)) (node (lf 130306960629963) (lf 9371729708147047514152) (lf 130306960629963) (lf 130306960629963)) (node (lf 1621361843598065704) (lf 747686057956655112) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 102265185861787) (lf 3473785) (lf 6272640657369000624136) (lf 102265185861787)) (node (lf 12416622745) (lf 9297978751853001097240) (lf 8781541985277836836906) (lf 12416622745)) (node (lf 5839167571) (lf 9371864818334892130348) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1157518572252381198) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 110511187370119) (lf 14093889002893308837950) (lf 1157536165243994138) (lf 110511187370119)) (node (lf 1026919682631073957) (lf 1135020368882270286) (lf 8781343811501069385742) (lf 1026919682631073957)) (node (lf 2105535) (lf 7822257242551085383708) (lf 2105535) (lf 2105535)) (node (lf 14832853203) (lf 9371900852629469298742) (lf 14832853203) (lf 14832853203))) (node (node (lf 87420906365063) (lf 3178789) (lf 1157552658992398378) (lf 87420906365063)) (node (lf 24741897609229) (lf 6641602564839673528336) (lf 6272640665065582018582) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 7822239229252087496734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056849) (lf 9371909873022863589454) (lf 1056849) (lf 1056849))) (node (node (lf 47832447000599) (lf 3195219) (lf 5534653800828964536328) (lf 47832447000599)) (node (lf 11879686289) (lf 6198817661073102192664) (lf 7305676355290286866468) (lf 11879686289)) (node (lf 61028197556295) (lf 7896107275837910876200) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941739) (lf 1071945231127920648) (lf 1941739) (lf 1941739))) (node (node (lf 85837127663781805736280076) (lf 3473791) (lf 7748542312855034740744) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 7822347312344609701912) (lf 8781596042767016542276) (lf 1564859)) (node (lf 121510330785989) (lf 9372080991117006307372) (lf 121510330785989) (lf 121510330785989)) (node (lf 111225898279994892218925104) (lf 1071945231530573838) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 7379454317793767399558) (lf 3187075) (lf 882795697723179044) (lf 7379454317793767399558)) (node (lf 100617059360903) (lf 7600743184681767469072) (lf 7748542316153569624078) (lf 100617059360903)) (node (lf 1613893) (lf 7896134290838605381660) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 8855419042361449857082) (lf 6241869901) (lf 6241869901))) (node (node (lf 9346855575561) (lf 3440941) (lf 1044942876494856260) (lf 9346855575561)) (node (lf 130304007577765) (lf 7896026197850478526480) (lf 909809596020375574) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 8855355976573503766558) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1712289) (lf 9298239994716249522262) (lf 1712289) (lf 1712289))) (node (node (lf 963857191877664902) (lf 3408225) (lf 6124985639985762959368) (lf 963857191877664902)) (node (lf 12685058197) (lf 6715371531134182948888) (lf 8707809048879858073636) (lf 12685058197)) (node (lf 131405532717199) (lf 9371900844932887904296) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639371844329504812) (lf 1157516373094875148) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1302559) (lf 878288798956634136) (lf 5682272791614206427148) (lf 1302559)) (node (lf 8389107757) (lf 6346391615862070296604) (lf 8389107757) (lf 8389107757)) (node (lf 47834326425623) (lf 9298077843139431333934) (lf 47834326425623) (lf 47834326425623)) (node (lf 15369674933) (lf 882794047583322132) (lf 15369674933) (lf 15369674933))))) (node (node (node (node (lf 11074117765) (lf 13872528070710259286072) (lf 1157518572789252118) (lf 11074117765)) (node (lf 7010483411371519295630) (lf 1080971123422527516) (lf 765688910386118668) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 7895963154052764991516) (lf 8523341855) (lf 8523341855)) (node (lf 5973401685) (lf 9372062977818008420398) (lf 5973401685) (lf 5973401685))) (node (node (lf 42334217805837) (lf 3522833) (lf 882796790993436705) (lf 42334217805837)) (node (lf 128104984289447) (lf 8855139796094808195088) (lf 7748371182666264117268) (lf 128104984289447)) (node (lf 1468220762757857351) (lf 6420223629252828135454) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087631) (lf 9298122893429356281928) (lf 6376087631) (lf 6376087631))) (node (node (lf 7674638256168252850312) (lf 3473729) (lf 1071965570347876385) (lf 7674638256168252850312)) (node (lf 131403519221927) (lf 9298086833846011674640) (lf 8781415875692177211418) (lf 131403519221927)) (node (lf 59929625468997) (lf 7822194198753371848744) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257863) (lf 141303082745889) (lf 15638257863) (lf 15638257863))) (node (node (lf 50029859676187) (lf 3375473) (lf 7453178234893030866952) (lf 50029859676187)) (node (lf 3825655833) (lf 7600842268271616311320) (lf 909818392113397798) (lf 3825655833)) (node (lf 14027448525) (lf 7896044227642150830124) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 88520082243596) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1122313) (lf 138554170359994) (lf 141297311465494) (lf 1122313)) (node (lf 1315079681447624741) (lf 963877534855512118) (lf 6124994650483552600078) (lf 1315079681447624741)) (node (lf 499761) (lf 9297942725255005323292) (lf 499761) (lf 499761)) (node (lf 14564368537) (lf 8855355989767643299894) (lf 14564368537) (lf 14564368537))) (node (node (lf 7527046286980976582788) (lf 3522841) (lf 882798996258062378) (lf 7527046286980976582788)) (node (lf 3959808043) (lf 9150296708473952649232) (lf 1044916485330108436) (lf 3959808043)) (node (lf 8486466154191170060422) (lf 9297933719155262193694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587343) (lf 8855419052257054507084) (lf 17114587343) (lf 17114587343))) (node (node (lf 99516339626117) (lf 3424585) (lf 1062964968028782625) (lf 99516339626117)) (node (lf 3288719377) (lf 6641530511643681980440) (lf 8707809043382299934746) (lf 3288719377)) (node (lf 130306155323533) (lf 7822239234749645635624) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 1157532865501102088) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 119859250970779) (lf 3219847) (lf 8560036922513145774088) (lf 119859250970779)) (node (lf 33539064422427) (lf 7896044216647034552344) (lf 8707773023381373927466) (lf 33539064422427)) (node (lf 981902380739748034) (lf 7896161321232462676012) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372026984762366017710) (lf 891790796242821134) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 110510650499205) (lf 17114718399) (lf 1157552657918656538) (lf 110510650499205)) (node (lf 1368103) (lf 1135039060579942512) (lf 6272640660667535507470) (lf 1368103)) (node (lf 2105533) (lf 7600959364060951412764) (lf 2105533) (lf 2105533)) (node (lf 122610245066955) (lf 9371909859828724056118) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 113810124972175) (lf 3326245) (lf 1157555957527330858) (lf 113810124972175)) (node (lf 90671650296583557193433100) (lf 7822194185559232315408) (lf 7453250300183650320406) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 9297978755151535980574) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 9298276019115222040654) (lf 1827033) (lf 1827033))) (node (node (lf 1252047979033067543) (lf 3424597) (lf 7231754255613330292744) (lf 1252047979033067543)) (node (lf 16174686353) (lf 6862900447727854010392) (lf 765702104525652004) (lf 16174686353)) (node (lf 61028197523471) (lf 8855355982071061905448) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 639588115115261964) (lf 16040943819) (lf 16040943819))) (node (node (lf 103914386186381) (lf 878287698908119056) (lf 909801899438981128) (lf 103914386186381)) (node (lf 1532075) (lf 8855392002071987912728) (lf 1071965570885075014) (lf 1532075)) (node (lf 14295916693) (lf 7822239238048180518958) (lf 14295916693) (lf 14295916693)) (node (lf 132507057856689) (lf 725162013311025172) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 352269) (lf 3416479) (lf 1157533966891794468) (lf 352269)) (node (lf 1035923583082487942) (lf 8855121781696298680336) (lf 945833994992893966) (lf 1035923583082487942)) (node (lf 178125984563269) (lf 8043735265026314502172) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241820701) (lf 9372026955618059157562) (lf 6241820701) (lf 6241820701))) (node (node (lf 44531361898505) (lf 3391797) (lf 1071964474259128388) (lf 44531361898505)) (node (lf 130304812884109) (lf 7379535378184181071888) (lf 1044917584841736214) (lf 130304812884109)) (node (lf 1663051) (lf 7822347315643144585246) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 9372081014206750490710) (lf 1876163) (lf 1876163))) (node (node (lf 1253401) (lf 3514795) (lf 8559955857719852957704) (lf 1253401)) (node (lf 1482901) (lf 7822176175558769311768) (lf 7453250308979743342630) (lf 1482901)) (node (lf 131406606491791) (lf 9371909852132142661672) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104396091597) (lf 882782497342234636) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 34636696870927) (lf 878300893584719896) (lf 7748326142271943819276) (lf 34636696870927)) (node (lf 12685107357) (lf 6862900449926877265948) (lf 12685107357) (lf 12685107357)) (node (lf 65426780905495) (lf 8855364992568851546158) (lf 65426780905495) (lf 65426780905495)) (node (lf 136354744402100) (lf 909808493555621908) (lf 136354744402100) (lf 136354744402100))))) (node (node (node (node (lf 13221798021) (lf 16712016057) (lf 891801246972297238) (lf 13221798021)) (node (lf 8191210140627843072142) (lf 878297595452440606) (lf 8707754992490189996044) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 7379472334386467536924) (lf 17114325179) (lf 17114325179)) (node (lf 5973385289) (lf 7822320306140008218676) (lf 5973385289) (lf 5973385289))) (node (node (lf 95118293082253) (lf 3293461) (lf 891803996489564198) (lf 95118293082253)) (node (lf 128104447385737) (lf 6198817656675055681552) (lf 7305676346494193844244) (lf 128104447385737)) (node (lf 118211393167559) (lf 7822176178857304195102) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604055) (lf 9298276015816687157320) (lf 8523604055) (lf 8523604055))) (node (node (lf 46731190542357) (lf 3178821) (lf 141300532691014) (lf 46731190542357)) (node (lf 105015105904783) (lf 9371900831738748370960) (lf 8560172040397571784730) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 6715398561528040243240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1157503178686709768) (lf 15503777959) (lf 15503777959))) (node (node (lf 3959676955) (lf 3482023) (lf 693629117324804104) (lf 3959676955)) (node (lf 3825541145) (lf 8855220865286147522584) (lf 7453367404769078444074) (lf 3825541145)) (node (lf 14027432137) (lf 9150485875051465343020) (lf 14027432137) (lf 14027432137)) (node (lf 1648386740299874350) (lf 1157507577135939598) (lf 1648386740299874350) (lf 1648386740299874350)))) (node (node (node (lf 40134926082057) (lf 1711438235534458940) (lf 747686059164614682) (lf 40134926082057)) (node (lf 160532187676709) (lf 954873085252239432) (lf 8707538820807587446798) (lf 160532187676709)) (node (lf 1056825) (lf 7379517370382741323804) (lf 1056825) (lf 1056825)) (node (lf 1794139) (lf 7896134305132256542774) (lf 1794139) (lf 1794139))) (node (node (lf 5301739535) (lf 3473693) (lf 909820588183601185) (lf 5301739535)) (node (lf 129205167038635) (lf 7379454313390888255504) (lf 7748326147769501958166) (lf 129205167038635)) (node (lf 48933166964805) (lf 7822203200455068467230) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 9372026965513663807564) (lf 778329) (lf 778329))) (node (node (lf 810733705035423876) (lf 3162443) (lf 1157554862176436328) (lf 810733705035423876)) (node (lf 3288670225) (lf 7600761203478323494936) (lf 1062934182374506522) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 9297978760649094119464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835670185) (lf 1157536164036034568) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 51129237069845) (lf 3441021) (lf 7453250292487068925960) (lf 51129237069845)) (node (lf 12685107371) (lf 7600959361861928157208) (lf 8781596028473365381162) (lf 12685107371)) (node (lf 1744981) (lf 9150548925446248644652) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 1157536164438687758) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 92919001391241) (lf 1056895) (lf 1157555956453589018) (lf 92919001391241)) (node (lf 161631296618535) (lf 5829855753602429288464) (lf 747675611388231694) (lf 161631296618535)) (node (lf 1450145) (lf 8855337961075482624028) (lf 1450145) (lf 1450145)) (node (lf 14967070875) (lf 9372062982216054931510) (lf 14967070875) (lf 14967070875))) (node (node (lf 113811198697607) (lf 3309863) (lf 891820489163980868) (lf 113811198697607)) (node (lf 97318390292645) (lf 7379481334988652527632) (lf 7305793441184017317910) (lf 97318390292645)) (node (lf 128106595147913) (lf 7822257243650597011486) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810649) (lf 9298122900026426048596) (lf 1810649) (lf 1810649))) (node (node (lf 118208171548823) (lf 3359063) (lf 5682236760618164142088) (lf 118208171548823)) (node (lf 1523892) (lf 7822131139562495524888) (lf 8781532974780047196196) (lf 1523892)) (node (lf 114912858300559) (lf 7896134297435675148328) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 725162012774154252) (lf 15772246187) (lf 15772246187))) (node (node (lf 121506572181645) (lf 878297594512916496) (lf 1062924286769856520) (lf 121506572181645)) (node (lf 4094124085) (lf 9298122867041077215256) (lf 945866980341727306) (lf 4094124085)) (node (lf 121510330671253) (lf 9371765740242601426990) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818463007429755056) (lf 738671705165406228) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 614415) (lf 3547567) (lf 945846087204503585) (lf 614415)) (node (lf 22542605918217) (lf 5829873768000938803216) (lf 6051207677487115059220) (lf 22542605918217)) (node (lf 125907840344261) (lf 8855401011470265925660) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853205) (lf 9298077857433082495048) (lf 14832853205) (lf 14832853205))) (node (node (lf 82209907429036952849072140) (lf 3359031) (lf 141300398473284) (lf 82209907429036952849072140)) (node (lf 8707709976289488486540) (lf 7600959357463881646096) (lf 7748371185964799000602) (lf 8707709976289488486540)) (node (lf 129206509478091) (lf 8855392005370522796062) (lf 129206509478091) (lf 129206509478091)) (node (lf 128658297356482) (lf 9372081016405773746266) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 84628054252200188107194376) (lf 3309929) (lf 6124994647185017716744) (lf 84628054252200188107194376)) (node (lf 34638307581975) (lf 6420241640352802766872) (lf 8781415882289246978086) (lf 34638307581975)) (node (lf 8781650092566125297806) (lf 9372062974519473537064) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307497500845) (lf 891801246301208588) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 52228882882575) (lf 927848735823216664) (lf 7305649320498383061004) (lf 52228882882575)) (node (lf 12684992669) (lf 7895918118056491204636) (lf 12684992669) (lf 12684992669)) (node (lf 119311441649815) (lf 7896161322331974303790) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 1044923634168954900) (lf 8121147479) (lf 8121147479)))))) (node (node (node (node (node (lf 1597575) (lf 8523800663) (lf 1157509776696098838) (lf 1597575)) (node (lf 86441664369572614550765582) (lf 878297595318222876) (lf 7748380185467472363532) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 9371657643955939688476) (lf 4228341791) (lf 4228341791)) (node (lf 999917878962176198) (lf 9150548926545760272430) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 1946296333) (lf 3293449) (lf 1157554857613033508) (lf 1946296333)) (node (lf 89462576903014139050622984) (lf 6862891436130552741904) (lf 7748308132271480815636) (lf 89462576903014139050622984)) (node (lf 8412670172896167502018) (lf 9298140883638609985564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353237) (lf 9371873840927309676616) (lf 16980353237) (lf 16980353237))) (node (node (lf 114908697059469) (lf 3391803) (lf 1157540566243360838) (lf 114908697059469)) (node (lf 61026049810471) (lf 9150485859658302554128) (lf 747682208457998362) (lf 61026049810471)) (node (lf 1053962173263995074) (lf 9371927861033094037534) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1941733) (lf 141296371245064) (lf 1941733) (lf 1941733))) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 8559964864919107715080) (lf 7969714099905612644488)) (node (lf 12416639127) (lf 7822194189957278826520) (lf 8781532975879558823974) (lf 12416639127)) (node (lf 7583965263) (lf 8855220876281263800364) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1044912086343491596) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 13355786375) (lf 16980467899) (lf 1044917583901630486) (lf 13355786375)) (node (lf 270353) (lf 927848736225869854) (lf 8707809035685718540300) (lf 270353)) (node (lf 17114325167) (lf 9371720694350722990108) (lf 17114325167) (lf 17114325167)) (node (lf 8120901657) (lf 9372080995515052818484) (lf 8120901657) (lf 8120901657))) (node (node (lf 112711552835717) (lf 3293463) (lf 1044926379994693665) (lf 112711552835717)) (node (lf 8560081976655523119240) (lf 7379409277394614468624) (lf 7748515297854340235284) (lf 8560081976655523119240)) (node (lf 127007083520135) (lf 7379472335485979164702) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967070935) (lf 9371873843126332932172) (lf 14967070935) (lf 14967070935))) (node (node (lf 1243039680132481045) (lf 3162439) (lf 1157552661139882058) (lf 1243039680132481045)) (node (lf 8781442908838841073806) (lf 9298275985030361579536) (lf 891797396534116378) (lf 8781442908838841073806)) (node (lf 121509793849541) (lf 8855220874082240544808) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500509225) (lf 725164211529007112) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 120407194837147) (lf 3408249) (lf 7748371176069194350600) (lf 120407194837147)) (node (lf 12416639129) (lf 7600878297068635340824) (lf 7748524317148222898218) (lf 12416639129)) (node (lf 16174948497) (lf 8855355984270085161004) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735727) (lf 1157516373229092878) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 92918464454791) (lf 2072797) (lf 882794047985975322) (lf 92918464454791)) (node (lf 99517413499013) (lf 1144026468625399884) (lf 7453178238191565750286) (lf 99517413499013)) (node (lf 1564857) (lf 9297978754052024352796) (lf 1564857) (lf 1564857)) (node (lf 12765570287955625000986) (lf 7896161326730020814902) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 5301854223) (lf 3440927) (lf 945849391041364010) (lf 5301854223)) (node (lf 128655344107691) (lf 8043537100045640073232) (lf 7305649325995941199894) (lf 128655344107691)) (node (lf 99135754527527676485877828) (lf 8855247890182446678046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 761889) (lf 8855392031758801862734) (lf 761889) (lf 761889))) (node (node (lf 1237015) (lf 3490125) (lf 1157555961956515948) (lf 1237015)) (node (lf 11879702673) (lf 9150287705672744402968) (lf 7748380198661611896868) (lf 11879702673)) (node (lf 8707854109071898083468) (lf 7527172394363048755240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579047833768) (lf 1157552656710696968) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 85835946946058649289785356) (lf 3383707) (lf 765686711362863112) (lf 85835946946058649289785356)) (node (lf 12685107355) (lf 9298059816646293913624) (lf 7748542345840383574084) (lf 12685107355)) (node (lf 119311307530437) (lf 9298239971626505338924) (lf 119311307530437) (lf 119311307530437)) (node (lf 111225898279995991999184944) (lf 1062927584633036814) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 7379382255801213173892) (lf 2105597) (lf 765702107411333156) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 6862873421732043227152) (lf 7748515294555805351950) (lf 127005338443943)) (node (lf 1630403) (lf 9298077833243826683932) (lf 1630403) (lf 1630403)) (node (lf 8191345281055680184474) (lf 9298077849736501100602) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 927837191354318991) (lf 3162411) (lf 945863684692525124) (lf 927837191354318991)) (node (lf 103915460059277) (lf 7379508356586416799760) (lf 7748524306153106620438) (lf 103915460059277)) (node (lf 128107668906121) (lf 8043681222930297585694) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105561) (lf 9372062998708729348180) (lf 2105561) (lf 2105561))) (node (node (lf 118209782210711) (lf 3539291) (lf 639585921796259848) (lf 118209782210711)) (node (lf 12416622757) (lf 9297870665461944008728) (lf 8707773020082839044132) (lf 12416622757)) (node (lf 131405532717255) (lf 7896161319033439420456) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 738678858970333196) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 8117414157133615939732) (lf 981891930814890000) (lf 6272559594774731063308) (lf 8117414157133615939732)) (node (lf 4094074909) (lf 9372062965723380514840) (lf 1062977063327989864) (lf 4094074909)) (node (lf 65427317907539) (lf 9298059828740921819182) (lf 65427317907539) (lf 65427317907539)) (node (lf 16980418773) (lf 765693303332282388) (lf 16980418773) (lf 16980418773))))) (node (node (node (node (lf 11074084997) (lf 2039929) (lf 1157516373765963798) (lf 11074084997)) (node (lf 105014031999119) (lf 954870333855924252) (lf 7453250294686092181516) (lf 105014031999119)) (node (lf 8523341879) (lf 7379454319987958022172) (lf 8523341879) (lf 8523341879)) (node (lf 999917878962077846) (lf 9298239972726016966702) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 24740957921293) (lf 3440913) (lf 141298250989604) (lf 24740957921293)) (node (lf 92919941079177) (lf 7822122127965194256400) (lf 8559982885914686996500) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 9372062967922403770396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353181) (lf 8043744296414825070664) (lf 16980353181) (lf 16980353181))) (node (node (lf 97316510998665) (lf 3375425) (lf 1062958370958917665) (lf 97316510998665)) (node (lf 97318524510375) (lf 9298077826646756917264) (lf 7748398207562563272730) (lf 97318524510375)) (node (lf 42336231399437) (lf 9372080983420424912926) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876133) (lf 88521021857818) (lf 1876133) (lf 1876133))) (node (node (lf 1269787) (lf 3244399) (lf 6272586614173472079880) (lf 1269787)) (node (lf 12282290327) (lf 9297933715856727310360) (lf 8560199068592405823526) (lf 12282290327)) (node (lf 7583965257) (lf 7896026213243641315372) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 1157554856002420748) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 11208417415) (lf 139654890078426) (lf 1071945232067444758) (lf 11208417415)) (node (lf 1319057) (lf 1080971124227833896) (lf 8781316789903305113614) (lf 1319057)) (node (lf 516145) (lf 7895990175650529263644) (lf 516145) (lf 516145)) (node (lf 14564384921) (lf 9150485880549023481910) (lf 14564384921) (lf 14564384921))) (node (node (lf 918828891648401540) (lf 3424537) (lf 1157555957258895398) (lf 918828891648401540)) (node (lf 1400875) (lf 7895918111459421437968) (lf 7748542319452104507412) (lf 1400875)) (node (lf 8486466157489772093634) (lf 8043555122140730982430) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14967038159) (lf 9150548943038434689100) (lf 14967038159) (lf 14967038159))) (node (node (lf 99516071190661) (lf 3293511) (lf 141300801126474) (lf 99516071190661)) (node (lf 1450033) (lf 6198808653873847435288) (lf 8781559990880253329434) (lf 1450033)) (node (lf 121509793849485) (lf 7379508369780556333096) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803303) (lf 1157516372826439688) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 119857371906203) (lf 3506553) (lf 7231871349203642138632) (lf 119857371906203)) (node (lf 16711622837) (lf 9371765728147973521432) (lf 891806192627138602) (lf 16711622837)) (node (lf 6107619411) (lf 8855364991469339918380) (lf 6107619411) (lf 6107619411)) (node (lf 131407143362735) (lf 882783596853862414) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 110512261111943) (lf 14093889002892771967038) (lf 945844442769276954) (lf 110512261111943)) (node (lf 1026915284316102788) (lf 1135023667417153620) (lf 693632415859687438) (lf 1026915284316102788)) (node (lf 1548473) (lf 8043618171436002656284) (lf 1548473) (lf 1548473)) (node (lf 121510733439131) (lf 8855401025763917086774) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 96216999387271) (lf 3195173) (lf 1062942981353209898) (lf 96216999387271)) (node (lf 59926403964965) (lf 6862963493724590800912) (lf 7305658333195195957270) (lf 59926403964965)) (node (lf 114912455614661) (lf 7896026205547059920926) (lf 114912455614661) (lf 114912455614661)) (node (lf 663585) (lf 9150666037728258162766) (lf 663585) (lf 663585))) (node (node (lf 47832447049751) (lf 3277139) (lf 6051162634893771505672) (lf 47832447049751)) (node (lf 16174686381) (lf 6346391613663047041048) (lf 7453250307880231714852) (lf 16174686381)) (node (lf 43435743043599) (lf 8855337967672552390696) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 1157555955245629448) (lf 15906726091) (lf 15906726091))) (node (node (lf 85837127663781805736230924) (lf 3506559) (lf 8560199052099731406856) (lf 85837127663781805736230924)) (node (lf 12819325099) (lf 7896134288639582126104) (lf 1062957272118689860) (lf 12819325099)) (node (lf 14832804051) (lf 7379508373079091216430) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107241) (lf 1157555955648282638) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 7379454317793767399556) (lf 3219847) (lf 1157532867380150308) (lf 7379454317793767399556)) (node (lf 127005875364007) (lf 7822104113566684741648) (lf 909805197973864462) (lf 127005875364007)) (node (lf 46734412161093) (lf 8043708243428550230044) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369947) (lf 9150566947541339553850) (lf 8389369947) (lf 8389369947))) (node (node (lf 26939175854093) (lf 3457325) (lf 1157552660737228868) (lf 26939175854093)) (node (lf 130304007577741) (lf 9150404794865009737744) (lf 8560235088593331830806) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 9150503881753393463326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9445732885817342951584) (lf 9372026971011221946454) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 963870386419859607) (lf 3440993) (lf 6272559592575707807752) (lf 963870386419859607)) (node (lf 1548469) (lf 6862945483724127797272) (lf 945846089620799524) (lf 1548469)) (node (lf 131406606491847) (lf 8855401018067335692328) (lf 131406606491847) (lf 131406606491847)) (node (lf 1639378441399271468) (lf 765688905285771276) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 17044242358287) (lf 878294296514854936) (lf 6125012663782550487052) (lf 17044242358287)) (node (lf 8389107741) (lf 6420178592157042720796) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003799) (lf 9371864819434403758126) (lf 65426781003799) (lf 65426781003799)) (node (lf 138555109966036) (lf 1157532866306408468) (lf 138555109966036) (lf 138555109966036))))) (node (node (node (node (lf 13221601413) (lf 113643749955258445145505848) (lf 882787994900373526) (lf 13221601413)) (node (lf 8191075032088930599054) (lf 1135014318951071772) (lf 7453367388276404027404) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 8043537106642709839900) (lf 12819325111) (lf 12819325111)) (node (lf 5973401673) (lf 9372080992216517935150) (lf 5973401673) (lf 5973401673))) (node (node (lf 86321394720901) (lf 3178773) (lf 882796797234806822) (lf 86321394720901)) (node (lf 101716168335497) (lf 9150287701274697891856) (lf 8560027921910960783380) (lf 101716168335497)) (node (lf 179225630408775) (lf 6715371534432717832222) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604059) (lf 9371909869724328706120) (lf 8523604059) (lf 8523604059))) (node (node (lf 7674638256168252833928) (lf 3506497) (lf 1071965573770756166) (lf 7674638256168252833928)) (node (lf 131403519221903) (lf 7896161305839299887120) (lf 765696606967513114) (lf 131403519221903)) (node (lf 59928551661581) (lf 7895981175048344272936) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 725156514947497992) (lf 15638257831) (lf 15638257831))) (node (node (lf 3959660571) (lf 3408241) (lf 7748326140072920563720) (lf 3959660571)) (node (lf 8120639543) (lf 7822203197156533583896) (lf 8560235097389424853030) (lf 8120639543)) (node (lf 14027448521) (lf 8043618180232095678508) (lf 14027448521) (lf 14027448521)) (node (lf 1648386740367253582) (lf 725160913396727822) (lf 1648386740367253582) (lf 1648386740367253582)))) (node (node (node (lf 22541666230281) (lf 139653681987770) (lf 738675003700289562) (lf 22541666230281)) (node (lf 1315079681447624741) (lf 1080971125167358006) (lf 6272568603073497448462) (lf 1315079681447624741)) (node (lf 499745) (lf 9371729701549977747484) (lf 499745) (lf 499745)) (node (lf 16711885001) (lf 9298077847537477845046) (lf 16711885001) (lf 16711885001))) (node (node (lf 1171471) (lf 3375389) (lf 1157532867782803498) (lf 1171471)) (node (lf 1342104577880981547) (lf 9297870661063897497616) (lf 1062930883839623188) (lf 1342104577880981547)) (node (lf 8486466157489704943750) (lf 9371720695450234617886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14966972575) (lf 9298140910026889052236) (lf 14966972575) (lf 14966972575))) (node (node (lf 117108525670533) (lf 3457353) (lf 1157554860700041298) (lf 117108525670533)) (node (lf 7583703087) (lf 6715317487938654404632) (lf 8781596019677272358938) (lf 7583703087)) (node (lf 121509793800333) (lf 7896026211044618059816) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108474212521) (lf 891801246032773128) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1286173) (lf 3375485) (lf 8781397851398063046664) (lf 1286173)) (node (lf 11584834534455803985946) (lf 8043618169236979400728) (lf 909820591136653354) (lf 11584834534455803985946)) (node (lf 117661972979906) (lf 9298113870836938735660) (lf 117661972979906) (lf 117661972979906)) (node (lf 8855513644349823500462) (lf 891801246435426318) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 92919001325701) (lf 17114587327) (lf 1062938033081122842) (lf 92919001325701)) (node (lf 30239724216359) (lf 1144046259834699888) (lf 7453232281387094294542) (lf 30239724216359)) (node (lf 1515697) (lf 7822320292945868685340) (lf 1515697) (lf 1515697)) (node (lf 14967070931) (lf 9150666024534118629430) (lf 14967070931) (lf 14967070931))) (node (node (lf 113811198713999) (lf 3162407) (lf 93466407551009) (lf 113811198713999)) (node (lf 90673421238059478307651620) (lf 7895981161854204739600) (lf 7748398205363540017174) (lf 90673421238059478307651620)) (node (lf 128107132035271) (lf 9371765731446508404766) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827025) (lf 9372062995410194464846) (lf 1827025) (lf 1827025))) (node (node (lf 1252047979033116695) (lf 3473749) (lf 7305541231908302716936) (lf 1252047979033116695)) (node (lf 12550856885) (lf 7379409281792660979736) (lf 7748515306650433257508) (lf 12550856885)) (node (lf 100949364644900102929465358) (lf 9298077839840896450600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 725157614727577612) (lf 16040943787) (lf 16040943787))) (node (node (lf 121506572230797) (lf 878288798419763216) (lf 8781596009781667708936) (lf 121506572230797)) (node (lf 1532059) (lf 9371900836136794882072) (lf 8560235117180634153034) (lf 1532059)) (node (lf 14564368581) (lf 7896026214343152943150) (lf 14564368581) (lf 14564368581)) (node (lf 132506789224625) (lf 1157507577538592788) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 614413) (lf 3449251) (lf 909817289648668705) (lf 614413)) (node (lf 1035927981128999046) (lf 9150269686876188377104) (lf 1044913186795225102) (lf 1035927981128999046)) (node (lf 178126521434181) (lf 8855392004271011168284) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369933) (lf 9372080998813587701818) (lf 8389369933) (lf 8389369933))) (node (node (lf 44531361882121) (lf 3424565) (lf 1157555959272161348) (lf 44531361882121)) (node (lf 6936768500368374268044) (lf 7527109330774125920272) (lf 1071939182606008342) (lf 6936768500368374268044)) (node (lf 50033081294923) (lf 8855364983772758523934) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925351) (lf 9150666044325327929434) (lf 1925351) (lf 1925351))) (node (node (lf 13745439023113) (lf 3539297) (lf 666607519560531976) (lf 13745439023113)) (node (lf 12148056213) (lf 7895963151853741735960) (lf 7748398214159633039398) (lf 12148056213)) (node (lf 8781650092566125297862) (lf 9298239969427482083368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091565) (lf 882794047046451212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 52228882915343) (lf 878304192119652376) (lf 8559982881516640485388) (lf 52228882915343)) (node (lf 12685058221) (lf 7379409283991684235292) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038939215052822) (lf 9150512897748741242926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138553767657652) (lf 909815645347594260) (lf 138553767657652) (lf 138553767657652))))) (node (node (node (node (lf 7231862348606289805445) (lf 1153058409375531192) (lf 1157533965952270358) (lf 7231862348606289805445)) (node (lf 1318945) (lf 878300893987373086) (lf 891789699952721932) (lf 1318945)) (node (lf 12819292335) (lf 7527046286976412385308) (lf 12819292335) (lf 12819292335)) (node (lf 8120901717) (lf 8855355988668131672116) (lf 8120901717) (lf 8120901717))) (node (node (lf 112710479126669) (lf 3326229) (lf 909818394999078950) (lf 112710479126669)) (node (lf 128104984289417) (lf 6346391609265000529936) (lf 7453250299084138692628) (lf 128104984289417)) (node (lf 127007486189767) (lf 7895963155152276619294) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376054815) (lf 9372062992111659581512) (lf 6376054815) (lf 6376054815))) (node (node (lf 46732801155093) (lf 3195205) (lf 945866977925742625) (lf 46732801155093)) (node (lf 131403384971407) (lf 8043744265628499492880) (lf 882790197279359002) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 7379481348182792060968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 725160912994074632) (lf 1908841) (lf 1908841))) (node (node (lf 6107160603) (lf 3506545) (lf 6272631650169745866760) (lf 6107160603)) (node (lf 8120639529) (lf 9371729699350954491928) (lf 7748515309948968140842) (lf 8120639529)) (node (lf 16174948557) (lf 7600977387255553949740) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 725164211931660302) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1188972293469110281) (lf 1711438235534327868) (lf 1157516374034399258) (lf 1188972293469110281)) (node (lf 99517413531813) (lf 963880284506996808) (lf 675618017350172686) (lf 99517413531813)) (node (lf 401441) (lf 7822239228152575868956) (lf 401441) (lf 401441)) (node (lf 51133398278219) (lf 8855364996966898057270) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 25840603766799) (lf 3490077) (lf 909820594022334506) (lf 25840603766799)) (node (lf 129205167055019) (lf 7527028265980833103888) (lf 8559982887014198624278) (lf 129205167055019)) (node (lf 57729259987013) (lf 8855220868584682405918) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 9298276018015710412876) (lf 778321) (lf 778321))) (node (node (lf 954848893111279748) (lf 3195211) (lf 1157555961688080488) (lf 954848893111279748)) (node (lf 7583703081) (lf 7822122132363240767512) (lf 1071941381629263898) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 9371765736944066543656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063176) (lf 945844441561317384) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 33537051025421) (lf 3473789) (lf 7748398197666958622728) (lf 33537051025421)) (node (lf 12685107355) (lf 7822320290746845429784) (lf 945849388155682858) (lf 12685107355)) (node (lf 46734814781461) (lf 9298122878036193493036) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 945844441963970574) (lf 1974385) (lf 1974385)))) (node (node (node (lf 110511187435657) (lf 1056893) (lf 88521021767706) (lf 110511187435657)) (node (lf 161631833489447) (lf 6198790635077291409424) (lf 7453250295785603809294) (lf 161631833489447)) (node (lf 2105521) (lf 9298059818845317169180) (lf 2105521) (lf 2105521)) (node (lf 14698569931) (lf 9372080996614564446262) (lf 14698569931) (lf 14698569931))) (node (node (lf 113811198828687) (lf 3326247) (lf 1157533969039278148) (lf 113811198828687)) (node (lf 97318390292621) (lf 7600842263873569800208) (lf 7453367393773962166294) (lf 97318390292621)) (node (lf 128107668906181) (lf 8043618172535514284062) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810641) (lf 9371909876321398472788) (lf 1810641) (lf 1810641))) (node (node (lf 100615582834823) (lf 3359067) (lf 6051171642093026263048) (lf 100615582834823)) (node (lf 1523894) (lf 7895918115857467949080) (lf 8560181053094384680996) (lf 1523894)) (node (lf 131405666967751) (lf 8855364989270316662824) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 1157507577001721868) (lf 1941613) (lf 1941613))) (node (node (lf 121508719730837) (lf 878300893047848976) (lf 5534662810227242549260) (lf 121508719730837)) (node (lf 4094124077) (lf 9371909843336049639448) (lf 1044946172144058442) (lf 4094124077)) (node (lf 14295802005) (lf 8043618181331607306286) (lf 14295802005) (lf 14295802005)) (node (lf 974931) (lf 738678859507204116) (lf 974931) (lf 974931)))) (node (node (node (lf 352283) (lf 3383707) (lf 945846092506480676) (lf 352283)) (node (lf 57727112241189) (lf 6198808649475800924176) (lf 6124994653782087483412) (lf 57727112241189)) (node (lf 112713432342661) (lf 9298122869240100470812) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 9371864833728054919240) (lf 14832853197) (lf 14832853197))) (node (node (lf 82209907429036952849072136) (lf 3424567) (lf 909835981346619425) (lf 82209907429036952849072136)) (node (lf 8707709974640019669132) (lf 7822320286348798918672) (lf 738675009203240986) (lf 8707709974640019669132)) (node (lf 129207314800843) (lf 9298113863140357341214) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906709733) (lf 9298276037806919712880) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122774184073) (lf 3342697) (lf 6272568599774962565128) (lf 84122774184073)) (node (lf 65424633159703) (lf 6862963498122637312024) (lf 765703204037279782) (lf 65424633159703)) (node (lf 8781650092566125265038) (lf 9372080988917983051816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127393965) (lf 909815644810723340) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86440483642843358226989070) (lf 963877532842246168) (lf 7748371178268217606156) (lf 86440483642843358226989070)) (node (lf 16980091037) (lf 8043492070646436053020) (lf 16980091037) (lf 16980091037)) (node (lf 122609976631495) (lf 8855392014166615818286) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 1157552657516003348) (lf 8121147447) (lf 8121147447)))))) (node (node (node (node (node (lf 13020217476) (lf 8523800631) (lf 738678859641421846) (lf 13020217476)) (node (lf 87421577519247) (lf 878301993364799516) (lf 747674511876603916) (lf 87421577519247)) (node (lf 8523341883) (lf 6346436651858344083484) (lf 8523341883) (lf 8523341883)) (node (lf 8191327264458147414166) (lf 9298122879135705120814) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 5167521805) (lf 3326217) (lf 1071946878649925665) (lf 5167521805)) (node (lf 89464347826477860678582280) (lf 7379400270195359711248) (lf 8559964871516177481748) (lf 89464347826477860678582280)) (node (lf 7822338331541218279556) (lf 9371927859933582409756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832803997) (lf 7896161336625625464904) (lf 14832803997) (lf 14832803997))) (node (node (lf 97316511015049) (lf 3506491) (lf 1044943972181000225) (lf 97316511015049)) (node (lf 61026049810447) (lf 9298059812248247402512) (lf 7231889373497756303386) (lf 61026049810447)) (node (lf 1053962173398212802) (lf 9298239963929923944478) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906676933) (lf 88519813898248) (lf 15906676933) (lf 15906676933))) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 675614718815289352) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 7895981166252251250712) (lf 7748524314949199642662) (lf 101717107859607)) (node (lf 5436465169) (lf 9297942734051098345516) (lf 5436465169) (lf 5436465169)) (node (lf 9298226494919463764140) (lf 1044923633632083980) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 10134610055) (lf 16980336827) (lf 1044923634303172630) (lf 10134610055)) (node (lf 1319071) (lf 954870333990141982) (lf 1044912087283597324) (lf 1319071)) (node (lf 17114325151) (lf 7379481341585722294300) (lf 17114325151) (lf 17114325151)) (node (lf 14564384981) (lf 8043618185729653817398) (lf 14564384981) (lf 14564384981))) (node (node (lf 112711552966797) (lf 3326231) (lf 1157552658723962918) (lf 112711552966797)) (node (lf 8560118005452542083208) (lf 7526983229984559317008) (lf 882786898744475668) (lf 8560118005452542083208)) (node (lf 127008023109831) (lf 7527046288075924013086) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 8855392030659290234956) (lf 14967070927) (lf 14967070927))) (node (node (lf 1243039680132513813) (lf 3211591) (lf 1062960569982205985) (lf 1243039680132513813)) (node (lf 8781505959783715651726) (lf 9372062961325334003728) (lf 7748542322750639390746) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 9150368779262130241576) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361844068098088) (lf 738678858701897736) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 120409073885339) (lf 3424633) (lf 8560027915313891016712) (lf 120409073885339)) (node (lf 16711622839) (lf 7822239225953552613400) (lf 8560181056392919564330) (lf 16711622839)) (node (lf 1728595) (lf 9150503889449974857772) (lf 1728595) (lf 1728595)) (node (lf 132507191861423) (lf 765690004797399054) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 110510650499207) (lf 2072765) (lf 891801247240732698) (lf 110510650499207)) (node (lf 125906229502117) (lf 954876383787122766) (lf 7748326143371455447054) (lf 125906229502117)) (node (lf 1564849) (lf 9371765730346996776988) (lf 1564849) (lf 1564849)) (node (lf 12765570287955624935450) (lf 8855392018564662329398) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 5301985295) (lf 3490079) (lf 1157540564364312618) (lf 5301985295)) (node (lf 128655344124075) (lf 8855193839290336739344) (lf 7748371183765775745046) (lf 128655344124075)) (node (lf 99135164195684672269221896) (lf 7379517371482252951582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 729169) (lf 8855401038958056620110) (lf 729169) (lf 729169))) (node (node (lf 30238650343447) (lf 3359055) (lf 141303082827884) (lf 30238650343447)) (node (lf 16174686383) (lf 9297861658262689251352) (lf 747687706016137252) (lf 16174686383)) (node (lf 1695823) (lf 7600959370658021179432) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 1062938031873163272) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 85837127537679366701088780) (lf 3408255) (lf 7453367386077380771848) (lf 85837127537679366701088780)) (node (lf 12819325099) (lf 9371846792941266337816) (lf 909834884787814468) (lf 12819325099)) (node (lf 14564368595) (lf 9372026947921477763116) (lf 14564368595) (lf 14564368595)) (node (lf 111225898279995991998988336) (lf 1062938032275816462) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 7379454313395251101828) (lf 2105593) (lf 1157518573728776228) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 7379382255796850196496) (lf 882783600209592334) (lf 127005875314855)) (node (lf 1663171) (lf 9371864809538799108124) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 9371864826031473524794) (lf 1810525) (lf 1810525))) (node (node (lf 927837191354310790) (lf 3309867) (lf 1157540566109143108) (lf 927837191354310790)) (node (lf 130304812884139) (lf 7379517363785671557136) (lf 8560181045397803286550) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 8855337962174994251806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1777825) (lf 9372081013107238862932) (lf 1777825) (lf 1777825))) (node (node (lf 118209782145159) (lf 3318163) (lf 5534689829625983565832) (lf 118209782145159)) (node (lf 1515701) (lf 9371657641756916432920) (lf 8781559996377811468324) (lf 1515701)) (node (lf 113813078204559) (lf 8855392010868080934952) (lf 113813078204559) (lf 113813078204559)) (node (lf 1639378441600868428) (lf 1157515273583230988) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 8117414157133615939724) (lf 1135014318145765392) (lf 7453151215494289850380) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 9372080980121890029592) (lf 8389107765) (lf 8389107765)) (node (lf 52232641470487) (lf 7600977388355065577518) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980418741) (lf 765700457271476244) (lf 16980418741) (lf 16980418741))))) (node (node (node (node (lf 13221568645) (lf 13872528070710259417176) (lf 765694402843910166) (lf 13221568645)) (node (lf 122606218043535) (lf 963877533110681628) (lf 7748398199865981878284) (lf 122606218043535)) (node (lf 4228243487) (lf 7600815248872875294748) (lf 4228243487) (lf 4228243487)) (node (lf 999917328870719638) (lf 9372026949020989390894) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 42333143965709) (lf 3457297) (lf 765703206922960934) (lf 42333143965709)) (node (lf 128104447402149) (lf 7895909104260166680592) (lf 6125057704176870785044) (lf 128104447402149)) (node (lf 1630279) (lf 9372080982320913285148) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 8855401035659521736776) (lf 1826911) (lf 1826911))) (node (node (lf 114910844559497) (lf 3408193) (lf 1062958374515998790) (lf 114910844559497)) (node (lf 97318524510351) (lf 9371864802941729341456) (lf 8560054946807259938842) (lf 97318524510351)) (node (lf 59928551710733) (lf 7379472340983537303592) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369543845) (lf 141300800765985) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080612379) (lf 3285391) (lf 7231817306008113594376) (lf 2080612379)) (node (lf 855785096552431766) (lf 7379481339386699038744) (lf 8707773021182350671910) (lf 855785096552431766)) (node (lf 5436416017) (lf 9371765739143089799212) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 1071933684510367756) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 13355901063) (lf 139654890078394) (lf 1157555956185153558) (lf 13355901063)) (node (lf 1351717) (lf 963877534318641198) (lf 666610818095415310) (lf 1351717)) (node (lf 516129) (lf 8043564128240474112028) (lf 516129) (lf 516129)) (node (lf 14564368585) (lf 9298059833138968330294) (lf 14564368585) (lf 14564368585))) (node (node (lf 918828892453732493) (lf 3473689) (lf 91270270599206) (lf 918828892453732493)) (node (lf 32438747504683) (lf 8043492064049366286352) (lf 909808496508747796) (lf 32438747504683)) (node (lf 7896134315035445444742) (lf 8855211861385427648542) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587351) (lf 9298122895628379537484) (lf 17114587351) (lf 17114587351))) (node (node (lf 117108257235077) (lf 3342663) (lf 1044950569250865185) (lf 117108257235077)) (node (lf 3288719405) (lf 6346382606463792283672) (lf 909811795043631130) (lf 3288719405)) (node (lf 130305886871693) (lf 7379517376979811090472) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915977) (lf 765700456466169864) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 981886983952629915) (lf 3539321) (lf 7305658325498614562824) (lf 981886983952629915)) (node (lf 16711622809) (lf 7379535382582227583000) (lf 7748542331546732412970) (lf 16711622809)) (node (lf 1522266157846528083) (lf 9298086849239174463532) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773255855) (lf 882794047180668942) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 84122371432581) (lf 115457138711701987074490430) (lf 1157540563290570778) (lf 84122371432581)) (node (lf 1026919682362613892) (lf 1135024766928781398) (lf 6272631653468280750094) (lf 1026919682362613892)) (node (lf 1548465) (lf 9371783744745506291740) (lf 1548465) (lf 1548465)) (node (lf 14832853195) (lf 9150548930943806783542) (lf 14832853195) (lf 14832853195))) (node (node (lf 113809185431687) (lf 3227941) (lf 1157554858015686698) (lf 113809185431687)) (node (lf 59926403964941) (lf 7379472327789397770256) (lf 7748380190965030502422) (lf 59926403964941)) (node (lf 119310502125765) (lf 8855256897381701435422) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 9298239990318203011150) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1252030385236410391) (lf 3375445) (lf 6124949611188743929864) (lf 1252030385236410391)) (node (lf 11879653521) (lf 6420178589958019465240) (lf 7748398213060121411620) (lf 11879653521)) (node (lf 61028197556239) (lf 9298059825442386935848) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726059) (lf 88519813808136) (lf 15906726059) (lf 15906726059))) (node (node (lf 86322065875085) (lf 3539327) (lf 8707773004689676255240) (lf 86322065875085)) (node (lf 12819325083) (lf 8855364980474223640600) (lf 7748542346939895201862) (lf 12819325083)) (node (lf 14295916741) (lf 7527091332868290822190) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107185) (lf 88520216461326) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 122893) (lf 3318163) (lf 891802890870751265) (lf 122893)) (node (lf 819750800968704134) (lf 7895891089861657165840) (lf 8560235084195285319694) (lf 819750800968704134)) (node (lf 1459212463857270853) (lf 8855364982673246896156) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869853) (lf 9298140900131284402234) (lf 6241869853) (lf 6241869853))) (node (node (lf 44531361898509) (lf 3506477) (lf 1062957271447273505) (lf 44531361898509)) (node (lf 130304812884133) (lf 9297978747454954586128) (lf 8707809041183276679190) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 9298077834343338311710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892581) (lf 9298276023513268551766) (lf 1892581) (lf 1892581))) (node (node (lf 963870386017198214) (lf 3473761) (lf 7453151213295266594824) (lf 963870386017198214)) (node (lf 12148056213) (lf 7379454317788934766616) (lf 7231889380094826070054) (lf 12148056213)) (node (lf 122609439662223) (lf 9150548923247225389096) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057873069) (lf 765700456734605324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 34636696870935) (lf 878296495538143256) (lf 6272586616372495335436) (lf 34636696870935)) (node (lf 12685107381) (lf 6641539521041959993372) (lf 12685107381) (lf 12685107381)) (node (lf 52232641372183) (lf 7822347324439237607470) (lf 52232641372183) (lf 52232641372183)) (node (lf 138555109966004) (lf 891801246838079508) (lf 138555109966004) (lf 138555109966004))))) (node (node (node (node (lf 11074183301) (lf 13872528070709319761976) (lf 882794047717539862) (lf 11074183301)) (node (lf 8191210140627843104918) (lf 878294296917508126) (lf 8781532961585907662860) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 9297915703657241051164) (lf 12819325103) (lf 12819325103)) (node (lf 8120901719) (lf 9371765743541136310324) (lf 8120901719) (lf 8120901719))) (node (node (lf 95117487743109) (lf 3195157) (lf 1157532867514368038) (lf 95117487743109)) (node (lf 128104447402121) (lf 9297861653864642740240) (lf 738671710668357652) (lf 128104447402121)) (node (lf 179226167279687) (lf 7379454321087469649950) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376087583) (lf 9298239987019668127816) (lf 6376087583) (lf 6376087583))) (node (node (lf 1220629) (lf 3522881) (lf 1157555959406379078) (lf 1220629)) (node (lf 96218744414351) (lf 8855391997673941401616) (lf 7453367395972985421850) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 8855211866882985787432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 1157502079175065608) (lf 16040911047) (lf 16040911047))) (node (node (lf 6107144219) (lf 3441009) (lf 8559982879317617229832) (lf 6107144219)) (node (lf 3825639449) (lf 7895990173451506008088) (lf 945847189132427302) (lf 3825639449)) (node (lf 16174948559) (lf 7527172396562072010796) (lf 16174948559) (lf 16174948559)) (node (lf 1648386740367253550) (lf 1157506477624295438) (lf 1648386740367253550) (lf 1648386740367253550)))) (node (node (node (lf 40133852274697) (lf 2072701) (lf 738678859909857306) (lf 40133852274697)) (node (lf 160531650773029) (lf 1144021519950659638) (lf 7453160223793056235534) (lf 160531650773029)) (node (lf 466993) (lf 7379508363183486566428) (lf 466993) (lf 466993)) (node (lf 14564270233) (lf 9371864823832450269238) (lf 14564270233) (lf 14564270233))) (node (node (lf 2080514063) (lf 3391773) (lf 891806195512819754) (lf 2080514063)) (node (lf 102816082665643) (lf 9371657637358869921808) (lf 6272586621870053474326) (lf 102816082665643)) (node (lf 1646665) (lf 7379481342685233922078) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 9150666036628746534988) (lf 17114587295) (lf 17114587295))) (node (node (lf 117110136348821) (lf 3490121) (lf 1157555960211685458) (lf 117110136348821)) (node (lf 3288702993) (lf 7379400274593406222360) (lf 945840592062660634) (lf 3288702993)) (node (lf 130305886822541) (lf 8855256902879259574312) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803241) (lf 1157533965012746248) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 15944730714125) (lf 3391869) (lf 7231889363602151653384) (lf 15944730714125)) (node (lf 1414164371881811994) (lf 8855274908481676066840) (lf 8560235099588448108586) (lf 1414164371881811994)) (node (lf 119860996235458) (lf 9371900847131911159852) (lf 119860996235458) (lf 119860996235458)) (node (lf 9372026984762365821102) (lf 1157533965415399438) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 110511187370117) (lf 1153061708313116862) (lf 1157554856941944858) (lf 110511187370117)) (node (lf 1324087980348211239) (lf 1144052856904466556) (lf 7748380186566983991310) (lf 1324087980348211239)) (node (lf 1515681) (lf 7896107269240841109532) (lf 1515681) (lf 1515681)) (node (lf 122610245066907) (lf 9298239977124063477814) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 96217938911367) (lf 3211559) (lf 93469293854762) (lf 96217938911367)) (node (lf 90673421238059478307651596) (lf 8043555114444149587984) (lf 8560054944608236683286) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 7379535385880762466334) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 9372081009808703979598) (lf 2105567) (lf 2105567))) (node (node (lf 87421443301511) (lf 3490133) (lf 7453115184498247565320) (lf 87421443301511)) (node (lf 12483739828) (lf 7526983234382605828120) (lf 8560172045895129923620) (lf 12483739828)) (node (lf 100949364644900102929432590) (lf 9371864816135868874792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925323) (lf 725160913262510092) (lf 1925323) (lf 1925323))) (node (node (lf 121508719730843) (lf 878294295977984016) (lf 8707908112678497615880) (lf 121508719730843)) (node (lf 12550758555) (lf 8043744270026546003992) (lf 8707809069770579001418) (lf 12550758555)) (node (lf 119311307415701) (lf 8855256906177794457646) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107209818288) (lf 725164212334313492) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 221199) (lf 3482023) (lf 909817295487451172) (lf 221199)) (node (lf 1035927981531652230) (lf 9297843639466133225488) (lf 1062927585304739854) (lf 1035927981531652230)) (node (lf 178126521466949) (lf 9371900838335818137628) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241755165) (lf 8855355999663247949896) (lf 6241755165) (lf 6241755165))) (node (node (lf 44533509398537) (lf 3473717) (lf 107760058925089) (lf 44533509398537)) (node (lf 8707709976289488486564) (lf 8043618164838932889616) (lf 6272631660065350516762) (lf 8707709976289488486564)) (node (lf 1486237360290627659) (lf 9371873817837565493278) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1892547) (lf 9298239996915272777818) (lf 1892547) (lf 1892547))) (node (node (lf 84628054252200188107210772) (lf 3178857) (lf 5682272789415183171592) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 8855193843688383250456) (lf 8560054953404329705510) (lf 1499191)) (node (lf 8191291231262545068174) (lf 9372026945722454507560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 1157532865769537548) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 52231030431771) (lf 900827138058944536) (lf 693631316348059660) (lf 52231030431771)) (node (lf 12685058205) (lf 7600770212876601507868) (lf 12685058205) (lf 12685058205)) (node (lf 119311441748167) (lf 9298086850338686091310) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043460841767092) (lf 1157540562887917588) (lf 1135043460841767092) (lf 1135043460841767092))))) (node (node (node (node (lf 9597689991) (lf 17114833131) (lf 909815645481811990) (lf 9597689991)) (node (lf 270367) (lf 878304192522305566) (lf 7748542315054057996300) (lf 270367)) (node (lf 12819292319) (lf 7895981168451274506268) (lf 12819292319) (lf 12819292319)) (node (lf 5973385241) (lf 9371864822732938641460) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552868493) (lf 3162391) (lf 1157536166049300518) (lf 112711552868493)) (node (lf 128105521160329) (lf 6420178585559972954128) (lf 7748398204264028389396) (lf 128105521160329)) (node (lf 113812943986823) (lf 8855193846986918133790) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523604047) (lf 9372081006510169096264) (lf 8523604047) (lf 8523604047))) (node (node (lf 46732801187861) (lf 3227973) (lf 945866983227408458) (lf 46732801187861)) (node (lf 131403384938639) (lf 9298122862643030704144) (lf 7453376403172240179226) (lf 131403384938639)) (node (lf 114912724082885) (lf 7600842277067709333544) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642313) (lf 1157506477221642248) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 50031738740763) (lf 3539313) (lf 7231862342004387381256) (lf 50031738740763)) (node (lf 8120639513) (lf 6862999526919656341528) (lf 8560172049193664806954) (lf 8120639513)) (node (lf 14027432081) (lf 7822338316140471222316) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735783) (lf 738668406630522894) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1188989886728896521) (lf 14020102025498287898684) (lf 765696601867165722) (lf 1188989886728896521)) (node (lf 95119098552453) (lf 981894683016511560) (lf 6125012664882062114830) (lf 95119098552453)) (node (lf 1056817) (lf 7896026204447548293148) (lf 1056817) (lf 1056817)) (node (lf 50033349713947) (lf 9150512902146787754038) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 43432789811215) (lf 3522845) (lf 909820591874850858) (lf 43432789811215)) (node (lf 102266259734699) (lf 7600815242275805528080) (lf 8707556839604143472662) (lf 102266259734699)) (node (lf 40136939708425) (lf 9297942726354516951070) (lf 40136939708425) (lf 40136939708425)) (node (lf 778273) (lf 9372062994310682837068) (lf 778273) (lf 778273))) (node (node (lf 954862087519273109) (lf 3293515) (lf 141302814392424) (lf 954862087519273109)) (node (lf 7583703057) (lf 7895909108658213191704) (lf 6272640672762163413028) (lf 7583703057)) (node (lf 8707800064226900869260) (lf 7379535391378320605224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063144) (lf 1157540562082611208) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 51129237069837) (lf 3506557) (lf 8560054936911655288840) (lf 51129237069837)) (node (lf 1548475) (lf 7896107267041817853976) (lf 1044928579958013994) (lf 1548475)) (node (lf 51132995510293) (lf 8855419034664868462636) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946281) (lf 1157540562485264398) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 110512261177481) (lf 1056889) (lf 141297579900954) (lf 110512261177481)) (node (lf 161631833538599) (lf 6346364587667236257808) (lf 7748398200965493506062) (lf 161631833538599)) (node (lf 2105505) (lf 9371846795140289593372) (lf 2105505) (lf 2105505)) (node (lf 120410684874907) (lf 8043681238323460374586) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 783713206245908614) (lf 3424553) (lf 909834887673495620) (lf 783713206245908614)) (node (lf 130304007577771) (lf 7822203192758487072784) (lf 7748515298953851863062) (lf 130304007577771)) (node (lf 119310502109321) (lf 9371783745845017919518) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105565) (lf 8855419056655101018196) (lf 2105565) (lf 2105565))) (node (node (lf 118207768879239) (lf 3391835) (lf 6124958618387998687240) (lf 118207768879239)) (node (lf 1482805) (lf 8043492068447412797464) (lf 8707755005684329529380) (lf 1482805)) (node (lf 114912858267791) (lf 9150512894450206359592) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930637) (lf 725164211797442572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 121508719730829) (lf 878304191582781456) (lf 6272532573176966791180) (lf 121508719730829)) (node (lf 4094124061) (lf 9298140881439586730008) (lf 1062960570653573194) (lf 4094124061)) (node (lf 8117540287063797563540) (lf 7600959373956556062766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980582613) (lf 1157515274120101908) (lf 16980582613) (lf 16980582613)))) (node (node (node (lf 614427) (lf 3178761) (lf 1157540563961659428) (lf 614427)) (node (lf 57727112241161) (lf 6346382602065745772560) (lf 7231799298206673846292) (lf 57727112241161)) (node (lf 117111478853765) (lf 9371909845535072895004) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353243) (lf 8855365006862502707272) (lf 16980353243) (lf 16980353243))) (node (node (lf 82209907429036952849055752) (lf 3506487) (lf 909835987185123398) (lf 82209907429036952849055752)) (node (lf 8707709976289488437388) (lf 7896107262643771342864) (lf 6272640667264605274138) (lf 8707709976289488437388)) (node (lf 8634058124478226456770) (lf 8855401012569777553438) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1908965) (lf 9372063014101892137072) (lf 1908965) (lf 1908965))) (node (node (lf 101715094462601) (lf 3178861) (lf 7305586267904576503816) (lf 101715094462601)) (node (lf 11437260579666835849238) (lf 7379472332187444281368) (lf 7748515307749944885286) (lf 11437260579666835849238)) (node (lf 8781650092016033906830) (lf 7527055302971760164908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167116) (lf 1157536164304470028) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86441664234464075638292494) (lf 981891931351760920) (lf 6272640659568023879692) (lf 86441664234464075638292494)) (node (lf 1564735) (lf 8855148809891132719132) (lf 1564735) (lf 1564735)) (node (lf 122609976631447) (lf 9298113871936450363438) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827109511255) (lf 1157554856539291668) (lf 69827109511255) (lf 69827109511255)))))))
set_option maxRecDepth 524288 in
private def p41246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd72a84c6e508be11640c380210315541e1ea835caa0b1c34a0e5503a26a54063ee9146a9ff21944318751105d53f61ea81aaa9f71c5ca7254f9840e06b2a7bc6e90dca005400484f0a9eb235443fc9b110fd53ce4328863105a198468b540d91ba503424b541788d2505aa78c60129c953be38294ed90d221943a7877ea9d7218c35986eca9d30d2411e82a0a9cf217c30b86910d9d539623284b4a9af166ca6b54aba9560732a4bd497055152c636b88632961538e22586d70431538642d86690d9e212c4e18968a99708a434094caa92f0d24a4b82a6a9bf08a41f9841508c153762da8664a9b7030405f8b4ea9b30d0417d54d788f213a2a65c6a70dd952d623185950d4e532ca5a86ed09f218bc24647db90d216843ed54d584c60a827bbcf751eee1182a69c6d70db21182a68c4790d0614f2a67c7330e6a1beaa66c8690fb5532e33d867d09193f7e7ef8fdd08c153265ac80bd1725531e4878440a98b10741ae47998f7e1e62a61c14d174952d62ca94b50dd9530627c8540a97f52fc06080bf196d52fe67080bd1bbd52f615082ab0e2a09daa5dc463091552e611e82aaa96f22f41db8879120d52d62678576a967119424f8006a96315dc2be87530f6552be43d8974a95b21d44d354ab8d9e22dc4dc896a9a3734f42088d1aa8ff51fc0e254a98dfe12324b8c2290d16029c0f3494593722542477c87912e21b3a16cc6750eca0b6428e88ef12e625124e1c9c51385529e27c8664914326cc45054a5855200c427754a3a0da41ac23054a18e02122aa4fc71b0df552763a58786a937177409e549987960e241ae54978e1a0942a4ac74b0f053d967b38f6508c1524e1a483f5047a0bd2a48c22b28de1b94230548f935223d2a46c7590df5522e38a86faa9131bf437d548787ea0d2423054858e121c3c29d41838456060aa41c22704255206317859b08f213c2a3fc8bd088221e448a4fe39fc23f8c230508fa11e4244230546b8ea251aaa3ec4690b9e16da1abc37106ad51ee1b9835aa8f30d545a9547786de04ea7f4cfe71fd21182a3ac7190df551ce1b88358a8e308ac31b8188a8df08ac0c4546d844e1064109546b8e2e1beaa34c7550df551761f6945c909f119c3ad85068bcf216c34d884e8bc7179c2f186cea8cf174c2db54638eb2518aa32c9c51205518e1e982c6a8c31d4437d44ad88ca12b2a2fc85b109d517642e867908820734487945b937222daa2cc9b91329515e17080a8a8ab1c3437d495b938a256aa29c99328a327144a3497f936225faa27c37504a1513646c88a3931e228aa25c86910ca218c70a8e0f0ebe37b2a00c6e90dbe0084003800f001215129fdc45d08a6006c00a82fea147428c24a53f992ce24b268bcd1727f6417c3a8886510c620b4a00904b0cba4fe2a00cd1727f61d444328863105e0f4ca005449803e0382a09d42711a94fee68b875110ca218c41783d327f601f4a095447a24a511604090caa7f7345c3a8886510c620bc1e993fb0fba510a4a5c86910ce252aa21c07d21b14fee68b875110ca218c416865d105e0f4c9fd487190e2248aa20c87111b950fe46e8499281b21c4497540390d2219c39e873f096e09e424a825b214724b44b388daa0b7003c0034f61802e001a6c3c86910ce1c8c3928e5492971c8c3928ee8924f249c4d9894a9a2f2194431940d105a5034432886328063d8441783d31a2e416a6bfc87111a5345e68b8705218e094c851844b08ba0c8c4348459226a1bfc3869131054641fc3df827d1a49345e36f86d70cca1bfc382870d0fba114c22e82f704a6112c191914710d2218c68b908121960b341828d891b0e36143c68d7f09f2360268bc45908ba094c15187bf1a2e09f48464d1790d221944318d251aea35dc68b87930eca357427c8d529ec33d8436f86d728061994233940d0df550f638586fa9ec3500ca06886510c620bc1e98f61209e4fee03e90c6a073119c00a852909193d86a06886510c620bc1e983b10dde1b7c36b94030cca21a443386e508be117422987ed0fde50741b9835f03ca177ca1f82f50f0250f47b0904327f6415c81c82cf11cb239415a543d80fa50f2a1fc86910ca117422980150a521dfc17b80b0a87b0f4ca1dc7dd21b1239611d942711c922564d88894a87304e400354378f261e3c71e54358042001a4a6c98f129950ce184825ea807503443288630cba20bc1e99402a86345242a5911aa85f12f424a542d802a001aa15c6ef10d2219c37486e50e2613a43a354298b9e1fb2a13c9b11195509643388650ba61fb282dd05b21a5508e080801f01c5416e03e905aa843202c709541f90063b52a0ec86710ca0dc43f7541380fe43026c3c86910ca504c6c3493f92ce24faa0dc02b000d235e43688d704b150664d8891aa82f173c24654158dca117c22c802f0c0216d4259816f000e015c097818aa82721a443287630eca38326c3cd870ebe3612a06c7590eae500ea01940d00fa4302a08c37d04b9503e0138006a81b01fca01540b8012502637c9407803e001aa02c50b08ed500e82594018102410a9ffc86710ca1fba9fec9b3124d4fee82d830520854fe63ee904ea7ef1be49fac6010b713bde3b187651ded4fce4d988d6a7e3152c24c53efa05e0c1480950a3a26e0c1485153ed8b1a0cf439187c8a7d7098415153e98dd21b949f3c49b09cd) (ReplayFast.packedGroup 6 0x117c22c85bb08f2535c878853b08e2246c48e886b10da235444095432a8e3ffc0c585df175a05d437d902b09f653c2aa3c863146e55160088006aa871fdc25b88cb10c600ac018849f007e3f248558e430182095aa90c7f70066232c43188691cb2219472e86e90dca1b7c3b0954b1b1e54cc57895210a8a13c42748083014a029c38e8c472a6e218c4338e5b146e185c72984a3000d54de43288631cba0fb433c88691cb2164419f822510ce396c42c845f2a6d54e643288631cba0fb433c88691cb2164419f822510ce396c42c845f0c3a54de40b89a5134e21cc43a88b7111a25b40e580fb0d9e06340fa80b529c63352a90c86310d239644328e5d0ec2363caa587f70066219c72d88590dca1b7c22f845908a611ac23c8e4b0c3a19c4a90871d102e269443989510b86045c0c58bad023654e2a90c86510c6397423c886708f621a472c87f700661d846c7845d08b2550c15547f79196218c4338e5b10d239644328e5d0dd21b9422e84592a421c743908d3d2a6e3d2427882ab0ec21d7c3878d8f1c6e08f423c87f6aa6f218c4348e5910ce396ca9087211a7a01640269536aa8708f43fb553b90c654de51b8006aa43232c43188671cb621a472c88651cba28dc37486e50dbe117c22c95470ec21d7c6c78e372a965514a9d85450106027c0538af1188e089419f867907da54844458873116e072c0e681172a6e18945d695432aa750040c3554b90c621a472c88651cba1d846c788671cb628dc372845f08b20e741cf83992a9634f45d68e1729d2062ca37812d005a001aaa2c86710ca55147a295498dfe1fb2aa2c86310ce396c725861d10ca397442c8817135621dc47089a710ea22344348e592a8e1d7c71b87611b1e232c37486df08ba114caa295210a8a0bfc23d822f05121fdc11e8d3caa43020c04f8af1044a5482aa3c8cb10c6219c72d88691cb221647a4913b09b61384aa29547132e21d44d3954b2a92392c30e8816aa93218c4338e5b11963d24aa5913b09b613848789111096e16ecaa486172aa3125caa7c4752a9b5064492554b873a0e7c69e8061175955264658f492276136c270886310d23964aa29547132e21d44d388671cb6216440b55479196218c4348e5910b21ba436f86d70f961f142c485850b221e2c71b8e4315e21514080857caa8b0cf419f8d3d00be2bc2aa1c863146e1ba4372845f08b2062ca3784e9025e54fe0178006aa77232c43188691cb2219472e84791c6e1d7c7a484e1227554de0c688cb10c6219c72d88691cb2219472e88590dd21b7c22f8453022e079462388172a6a06dc4d387610ebe21d46c78e37111a151404f8af1067e54862c880fe91971c143a5886310ce396c43488650dca1b7c3bf88cb2a42187431086251c9638c45d684790bbe04c43f75521aa6e045ca90875d10c6219c72d88691cb2219472e88590dd2117c22e953b188e088433c83ed2a6a210421b839d073e26dc4df8d3d175a21cc43c8995117a1f2c0e6858d0b22020c7188af100c20452a9dd537022e21a4432874b0efe1e04a90875d10c6219c72d8e5910b254ec40b89a5134e26b4439887510f226dc4cb88b12a7e2eb4111817b006654cc5789541867e16443e5553f90ca218c72e8859025604a47258e170ce254f61f38840aa770e7c1cc8bad0252385aa9bc86910ca1d2c3bf878110c61b7c22f84532a6e54e662380a703d154dea90875d10c6219c72d88691cb2219472e88590dca117c22c867907da2104a9a89b7086e0e741cf88731a7a2eb44ca818b0f9601842c68e30aa6b0fb433c88171082546e4d28fed937226da465c86910ca1d2c3bf87812a421d7443188671cb6396472e88590dbe117c22988cb1a7a0e7419e8fed022e54d440b89a5134e21cc43a89b7132e1f2c361859110822bc41f6809f2a3554d67f6811710c6219c72d8a370dca117c22c86210c4a38c45d6818b2a12015c0034fed90c6219c72d88cb1a7a0e742d388652a42397442c95311fda54d4a9b8816aa671ba422f845d2a6554de42c886510c639744338e5b2a42169c4658d3d073a54c47f68e4b10d2396419e874b0efe1d7451b86e90dca1b1c30b86210f96394c718899708f221d437d88df09420a2401984e8aa6b218c4348e59067a219c72d839d10ca1d2c3bf87812a421d7442c86e908be11744d389ab10ea21dc4cb88e10f960a242c8803315e254ce04f8114aa63187433888170b8225144d24fed919621a4432874b0efe1e04164952110c6392c7f685d31ff954bea9384769fdb218c72588670a1221944348747096e11e47f6952d86be1fba7f6d52b284a3fb2a95c46f2a4f248c6bf823a919721a4432874b0efe14243c082c92a42218c51b886704f21fb43f786fb0b76173c1af823d10e21c544659526aa53504c12e5527a9e6418a465c23311962344435886f11aa248423b825d212d21c684090ed10e208caa92c8d111a7259c490487191a621c423b55238e661beaa90c74b10c6219c72d88691cb228dc43286e90dca1c74390871f1a7a38c438287810efe1fb4a8c847909cd547e47a951d935226ea459c87b1165546e0f48c46aa33219c432845d08b21bec3f7871b047a0a8aa8bc059000d545633c83ed0395544e378886710ca54461ba87eeaa1f17743f6550d88f21fb23dcd0cf1f1a0b2c84247b78f721bd43db550b87a2)) (q (ReplayFast.packedGroup 6 0x218c522845308ba0bfc0088007022e219c75f88691d76554c6ab87211e220cf41ce808305ee219476088590dae117c2259053039e0f4463380ab1cce06ac1f6947f0802032c27d81630435556643388631d7e21a475d95531aae1c8482986d708be112c01680292aaf40a410b8fc303da33c2aaac0351e89554ea828d0b2a8e114c22e82ff10c62914aa5c45905560a8c01195498012001aaa3d5051a16218c52288671d7e219476088691d76117422c8dab0ec244ec38f87211cfa355ca529517055554ee386824eaa73009c08954a58dd21b9422e8459009a5292a9bc031055153be374845f08ba017c08a4f2d8e0621a44338715051e1cfa772c617102d3a96a8282f49c6f11cc718d525046d376e43388651a7b1c143f74d0b90ca21a4578c70515e132d645b89b911552bc63a5877e956f37b40608ea4933321dc4cc47898052044a3c2c7890de21e12528d4ef05e91d1e22e8453000e09143a2c00905fd02ce0da82c90ec202340598f8c82e71d1c377874481bb051427d814715e2045c1c9886910ce219443188590dbe117c22980dd1a1a3424685871f2a6a205c60289a703d221d44cb87cb06720cfc65a809b156d03760a284fb028e2bc425b814b14a2045c1c9817310d2219c37286d708be117422c844b0436085c69e83590fd654141ae83d10352376c2dc860d0056001c06e8f5106fa3cb438d873d055609d206ec6d7028a112c22f821b005621a4433845d08b2114c00482f51c621cf425880dd01a609dc151806a9c6321a443286f50e361e048a3837d2155385e79b8f33097a3d126edc86910ce218c42c86e50dbe1b5c2ef860908d63bb4778871f1b1f205c26589ab126b266c49a4d3d89f605141c98d3d10d2219c432886310b2046c7718ee71dca1c7ca9a4d3d90da112c36b845f042e21a4433886510c61fb41ae8705034644ec645871f1919294643186e50dae1194234860714a12bc643488630dae117c225858d0b1e160c6848b231da2034c10d4a37926626a44cb48e38036003c15548cb801a501a438c86910ce091c11e87468fef21ec47144fb8fee218c4348e5910ce396c27d8e310e3e18842c688cb10ca397451b88590dca117c22c88710dfe1fbc5788d8f06721d841f587cb132a265c4398875136e269c42088170cf219d41cf8c471c6e2eb409b8dda95e321c437f886710ca21a427d873d0fde1c543a387f71196218c51b845d08b2114ca74823d00660bfc0048af1175a04c466a4af18106218c4348e5910ce396c27d8e310e3e18842c68859073e205c4d388751a7a088c4468c4701362bc419f80fe9a7b020c43188691cb2219c72d84fb1c621c7c31088651cba2164a9a95370ebe2bc404f8e3699ab542400348718fee16ec43188691cb2219c72d84fb1c621c7c31088cb10ca397437486df22761d843af8d8f1c6e33542a28083013e029c5788c472a6e0e741cc8d3d1c2e08f44384cd590c621a472c88651cba232c4338e5b09f638c438f913b0ebe38dc3b08d8f0fee188451b86e508be11642ee8cd50106027c0538af1188e54dc1cf953899ab218c4348e5910ce396c27d8e310e3e3ff44328e5d119644ec3af8e370ec2363c51b86e50dbe117c22e845908a60bfc0f48c4719aa54e65d68ddbaaa6062a66ac22f10c621a472c88671cb613ec718871f0c4221641cf8119102e385c4d5823d10ee34f4470833d00760a223fbc86310d239644338e5b09f638c438f88cb10ca397451b87f712364fec6c7886d0ec244ea48dc70b09151fde4318e4b10da1b7c37488cb10c6219472e88691cb213ec71887f71c6e151404188671cb61c7c51b845d08b244ec3b08d8f013e02940538af1188e54e41ce839f073234f45d68e17047a0aac02480068fef1d7c23690f089f7219c43286e90dca1fdc01984fb0a3a5524278451d90ce219438587ec89f7218c4348e5909f638dc2c488651cba1d7c33a87f70066216437486e50dbe117c2298cd508d6246c277871d2a76376c578833f0f96265443989410a3a020c0478c470bba07a26edc86310d239644328e5d09f638dc3af87f70066232c374845f08ba044c06680cf1bb6390c3db8791228954ee66a847f2a75246e66a847f123654ea66ac86310d239644328e5d09f638dc3af87f70066232c37486e508be1174274891b2a8e335408a8f8d15e2023ca9d8135188d335666a95478fee00cc37286e909d2246c43188691cb2219472e84fb1c6e1d7c46586df08be11647ff818b0bbe2eb40ba902b2a8718040b74cd58fee00cc37286e909d2551c48dc86310d239644328e5d09f638dc3af87f70066232c36b845f08ba1164229844b005600bc251821b292240ac7298cd502922eb227dc7f7006621a443386e90dca13ec48d847909e254cea1595218dfe1cfa48dc86310d239644338e5b09f634f4390839d0fee00cc46588651cba28dc42c86e90dca1b7c22f84591c9618743388817134a21cc4a8891b0ec2363ca998af1006a2eb40c5946f022e170c235854509d20294a9f491b90c6219c72d88691cb213ec69e8721119644ec436c6ff10d513ee3fb803310c628dc37486e508ba116427d871d09e213bc154847d0062001a27dd52111961ba436f913b0e6a21ac23c84fb0a8921ae43388650fd913ee465952122761cd439982790a121fdc01984b710c628dc37486e50dbe) (q (ReplayFast.packedGroup 6 0x525e3c48ebb10d20004433817300960dcc09d4bc98ec6372a3c4cebb292e007c012802310ca218c5938c8f10d23c0400080cb10ce1ba436b845d08b2112c1518789009a1bfc39e8bc916521c4404783290afa3e44aa9ce150f223b5aa4bc00106ea1c3409d8049049d3aee5938ab710ce219475d942b86ea3c4e38687ee9d7700040658ebf0156294475d4ebf90ca218c4338f0310d23c0437486e508be11743c481131afa00ac06680cf0e4213a470a87b71dae05cc3c8913c9d77219443188691e021ba422f845d08a6045417f8b291b9602443b18f8c94a321a4432845d08a629443c24b27956e0004065845908960dcc09d8dab164e00846f6c38f06b10ae6434886305712c9e6d5800110ce2194374845f08ba1164229844b292200bc013815f02ba044c27d8eb10dca1ba4274886710c61164a4b8ded1d3a35ec59380391c2d37b637286e909d221a443183951bda385c6ab8d7700722c8a6f6c86910c6216474c8d5118be3a543af87210c2e54d26d5c45d08b2114c2258023005a52426abc71f1c2e43b4685c4bf221533c643488670dca1ba4274817310c63a745f28d7b0076385a522c86910ce05cc4318eff17c635dc74c8725120700ec7a242b98ebe1d946e340cb90d2219c4328863148a541406582b901661bfc4818ab7000e2f240b9873f28561fbc3f68047026e02aa5e4c789015621b637f886710ca21b409b87ee961f21a443386e90dca117422c82a109d21c5439e4ab78bba1472481cf130166020c065871d2a0a219c4318ebf10d23aec42c86e90dae117422c8cf12a122f241118625102e269c43a888d132e240c3c48b0f067e164407f80fb0f9200cc05a878b054200c4131857d156d240e67880cb0dfe5414685886310d23aec4328ec112061d846d5845308ba0bdc433845908961cfc37a87150e221fbc6ab838f06aa009c19482c69aaf114ca8288670196219443488631d76355c19e8ebf0e3a3c4c42c8cf12a122f243128817134e21d448882231a16117476089030ec236ac17b86df08be13ec1ae82b707a237b40f2840918ce0fb42204f1390c60ae452288671d7e0e746ab8f13000d1e26374845f08ba116402287890541551e1f3836111e7205c47989b913493c4e43388631d7e1b9422c839f072a2f2427d804902ba51ba782ce6708e53ac637f87ee9cfb11dc733d5250471387e43488670e2a0a5c39f4903920633c615c8863148a001a481c9031c3e00b40148cf09c3f342c7a49505210a218c22e84591cf933c6065871d10d2218c75d86e908ba117c0898b0f067e21642c887cb132e21d44d388671d7e1164229844b29222f24312839f102d240e15c80cb1a16218c522886710ca1b9436b845f08960094010801f20563f2410d8cf10dfe07b43f787ed20ae0dcc66a8bc9028e052427d8eb106aa181c1dac5b1036502ce15c80cb0e3a54146858863148a219476088691d76216436f86d708be1174229844b05fe36ac19c876107d61ee478982ad1c3e2c3c059859118ce1f2c0f38993133a0634003887d10f2240c4488f050066008400f80fd2056086c1e88cf11cce07e41da4f0585725414685886910c63aec4328ec108a6117417f8dab0ec2387c5878a45000e3e3484284591e9203ac7e480291cfb0a84855827b1aad387e431845d05722914374845f022a501c08842b981965414685886310ca3b044348ebb10ce1b7c22f845d08a60ae470f82ff1b561d847c68f49001607a4633808d161e014402981729c3f0ae4065871d1a16219c4318ebf10ca3b044348ebb10b21b9422f8459010600240088f491e0a062c3b08bc91b5618941cf8097102e2c3c4d7833f0b2203fc200c87b11250ae6065871d10ce218c75f88651d8221a475d88590dca117c22c80331c3e00440c58bc90c4a0e7c15c8b0f012e02546d58c670ec254d215cc86710c63afc22f845900661b9470f801103162f241cf86250446032c22e95050802355c15087150e3a219476088691d760cfc2c880371cfa1cd4aa38dab0142319c1f684531a161174a8282f701961c744318a4510ce3afc42c88170df6269c15c82bb10ea37b4733891108061102aa3c8590ec21f2c4cb953390ea269c40b4e1f8066116422e950510c610046ab82a10002342c4328ec110d23aec37486df08be114c17f81151b562c3c3b087b91f1a02340758c671f92079c18b82bf0346037a200c0332a0a342c43188651d8221a475d86e90dca117c22e845908a6100417f81151b562c3c3b08035210a3e345e48231011a062c70f813318cd100643382790066032c43480152a65032ea828d0b10ce218c75f88691d761174229954705fe554c6ab8721019653dc00480971cfa3d1401c8b0e8197032c43388631d7e21a475d95531aae1c847fe9505210229140038cd51792555c814840102ea007c7a25557804200b47a2827b214d100643188651d82114c685845d2a0a551c17b80cb10ce3afc4348ebb2aa6355c3908a45000e100482983d11cce0f8466a8bc90c4a0e7415688590dae117c225821b19e2101440b83b528ca268a200d50510ce218c75f88691d76554c6ab872121021b5c22f844b0801032ea82886710c63afc4348ebb2aa6355c39090811a16551c229845d05fe291436b845f0896004400380cb08030634aac90a704f63d14010801f2aad032ea828d0b2a8e) (ReplayFast.packedGroup 6 0x371c0e7813712e2026c0658b230b1654c40198037006a3a646bb94a529d208f46ed873500622c3a0fcc11710c6219c4348eff01ee2f8c1cf862501062194780885908be146436186790cea322c06581cf014e02746e38b23066e1e24a718d0903f2205c38e9531006e00d474c94a51aed54c6111817b01fe21b645689a9111907e611189a7135a21d443c888d122222c407d844103f205da3c4c02b003e00a443695848a33218c43388691dfe03dc5f1839f0c4a216428c87890056007c01495850e3a205c08b886310ce21a477f80f717c60e7c31282230106219478088590dca1b5c22f844b134a26b44398879116e22c470b81771916073c10b8d0902923bb430385a72a62551c77181371c45561637486e508ba116415484ef1489401643488630dca1b5c22c844b0c1a0e3c776814b09f51e2628c886310d203dc5f186e50dae117c225821b1a121e2480281491dda250430395838dd21b7c49094250e0a55de385853aa00b045c431886710d23bfc07b8be3073e189411188651e0221640bb88ab10e626dc41e478990c621a436b85190896117c10d8d09022e219c77f80f717c60e7c312822310ca3c0442c87890a5255dc77681491f3605dc45588ad10e621d4ab989111916073c053809d200a371c59181f3066e1102abbc86310d21b5c225845f0436342407b8be30dca2504306495790f2255a4a0c86910c61ba422f845d095200942518ed102263a645918037017e3c6a28cc11710c6219c4348eff01ee2f8c1cf86250446020c4328f0110b21ba437286d708be117422c8145005a0084013802f02ee044c45588ad164621cc43a88b7128224444b68e171916073ca718d091e221b3c34b86a10d3a3be47688eed0aee15f427c816709e6032c27d8519081611ac22084e906663a645228e0f1a160a843d687030e793c4643188690dd2117422f811316461b9436b85870b1e162c7688e99019615dc29484e881ef020c432886310d23c044338eff10b21ba422f845d1e22560ca848157004205740af80272aee045c68484fb1dda044c645821f072a102c30b869d10062c8c33c83ed28ba52ac07b8f50920321ec4805583aaf2560643488632aff2954003557d860e42b2abdc9c511f555e6372845f08b20044004818aaaef557ca844f1188ba1164229844b29220024041886910c621947808a5510ce3bfc372845f08b2061c08b80070092012c0ab8043003e35dc0b994ed1a122c8c1ce8f1120523f0c19d81f903da517482981cf191555d63ae8840aae7216437486df116e26dc70b884101061d742a25571873e204c0bd956f935a55b64b988b0a1cf12f487d85e921cd55ae19a87caaabb1c8caae556990d2218c38c831f0f65559e88591250a9644f2ab0c029000d43760b0946e9c2f0fb40e64d0b9a16385c86e84c121d953b643488632ac21c7ca76556190d2218cab08e98aacb117422c94b8aaab1c84aaa556390d22194aadc7050f0125a6a888968aaaf22b44d4896caa4b21dc44741578dca1b5c22f84590896055ca37801f0435547e4608202aa3b264ca88c9c5118152a6a8e8952a85700642464ddb803252a25e4c3730fe12ade0bd8cb50399248649086f310dd248655b892100161e240034b27aa3e0d82578c6ff10dd2486065886910ca24846788ddb1a162bc437286e909d22f24678886710ca117422c942b164d342e70b84c31a153cce88891350bd2451a6edc92119e21b9437484e9019621a4433886308ba116479990dd21da130474c8e9d17921c848788d512ac6376a678c6e50dd213a4434886710ca1bfc0b99511161d2f26434886510c63a7c3af8e98924333c42328920857321a4432886305722f2478049218dfe1e2443388650fde50e43f6486f90ce21941b987ee90d721ac2dd8475124221bc468952d0471544e1b98ddaa92f08cca92847499e311943c480cb19e2525ca89812d000d544e43388650fe204bc0034b278dd21b94278886910ce218c593913b1dfe3a64a76c7251aed525e433886508ba1164a4b942ba8560aaaa4bc6e90dca13c4433886510c62914593875f1e063a7c5f389039afa1c7c4814cf188ca21a4432845d08a61e143828ddb29da0dd4aa282f4964f1ba437284f110ce218c89d90f11e92130cab08e9c8f13032c43186e90dca117422c8ab70f12525caab955b09e2557c5938cf100620aa4522875f227643c47a490ab04fe130c6a84cf18f122c9caaf955b156e525caab80cb08ba1164a898cf12ac70dd41554b278e0a2c9aa89c005156e525caad87892abe555c065845d08b2376c67882ab055209a4a8994549aaf43ec285912c99e31ba437284f110c62914678875f1aae44ecab0c7211aa1557e4338865025604a43f8555d80723d12aadc86d0f11555e43288630dd21b9422f845d08b2555c015802f022651bc5948be710da5566432886310ce3c0c4348f010dd21b942788e9f0e3e00dc7a2555790ca218c4338f0310d23c0437486e509d221b46ab8e9ea92f008c0108ded88b2112c1b98dec9d77219c43288631e06200c7794b2790ce21943f781370fd91e2655b80cb10d2219c4328863164e3c047818c8f0b12088433b8ebb004a008400f87891afa0e7439094970977219443186d70896117c10d8d0d10ce3c0c42c86e90dca139c7e190ed221640a474f81fb09761b3c40b94ad12d9)))) (q (q (ReplayFast.packedGroup 6 0x56ca3740f190c621a44338eff1faa188474c86171dda1aec45580f717c60e6448788c310ca3c041f6822101ae21647ae815b02c2342427d840b0882081419d80f11aee018478b500580b60174a7641ff92d6230c432886310d23c0433c822101ae219c77f88590dd2117c22e880309f60564684869d0d9e07fc05a80ef02222c8a7eac86310ce21a477f839910b2269440b88ab01ee2f8c372845f08b23f540c5900d20094fbe776880309f5403602b805529d94016a8495809fab2194433835f01ae1ba436f87f112423ede2ee95130a8903de1cc82210c4a04640bb40d781ee218c43480d72afd23864cd88e0956f088c55b49a390ca218c4348f010cf219c464581371dc523ee1f6957291d3219c4329428911726a445643338dd2117c22e80d5022503de431886710d23bfc07b8be300260e7c312885908ba002422c888b05561c7440b89a710ea24444d1887d11f61bfc9ff8fb71a1223a4129833309f6051c205837e9f6f035c434886314aa001c00880d710c621a452a80071f6e541406b886310ce21a477f80f717c60e7c312886510b21b9436f86d708be117422c844b0012005444582ab0e3a1bfc40b87ed161e26944d385df10e621d445b891106660d747ea9543042d3f56431886901ee2f8c111808310ca3c040c681a32a2a322a199c8e910c6219c4348eff01ee2f8c1cf822310ca3c0442c835504c239cc70783e108061104199832f1646025c6e3488b802a002407b886910ce1ba4372888a9f6f541406b80f710d2218c52a886710ca117422c87ef0dfe001c00494f70556291279bc5df0fe13c46488844091d3218c43480d714aa001c43480f710ce1ba4372845d08b2004c00480150542222e52294f709d21c4ca9048778e021cf239ac7030df5154638e88168a33004c00340d790c621a407b8be314aa035c28c802b004e00a406680cf1c1e3b443db8551203a403481793ef0a9640843ad82c3013e140a2a8c86310d2035c07b8be30a3200ac014802720091466431886710d23bfc374845f08ba044c01080250046011c02294ed02e6401481440d790c621a4433845d08962c8c39a80d7003e00840128023009a14642a88e0f06521c4437f873c8aa3218c43486d70896117c10d8d0901ee15445f1451990c621a4591873501ae013474c858f0dae007c225845f0042086c6848023004a00cc07b8be308ba116415185190642383c2a8c0bd200a3e6a28cc22f10c621a407b8be30446020c4328f01055a0b846e383eb066e0b4c07f88e91372222a0fcc86910c61ba4a5887b681af1cd44318869164603dc5f186e908ba11644a080d71d3200dc2c781f90a3221dc1548d0b04c609a4a58855090ef21a4433886308ba1164388873d0de21c0ca6a87b28a333c6c79b886910c61ba436b857d1e9a154c76841f9804e00a48028f2281af1cd428c886310d22c8c0fc88671dfe03dc5f1839f0c4a088c42c86df08be116422994a50e3a21dc05a80291f6e3b442c38fd51c1e035c68486a11e2210b419b8dc729d2388c08c88171916268c0f2887d031a547a788c86310d203dc5f1822301063c427eac86310d203dc5f1822301060ccc788cf1101f53ede43b80b50e6a529438e886310d203dc5f18b230a32219c77f839f0c4a088c041885901b2036c6848e0f081e0ccc78880fb01f21af40ba8205118221f44d188169e23218c43388691dfe0e7c31288592a66223243bc86310d203dc5f18b230e6a250437286e909d2529439980010dae117422c844b1e2215442bb94b10a52098c19080ad05c20a822a8c73510c621a459188671dfe03dc5f186250446020c4328f0110b23b446ed8e0f0f6e03041998fcd1f6e03ec2a8854b111e3eec43b852912de032c33a86ce9bb721a4431845d0896098c19083290eaa1ec24a0c00110d2218c43386d708be117422c844b005e00ac018821b05520a8468487130e06250439e8eed2966052476880bf1f351cd643188691646000407b8be30446020c6bb803506761cd45228ddb10ea223407f80f90b0e02d476894b31e21376e19d803510c6219c4348eff073e189411186e90dca22b446f8179028a1e24277871d050e094c8024789800221a443186d708be112ca59802b1da23c6c10d80bf1a111cd64318869164635dc19d80f717c600d400088671dfe0e7c31282230106007c0108025004601b439a80ff111a21d4456900502f11cd6431886910ce1ba437286d70b16161c0658ed10aee15f429484e70e22548228cc86310d22c8c0fc800101ee2f8c28c87890b16161c2c780cb1da23a64a5987351aee00d478f80210046376a39ac0012966219443386e5009a5294a6b87350fd914660fc886310d203dc5f1833306760cdc7078d771b8e098c28c8f1f004200946edd0051fa91e264318869164607e44338eff01ee2f8c1cf86250106117422c9531006600d46bb878911e7541415045198066116422e886310d200d46bb8789054208bc01b8e99294a1c744338eff073e189442c851929d2388c47983628f1321a443186d708be112c014802d04c63e5c10d8e0f017a342228cc86510c621a478086df08be116422983ed07ce0f846458e231ce60794a7481a30052098c6848f97017a383a0fcc86310ce21a477f80f717c60e7c312808310ca3c0452a845908a6045c0fc843307da0f9c1f58c8b1c46) (q (ReplayFast.packedGroup 6 0x3b4aaf8a5501e2001c431886917c61ba422e845f01ae04545918941005e35dc52280350f1103c6434886308a6035c36f845f0166322c0f481371dc6268c07688671dfe557c5f1839f0c4a037408b8a5510b21ba437295130a8a11ac38585c30916254427788730e3a269440b40ed90ce219409981350fe10376431886908be035c36f84530166322c49081e88167035c43188690dd2117c22e845908a6112c076814501660454a488b2317c60374065808f1e2e05d44908f5881df1e1415c8f8c81bb1ba406b80f10dbe14f42a087070eba218c43388691dfe1174225845308b203b40a280b329222f8c1cf862508be045459188651e020fb433c822110b21b9436b88e9108226dc439896b134a204c3048eed0bda17c47c18f3f01ea1b3a059c0f101da0514432886310d23c041f6867901ae29544338eff10b21ba437286df0dae11642258033121e3b8c45b80f317c618941cf82d901de02cca6885410a7a3a643ae85cf01ba2104a9a89b729da21cc4d288130c120e3c776802304ce17b42f984b3220903be110886510c621a4780867907da00cc4878ee3116e03bc0e580d708ba114c0498dc70d22541417f469181ae1424a828a5081df22f443c89bf10c621a443280ef1e010b66110869081e722dc07880ed028a219443188691e020fb433c822101ae219c77f88590dd21b9436f845f08ba116422981870262045c71181c9117222f443a887911ea26fc0798841045e1d7417f82d8916f03c4076814510d2218c37286df0dae117c22c844b031a085c68481931df2199445b8be32b06061a487c0f101da0514432886310d23c041f6867910ce3bfc42c86e50dbe1b5c22f845908961874739818d042e34240c98ef90cca169c41e89bb10ea254c2e081170236243a739c86310ce21a477f861d10ca3c0407880ed028a0fb433c822101ae1ba437286df08be11647398be3030e045c0e488b910ea254c2e1846b0a7a2482739c61d04420e7c08d869182f632d40e440f190c621a407886910cc63be266ac6e50dae182243ec86710ca1ba437286df08fe13c42ef81391d611a46076814510c621a437286d708be112c43e86930d2e1a447688d091dda086c2b3860c97930bd43c0487d81e20634279886510c621a478083ed0cf22164323895d10fa26d441e490f830e2f8a078c86510c603c43ab882c81e303b40a2886510c621a478083ed0cf20884372845f08b203c44878be3030e045c0e488bd10f226fc077490f90c621a443380f110ca22dc771811b17923f6245bc86310d2112c36b80ed028a117c10b8d090dca052477688158b62182230bc3550fe115462d885de81e3218c434844b0dae03b40a2845f042e063c68440ef87da19e442c883c81db219443188691e020fb433c885901da21cc4db95750aa203b443988b701ae21a44318a550dd21b7c2a286171eba500407780f11dc611e474c46178c2e218c43480d708a61174a8282ff1b8e1ba42a88a5508be02341688b232012500408a461790c621a40768873136e219478083ed0cf221644204551aa0a035c434886308ba114c065855105fe371c15c80931f191546a8280d714a10e66387848a85b315040ffc2b9019503ce1cc836281df218c43486e908ba117c06b8115164626dc4a888b710ca3c041f686790442219c77f88590dbe1874420875d01de385c2e1808f08d6151405940ef90d2218c372845f08b2045c08d80ee81e3218c43486e908ba117c06b81151646219478083ed0cf208843728459039a3c5c08b803701df062c5f140ed90ca218c4348f0107da088406b88671dfe216437486e508be117445589a501da388c0778be30c4a0e7c0bc81770066046c08a8ee3164600d401b8d771d3203c4117823d1b8e0234079855109e103ce19b846b08f2032c2c582d881e3216422e84590aa20aaa077c86310d203b471186e508be11640778373030d03be4d280d710c6219c4348eff10b21ba422f845d01e23bb430b80ef16460454802817d00b601746bb8173073a3e247fe8815036e07fa077c86310ce21a477f80f11dda185c4b588c310ca3c0433c822101ae2164487842b073a0e546bb84fb1faa05640be8d090d3a1b3c10280f301de3c5a487c9a510c621a40768e2310ce3bfc0788eed0c2e335448788651e020fb411088590882204c40184fb02b2342420283551ce53f5622f84590dca062ca84886310d2295407b4cd590d2218c52a86e508be116421b833b066e35dc6e38fd50316015466a4fd590c6219c4348eff10b205f47ea881681e3218c43480ed1c46269448788651e020fb411080d710ce3bfc42c86e908be11740ad816102be342427d839508161104078817d026204547718b230c3a0cec19b88171aee371c7eac71d2ac903c643188691186088406b88671dfe1ba4372845f08ba11640c580f11faa2c8c02d8111200a05cc05a8ffd1f1206dc0fe4fd590d2218c52a833b1aee03de02a800681e321a4431805d00c22c8c19d8d7681db243c46188ab10ca218c4348f0107da088406b88671dfe2164374845f08ba0e6407b8be31faa1aec30b861d0c423bb47718e992852056c0b08d0909f6102c2208205016a044459180ed01e150a6434886314aa1b9422f845d08b2114c2258187292204bc806c04b000d03b643488630dca1164216833b01da35dc10280611a12) (ReplayFast.packedGroup 6 0x3b4433845f0dd211740138021005e044c59488730dfe543c678415782ae243c437415790ca218c52b8011000e24840c4852f0a5202cc4318865013e2ca42c8833f014e323c0088083022e219c7818a5708ba114c0ab8be7027a084c09d415789e602cc2c8822510ca218c4338f030dca1b5c6d581571a1a1b0476b84f91df619bc34b8193038e22d445f89c5123225744ba864329ce169c77984a902be181a360c0b30b220cfc112886510c6117422588bd017e1a840c880fb1cea22244e289470aaa1e2c3c88e15056e0c8a109c39f0c4a0dd43f5953105ee00cc01a80370eb655646be95231d3d0626059886310ca248404f8b290b220cfc0538c8f0022020c08b88671e06295c42c845f0dae112c43c8213031a5514456871d0dfe06244648ed7117a34340ab821b17ce051436048c990d2219c37486d70af615dc388849f0e79062622f86e508b2007c01580270312526c67848bd844a02fc35080fb1112223c4e2899b118222ec1018429038922b6432886310ce3c0c059845f0dd21b5c22e8459089619d443980230042007c1518577043635f476b8d0d0e4202fc7e1421395e2084a43cc86710ca1ba436f82f106ea14ec2ee87f0842721944318a57000e219443188671e0602cc22f86e90dae117422c844b0cea21cc0118021003e0a8c2bb8d7d1dae1c847e18213017e3432439c0b310ca218c37486e508ba116415584ef1afa557474f467590ca218c4338f030166117c372845d08b200c40178025054606246be955517cd03c6166908081db1c34a2740dd8cf2385c439884081af219c43280ed01ae24840cf870b2a1d035e07680f108ca21a443288630dd21b7c22f845d08a607a406b887901961e1407780dd02220454103800710c60374007804f0cea12d6300816a81df21a443280ef0195035e36f80ed08a6117c0f484b501ae119443cc19f0e16219c43287ed0902001a06bc45f08b21b940c384530dbe07a4434886510c61ba422e80cb0f0a0ae47ff902b1f1a035c33a870b0f1204547a4817514f11e26232800f09a6122233ac2b9226a3ffc43186e50dbe177c87885bd18ee024c6db44b581da03c443488650dae117c225812f033e032c3c282b91f1a43c428691290cbe06b4464821a833f1ba436f853d0a8a1d34ab1412f8e1623a2096c86510c63aec33a8ef281db114c22e8ea501e20634232886710ca218c42c86e90dca1b7c22f845d08a6067c08b8921000e005c076800b00320bfc08a853d0eba12d40a2812d025e13c438e878904461b04781887519191b06111839f0c4a05dcab78816825f02cc43388630d821e245f2871f178d04b64338865025e04b43f846c18166219c432886310b2088c43c88751e062ca43608e9e90f302cc433886310b2323462f8a990d830e7c38f86c12a8121d633c83ed10820724439c9bf10e325cc45e46c18446219c4328863132a265c4398875115a05dc36086251e0623ec646478981662194431885914f22d245f382250b220cfc33c83ed0f965164ab944b58f12213c32f8cd508ca1ba437284b5095e1c4c27847898dae117c225856709f2086c0d6469190d2219c348419f81e254140cf46918e261cfa33ac14b2065067e22986df08be07a4487846508ba1a4417f8771293e119422e845908960f4437d81ab06ba0b1c38b838f040e0ca2078c46501661ba436f8d170cea03c40cf81ff0eae1d2c2a041ff8dd21b7cab186fb0e1615120cfc86910ca1bbc37a871b0e261c5c3c0887881e303c433a8d1708ca02cc0cf874b0f121c6c38981ff214d1e2648786fa83ff1c7405980f11a2e19d40cf874b10ce219448787ed0fde07fc36f845308be079c232886308ba1164225871b2a323daca1c8fe3036e1e220cfc86710ca243c3f687ef08ca1ba436f845d08a6151417d82ff08f2067c438871b0e2e21e685690a70f7e42aa33ac9210cea541434846758166032c2c486df08a6117c0f3886910ce219443188590f0a0ae443c8f8d191a323c61280d70cea20e419c8a99136e21cc4ca87cb0e421c7c60c94ef18bd07fe23286e90dbe345c81e871b11ea1bec3858705121e15140ff48f58dd21b7c22e84530eb21d5c3a5854105f607fe0ff9056833f243c15d86fa833306646438c4f033e30120ccc19919be064c73840f191ea03c2487c45d08a61c3438282fe91eb21944318759105d03c647a86df08a6117c0f3846510ce219443186e90dae1174a8282f5105e1bc437a87570e961fb433285410b6203c4259800700a6045247ac86510c620c2464c46510ce219437486df0ace140428386f10dea1d3425887ed08f2151245bc46527e921ee43d88c881e321a443280cb0f0a0ae40784879a0ae3e340db8ffe8f1332343908c18833306640c88d048d2311742298a5105fd0b6638b87b081eb095485340f190c611742298f8d05f6037606b8a9901262b6206bc08f01223092059c86910c61b7c22f845314aa035c0598c8b03d2037400580f101e7009400340f188a6035c36f845f10c621a40598c8b03d203740058a55000e218c43388691dfe114c06b86df08be02cc64581e9022e557c5f1822301ba00cc42c86252ae21b9436b84590896008c010838f0c1a4fba06ec0dd01ae218c43480b31916114c36f845f03d2219443386e901e23edc3f840f190c621a40598c8b08a6035c36f845f03d2))) (q (ReplayFast.packedGroup 6 0xe7c026871d10b2189440b89a7135224444b6822300b202cc22e80d70d22004c9ff82a10fda21f407b812d1cba0d541308e751c2a0cd4201844107be0f7464780a11b9503de059886510c6216424d85b11dae3bec2c286930d9e19bc3358c8f01463b02077c86708b2013402c886908ba05cc39e8715283a0a82026c15710ca218c4338f0314ae02cc22f86e50dbe116422980ef03d2013407b818b17ce062474f871f1e8a00dc5948095000d0626432886308be055c02684530dbe03bc0f48a5702bf53dc00340f7809a114c0ab86df08be03bc0f4886510c6295caa4404d88a6055c36f845f01de079402c886510c6219c78180b310b21b5c225950917ce088c1cf80f700660094010801f043634340268e9f0b1a1c7c3218ffd205211ac0a4814727fe12ec0af8ef31cba16fc77383550769013607b8021004a219443188671e0602cc37486e50dae139c026812f1afa181c390818881ef218c43281572a122f9c4338f030166117c37486e508ba0ae474f94a509de35f4015955502262ca2077c15710ca218c4338f030166117c374845d01de54245f384b9057203dc74f8115294a2ca4aaa8d7c8973219443188671e06055c077950917ce0e7c64780b310b2117c36b844b00660094010801f0436343425c8e9f0e3e190c7fe90291f8611ac08d814903da057c7738ef320a616c40d644b98dd21b942f184e681ef218c432815701de54245f3800108be1ba4372845d01ee0ae474f84ef0be200ac08980aa8573218c43281572a122f9c07b846b10ce3c0c1cf80b310b2117c374845d0e3e190c7fe803702ea2ca4a9c902881ef2194431845f0dd21b9422e84f12ab23a7c5948d0b0056044a077c86310ca03bc712815710ce3c0c52b80b308be1ba4372845d08b2179407b818b09e22f9c74f871f1e8a00ec6be82ab0486001a07bc86310ca219c7818a57016603dc38f87211d3e545c6be40f790ca218c52b954910ca218c4338f0301ee18941cf8033191e088442c8817135a25cc4588179028a269c4d4896d02ae17948768ffd0dd21b9436b80d71f12139c88581c31d3e12e436785ef0c1a3bca07bc0330bca21944318c8f0442055c4338f030166216422f86e90dca11645f3818701ee139c02e806101ae2ca46be8083067e1644390839d01fe057c448860112e63bcc4d68ee481ef117c22c81570dca218c4328be7030e03bc71288671e06295c05988591d3e163438f862101ee35f419e839d102e269c4d489970f961d743a382b928023b0207bc86310ca2f9c52b80f682bf219443186e50dbe177c0af8ee68bcb218c4328c8f0442055c4338f030166216422f86e508b211ac09786751d3e163438f86211ffa44c436080330c86132c2158437072a0e741cf8931126e24cc72e8d7d17ce27144b989a900b6061c46089ad111a2ca40a2816102b2203c07f8ef31a1a06dc2f282008d8302cc432886310ce3c0c38f8a5708be1ba4372845d08b2062c7a28be7006e2ca4a1681148ceb218c4328c8f14ae1ba437285e309de50b406b45f180b2219c432950c8bc7219443188671e06178c1ce839f1afa01845f345e389a600cc097815710ca218c4338f030166216437286d70d822f9c31285e30e4235f402f8b29067e164440888130c0a3bcc2f88ec108f23b9c08d8ff70cea3fc22f8c2210cee023c07f8893111e24644cd8975115e1b3c2f88178902302cc2c8833f10ca218c4338f030c4a08844d389ad135225cc44688b101fe05ec047811b1d8211e477345e390ca218c4338f030d822f9c31284d3006604bc11081570166216437286d71ffa44c440b811b134e26b477389a912e611e44b688b11d8205e42c48677028a178c3038ef28d83134c019812f04420164432886310ce3c0c059885900ba01845948d7d067e16443909131221619d440889a70fda26a423c888d1d82023c07f467590ca218c37286d70bd2181477946438b1a1c7c3108d8e81df016443388652a5901660ab886510c6295c378870b0e1a1bfc02c80ef0cea190c3f58e250d82372c4398c8f000e219443188671e0602cc37486e52a122f9c08c8ffd0e3e1c8474f8d7d009a13c2439c67510ca218c52b845f0dbe114c04d80a703ca2ca400388ad0cbe1412360c86310ca190c3f58e250e1a1bfc07786750e16219c7818a570dd21b9422e845910e6001c012802309ce0a8c360487390ca218c4338f030dd21b9422e8459055613c4360cd7d29da1b02321c70d0dfe03bc33a886510c63b9c32182128d8308c484040ef8e16055c432886308be1b7c229890f033e07a46e58ec101de024c647467590ca218c4338f030166117422c94f72af2002474f8be70556240a321c6ff0e1a1c2c43288630c86009433a8ebf1651190e432886310ce3c0c0ab950917ce0e7c11186ff0e1602cc37486e509ce3a7c685858d0e3e008400f8ffd21da16fc25d40598dfe1c2c0ab886510c6219c78180b30dd21b9436f85df1dce057c38f87211d3e35f4278804d00b2084e432886303ff295c003415f9ffa43b42de913082af21944318a571242055c0af886f0dde1bc4aa281fe8313442c89890290bd63bca0afc15710ca218c22f86e908ba116400080ed02be00c401580250542044c59486750dfe1a420afc15f10ca218c37486e510de1c2c37f84e71d3e342c0118dec82bf055c43288630002) (q (ReplayFast.packedGroup 6 0x2b64612880b1a0935be4a58d6e9b571c6c678838d04ce36ac6e3cd9d1b6f44142f6901c9b572b644c8878f1a1936762f485f3204534364348d0c99e31bdc00386ef10ce219437286df08ba11641ac826f048633c26c7c7151b0f1f74898492d90c61bd4432882f07aa24b26c0c8630dea219441783d50e361c6438a882d0dd21b5c32e8575134a36046c2826d04ca361c69c8ad89b0f02048924d858dee00a4003845f0dae117422c844b01ce038c10b838d06b209bc12180512979360643186f510ca20b432e8081225935ee43186f510ca20b47e880811f7619743ee8fbe9abf1bd44318865105e0f5468b807d207934e64038c249a4b0f5468b49a790d2219c43289a69a4744e42f590329a1b35b44a58e8e95b3219c43180b329da2b643918e9c9a0b20046b7894b1d2133c6a5e800b001e337e2ef87ec932321a4433899099ab1c843918de2991b382c69287251bc1321e32f8608989f219c43180b31de21c846b949919c0a348c3908e02925b01f482f48dd84be236c46e8967121624b44c88499100a1e6a612c86910ce30946c38e2b0e4238b2612c86910ce34dc69c871f1a5d2f9638b871117c71bdc37486e509ce13bc007943496531c6438886f708ba116415182a9048650d2591c00d28692bee7268d350e42393a578cd5d1abe1c7c6a34ad990ce218ca768d7a9007219c4318802953321a44338df51be61c7c6ef4a5790ce218ca768ed4907f3b2c3c78ec6900720fc40188010ffe3752401c86310ce20fc27d88031c112956013820701cd262e4d9898a94a350fc12f4a458e3e35ba4dbc00d000d269e77e8d750e4a3a5a4d2c6f70dd21b9427384ef1347007c82d4969802609324a8c07d2095251e37b86ef002a12224a0d13712671f748a449319b0a1e346c049218dd21b5c38c871b0ae9244689687dd025e4482487c0b30ff2370a481c4bd08e523ee146824c91eb3e44287914491d31efc2a58ecc91931e4c3c880b291830f4c41748bd9d6a3acc3b08da29163032c43488651d421e346ce87611d4522b637a86ef10d2219429b877e91271bd437486d700da1c5c2bb48919bbe3a143c78e7e911f52fc57d406d90d2218c22e844b0f6e1ec438c832080d701b4000806a9113088408d839b02f51f963f286fa90fb04d41fd86c090f3218419e87230f9507a637386db07ee07a243bc34b022121ce354885690831abc302483f9bb2508470244ed8b4a0d4c08944eb89d61b8c27648118012002c0f14433840623044e28889116a03ec21981ca901f166c33e86ec8f9321843e447478b460442399c3350f8d1b0611481e88d270adca6c469186960bea33ac46106ca0bd2335c17102da00841d5818a8c870fb441f45f18d6e109c42b43b582c20e941da45ef8e0e12322f2c6290d5a165437645e3804e037a2dfc6cf12d20812268c85d0ce2210225dc46928cd12e61cf862509171b3caab8176876b18b40c342b9a81a0972109c48709161c1c2a041ff862e0b1a0fdc86910ce1c4c2688876838738c423a41898a5202aa0abc893123224e207bc11b0ce62ada06bc99d00b325cc448404d90ca218c4338f03016621640ab804d0e3a0164a848be704460e7c3128817134e26a4446899701ae020c07b812d16520cfc2c887c901fe1e2c01b80351d3e35f439981c31dae376c0c441c38dd21b5c24f857c825b21a4433845f0dd211740898047008a05ca07bc0d70106219443188671e06055c02c950917ce0e7c026871d10b2189440b89a71352265c4468223016602d40778b29019a033c70a8ed7066a16143c887c881df0cfc2c880fa81af219443188671e06055c02c950917ce0e7c026871d10b2189440b89a71352223411180b308be1b9436f845908a607a464780d716520cfc2c880ef01ee02d4015802901f603f4046808f006e00d46e58ec11d3e35f4a7494d70fe103de059886310ca016406b8b29067e21644338f0302ae54245f3839f009a1c743128817134e26a44cb85910f921e2c37486d708ba112c07b812d005e00b42be83292aa506263c88e14825b04b40758f9702ea3e6a096cf5902ea3d7207bc86310ca016406b8b2901de02cc2c8845302ae1b7c22f81e9191e219c781950917ce0e7c026871d10b2189440b89ad12e622c44d389a912da088c36b844b1e363c5c78f817903860514367821b03f63432077c0b3067e2164432886310ce3c0c0ab80592a122f9c1cf804d0e3a189440b89a71352265c2c887c90f162234111845f0dd21b5c22e844b006600940118021003e03f410d857d0652343476b80c91c29035e22f86e908ba045400f811080b3219443181ff01ae00cc026871d00b2055c432886310ce3c0c52b80b310d2216422f86df08a600249ff81e9191e08840778e9f02e61634310805500a22f9c594839f067e205c4d389a9111a265c07f9541011a1d743a38dca81df2194431845302ae1b7c22f800903d2323c110800d0066013438e88671e0602cc42c845d00ae014c5f38b29073e189419f8591102e269c4d4888d132e03fcaa0808d0eba0bfc6e540d7809a01640ab886510ce117c37486e50dbe117422c818b01de03dc09684e901ae1a44109801305420e343f6816f0c02177a096c0ef025a084a07bc0ef0dd21b9410980f709d204b623f851c81ef084c077886510c6219c781845f08b2055c372818b17ce) (ReplayFast.packedGroup 6 0xedca32890c9b9724342204dc78882246448b4db7840e03826d5c7170ae2367601594e48aff04040564579840e06ca195c57f0daa15e2192c325088e0caa6c6c5bb08e92c3e796806d10d2219c39f8e1f161d361e5e488c9100523c64e288f09af74ff44664d6fa25a17a48904d5f8032001a6a8c35f0fe134e6273800f09dd23063ac88c097932f2443388631add348e3a782e90589347eaa684969a1b0c5c0148276846b09f411a4cf18e16139a674c4bd19ab553c24a4cd184ba0ddc1ac4ccd80da1bea578c86510c63432490c46711eb1bfc37d4893801650d241fc7eb06b111f623e8ad8894b333405f8aea833f08f43f7406d894a09e449080b50dee1bd4377886910ce219437486d708ba1164229889300da1c5438d826904ca099c578857d000e0d641af82430556003c00487ed0b7634e417a8781033e140c5f288f51a463344183883f1651334685c90cb097a42d247ad12b11ea357a5f1c3d5105d2f2643388631792507c27d4bc98ffe202c71f44a580da1c6c36b86e9124202d438c857d0e2a34e457884a517ca2644a234b29a25a020486c406d924234e403686f529e6372a449cd39124202d4252889288bf117c374845d022600240884b23a22e1efc8884af18e361c5437b86e90dca139c2778aed8046416a54cccd1017e2bb24dbcce9017e2c124c8c86915e2264439287211cfd264643488671d9a1c8c740447d88fa252a456c27f04b920fe6e8886710c637e44008df4894b01b437a849d90ca218c32e882c88fb202c612406d924202d422e844b00da1c5c38d8329115a178469c80f508fa200c03c90d888fb11f4036871b0e2611642258b23071d11f624e883f124201b438d87171a7203d405a844b08ba0ca438986f70dea1bbc43488650dd21b9436f8453132244fc4c684a5136e153c8968503000e53dc23e84f10a8a00345e449b790d2219c68f8df50e4237ca4c8c49d107e2484036871b0e2e34e407a88ad016a112c22e832910ce218c4c889b70ff6384a4dbc86910ce1ffc3c68e0a9323219c4318df90ffe37d224ec92100da1c6c38b8d3901ea02d4225845d06521c4c24e898d00f2432a456c06d0e36117438986f708b222b415182a9004a26da456c92100da1c6c38b8d3901ea02d4225845d06521c4c45684a1131a361c89f48ad924202d438d844b08ba1c5c19487130dea219443189911652429a41fc06d0e2e2502036c921016a1b9436b845d089601b438a87190c0a34e4193883f19aa349c4d28a45060e22b42a9911b1006099c5f1898c915b24840368719107e291469c8d27060e1c5466a845d089602d419386d70dd215f437a86ef10d2219c43286e508a637cc6fa8a990f7e1c8427384ef1e66347c1468781115a0bd241fc92100da1c6436b80b50dca181422e844b1a720c9c41f826904ce33c241fc6f50dee1b5c3748921016a1c642be883f17ca140c38a8d7b0dca252c2778d511b03008c003483f8e321c54434886710c63b1c7658ec9107e452489e88010e4238ec1338d5a9af7442c2a9913c9adf36047654a45948a45226a8c6e90dca11f4273498d90ce2632578c86910ce2bc2693cd5121b12bee434886715f53436331882c99ab442c89f85e922612f966ce8d6f222d01b637a886510c601b48588b299a4a20ba4c6c98d19aa349c38f8d1c80db1b9436b8605124202d422e844b1a1a0c8403680f51af6219c4318e090ff2381207ac0f506060c2486940f5aafa4242036cd0d124202d437286d70c0a1bd4388806d0a8e36345f280f506ee2c8c5948d7b80f2354686385e921712ca64a58b2896471bdc22e845905462c8c1544b299242442c8538dab14a1252e433894b1af503d65f2871108ba112c49080b50642200c1ac8b291b5630946a880f49b57432c18190a69b1b343437286d70c0a1164225838f1b8e1bbca0e845d0896248405a832110061bd444987110dde21a4433886508b20a8c6d587811b6e36347268e511c9e34d43b08721227536de4908db71b9701e48484db786060df48094dab8dea1bbc434886508ba114c17b82f50a5e1dfa6cec54f0aa64402460c86510c623026c7caeb017a3332686c6f51a1a36161e982c49a1b117449080b50896518c19482b729fd291688b85e9226d252e4338d0d129629126b7c54d225535464338ad91002202c6b740f590ce218c6c28ad901ea35426c2c80110163a42490c6f510ca218c4608920812f025c17f4d7b9a1a3a443908d4a9abf422c73e90f49a73218c37a88651181348e4348863112124a6851825e8f371e6c4944c8da7e62472627c75f01952636434886719191e6e4d0898d0f35295e8a485f3205d26964d28db7223526966ce8d22925b3b546fa878f1d9920fe4348863107e37c2490c92d1f56436449087dd218d248662788630dea21946af871b2172436438c90d30e2a432c416865d124243044d28d850a9609b41328d3914ad313e6af90d90e3642e438c90d30e2a432c01488630dea2194416882f0dca1b5c33181a90cc22484863860501ce17a41368c4e9abf218c37a8865105e117422c845308963494847492d9abe24b46bd4d0590ce218c0598ef10e3e3a52627c02910ce039c1328c4f1a0a1e346c0ce3b10023b22682c86910ce3ba44008e4c925b1c6c37286d71b02181401487190e2a219c4d28941125a363c6d5826d04ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb2a73c2e90a7950562349414a9c717841bb94918a8e294269cc6e90dca34e2a0fd44112f9371643188650e9620b4417941f0dbe1b5c6e2874b08d25242a70c37729b70d7c1ac54d9905e20b46e2c3d50cc9346643488651a321c846e24d6f9ade440289ed13d097a445aa6bc06d10d2218c22e844b06460c842b587b0a9ab14bc17a54d1851a342aa64d52708e552f6036886910c615943d854b388ba112c0158031065152c613e825ca95f0c2412d54ab804a52960058006a9431d3c17482c2a9371d2ca43549180da521e38286faa8ff014c08a4e139fda2452496ce1310d2219c431892ca8cf1e34706545d87a20b1a07ac8c117ca03d2a2cd427046d03d607a89829f4b0c1c1828fa4a8af00a443c4d8990d2218c6c4544f80e63dfa4e5c999139550fe1469420a87b2304a224e13919221a443388631c161e347095439a24a440425e90e09b1336c44988d88a85b117422c845308964204a5184bd20e536c6464886910c636b43c78db0a85712f471b54298e9a14bc2815421804609ca4c6c98d11922642a0fc70508ce1d34666541d897a11cca0bd54d0929505638486faa8071174aa553f58f5e215a4b5c3a7103910de112896d12d6549444580fd086e05ea9f7c68727db0fcc0f34cef87f60bea632ccef03223192962c03104ed4646317862709593ec67d78fb10dd944d633085b6a2230d1408a510b8d6615d2813d029204e118285ccfed298d429e06080fc926f16ec2da4907876e191449b8906a1231c0c82dc7110df511be38f846ea0af19842dc505388d2001a827c21701cd412e1fa834108c13e0e38b84b09f033e0c7c08460a07b413c8268460a0571fa441950238b3a533280ec60502d540261b48eb0a00b0d343eb4fd98e2a3f627ffd4ad102d3ff625f91969fef17a424b4ff18b2e12c27ecc28f04e53a462618e909fab17842594fb78e2612c27cbc0310056495a763c4e11d8d3dae3008df3096616547b54f91801204427b5c4b30b7213647814f5d8b6e16d42fb8f029eb320cc417842110e53d1600480689e7f135426c8f030b7216dc2fe85cd0dd93c7e38594169e07192c32a86ec9dff509c7654efb8b9e16d277cc1d303553bc63a88e249ddb1efc3944ee5852609ca0eac1ad045207543764ed786820bda76ac00f09a652ea768c4cd09613b2e13d82369d8f003c6ec4ec188c61c0437d4ebf8982125a75dc4c323213ad610385e29d630efc1ad43c5878a3ac2423c751106a20cc429884708c13ace2cf81129d630f3c2304ea58c720502750c68d07fa1b0274fcfed10793a7614582728a6b14d42464e95883e086a748c50b08e53a3e1668e709d0b0d7c3f94e8186e6382273ac5e90bda4b12739c50b0b7a11da738c283046d394619a8f109c9f0c7c1394845908a20ca3dec3010f7a1ed271dc38d06b938b61c695069c57247c4bb876c9c4b118ca1e4e238ea2119438b94549c2f0dc47044e158e1e006c2464e0987aa0d6a702c1cf0361376e232953e9a4f0d7c1ad49c58f8e26e64cc896c8867088421949b388d2505233ac3f50ce926c611094aa93530884a3f49a1880e5382109c463042512e611184b881bb088406e40f78c3e03da2f8c8630be121d611088749237118c48d499ba9b653224c7c22128b9260e036940292f3230469348898c3e2222399c8610e65190e42e864292e7217ca9e496790c255aa4b1c06d1bb524661d49486902f217c40b41cb8442072a0e4c2210391071611081c4838f08840e341cd84420732425c85b1095213642d884c81f3089407c481390be204a41dc85d107503fe11280fe81f7089407d47c590c21f123e1c8610f851f2e43087ca82f7088c0bd4177844605da0bcc22302f120f642e883c9073217441c47c790c21f1a484c919121122fe48c88be926f25cc4b1490b92e624da463c973118d229e48588a6913b242c44e48879216221a452c9671149226e4b3889a910b259c44249439336250a476c99b11d9254e4d4895291fb26a447e495f9372257a482c9b9120925764e2895c9133263c44c49779342260a4bac9b312f122064d9888092df26c44bb46cf92ea1b3a4b6c96f0d9d25ae4b686ce922b25ac3674441922a1102489c913088121f6434806d10c61ec243cc4632859080610f82008407087c10141fd843e07f207ec22501f9081610f820490ef163443c481184522042050c0a110f921ce43188728e8f08b443b4693845a1d1a0c4c01503110e6600d839889a30fc434943e787ce13422f7c4630bdd03b600b80ec81df08940774e0390c255026fac463285537ce01794f083f301b40fc4df18c5e535a6f6c3a929d1378e2cd94d09bbf004ca2b4dd988c6528208ac22d0229044e116811283cb08a40f2448988c61222088c22d0221078e11481e283c308a40f041e78452079a281c4670a05086e113821a842f089c10b47d990d21f623ebc8690fad121e2318486891b118c24645b588d216d22d9c4690b65375643093ec890b118c24244b388ca12ca257c465095d12c623284b08b6f11a42db45b988d216e227fc46709fd141e2338506831708ac0c54185845606120c3c22b030d140623385008a0b119c282485790c6215a40ec8671039085611382148433089c10c44ed845a13b21dac22b076925c61fd89709ba3230485c48df9352237a48bc4410d9e52bc48b490d8882) (q (ReplayFast.packedGroup 6 0x114c385870d21ea14ec28580cb22921fe475e8eb711821d8417b8da6866723041998dc508ba114c59143339cca0ccc460943a866739943788333297a243c49943339cca446c7328dc52a020ccc166849d0e1a423224ec7dd1cc90cce24e890f12821b5c372849d0de218141998e6500da21a443187b10ad61c3c2f480791fa11c3e43186f100da21a43d8856b10ca36e4387875f1b4213e4416470f9b8a01e47e44333921e1274378806d10d2218c199883f0e1e1eca41fc8650dca1b5c3028a451b791c3e4328333055a399424e86f10dca1b5ca6b86051b7a26942d5838d107e36d2199c3330e1a1bfc078cdc501e244ea199c2ad0de61bc46e2806d10d2218c3878cf10f621ecca6b870d0f7239e42948015015a36041994e798e3a371437486e509ce39e425e942d059a43c273cc04d1b8a219c4328e9b0e42353c1308e791c5d33c64878dc5228a0b34386908a8e1f243c24e86f100da21a4431870f0f662502387c71d055a1bc437486e529ae1c3c755826119e2269a755c86510ce21a477e804d1b8a395c73cc8011cef451c166908c8e1f1c7443488650dd21b9438784e71d2e53444d34e65921e1274378806d10d2218c89b87b1118215ac86380791f7d36c6026886910ca519c6fb4af181661d7c026490f95e236c424e88c1121e1f74a21905e921f3714434886708ba114c86391390dfe1c3489882f720fe1efc166890e95e31bc45784db19b8a1274a814d9b84f60ae222fcdc50dbe117422980110026117c0f282f7015d351632f850496471c3417b449d8de21272521c5290a0525e63b187611cc9067e17b80a8825f067c4bc812f2a4525e64608dc5033e23a438e886710ca1ba437290f109ce25e43f685bb08ea248c6bf950510ce21943f7835f284a371403686e508b2421411c823b04f209f414187b921563d24011800904ea01a41c6818692f3219c43286e50dbe1fb443785de833f290c46088e90e3a3714434886710ca1ba437286df08ba114c59189791ade14ec85a84e70a1639dc73c8d970e420bdc0cf8d449adf2304097943b218d25e6591871d10ce219437486e50dae35bc273812f0fda11e430289791b361d843b18eae9b3721a443289791dd61d947554d6f9646290c46088e91ade118c09790c70fba54526b7cdc50dd21b7c29d90b51a0b142c5f2c86910ca39dc3b08e7a964702045214a579b8a01b422e8453060236c417b82fb287e508c7d24a43918223a438e8dc510d2219c43286e90dca11742299129218244b43ee9121025e54143f787ed21c2139c17b907906be16ec16694971b321c846cd48e996461ba477a86d700da23a423486fb0ea215d45948a430bc216e4415866106ba345c5f29117215a0e3452b4be5918212dc22e844b125a0c8c1308ad91d5a2642591c6e91dea1b5c03688e908d21bec3a8857511822ca438e8dc50dbe11742259101225613044968f3b1a0a5432521cef50dd21b5c03688e908d21bec3a88575165212dc38e886910ce1b945918ee91d9a1834a188be5222e44f42608a4297cb219c43480b311821174225892d2a720c8a591c6e91dea1b5c03688e908d21bec3a8857511822ca425b871d1b8a219c37286df08ba112c59184bd0982290c4c88ec90c1a2f943df892d2a1e3d24682c327281615025f2cdc521ea3d34a0095089487371437486df17ca152c7e690f51e9a007c43c800f0a821222474cef5165212dc6e2886910ce219437486e50dae181479987510aea23a47748eef1a0a3b243c6914522561d7c52148e98dd21b5c2ba88e91add3cce43288630dbe1b5ca6c4ead900a50c2521c6d71dea1b943028b291b8a01b443488670dd21b7c799853b14863adc75686fb21ce1d445914f338dae3bd43728605165212dc036886910ce1ba423186fb0ea215d44748d051d923ba43c6894091d3371479988e9220a446e3ee911a91d321a443388e9128153b601884b29deb54dc77a496985c225a277ad535128254cca9a8465165212dc036886910ce1ba437286d70f7e53b4059857b005612cca90953d1dea182489c9539871a201c72a4ef5896e2ca4a99953508ca54e437486d729da15ec01595212a7a01b425987bf0fba21a443386e50dbe1b5c3048e2d0cca3bd482f553d8f7e21a4433845d08960c8c705953f060a431c3ee953caa7f3714434886708ba1164229844b211e541417b9063059a370aa9ec30521b13bd631f8ef4aa7354d489087dd225954de036846528c154d60368465291a54cc5948dc510d2219c43286e90dbe11742299535218204bca82853b216a0bdc2858da71d7a1d8475b553580da1194a46953316523714434886710ca1ba436f845d08a60204a82812f05ee41e429d82cd1b4e370c3af8dc8aa271c74a898990aa6711946e291292a42549e04090ceaa473714a81506780da21a4431875120ce1ec2a90c06d2919547e3fc884aa0cf01b4434886308ba112c2b8875106421eca74fce9f12291ee63dc951f20ce0b3c7b3551f859a0b447b8551980321222a86c4b72872543479d4b298e3e02cc3fc88c1165123ee00688faaa2f55142ef551580da523486c551380da117422c84b1004a54daa87c4b71b8a12f426090f11e9254360078488a9db01b4a76892caa13238c24454ff847a0bda471c45d08b2238aa78c27d04b553be1c68168a9db52cc25854e99b1a) (ReplayFast.packedGroup 6 0x2ce05988c1218102ce84f8617009a01b4434886701662164880812f224a1cfc39e8279096e096c46d93f9092e22c48108a5512a122c62f9912c90b302cc30b806d08ca00ac258885901c6001c374845d29ee51fa42cc0b310b244ac4968dc522521ba436f81fb0a76243ca2540b390b244ac026806d10d2219c37486d708ba11642ba80b3224a1cfc39e84db11e502ce6e2912910d2219c3df80b3121e382a42cc617213e013443488630f6e15c42a39101025e260c89246179f76230442c457faa0a41e2199ce6f03223212026c86310ca1bc441786170de20134199857f1f7655a4692909e8aff185c199857f10b301e4860457f855a0f5c2bf483f871e0d723e0c0f11d6d188685a845908a611742258fe91b8a433c43488650dca1b7c86385df0b7a367c75487611d4d185e37888630102219441783d50aff1bc4026845d08b2114c2258d171182410c847956900ee3eaa288c193194d1276434886511790e7622e845908a6112c1ce850f1eee142c1cecdc521e214347c6415f8a1638da026c04d02be090437f849c82bf23043868333073a43046e2912922561ba436f9079059a144cabb8dc506660e74894912b009a117422c86ff224a0aac3df84c502be14447bf45138dd21b5c22e844b0af60c9c6c445119b8a0ccc89485150e164382262c0090afd0e7637f8dc51182549c386870b098a422c1ce90f4898b14443df84c48a231c343859081073a43b2262c04d08ba116438686e906661b7c6e2870b0a76127446082ab10d21b5c229844b0166057c285850f294642d47bb82cd001215fc2bd832714ae24c224ec04d1b8a114c22e82ff0de6500a1cec70d0dd20ccc36f8dc50e1614ec285886710ca0e743f8835f093a032c02682790de2218c11c88d1119e24fc4bb84c50f1a13dc31d882c898b057c164876a873b013438682790b7623041ce908b21a60b347189404873b1c2c386839d0a161ba419986df1b8a14ec42c815e873b1164026845d05560a8c01186f31b8a1b9436f845305fe0024829951682bf013422e845905560ccc6e288690dd21b5c22588c11b4a1ee4004857f0af60c9c45888c91bd103c643388651d7a1d846d3404d907e1444026849d0f7e144c28586ff0e1643b2026c49d0c2e0134288883f0f7e057c078886710ca0e742628ea31d7a126c75787ff0dfe44fa262c3331b8a1ba436f847b0a750e7630b804d093a14443c7815f01e20ccc6e2886910ce219437486df0dae05cc1ce8ed31d7a35e47088e9b0af614ec24194b301aa019caae8b24873b185c1998dc510ca1ba436f839d2aee39ea1cec49d107e14443df8617009a1e3c3e0815f01e2123c1998621098a242c4d6870b0666371443286e90dbe14ec6aa839d102d13166e288650dd21b7c36b84c5099211ac29d8ea31bd635542bd80d500722c32288c6e906662194434861702be3b3c4338efd009a20fc6e286df0e161bfc29d8eb91aae1ffc775851127d2142c4d390ec8c2f144c41f849d0dfe185c42cc7bf2879185e37f886310ca1bc4416863b0166144c37483330dbe3714385853b02be20fc386886910ce117422986170eca355c3fc89911b85185e059886910ce3adc6a984f7127650643fc913f21f61c942394513866644b4288c49d107e0ccc37f91250f7e02cc378886910ce2194431882d105e1f7440388050ff2448472a86171dd1057e385815e89a73d9c1418f1682bf12741998dc510d2219437486df0a76057c06585110f1a3ae20afc6ff0dd21b7c24e84d30a9e151c078883f0de61b9436b845d08b2114c225850b0a1e3ec48768f770056057c4c64511893a20fc37483330dbe371429d894101661c3437f84d30a9e23242a380f100da21a44338d531d6e37a4a5984b1096e144428987f92119144e37483330dbe371429d886910ce3adc05986e50dae1174229827d0a2611cc7d89097062e0bdc85a82cd1b49144e1ce891f12ee1dac3fc83eb046238743f58ea70ce2187441e951b1025144637483330dbe371429d886910ce3adc05987f9227d134e24e88c90a8e03c441f870d066601b443488651e1e41e4499804d1b621e3434f94b31aea12c425b84d321c221a443286e906661b7c6e2853b1d72144428988671dfa0e7442c85bb0fd611d4710891f046225dc3b4485990ca219c4348efd009a2164770861d11de26b43fc881289a70ccc38084d3224a0a0c79d49338e1624ca4c6c06d096252cc4c64933907e12741998dc50dd21b7c29d893312831e34627493381660ccc37486df1b8a14ec41f886910ce25043b289331d6d25063868dc508ba114c4a0899191820bda4a0c0b310d2219c6e189338666243e3fc912c81e320fc3868dc50666127443486e90dca117422988c105ee03c44998941059a243c199808112832304860854b1ba124ce83c854b20e503c6386845308ba371446082f706661ba436b8575107e127443488650dbe24cc6d78ecf0f7e1d8c751853b0e0203c2499c70d08a611746e288c105ee0ccc37486d70aea20fc24e86df12661d94458853b08f61c044c880f181e2432a499c70d08a611746e288c105ee0ccc37486d70aea20fc24e88690dbe36b43df875f116214ec3809446921f1c2c37f84e72ace50e43df8d988c2f16c430b483f9b8a0ccc387d1291182549a24ecdc5228a0ccc895886910ce219437486df08ba))) (q (ReplayFast.packedGroup 6 0x4e41318802893b1a8c209891684c71ba436f8dc50a7613ec07a8465009a01b422e845310de54149ff86fb1182127c17b81e512222504496882b06aa1274288893f1002098ca8a493f90d2219449f494189f61fe46ab493f9c6a1d8471948e383f6238a49dcbfb028e2cfa499cbf102922cd2498c661035924b64348865125a24c44bc8e62926321a44328c650ec233ac0c88c60925b364460e8191194d24463fc905e8a23144460e48c98ff244e2431c0f508ca23ca251c5b10cc904e609c81450dae112c10b80f508ca04b46e2886303f6001c43c93fb11c6006c48888c910ca36a468c84a2921f040403248638a3a1ba436f8dc50a7604e40a286d70896085c07a8465025a02cc432886300223d84487839d1b5224463dc886b8eb20f5c1624863828a1b5c2258217093f013443388650dca1b7c24f8cde8273051436b844b042e13ec6e2886910d60fac1f6851d10c6232409c93fb183a1d7c6114139809a219c43286e50dbe1fbc3f68139125921ae0a286d70896085c07a8465009a01b443388650dca1b7c22c886b0a3a218ca4687ef0fda04e40c38911125b127c2ef49119b8a21a4374845d03f64fec00a800f11c6006c08a87b9180e29fc6119555165d243e07a8465025a371422e845300223d8417f4863828a1b5c225821710ca218c0d181a5106123260968dc50dd21b7c2a088790a7521aea8281450dae112c10b886b1b8a1ba436f85410cf2063440184fb0166117422982ff107a26d44df946510e2072c28783d511821ee46c88407076d21ae33c81450dae112c10b818d010621aa387c70f0a7522f60e580ef1163549445d487d87da19e4435c1cb10e226fc41e48038dd21b7c6e284fb019614ec2a0870f802a147607a84650a2704b400344fb9b8a1c3a252c0f500da0e344d9449f90ca218c33083d51061032e57880ca893b21a4432849d1b4637043af8dbe893b0b2443488651dee127223ec04d27fd057e2dd851c825f0f8448b40f582be03d43a894f31e6503d607a847d02be094c026812f118204b437486d708ba112c2ba832301c6511c026806d10d2219c22e84590e7e1cf402f82a081eb057c12988c10166013437486d70aee22f424f80811ba203d47d5447d894a0134097812d094611f400390530df23cca23ec8c11b8a1ba436f845d08a634e4009800d0036150417d8d0b08fa365a252c12d009a01b443488670dd21b9439f873d053613a4231801b000d128e6e2913b025a02cc285850f21da21e47c4449f809a04bca1e80b282bf013409788c10166057ca22447d8dd21b942778dc5009a04bc89d80b30dbe14ec8768d0b1a09057e46080b308ba1164229844b08fa423ca828dc521560134434806d10ce1cf425b873f04f2117422c906305420b34270815f212d11f60268b0f03f302cc0408d6e825b02cc22e845908a6112c074812d1182423c014807b1f5504b607480b3009a3714036886910ce218c37486df08fa1cfc39e81f9005e00ac0fd849f094604b44b1853b0f6e12947e891472292355c184854f1bcd129622c844b04a60e3c43488630f6e1b5c10d8bc91006361c8178fcd06fa13ec6c741f9809a21a4036886708fa1cf425b873f04f203a44608dd103f2009c80990d90be60df415c41f981d23744460886710d201b4026847d0e7e094c37486d70aee258c7d581f901e911f6074804d08fa230409790ca88fb094c07480b30dd21b9436b845d08b2112c0178025005651bc10d8113055211f424f84a3071e12942898f9b1e363f4413f837d192a34d40a48b6a8a2711642258253071e144c57d857f04fe3d441be8f228aff32746ad80bf1585144e22c844b04a60e3c372946f0a2615fc40490328aff0df40a6814b1ea209fc5a5451390d2219c27d8e3d1a621c8471f44fb89f6219c2a78a990ffe43648a4875510f9129622c844b04a60e3c36b821b10ce11742298fc3204e44fc5e4837d09f612943ff8a9888fb117422c8253004a0aa4374802b022600bc074800501660134036844b071e11f4254851311d2544c56c8c250df615fc86c8fd10eaa153c8a4457f8dae112c10d886706fa20044db8f9a88fb117422c8253004a0aa401586d7089600bc10d80e9000a013403686e9095a15ec23e9469219511f622c844b04a60e3c02688e9129611f461290331ea2053413f8c968a2701ec7e142639b8a39da074c081016701346e2806d10d2219c22e8453225202cc2bf88c1025e4304892873f1e5a41e417b82cd10d603a4131802903f2144c895486b809a15fc0979125016623048608b0f002a513a074c8c1218221aca27804d0afe02cc09791251c3e3cec796907910d201b4433873d096e1cfc13c8dc52252230486082cd046e2334440803f01d2114c22e82f7015921ae02680b30afe04bc8928dc50dd21b7c2a08879161d15fe2bf891121c1185e46984748aff15fc30b9125009a23a44588d7f08ca3714894804d00da219c43286fb0fde0d7c3ac823b059a430230bc1fb21c202cc7969079009a21a403688670e7a12dc39f827910ca21aa059c8c908ca02cc22e844b0c2e0c8c479c04d2a41185e464861701660c7483348c981660c0484f804d08ba112c4609101025e0c8c89289830a8e22f63a8887c8167427c036886910c602cc46090c1060a44ac3a887b2916301344338865124653a242cc75928b9) (q (ReplayFast.packedGroup 6 0x63c0ba811b208a405c6a481ad0aa205aa043c22d0452021c0448a869b53130c25e8f3481ab166406a4da787520e8413a44a38cf61a942514da5877a01b26d1c2070af206ac6d0c6810d81367e26d80250961366603180690b461d1a17ecaad028e29ba17cc2f9089e0bf26c8c6fd20b5363e22a844d0742093c124870905f536262a9942e9b0f00141a7834301c535e619f85910f9135be23284670f46165c2ba486d873e18940bc860f90da03f2305c60f0da6182a6abc0bd081e08126aac46508ce16542bb4d5388c6119436a86d309cd34e623184670d12210c29d4d3187460d0c13082a89a4b0e7c4094d198d6e086a68bc02102e1344e689835d1a2351b420c82190bfe3442689c41f12c60864688c6ab0b71251e29489469a1f1bd4685c27704ea0d641ae841706860ea41b6806c9a0b18bc31384b285df0bbc175806c99e31084357885692f7234c4bd4ceb8ace140a66fc7510f691f6e3ed8ff12999333601487191c9d32d638a874098cb1d4c2b5850298c3168c0894c4f85c20b12611c4270d6e08625f8c001048609ca252c2e1094925a64c58980894b0b0c16284a512d103561a280d502210b8e17082e30a8924fe3ad841d127d1ec63d887bb068e53324d9c6a5136525a600982e112d22fc412883ef184530963aa82c298470d0c0364c1d8d161b0260dc91d08e9301e34386c08533003414c824e97e30b840098969075209425f2c6b1043120560188814965300341468b28979300a438c831f04ed2cd6587803e965309341fa824e964b0a3c38a824d000209d2591c03129c9150e2c9857a8a7f150c36e853e961f221c4914b0d897e11ca57dc6b327e92bc6011829504dd2b6638d92c4953305d40204847908e1caa52bc73b0555291616383f105850cae4a882c50eaa0caa400c80102a526de14b9420936718a413143c387860b124d3c7550af5269633e853c93230ba469180af015a0fcc0d3801103c9149629284cf01e1263638d8031058e09cc161841513070e8c4a54979858e252c1614963883e0594358821a92a31d6c162494b86920fc403649418e2a1d0a49fc415058d24b601488a691c708b4115802311c524667b489111eb5238e00688e29223089c11594ee91e7089c11488e987a206aa471c28d00c523261168227114d230600b8229045651da453c31701bd21be07685de90d309ec12d8eff11a9219e113822b27fa4fcc24c825d029605345a54865845208ac09e47a78b2e1e9c1a387d890c712f43948495108f4fe44bd48158e3612c2407c6f50dde1e1c3c0859d0fb1200e0aa84991003229c49747c18c4e1ab407847b988321aac0d48216812f0d2c04b478987f607923b0c34505851bb63ab85048ceb1d8433a46e98c562072372c62710291b7e3a8871111e91b5e0ac81868ceb0ce43e346218eb60b1c16183f106960bfa049c639075e062a048c091011e024c56740919836024454345e58c5218dc0b7451d8c72061a289c00b00121b02288ccb502ed13ee37b86f30e7d134e32e8504894b0b0c20b82c4893f1f34388847f084a1ec223fc7110f9a1ed223ec67d0d0616da230c0b101560d2c089445f8e965222026c04d209511760268f3e88b301347b54453809a211a0eac04d03a9112e0268f5c878b0134781439d809a0f12131c04d101d07ee02685e483f3013433a415f809a52d209cc04d299504b6026891881eb0134a6f40f1809a1bb2036c461009b01b43ab8467009a3332074c5090a8e140a065ce6708e902ce2b3850680db03c405984fb01ea11946e2886708ba114c28e8139019603a447981f9025a004c17b806d0a16355c4a0901920da42d430082cd100a36ea036c0f508ca147409c80e911e6114c22e8dc5025a004c17b801103f213ec065806d0dbe1b5c225847f093e098c0f2845f042e02bc0698df2825b14740af812d048611f2096c45d0dd214740af800d022a1b9422c8017031613ec09c80f508ca03a447984531b8a0bec05981f9073a11fc078812d009a01b443488670e7e13c440184b317ca1804594902882bf13ec28e813901ea119407488f308ba114c6e282fb016607e41ce847f009a032c36b844b0f72509424f82631a2e085c30084a51b421ffc85841399b8a1ba436f8541002a14ea074c51d009a219c43286e50dbe03a400a801119bd03a607a8465009a3714036845d08a603a4a4682fa81d3147409c84fb01ea1194026806d02be03a4167948d03f511fe43488670f8107ee6e287b90036005c31040e989f6032c4338da7119203d4232804d00da5234074943a82bf02cc4318510827313ec07a80b3009a371443488650a1e0e740fd878927f6006c471815f1f12134c47481390eca1d8c6ba41399a1e11fc68940f189f603d42328dc510d2219c432845d08a604e407885131dfa23cc3b18dc905f60bdc009851c8a2703d42328867027221a407884fb0ebe23cc22e84531b8a1d946e182fb05ee004c289470f88262132078d5050272200437486df1b8a1c3c09c84fb1b8a21a4433845d08a63adc078886305ed200627d8dc510d2219c37486df08ba114c2a082ff0f8104e60a280f51b8a1ba437286df08ba116428e813903f600649fd8015001e006c47181870a820454400880311821ee2401c86917022b446d295551a21200628e8139002a02cc27d850f118214460408f708273) (ReplayFast.packedGroup 6 0x9840b48c3b028e0e4c205837f11fe231c05b8f991a1a404403e81fc84af08a41138bf5045a037c61380bd1e3205d44888f988487115c11682270452116c1158f2702ea00d4803816904862fd460682a104c2037c12b8c26848708ac1138f2702ea401c0b4803508ae08b422d8119048634b466182a104c2037c6e68257817a3e82121c22b044e05a422b822908b624441aa82a1035634fc64b8191206d08fe116822704ae2a941148bf5047e090c663826d0dca325c1308cb70002037c05c8f5484af089c1148257076206ac0cd8f5e84af0a04136822d0452095c5438af30486046459a8ae684af0a04136879d1eea115c228845b089236ec37284931ed208fc6da861706ee3c5412b800d11aa26a47b2449384da1b94140879d1eea115c116845108b6112411584931e2a238c0358f651b8a36c41308db48927094c1408dad04d90a06437826d00023d5c0058f150c2e08fc1408253159e24640a48492959f3d5c0058f150c2e090c1168ae715e62b3c59ac35515c92b3e0058f150c2e08fc3ce8f75002e0004114822b06be04fc2dd8acf166a11d2567c44908b6115c2288f65045a09e41418f870e2a09cc1188acf056e0bd2437c26d0f3a3dd4116822904562494a0c886f04f21b940358a871e2a08fc121828104a636e45798dad1eae11d42dd8355027d21be9fe892504da1e747ba800108ae114422d844910de3d5c4d48f65001a3c5430b81751eb6244411f49a9a832509c23a811d047121be22b845108b6112400b8dbf1ec91b96116822b04f200d40358f1484db08ac114826d166d0a061138229076206440d58f5e84db08fc121822b174608b4533822716aa36ec5c7826d1b82094c00086e70db2112448889191f2621bc30686e5102a0a0457d8413178d21be1158bbf096617cc7bd4281845a08ac11f82431746299c1138b551b762e3c130806b0f3a2ef41408117023e370c00e4281845a08ac533823f04862e8c1138b551b762e3c1308b6f067601ac78a84570452114422d84491eae005c09f8f6506aa0a045d781911eae005c78482270452114422d8f5f135206ac1e883e507d20d5417a8d8a848708fc00086e70db208b4113822b06ee05a47ad824304f201ac13a8f150e363e4c3068f7b0be60bf401a8bbe84870004115822706ee05a47ad886f047e1e747ba8c87051a005c1218f151eae05d40208ba11102047c60d4c87800208ac113837702d23d6c11f879d1eea115c116845108b611247b28c871e2a002c7ab8dc514ce2d546e0814d177e15445de811f047223349fe8493816e124c7aa4dc5823604640654c878f3a3dd4224845b08ae11447b280010456089c1bb81691eb608fc37386d9045200cc00e8dbf27fa220402081470296338c2498f5500ee01ec7af8f7d190e06b2249c001045a089c07088a70a8e3dbc24980811ef6159c7be4dbf845208ac466891d1b7d21be113822b192e051c5b7423f8f3a3dd40008457045a089c228845b089208ac7b4823f00d63c544378f57002e3d9413d8abb192e2dbc6dd8dc504ae0ddc0a381691eb53716114822b11b6235446994271b7f11d411c85bb06be04fa6ddc001045a089c6dd486f845a08ac11f806b1e2a1e7422b8449022e00744378db9071e36fc6e0823f045a08ac035879d022e0074000822702d615445de811f1b870dc45d045518dce1b842a84dc18456089c5aa8229035a2f040c98f5e9b7f08fc116822b00d63c547b4879d022e007443780010dce089c370811b023205d47ad816b0bc236fc01a8d490572177c3008f7a9b7f08b41b88ae49b7308b41158d2f174600d4573486f86ee51ca11fcf690002089c1158db91eae08fc1bb81691eb60df47c9423f84f200041168227045608fc5338b5510de36ee18080bd01be3d52437c79d1eea115c228845b089221bc78a800d1eca096446d88d511a6509c23a811f047121be02094f504ad08fe13c879d1eea00043738457044e1144370845b089208ac08d811901963d94006823f04863c5470d817510de3d6c0b585e10c020ae47bd4db988ae116c00b800b0541185e019879d1eea115c116822908b608ac5438b37006a30346d883011b6a0ddc13082a11ed2005c12182571eae30dc46d811d0c2d36d61158229166e089c5fa800102d230ec0a38f5a9b6308a41138bf5045a2a1c00080df1b611e760008457045a089c114845b0456006c007801500323d5c78a879d150e2fd459b8175006a3d6c6068169054209842f18db19b72309a3cec00f002a3c54224845b08ae114400d8f651b6209e413d879d1ed136c600780151e2a00647ab8db102ea36d26dcc0bd1ea936d600080151eb6003c2358911011136c600780150036000437386d908ae08b4113822908b608ac5338b6f16aa0a844888f5b016e063c7aa8f5f01c2037c45381ad04c23dbc5d18081029a3df45df8daf89fa197c27c8ceb0c0d1e7600a844908b6115c228801b1eca0064129800300021bac6d782831f0e1c54380874104e61bec3ce874b0fad36b60008dac9b5f3d5c1158b6f1b5b05d448c40898002115c113822908a2116c224822b0112006c00a80191eca0a847ab8f151ed209ec6068c9716de063c0ba81191ebe3d6c69681ab06aa05a2044c0010dce115c113822908a21b8422d844904563ddc84a8f310026004483582a11fd609ec6068c9716de)))) (q (q (ReplayFast.packedGroup 6 0x2bf4339861f038a071c0fe82011fae1a8c0d58829161107f61168227154a08a40c78a86839b222c78841c791862314a2d888b039a10c40bb41c5885210ac28881cc81f308b41138aa504522a1c0d68b0103263f5a05dc229045a0224543879d047e004400080b90aa22bf4339845708a2112422d80131fbe002478e80bb04f63f8c13c82831ff61c541398227154a063c0e388b52a2203e47ca831f10e62c243518413040503e61148227047e00441168089154a2a1c0c78fd7035601e41eb8fe6817708b41138aa50456299c0a38ae708ae116c55d82a104c2037c56d80c31f2902e61168227154a08ac533816b15fe05247e94089847e002400880130f3a000422b845108b611240448f1d1fd63f7c07c803503fa02ec361866f0ce6032c0e183e5066e02e405b818f01f622c40e240b99e3a00d422b845b044e325c05c8ce48177000411f80130022002404480f903fa089c1148243017606b467281971fad090e000823f00260044004808901f207f41138229017606b40c78fd683fb3c7401a8457044e08a422d822b17ea303415081fd04c205a461d81471fa507f6114822717ea08b406f8243184d02ee11f80110012022478e80f9006a115c009845b0f3a0004113826d192e02e615086e70db2115c116822708a2116c224822b017209840b48cc71fa6052c67180bb1f2a03844538fe900fa02047eb8daf1fe902ee1168227045201dc03c807b01763f5c7f38ff519c207f40d540b9845a089c06f8cb701723e52136cfeb08a2115c22d84491fbe08b411382290dd61b8405b818f1f2a3f5c0e380e101be06ac45d88ed128609b471b82c907d20cdc05784f90a763fd43ae808105ad09b622b822d0452114422d84490a12162c05782b71fd20bdc040875d0a3503e6113822904562cdc5aa818f01f1090e05e8f9481f308ac1148b3708a208fc00884570026116c22480891fbe002478e879d0002089c7eb81ad01f2197c7fa826d0ce6090a136c22b044e2d547f5845708a2116c2248475123a220402080b7010209ec7ca8fe711923f8a121c089045608a459b81c71176549445c8953116a544407c85a7044e2d542e086bb0d8e090c101842d01f5090e113822b016e2d5207cc229044e08fc00880891fae06ac0d6822b166e1e7437386e10bbe2ef433981c710e226fc07c41fd856e13e405740f9904e2f141f6883c811308fc00480110f3a000437386d9045a089c11486eb0dc208ac07c8b3716aa02dc0c7828103fa090c0448fb1208a09b445380e1202e42cc04090df0cbe159c87290db0c0e17ac5df42818456089c07c8b5504522cdc3ce823f031e00440098281206e06b40d58433177a16f483e865f07a241dc33bc08120c910ce1138229035a1b9c37085df0cbe41dc04088f320c90a06115822701f22d541148b370f3a08fc0c7800900221b9c37082811e4a06b40d58433177a177c32f8f39010223cc79744338b7a3cf432f83d11e72020479742818456089c07c8b5504522cdc11f818f016e0a040d681ab0cee19cc08f8ba106aa2e8c205843307d20cdc0e588b511765444a9282030d7a03ea219c22b044e03e45aa8ba1047e0d545d1840b04522cdc0c780b716fe02945dc858b0dca10ca33bc475123a248c440889d0082049419d83e504622dfc0528bb90cee162c0e588b101f50a06115822701f22d541148b37047e063c05b801300060004116845108b63e74140886f08ea24744918881113a01040928279050609ec118905120762dfc37f8715114e1bec3a0876f05ed21be113822b01f22d541148b37031e02dc2dd8673023e16f45d0904d0b6e0d545d1840b10de072c1f68827178921be115822716aa22d4a8882030dcb1a8c4148bc6850308ac1138b5504522cdc5d7840507be0a043398617a96e072a249d465076d0a0623a8923113a349c092426d845608a459b822702d605a42a88bbd023e0d545d0419b8dce1b6411682270dd61b8418080bd0335090e115822716aa08a459b81ab175e064482241fd8456089c5aa8229166e06b45e08193208903e611f80090022004c3ce8001044e08ac07c8f3102ea00d480b816b02d20ddc48885e11e6205d480b86e708ae08a4370845b212a0a8415c8c0d21b6046c30085df1a91066e06f8fb081f3000411f80130012090c1168227045208ac0fe80350336046c08c8475123a248c9f98d7f04760b2405780f91e4205a41bb825704da097c79540f9847e08b4114800100260024121819b0232046c23a89231afe08ec16480af03fa00d407c8f2b04db08b4113822904da3c6407088a71e5e01f40408f251e7213e40d6426d844e08a413640f98336000411f80130012090c08c811b08ea248c6bf823b07d224749f981fd067600d41cd82270452095c07c826d80ee01e479288e91e5d03e6783821d01f20164220837b04bd095e1168227060202e406f8f188337000411f8013002200240fe80350f3a115c2248257033609b41c7419b84ae1b9c11382290dc208ac0b585e103360d5461b811d18aa11d42ef891d0c024ff424b8f348337089c1148bf5035631240cd8f2484db08a41138bf50dce1b641168f210292315c05b8f1901c2229c797807d01023c9479c8daf0359095e114822717ea08ac0b48c3b028e3c820fec24308ae089c114845b045637145fa8c0d05420aac129871504ae) (q (ReplayFast.packedGroup 6 0x34845ca803515bd066e116819b04ae2b0456f827b06123c6212bc5a7045a02e42de83091e6209ec55c419b8b4e089c0cd80b90b7a0c2405b8f3104f6324a0cdc227045208ac12b827b18222dcc64d8d2115d637140cd4257844e3c6412b80b719752bae1158b731a4200dc12b4ae78b4e1b9c37085df045a08ac879908920023d2c13d85bd15822dcc01b81c295cb154427c80f915ca426c2d386e708ae08b411486eb0dc2116c1158083031202ac86d80130022002415090711fde177c79a84e904f616f40448ac1006e2dca572cf7b00e2198c8234acf8e3a1b9c11682290dd63dec0c480ab09ce436c0048da9011126464c88abd80de01dc7af49919eaa01c47ce493da16e01cc7bd493186e254ea462cf5500e2231248cc06b00ca003415148ff8dc21bac36c86e71f62020c00484f11e3223a62618088918b198c7ce48bb8cc6410245cc22d044e116c22480e501c200a419146c38d863dbc03c8f54810f021c044486f9eb601cc808455181f208b4114855103121f7443748b1844e08ac7268cff028e2f62453d463208121be4378fcf00ee01e482e88f321ad22062f0816a90e305a40b6802f0c0921be87c85a70dce1b6422b822d044e1bac224822b0d7a10b4070860509d244647a78029004e1dbc25f838f206238a46718147177d154607c822d044e219c35e80e10052009c3ee8f9300e2198c2a8486781f2219c03788698fba3e4a433c0f90fd71f747e7479d804e03823b7c5e90bd640c2372c6e70db21bac3708fb100f242ca361c07300de3ea217ec22d044e08a4115893b010a0bf229bc6eb0dc23b0437d86fd0a8910b611682272891021e1168229010e2be40428c50838b1b9c11686eb0456018c035800f09cd03e60e280f908ae114422d8449085a01c432e8f8088670ddc0b4442d838a10b407c822d044e08ac219806f0a6e1af449686c30cbe411c81d8551004e178c0b480e10602538c0b54551a076411c82e86e70db2115c116822908920e3c306900306fa1542361c8f320991af611682270b1700ac2b380e08aa317cc5758085187d14de7de865f1f3913de25b8064838b14dc07c81c51f7a01dc27b45378cba03e20e2c0f9085a19740e2451ba82608da0e2c22d04520624041875b0dce1bac87281c5015633ac00484e9220612d479e41c5845a08a40c490e51bbe41f405d8317214207141648467044e142427c80a501c2501c0158f3d220612fc288c27b1c6d10b607c842d00fa197427bc663209910ce22b845108b611247c0865f1ebd10c682384bf1e4910b607c865d218907161168227045202a4057800109f2038207cc0f9038a09b6136842b810201ec7d4426da17a08fe03c8fb8838b03e40e28fb900ee10aa0e2c07f00f623cc7ce40f9845a089c11481c5047e03e43aa831d01be00040558433045a089c06f802b003e00a400082c70bc623cc13640f9838a08fc36c822d044e08a437580f90aea038400080ab086610b207cc1c5047e08b4113802b01be232407c807500fe10c422b822d044e08a4370845b0456377c05780ab13220b2415b8009002a06ac79282a1208a40ec81b905504f6142c55e8b71006e38da0e2c1c5047d12d625f8088847f089c1218229047e089c1148081126243120e2c22d044e071407080df0db21bac464831d0aea03e421986eb0dc221e429d83d31a4510ce03f8075086323cc7af40f981f210b67be8071085723cc82440f988ae08b4114845b0456377c07c800900c6019426d82a28853089c11584b48503115c116845b045600240318065299e0a8a07cc22d0452377c83b8759213a0c0479c827b04b62354a1383d3045a08a46ef82c5059203e20e2c509045a08a431d80010052007c0158027038a090c1408759058a0b1c1648301063a10a4824909d1e7201c47be8ddf10d241da214c457045a08a422d807500fe400c7af903b1e4a411c82c8ddf0a960a8481b84f704f6219c49e42818486115c11682270452116c136807500fe400c7af903b1e4a411c0548ddf056e0a8481b80e504f6151c433893d09ed09b6121822d044e08a482480711efa02a46ef82c9056e03942a3826c8487090c85e807d2091090e03f8203810241020e2c1c5048623cc101426d88ae116c150909d1e7243fc80f907704da03e2121c08100e63df2101cf6f00ea42f20e2c0010052007c01581c5045208b40548243040614dc17490b2840708a411381ab000208b40548243104e23cc101426d84f6219c46642038dd61b8429d845108b6080c8624243844e08a4040823f9262447a101c2f7290a173c0fec3710fe90716284822d04521bac370846b0a7614f405482c905d20bc40e288d111a611cc0e380811e7212fc87f41c7a16e12fc79741c588ae114422d844901f20204832908f1d963cba07cd09d1e723b2c83b40bb845a089c11480df01ca000427c80aa81731b9c36c86eb0dc23ec42de8fbc811308b41138229045600043ce823f002600440048089150e299c55280b90236046457e8ae50fc61fa43f58b05160e0e7c31283ed0cf202ec2a881ad1602064c0e590451e4a40dc45c8dc5295a0a0c40b40bb845a089c552822b14ce08a4543845708a2116c224816b15fe05248038f21202e371413c828304f6409c4a0900a817308b41138089154a08ac5338229150e08fc008879d000202e407c85510176) (ReplayFast.packedGroup 6 0x1bac22d8c83073e189469394cd19020cfc2c883b3103e0c2c1ee83db184230e43f386fb04ca305401a8721102e26ac1b8952505fe020c07f426588ae114422d823d05ee0a8c13282c6861708a41168a910b220cfc312839f10be08746e38dcb088226bca8888f100b2205c692871f0e4231641858229045a2a441138bfd0dce1bac350869d03ea31b463c80fd093600cc277430b8db2112442b878b045230541168a91067e089c5fe8a1108ae1ff46208d2d185e355c05e830b028a094c1c74d2d88ae116c3d5826128aa0a8a1d9c229045a2a4422d86eb190e320c1cf86251a4e5334640833f10be089c5fe8405043a20d40cc87590ea21a8c69683b31b8e273ca8f4d2da1a243243df90cc9a4f08a4641885f08a2089c5fe8405045a2a44508821d0dd6116c38e86df0dfe205c3eb89af19020cfc6e383dd07b6308461c8cff106a1bd43ac94ff0e7d33fe36c844915fd339641b8ce510611d16116845108b608ac035806505361d12672c8370db2112442b8ce18ea220ca661c0ef036e05da643c227045208ac5af819116811cde375845b0e6e5332489d525122530de116822908a2116c17f8c1b802a02aa5fad0491ebe143c82a4bc78a520054521850519d6057c24440f98eb2197407c884e823f047c23b419f88b61144114822d033d2f0621287ab10ad2ee61a082fe908b19f442247898d021e225d0c3bd06b52e561108225043e29ec02e8bf482630eac0988b738c66062a5b8cb711e8209f47944b7184f60a0c8524b35862e09ca584c68507fa04ac3604b05834a2c0634081e695ff1b7c42b4afb82ca1ac410b4af382223d140894aeb8eb6140a573c0a718392b961a58114959f17542ec80f095731d5418e82c6930753ec4d98f82929b12cc2ca94e4927b14142c98506924f1d2c4218832918b003c24348bb89860a0c7388729114f25d446647a18f42165c3ec431b86360c3c0364535802a14d2434c6f10fda0eb43fa486586b60e841ae47c1882a09444c1953a899f133ca5d476f8b2611f42dc87c10b6d17be3a985068733118c1cc45518012501a27ec75910861c14419882f291a10943d5887281f32bec41a40878dc208a411386d901f2169c04382fda9fa199212bc22d0452114437586e108b614ec05cc0af03360bda043c0f90b4e1b9c11682290dc218ec2a884f90172021c27e825700de23142f7863b01f2154427c80b9010e1b84114822d0dce169c27e82fd04ad17be31d80f90aa202e404385bb0a8e00042f7876f124d13f60c480ab0022177a12bc5bb0a8e229c49340878aa213e404382570e16123212bc0010172123c07c85a70dce1b64113822b203a095c1168229010e06240078f1500323d5c05c848f01f2169c37386d9044e08ac3038f5b0bd605d45ae8b3f031e198c7af42578aa213e40438e15045a08a40c480b901f201c403984fd0002006400782570bde22ec37385a7091e1b643038457045a089c22d822b125a0a84479903720763f5c792900304f617ac0ba8b748bdf123c2d386e70db2089c115901c89fb154427c80871c2a08b411481890172123c37386eb0bde121c24684b70e0213bc12b8073091e151c22b822d044e116c00f81c5092a09e41518925125a509c83290cd05a208da043c0b90aa213e407c863b010e219417e80870c7603e42a884f9017213f4432807300e208b4113800101be0c0445d822d044e24b4479903720760f4c4a8835b06ba0b241af837710cf08ec372d41304bd021e05c848f0aa213e437386d9045a08a437586e110ce02ac00484e9010e21a43728fb100ee2b3a434c48f097e3c6403b8079127921962a3822d044e08a411588650bc217ac43480ab1eb6009c0b54869891e1b9c11386eb045600040b58f5b202e00242748f21097e021a432c86510d21f7487c4869891e1b9c3758869002200242748087097e3c742de89278932249c2d74865845a08a40558f75093224ac4a68865157113f605c855109f2151c07c863b0336219c27e82fd1eea229c24c892b129a230455cc5af0b7a3d5a453c5e91f250bf6233940f017215440398071091e151c07c85a70dce1b6411682270c0e198c8209003125a17ac17e903b14a20c0445344fd8336123c37386eb001a13a404384fd00e201cc55c90b3159f23cc8224ab9891e24f621888f3038d13f67ba84bf1e29066e1168229002602aa05cc19b0172095c11682270d7a24b449e40b98336154427c84fd08ce08b4114845108b6020c05780ab0002004c05c86bd11922b3c17b91090dfa522a05cc22d0452062407c85a70dce1b842a884f9015600442ef80090002066c36c822b15723e5405c8f1912223e640ba8fcf0c1217b45e84ab98aa2066c03b80791572159482388f3216d2ae603c80770aa213e4114822d015600240098001015e13f423386d908ae1144375845b0afa1c6c55c82730556229c479948905ed2ae637586d90aa215f438d84f9045208b405784fd08ce116c2248327056e0d6c1ae86fb0fce3d620cdc55109f213f422b845108b611245728ceb03363e8c03b8079207623cc847419b8aa213e427e8ceb0aca03e40cd8257932223cc361419b88b6112419485a70dce115c11682290dc2062405780ab05920004009801100120a842ef8ae703363e547ee8f1d04f63b2ca0994ae833708b4115819b1f4241ac79383090b7a))) (q (ReplayFast.packedGroup 6 0x4761138229035e05dc82a80db015e08b437586e10a8214ec231801501520b243858759106a523418582c710921eac41b8cff060241643b6905113021efc4c5879681b7089c11481af02ee213c3ad8505023a415482c850912a20b243ad82c70602151c23386d90dd6036c81d83170afa1c6c37d86ff20a21efc3cc89690ed5036e375845b0a121d6c16383010a8e254422b84510dc2112412983290d7a036c823819505c6067425b83990b9e40f40d0c7dd20b90676494837706ad065612982c908ce08b4114845108b640dc17f81890502411479284310a2104763ad85050a12254416482c7109e119c1138229035e05dc3d685650632411c81d86fb0e1a1c2c37f9037208a414413e942a811f05dc1138229035e04740ce81ef0376207c0d08195011e213c3d782c6811f119c0ca881f20aa08b411490410dbe023c0f8c2c9059a0b3c81b8f5f039b004c054408f8dce115c40e8467011e51543d485ee811f414422b822d044e114422d903705ee2a74658871f0e42329464881cd05463d7c38c808f1c4a38dc82241a1837607bc0ce8227045206bc0bb90550dd6068482080af03e641643df905103e233fa0f9c227045206bc0bb81ef0376068482080af103e07cc16482c4815f412482a822d045214245fa850b015e377c61b904483e7089c11481af02ee07bc0ce81bb0342410482a881f0dc220dc11686eb03e6377c81b82c706021eac18c876d1c4a40ec4c0853b27e6288ca788cff20a107ce82e881f0dc211443738457044e1bac22d85411446329c67f82ff20a22074711945519da411c38c871f0e421fec3fe82b9207507c669c8a22839b1b9c11682290dd60624283856509cd06ee670819503dd06e60bb8227045206bc0fa883483430204824419d823a089c11481af02ee06e40f7819d039a33d43d781f3106e06ec419419d83de06e408e8177044e08a40d7822b03e21d440d081f716c228a467a8d070f5206720fbc2270dd6116ca6687a3144a1b7a0f8c1ef037204740bb8227045206bc36c822d0dd6116c3eb8cf503e620dc4198757221607c42bd41f3a0aa4164113822d0dd6116c3eb8ab1109208a43ca898912fe1d9c3b48509011e0b240578f5e83df089c11481af106a06ee3ab8759048506e608e8177044e08a40d786eb08b611242a381b903de06ec41a87d720b21d646848793197a22e419341ef8a8e08b411386eb08b607bc3eb94cd039a03947ce822d044e07cc06089d50dbd07ce50d86de83df151c11682271562341c40f81f3197a03940f741f3844e341c1168ab11452340c1158b6110924154114830103e641643d5819d833a1f94662813f02323f5a0f9c547045a08a43cb898912fe1d9c3b48509011e13d416484ff015e47c20dcc54702ee089c11481af106e068482c88330eae1d640f99048823b089c11486eb08b6280c08e81b917fd04761138229035e05dc08e883303eb1d5c3ac8203209107ce2a788b91f3907c601580de823b089c11481af02ee415408e90590f7e41441168a7b0b220cfc501822b16562ff45f98f0d043a33fc60284070d2a07c45f787e10fd230045fc86250ff226820f8c3db072e243208ec229045a089c53d8177035e068460181bb023a1eac3d48bed01ca2fdc0f7c0c11f3904763a88229044e280c1158b2b033a1f945f78bf9027e04747eb41a1906e33820cec7e728c105de0ce81a102ed06fe375845b0f461f5a0cec177044e08a40ce819717e506f64d6881683771d4441a419d833a05da0cac6d90892215a0bbc19514721bac22d81771cd606e63eb86df29990666351870e82ef08ac0ca8bb5076639b4312839f09de28e41148c4d045a2bdc1138cdd08ae0874228845b067e16440fa8333033205dc1f283e9037206f470c8d952a621f9c01980351a8608f46f682ab05ee1c54a464199947208ac5da822d15ee089c66e8229082607cc0f7840f081606644368ddd1c4e33fc01980351a62350a0bbc1f10b220cfc48b8441037606fc02c956d01de07b40bb41f1867e07c20fac33f0c4a0e7c1f683dd03e307dc0fa81f108820164ab68cc287bb0fb433c8591067e18941cf89170d9e07cc0f7840101de06dc25c43b389de065451c822b176a08a41168af7044e33744d783dd07360e5c6a18e190e6e0ecc73581990b221a8c1158bb5045231341138cdd043a1f8c3f08e69066619cc30f8e9e89df065451c822719ba08a4375845b10c2216c42e8e6b03320ccc40f87d7299a1e7c47a43dd832a0f744d784ef04562ed41148c4d045a2bdc1138cdd043a1104a63956d1fda23c46a180351112217c73448f1832a0f744d784ef045a2bdc39b88f10b2239aa1eeca39044e3374114841307b926be1148195189a089c66e83e507da38643f0833291e308ac5da8229189a089c66e821d0882531cab68fed10be39a4339861f0236245c0f8817690bf1f7c1998679107913be1168af706760cfc6a187371cd50f760cc83b38dce1b6422b844915fe2072185c75910650736375845b0f4a1f5a0cac195039909963ab86fa839b321c22b822d044e0874114845b04562ff4548840519ca321413287e10fbe30e409f8c7307b60e5c08e861f1e16073460a873719020cfc788888b291e05ec1b18033006e08bc52b8c58839b00d419d81cd02f50996228822919ca32141138bfd080a08b45488a11190e) (q (ReplayFast.packedGroup 6 0x2a624d0c5eb09312636946807d2541108e2118216931311d4aa68984930f12f4a13941912de08dc48187630e5126162f5849693030e0c13b497f8306061c31b806692d302a4056868b03c9259616e82c4928b14e40784929810201fc920491f8a4603c42ac8502922f158c29140b181523acc058490f89860a0c065490d845208b4054490584f208e224ec21f093923fe4bb88ce91e3107402648c383b602c245fc07d24bd22f60d388748a5b105403645238a4614b245ac4bf092d21b6377886c90eb0fcc0f2486d8bee34142da485f882e09da424c02304e908563558214903f4914925854b24851f961d281868fc302ac1fd80ac8fbf08ac114813a8f8317dc26c83c28f5f074c03642f385e60bb403647ad948a01b23d5c5650a0e260c28147a3871a0d623ccc02f09b217ec25947978cf61a0c282476f897a125a3b4c01102811d9e49284968e9317e42da473f87a60d6a39bc6f30bdd1c7e32e84d389a61dbc283470f8cf603c236bc02509b612ca367c3d106b51a5e13e84bd01950c2e25f827b01950b96172830a8a5b14b407846959366141a337c62d0959127642d849c839b187c0e641c990c2072205cc225017119b620a8da488b31c4c22c41bb801a06ea07cc0f9073d190e00a88fe8c7b1c5c66f46258e1a1f02292c4cd0a49114e4c68ad8866b023c22940dd87da037218cc71106310a0619f828083ef0cd40fb46178746363a2f7c0092869162e004890e8af7217443a40db8b22036a28ec029166907f638681fc854f1c2c00c85dd29750a961538455054911fe3a4847e89df0e9436b449f8e92127a273c7031649134e3ab84d2897319e4321446f8eb61412100c7090401110620f8afa88530fec5734407805e10a2202c71b16450f963598d6e87bb1c4c6cf43db884e34621e1c71b29d90ece1d7851c873f1d6c16340a18d0e02821cbc4c308e90d5e2cc811086671194a4f43198f9a1cfa185c75907850b8e2a9830914a10b061dd831a8503164407d80d701b509862f9849684070d04190420180260bc412641f78f221f220fac343083a098419041f38dea1bbc28f84890b2a140a0f8cfff132d07be3d48856839b046c0bd85c3128a22aa0e5c66d107107262c889b91c0506fe3a4948683731c44760408f924e023a0cdc7491b2105de2b585ee823b116c22483210e320c9a06dc33f0f8d02e619f8591138902be3a6852f0a09023e11480db045a023c1648227035e05dc82a80af20820b340e69036811f036c057845108b6047417b808f0a12066a047c0b9045208b40478af5161607bc54441198dd61b8423384630a75023e08e80af08a2116c17b8227045206bc04781b904861b6422487570a0e215c3ab80b9045a27943d49454811f0474057845108b60bdc05c8227045206bc0bb808f045a08a4542822b14ca23047eb811906e22b8a047c08f01b6020c05c8177045208b41158405037e072452c41bf811e1a5c08e80db015e114422d82f7010602e40bb8227045206bc11681f120921d5c0c488350a0e41140df81f30cde0f7c0e5864712ba22d20f9d04908ce101434b822d045207cc54981f50c8e259448483b683eb415411682290cda19a454b876d151a26143ef8cff11a62a54237905083e302bc228845b023a0bdc05c8177044e08a40d78457045a1bac370844909e614ec0f781f303e219a431e8a8d0b9e40f20f9c22d04520f6c1b88a8283e307bc04784050d2e05dc483808f080a05dc2d381f1118624141db41f1817205dc114808f0dce1b641168201028a05243048a8e83df023c20280db010605dc0e4c66f07be185a08ec0db010602e40bb8229011e1b9c36c822d0456297c5668ad714fe101434b866f07be072c45a951112ba080432281450292169c3048ad481b702e40bb8227045206bc057904120aa08b422886eb0dc2116c7af82fb059e036c2a08bf515a1036e1138229035e05dc05c80af08b6114417d905520823d7c167822d159a2b5c53f83df0cde023c34b822b14be13cc3ab864712ca22fc0e4811902362b2c8158ad2817305dc1138229035e02e406d90490a121bb206dc50920aa08b411484f30a162fd460d90448173089c11481af02ee41540579041045a07c41138229035e02bc1218227045206bc0bb9055015e4104047822d08a2116c06d82fb0106062482280b91e4a07bc34b819d09e602d435e9047161a247c4bb876d0ed60474077840112c907be0bb8227045206bc05c8f2520aa08b4057845b08a2036c17d8189208a020c82086e70dd601e47ce86bd208e10c42748b0d18b2247c4bb876d0ed619e445e83df1cbd02e61138229035e05dc057904108b6114406d82fb05ee02e4052819d037708a411681890dce1bac11586bd003e243c031829b09cd036e1138229035e05dc057904101b608b41138229010606240548009032a162c0cec0791f39065682286e70dd610c408fc4e9011104763368646817305dc1138229035e02bc82080b901b701cc7af40b9845a08a4228845b017102be05782c90eb20b12057c227045206bc0bb80db209208b405790371bbe01d47af40af861608bc08e8227045206bc0bb905501b64124057822d045620dc3b68759106a26144c388d31afe0654822940508e608dc11d85bb096e09e41af806b027e3c947eb8039023e2a220cac7590db230dc7128bc10581) (ReplayFast.packedGroup 6 0x6be1b9812082cb0d542db8137036105461fb86c082431d8c1af8fe50446088410f83770242225c4508733035e16d42db85e1076a19340a88863201e059459541af9fca0ddc3b1835f0242225c450873310263db40d7865f00ea42ea409c4690446087c409486388d2088c10f83f70d82204e2f7814f201d06be3998fe50ec60d7c090889711420d542348223043e0ddc2dc85e102a2403c2f78165035e1ff61fb8c068e6711a4399476388d23824399d03f00e201dc7b685511f4d187602180068b1317342db439584460884112821f1656013c53d433988d250d20aec15d000d0b5e1d28e788277002c1108225043e069c0d480070276010c53d408b84fa12f4a0e88630ec6125466a8589124a24bca13896f288208e4395825d04b60f8c1ca861d01160b5c4d587fd10250b5e19c88ed13320b5c182873291872434078852311851d8ea0e876310c514b61d0852c9a171bdc0028d0a9d3b0c1412d4e6f86223a72478c3a11b0a23c4a3149658eb20f4c17289651cde518a74fc8430e96249c41786a90cf619926ccc021001605f46cc4e318dfe174c2db85b50d4a38c43064e9b915a09fca7a8c829d0b04ec0a0868703cd134617784d09cf71c4c37d4e798c5a437273bc35f0249043e087829d09c601aa737c41d00d9092e1b8824a9cdb04c40b6430d8eee4012125c70d04950a2e186828a964b2c940d542ff8696026c17f4369883e0d7216dc36906b50a2e14582da9783037c5e080e29cd700a41374e5f8b4a1f625f8c68d03cd240648089ce85b70b6c72f86f50de22fc2734c02d071a09ba733c12903c939961e882be9cc70d4c0884e5f85b60c341614e5580020dc41ac89a98c4a0d6a020c87f04f626a40204e4f8b6a0004385848c9c9b10741a3806c9c7f1fd43f68635075a2072230c0ab0b32033c230412582ea0492269c6f509a538d633d86270d4a03c2719d4930e81123624694ba9c633a943f94e27927a53ac2834e21874226ce1d387ee891b12344d985b69c3f14a42444e1d8fba484a70dc7dd23ed386638988f482670dd4a9d40d981b206ca051c0a3026630726cdc4bf1b35017e38b805e839b19cc0e641c9844a072205cc8610171116601784589c2b119c132428d80460a3238fc7570e3d190e38e864281bb217406e4e1188d25232494c07b125136163ac8d8483ef16140fb43198dfa0c622c5c01f0b151e6638987988daf1c4c36b4911805a2442705c0090202007c033413d845608a409e8fe08cdf18dc337426389b2098a6f9c1cf035537ae23380069bd301f403b92609bcf1194a0d47db86a21f6a464c74b0e0a0cca229c0311192114a6eec6d30cc93746421882c9b9b32341cb4dcb84fa362a6e4c56529f52fc61258bf10499212638a82971091371623294aa85370a6c006824e9a73159c0158d389b87119cab04d9d8ace36726e0c843293936fe3ee92d8894b1d642524dbb8efe1e7c4164db981024c52620c75718812b8e3ab8ae2920b0d7c4824a37897a09f415c47c38b1a132451b87c29b6b1d0c1a887d69b63210c3bf4daf8e9e0b9c1e082c49b5b01f499d4123831e048a407c843124e20bc407844710e536963e687409b3f109c42b4d8f8fea1fbc3cb8d8e80bf017c3e68cc299c3210c67089269b2b210c3fa4d9182ea054a6c7c6310bbd362ea9482369adf01dc9314d4992d61fca6a1c07d266d34fe42b882c8ed71dac11b4d3989621a54a724d3183ce04fa696c80d1d09349e3ab85069a4b01d48f6428d91c60a3268cc0812625340e040807b24a533fe040930e99eb1f749b4487ba8be081443d89ce8d2b1af42b3869519d503b617080ec961f130c13f8397161e2a62676c759058d339603b8fbc990b01fc6424b298eb223d247dc07d269d0a36594943f051a23ec13a824f068210746d3806c99c320b466fc41b10ad33763448544894b1294170890c998b020403d925e998715c418f863c88a70c5c2294cbd8fea1fb4658c3ad0dd1245e3ab89168f571d4c3d54c9180fa4bea643c077247125162998944990b01f49d74c8389862a62453c8a71dd9320607883c50b9a16ca636c0870a0d15be2b7855f01e1316603f8c4d81024c42620c6630a0930e63ee933a986f1f749824c2f8fba4bf2568c07323e125ee4bd8ad08a373614a3182c90602146a610c7dd2629247e3ee924c8fcf1f9c4174917922e1964327891e98371f749574ad58fba4aaa02fc571063e333402f8ad501c5017e2b8831f199a038c02f84b0922f141c48b8504982b10741904c0384fe096a600c081260d2ff6040930c82430884111812097eb12f44c24bf38dfe4ca25f7c7050e164d625e0c6b5042d2ed69db87012739146e13e851b29e12cd60f083f3164b0fec1624b23869a5332459c8b313812c2e1438afb8fee267a57bc51512052bd698786fd26212b9e03e93b695c7198c2834acd897e2b3256cc5c70b651eee2b58ab9063a141c41487ba95af0ddc4014ad5869e2a42569c10101512b4613e8eec959b505c5864acb897a469a548c27304ee0e8c1554a8989860a0c71b48ff80ca018c25b82791c6d1dae47f876a89bf175c26f88c4950b0a0c2608987124a2612541c4bf131316f44c44a5792fe018a51cc07d273928a61a2806c944b1efc16688ba942316f44e2c283137305d42618397161e01024d7c7bf059a1daa4d6c4c10506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b41d183a703e20aec4e883a10042224c03186c101420b5634687f0857703443a386dd0daa1b046cc821a83e30d0420f82230442089452c80d10e8e1a4c36a82bb0042086a0dec1210e9e03b416082230442087411281f105ce0ba416f852d05aa06f452c42d583462cd4169d3ef001605020dec0ed083e04840f882df043a0b9c03683a3074e0b04111822113d22d1459682d308820c3c00f80d3000e08841118b3b167e1b3436484390066014c59b87250922132448581bc85a70f4409042bb8442088c5a28b2d166e1c944b18c0706ae2cfc0b98b3b095e2c920f8c1210e9e1d74076841f058210f421c84350446088410e8033058607c416980d105fe27a4597830f1b5e14b40368b33074e0e8c5a28b2d04620b5447588df05121c9415d8b36861f107ca41821900421b547c8800685ff034420f81a307e603d4a418219074e0e8c01083870da21b5457983290a260c646a9800685a71d7416086c5087a10e421a822304420874112803314b2297c0d183f301ea14b41d383a314c629d452e823105aa23ac47688df137a0a244b9872114ee29cc34687730a2602b40f341f1844608841128345061e274452c81a32906086444986d110e903b616081210446089410f8a5b05a603b43a783610eba088c1608221043e2cac1f9822514b627ac10e80f50a5a0e9c1d18b5116c62d2c1958b4d05fe088c10f8b6316a21d7436486c5087207c45b289732a36205a0f8c75d0446087c36686c9087a10e43ba81f116c10cae111821f044a296c4f5843d087210d4019823105aa23ac46f828905ff1c945aa82bb80a61d82076c2230582088410f8b2b05a60fcc1128a5b0242087415d868d104e0f5c5af81e703ca043404e809b01da12ec07a852d08de2d341d18b51169608c481a90750c7e41ea15dc2230582088410f8b2b05a60fcc0908b6506560aec5ab868b07a2079a15dc2c105a6087c111822116560fcc1128a5b043a0aec5a6834b05fe14b400686248577142416082d3043e088c5b2832b0576088459583f3044a296c4f58121043a0b243b282c31f160d1406a80f50a5a2bac1d18b51224e2d2c47b850d04621c345f7432b8446088410f8b2b07e6089452d821d012a043404e809b01ea14b45ab8b4d07462d441248765169608c484142bb8582087c1118b6504422cac1f9822514b627ac090821d0de21d6c15d8b4d06562d5c3b2912711ee043407a852d136523de7c5850d21de003c2448761808e001a195c59f013a1a2c2a042d3844a0b0410f822314b60874090822116560b4c36686c9087a10e4195875d0e9e0b1418d83a707462d8c5a587610eea2d8439081f183e21f2a3b0c3a7074234f2195c223043e0b0410e812104422cac1128a5b05a61d64162831b07f60bfc1d083a3001a54ea14cc2c7057e1bc43a7834b07f60bfc03683a105310b0609082c105a7107420a8cec85830874090832b05820e941108225043e0b4c37c8a0313aa0c6c07a836186961d8218dc2c7058a0d141fd806c85a7048418d821d06560b0400581170d921b1421e8439086a0884112821f000e012c0248043153629ec552812902560d6c5508aab07e60d8447b88f911da255c2e1846d154e25c43458a9d03ce08c404182d28637087419582c100160884112821f0636001c0218a7b07a21eb6094835a863708741d286f916110b060be841f0582520c10d86ab07a20d6c09481b08583107c0be83a5003e2aa43d682c101c61ad4584821685830c6c160836b06b52aa6005940886570e9410e832b083e13bc0ac86d30436085c58486f915520154a034b0987a251741ad804d05892aa637a851d071d1eb606881070f590cae1d28221043e0cac319818700422aa44318b0919ab280c0034c078b4a398a592c491220d2c263438b09021a026c00380f50df20b12584c1e30d820fcc00386f916492aa6112821f001e00340048055009e0e5454d80a116121a1c54e8ab50a2620440a883f31b5e2a844a8853f04622a9c3b2908286570ed4112821f0656015c0278aad154a089410f8aab072a003c4d586810b6e26a24d5c0090a2605441fd83f307fa238416249a9844a087c3458681154e2abc4b2c46d0b52438a470c6f10fe9225e1da81e30d0216ca409d107204a17ac897432b876a204c19586f30dfe089410f80070b6a0084025804900860ecc5558aa515662a6c3928ff921d216f4897432b8442089410f89a906560fdc1fe87f48657225c19589ab0d821a343fa432b8442089410f89a9074a08741958aa900da107407a88e112c92aa616e810d0159259644b8d23044a087c3f987f507661a3401081e5000e21ac17f89d4912f08741d283551356259444b49ab8442089410f89a994f6280c30e48e185c20afa44bc1e11b4206ca195c813112e26a41da86cd0d9210f421c8221044a087c01980250042007c024804307662a6c5568a7b154a2acc2148725153a205c4d588e1126a0a24264823109222a845548355065526a61108225043e26a40038a03013a27524d4cdeb0442087c29f874f10c6167c29e868b0d12280ca0387471cc61e02431c225043e218a44bc225043e0174025886393aa001a409c4630e164034a5d476386e226a20d7c3fb00da0d240d74121824204ec861473386960d3c12441af8696018a09dc7dd21a90486399812108d206bc1ad813b0975) (q (ReplayFast.packedGroup 6 0x41c1fd81e11ec20bd2030c0d3003e088c112821f059201841fb81dd13d6296c08094a503c107761fb81291cce078434584c480c3034c00f80610012040443141db87fa1fc2030c0d3003e025c16a80611022078c09588630212017419a8deb03b5018616a80d3003e025c343868b06c2077419a806086c31a2c34382d501a6007c04b8225043e0ed444b833513aa2aac5568007001e015c4d48aa4866b0b2410f804f00b60174124848706360cd41b0846d1446001a1b0ca27000d0cd6510800685ab034c00f80970446089410f8a5b16a2041c19a8b53055e2d3c20e80d506c20b54343868b16b60d8c5ab42d581a6087c11189eb003e0b521b1c21f04460ff45b289eb0eca0f9c4da89bd12ba250c16a8509043e088c5ac86cd0d8a1afc0ee86810a022d7c27a8ff30c8216f428b4361843a079c03686870d1a0e9c3f8433587e60282195ccd7055e32da18dcf73059641a2169ccdb055e32ea109ccb9055e33620efc2cd059e3d8a030c6c90d8a10e421a8225043e07840f38117025204ac345868d15422aac5538ab50eca0f9c4dd948f12a60d8c2e1823108da2a6c0308aa483b71a2c0f1853d0256084a090c3f706b5034e069812103b6016c02781df025209240218097043e0aec18d8a1705a6287218dc12103b6010c187c04f000d077e09081db009e010c069809703be0ac410f82bb9432001a0efc1db05760434090804f00860b9c1fb81db05760484021804f021a077c173c3a5043a087c036841d1436001a0efc12103b6013c15d809d00ba010c1fe81df074a0b9c31981870e6e001c24484690bbd0b9e3f883b30e6e1fd215dc1e103c6113c36e811083b7034c09083a5012e0ab4112821f153a0aec0ed81e103c6110c22783f30d022a8c1578a9f066a0c9a0edc2bb044a087c0698a9d02420e9404b82ad001604a409582e703ea2a7c1578aa307e603d40f381db0d162a9a173c21f044a2a841738a9c8577089410f80d3153a2754090809700120aec0948aa1000e0124173ca9b04920b4e118807d20690aee112821f05762a9c345800901a62a744ea8097055a25a443a8443089e2a8c1578a9f0583360419042bb8012034c28480ac850b08c483d41db844a087c555850900c20a44552848708da3eb41819092837b1e142d4913281a704841d28225043e0fec06989d5037a002414282bb0db6076ca1a81868577399c1ad428582420fec0698225043e06f400489d5074a10546c09435071d07c685483031f8906f63628439086a089410f81e103ce045c094868d15422ad4593883c8243088c112821f14b60484069c3fb0136034c36e81e68243089410f822314b6025c15686cd087a10e421786bf043a00cc5a6812116a60abc5a781f5083a0d14193832116961e2c129838300da0ff41fb8b6516a208c414288df1392265c426867516ce1e945b04121843e088c5a6822514b627ac04b82ad082a0fcc1aa8b510142025408680071b0201141908b4b04922d3c076c2311f3e0c0c83040d381361d1a050c2d303c1025e16081210446088411280ed037a2964069809701a2216204bc0d30442088c11282c1037a29644f480a101da107c0908963167e0b9c10d80210bde001c007800d00a62cdc04b82bb0b3e166459c8aeb167612bc0f840978442088c1128a5903520f0404b830f0b32035431089a705850c3e1108223166e2cfc59d884f095e124429f8f79221a43f42878b3885cf1aac1eb81b0857704443a38345057d034e1108223044a0b040de8a5913d203b406982998202043418740d381da11041108223044a0b040de8a5913d2028420f812101a6520c6118219180e0c3c0108b490d6a2d0c1a58345000e2cec3c68b2f0f6e00348a08f8f05a2421a069c22104462cfc1128a5913d2007c06880d31196501c3108b3b001e014c29f8b37095e2ce40f8c4911ef2443428790fc837b03b420f8121043a06f40f8831b05ce002c15d81e101a20fcc14c42e783e206f4076841f0582048410e831b05ce0fcc0f081e71d0a1b44296810704310c6e07681f1088206f420f82c104460404086809d04320c3c35586b508ce11a44fc89fd13fe27ec27a85ad223907c60de80ed083e0b04090821d03460a64068834503e20b9c04d82c50df21d546c0832885cf107c14c834501a2044434986d50436008400380690df20e8c18d41f181da06f410e8121083e068c14c80d112c60d140d2800f0016002408886dd0dc616e42ef89aa837b04840de886b024207c400580091022078459a86870d1a0fdc47041f18582088c112812101da274420f81bd03e2001a16ac811000d0aee10c86d1102107c6010801f10d6520a0dec0ed083e0b040908223043a08941fd81f100120b7415d806d0042007c1d381bd14e907c605080ed083e0b04090821d03e20aec00f80210446089420f821d290606f453a83a70eb22c2215dc063074606ba0f8c3fb001a002c5dc885903c106f620f8435085e1afc111822512c6520c1ed8a6f031a068c53c8a650ffe0ee417f884a814303b420f82c1024210d421786bf04460874112874f037a348c16382c506820b9c03683a707420e8c0f882bb14ca028416a800b00c6008c00f8e8506520f6c0c6878b14f20ee442682ff9212273a16ac6c10d0e0b52050c2c104460894076841f024206f4691874f058e0b141738341043a) (ReplayFast.packedGroup 6 0x63453b81bd1079026e0698061008a026c050835a83af01a45bd8b81171a07745c541d183a2075c1a281a38686018a050c1a30141075e0eb800683d3298452f82af14c9073e37786f50efd04ae22a82f5001a185a069c061008a034c0d1835b025207a427740ed88ce1be437984630f021e1c345859d0a79034e022841f02b2018410b86d103c604a40f3809b87e60d6a034c1df21060b2c7c54061808a107c10e8069074a05640308101021a1ebca414061808a01a40ac83a500c2002420f8097043a089404d82170436068c0e981cf0aa2277c036897f06920d0c4ec82af13b5026e022806902b20e94004841f043a089436986ab0d6a1ac43f281cf025204ac0ec94830b6601b42a894230de627846c389e313ca27741a082510b52275c14289d880d301840048223044a026c08080688137011420f821d01a6026c086809d01da01b40e983fd2906086439b86ab0d6a140414c82230df227e44ff89ef140227ec3c3876509ea449a076c097055a0114069810d01da026c4b180610012107c11183a1074609240e8800720a611944fe89ef13da27cc0eb8231064241bc83d83870bd639d496441d793de0abc4f841d193ea001a076c41f034603d41c2948281a701840048223044a01a64e8800680c3011420f80230042018422a838e80c30114010841f003e520c0e7821b0da61f940e981a3031a1ad4355896307b6008c04b82ad0d8a10bc35f8223044a3054a6983a1074601845388a6b14ca29e45308793055e213452f89c7014e257c53484f50c8d018601280090446026c04e804704921404069806117222e4c5cb8b9900d22e3a069c22317122e0c5c38b8116fe01a627a849121f9018611182af175e2db45cf8bb3176208c415d4045812e0ab4111821d044a087c03080d314b601a400481d3013604040868b4d03a2008c60a8b4f055e2d4c2968045043e088c5a88b4d1696092407641d18446034c10f8069001227ac0034069844a087c11180d314b627ac04b82ad03a208bc0068213169a0fec348875d00d2088c10f80d303a200341128a5b13d6075a109c1d1001a089410f822301a6296c4f581d7059207440068097055a185c112821f0446034c52d821d04920fdc0f88b4f055e51e20e8c06103a20fdc5d041d7808a001a0e8c09700c2034c10f8223055a07441098b4d03ae077c1128a5b13d6087416a80f50a5a093a16ac09700c2034c10f8223055a07441098b4d03ae077c1128a5b13d608745a982af169e07c41d0824f87462d445a5823100d301a43b08b5480d3087c1118b4b044a296c01984b703b601a45b0801f180d084e1fd82f483af087c111822514b601445a5805316aa002c0078001043a00cc0ef831b0426075c1f983f716a606cc5a882af04622d3c7ed81db01aa2d845ac85a5049e2d6c71a8b5d095e0aee248906e849f089410f822314b611b42de8b5720f6197c09042138446087c1128a5b00a62d540058513183a084a0e8c225043e088c0698a5b012e113c1a58345069e0d4c5a68b4f16962d840ef82af16a60744007800b00a6144c18d8c1d16aa084e3438b5708da2d6a0e8c225043e088c0698a5b13d600cc003804716aa0d540ed823116a1034e11280d3043e07444ea817d00160e9410984151b020e3a109c7ad01a5076e21e84390e4621dc57d828883a3034c095812900c207440e7809703b6010c0058097066a001c2338463024107c620e8a2883b7010c15682d48243167c29e40d381a63a84090805b009e010c0698097055a076c0f882bb04261ccc124824f0e1233ba15dc21f0d0e0aea109c1db02420174027804301a6018404b82ad1236087c10982bb8d820fec15d4213876a1a2c34081d70b66084c169c34b05e9084e10f8cab194a329c6568965195107c60ed812101a60e940308097043a087c1fb81e9183a061c1c58355071a01b46d1834b068a0d4c6598ca7194632bc3c281dd8ebe07c20edc12100ba016c02780d3074a025c16481dd07ee05440f48c1d0d0e061c46281db0e1a09320edc21d043e0c6c1c5835500da0d140ed41dd80c22e84090804301a6025c3608c1d0d0e0cd20edc32b042611b416941bd892626d2090c0d3076a0e94112821f03b62a7c0de83f3024106f620e821f044a2ab410e86c1183a3684726806d0d0e1a345538aaf15620d0455585b3156a1d7c0de41db83b6034c1da8097044a087c17381dd154a015c43141dd8d821a1c60e84b7118a0772173c3fb07e62a741578aa283bb087c1128aad0d8236843438aab0b6626a20edc0d3074a00841d981870db618cc0f481db0d81034e1da83a500c2025c10e8225043e074c06981dd05ce008c01280210096012402183b3030e2a9454d8aad156618cc39285b5102605cc7268a9f055e2a8c187c415071d0b9e004886300c20e9406981dd03a6025c10e821f021a03d4036841d2a92287c1578a1a83bb0024112821f153a286430e40d380120ed41d28225043e029c04d8aa713aa2ab42f781870c6e18cc55284870b6a2aac236901521c617b487b4061844a087c069801f00c2077418780090202037c54e830106820fec173430f812e0ab4069801f00c2077416a8225043e07841fd8a9d14320c3a16ac21f001604a415d886307f60d2c04d805b0d220bd4384824e83bb0184069801f012e0ab41118225043e27ac52d8b4d0136))) (q (ReplayFast.packedGroup 6 0x22e413641f5810240420f4c6e10dd611ac279853d0a760ba421586e10dd611ac279853d0a760ba417882c90a1208b411381e9085a0384015821d0ced07a628486eb0dc211ac279853b0a7a0bc417480a504260b242b8808120ca07a40fa421d810207d2109c4f30db208b411386eb08b61124191842b01be0394015857483eb115c228845b08923cbc84781c70a2107a616481e9003e10aa09bc2c920ee42f409b81e9003e08fa0f4c22d045623fa09bd077026e0ccc79c846b0dce1bac27490ff097e38dc13c8283196a448a09bcf3920ee115c22d82a1213a144425b84c3097e448c09b90fe83bf175c2ed80f083bb1c0c14d41db86ca0d620ebc26706b107461b8870d0fe506f620c8368835f016c0c341378e261d02095c66b0c6605b206ac5b90b6e189c356860c81a71a942db40d1903a1ba431885b4814309d41a1827681370a441889420812f00c4189827306a218f2034c85710e61abc2dc406187560d6202dc62d0c6616d202bc62927cd015611e82410fe9014e313868501e1011e10b8219004e05ba022c02102d1010e02383a500a6107c0ac838f044a088402280470086014c02d8159003e001c005805500ae013c1da84ef076629f45438a8f078618cc54a85b50e4a204c37f894080b7007c37b89d300b60344139405d89221322029c0450086007c1ca809a8087011c02280970d9a10f41108225043e00cc030804314f62e5402d8c0717d22ffc391805317ee0d5c06a834b17da2fac02e88df132e37543e58307059e3d4a02ec43d08720a1c144830305963d4a029c723044a087c1108a7b055a1b34364843d0872014c602842100ba07dc6ea8bed0f160d14193405d88420e944ce899f12161fdc26482870922094c5fd8161071d014e39180488087011c0228221044a107c0ac821b0da613bc005804300b90126366843d085e1afc3c687c913962132021c04702b2107c10d86d309de002c4b186b500a61b541ed8061008a025c11082250092010c02d8c070222034c1a287b7014201a4505800680d3124403440a1941e001a034c2211f66444c034878d1869012625b8049008e056420f821b0da613bc00589630d6a014c0308045012e0ab436686c9087a10e4110822500662a3c54584911ef23ecc88384c912721fdc0508a7d00ce01a4144802315020b2c1018a7e81433ecc0228097055a088411281f5052e02845404049808e056420f821b0da613bc005804504420894095804900b6274c003412b808e056420f821b0da613bc005804504420894095805d80ba274c8068a8680bb010c02e8a09000d04ae4b1804702b2107c10d86b500a61b540308045012e0884112812b14fa304c607811109220d147d98069181104ae25b804702b2107ca41821b0da613bc00589630d6a014c3558061008a088410e82250e46034c6038a8f1516019c2488023036242641b9862504fa41ba069ca9314261872030c04700c2034c20f81590d6a086a069c221008a087c023822514f6010c004809b8442087c66a406180c2088410f8045008e089404d804301a62fec1da821f0442280caa240d3883e05644b1821b141e1b4caa284ee813729ec4b18a8e80c300240238045012e0ab41108225043e178402980610046012c024804314f62a1c54580a9083e12441018fb300d22a02030c5e100a6011c0228221043e01845ca8bf709223ecc03c809680d30c0418183072132444c38c942080c3011c1d2804504420874112841f02b2086ca4186d30d5613bc702954513a604341ce4053808e0e940228025095e101425b8b95083e05641c7404784460114110821f1656018420f8069012e258c59f805307b6086c36a86b50136089452c810d167627a4156804705822cc2023c053044608841128a5913d2001c6c08025008e2cdc2488fb301430c0c84c409b8442088c59d8b49044a296460381110e8e2d0c1a78345165e1e343db8f8f05960b3c84391410e120932034c097008a01841108223043e2cac4b18b3f00a627a4a1a40538442088c1128a59055a1b34364843d087200cc006800900a2014c6038b2d166e2d0c391809b165e077c03481db10ee0b2c4cf8f531f0a1fdc37e82870e82094c1818711064a2cc204dcc0716861c8c1a582f906ae1d7459d88770922267448584c880c30884111804500c22cbc1128a59043e2cac0688b310562025a030c221044608940228a590202025c1568061089a04aa030c0450442088c10f8b2b044a2964083841f043a01b41f883f506b501160698061008a107c04b86c904460874019809b07420fdc0368b0506aa02841a7834b03e2041c1a98963035e06340de81d10042011c10d83db0da21ad40a8813706de075c0ef81dd055e2ebc5b68bb117662edc391879109221f0a0eec6c904462da45c78b93172e2e6c5ce872309221e343e141d78d8a10d421786bf04462e245be8b87170a16a448341bd808a107c04d83f7043a0e8403680a106a6041c0f8834b01a6018404b8223001a002c2898c1d0da21a3410d8785071a075a0d7c2190da2079a050c0a101a601141fb8223044a025c1aa841f043a0e840368435085e1afc0d7834300c6008c010838e835f29940f48a61035e008400f821b07b6520c35a8a79031a29ac3c9884d05fe0eda050c0d300c20fdc11182250d8a10d4217800b0a260d540f0868d14ca) (q (ReplayFast.packedGroup 6 0x9b61158227004205ac2f08911280e09c47d142518dce1b64113822b0c0a09b479e41c580ee03ae15d8911091e015c4798227045640ec826846901d63c94010804502d60ddc2f082510572125c1268271208a09e44928f9d00120714a0c82e31ebe11cc82c851503364152075c2bb00ae23cc8268469044e08ac07585e102da05ac2da8377004e16ec7ce82b511b64fe446984950a8e15348248aeb0a1211c42e79044856b244402b88f3207622b412e9433056903ae075805711e6244481d824d1f3a125c49794410576413423482b9115a0b8c15ac27b20a2416481b8755212103ae02b88f3122240ec1268f9d092e2494a13887f044e08ac1bb835902d20d7c00082b51ebe03ac01f827904f624c481b424d844e08ac013843304990aee247891100ae23cc37386d9045a089c114822b0b4e1814438816b06ee009c01082bb20763c9482e85e9057209ec81b82c19bbe264215dc22b044e1b9c24786d90b4e18140b58027058201dc15d42c18456089c37386d90b4e21c41bb891100ae125c497944128c61f74180825f215d0ad602b88f3045a08a46ef890d206e08ce16482328483503412f423f845a08a400480aa833f015c36c822d044e1bac11885e3063a15d209ec71128c1015e12780870db2115c375845b08ce0b044888057000200bc01087570a0a141c2be813d055224c404382270452015c0d6875705820004282823f121a264209ec13d0482066c0cf8536848304f439a42139a5235840648ca080af021c0478227045605a41aa816b1222119c37386d9000e1d5c28285070482159430285b70976120437384570dd61b8436f881d00ae0a1410980890106151400e88431e250906043844908a2089c11481ad0eae14142838467000e08ac0b582c10db2115c37586e108b615f442b84070936129c41686fb0ef2120c2a28083001223d40448241218a01f481e424185aa0ad412042d5856a42ca160c22d044e116c22480270bc603842b5891106450aee7e785e91f690ad63ee80791f9d08ce13d8232849b009c11682270bc6093407042af9df614f214dc6e70dd6123c14d40a5845a08a448680a501550a6e27484b4849308b41158248812308b4114809118a22be40468d968533089c11481ac85131c54760428588ae08b422d822b0042246213ac82b11e909c6116822b00c6019413c84b705710946116822b001e018c03284e104a109b6010816a84d71b6411382290dc2023c0d5866484d3021c0d6426784ce38a40a48cc684cf052c0a38ce284af3d3c3ee8f3c8427095c10990da84cb0a3c38a827084af084c87584c11e61094622b822d08b608ac13c82a909ee0ae2127c227045253f4121424d86025242124c02100c9091e232946a848343242618f2e847f114422d94d505ed08c611682270f3902ee04380ba843b1bac37094e70a7502ee05d81ef87a6023a0f4cacd213506ee79a8f2b1e963c8437386d908ae11241c7860d10ae3d3c1be85f314a222c43c78e5282cf01c47bd413d8db21bac38987110af904de3f58fbc817711ac36c84510dd61b8422d8449014a0bec29e87710ef61df405d84f91c2a07bc41640bb8176114422d80a505f61df43bd87710dc21bac235853d05ea37ac2838245118211ac32e8d8e823b00ec53640bb8176116c22880a505f61df43bd877108b6114417a82fb08d6047409b80010dce1b8411e87df027a177c0fe413da82a1cc43f74137800224c208ec00108b6114417a82fb08d624c400086e708ae1b8422d82a9047a09a43ef9415103a3cda05dc6e10dd611ac052853d08a2116c17a88e3017503562339406817708b4113845b08921b0c216801f01be15ac19140a588d6029409b82f104ae04643ab80bb010e230423582f104ae06ec370846b0a0e035437385df0a0e1b643758007004a15f4373845703a21b7c40e40d5a86a001c01280d4817704dc08e846b05e2095c3ab8119014a0b2428480bb027a141c2dc800706e212a41ac816701a904f623582f10cba095a05dc0bb027a021c37386d9044e1bac0ea819d80fa067209ec6e70db2089c3758fa9010e01dc0ea9040817711ac12b80bb0ad631b205dc46b04ae1af437386d9045a089c37586e108b6112419185e30176023c0ea83b11182177c0f48231047e0874182909b027a3cac541900a847f44547a59001150640b2118c45708a2116c22490b71e5e40445418fe8843b0ad447388d300fa3c94586904683d3431403e904c823b11ac09b82f104ae02946e181e9026e0bc408c80a508d6095c08e800704d60994123835883d304dc23582f104ae1d5c0f4871b006209cc120833283d304dc23582f104ae1d5c38681e8842736a47a184bf221107a6375813705e204640f49475061907a6375846b0dce238c27481190db21124a3a857d043a1bec38a885703d208c47e08f432212154c25f821284631bac23586e709d236a43df88911bc21e4c74c421d8dd61b642be846b0dce13a41168227222a3d2c7e584bf297e084c56d80c91549084e1168227111d07a637586d90afa11ac37384e91f8e3d1c8879143097e154c4484137814a07a4284845108b60bdc29787710ef61ddc09b41e988d61bac37084f30a7614f417487710ef607a4199822d044e0874002821308560c7c06f421389e61b643758212843b0ccc27986d90dd61bec38c82138aea) (ReplayFast.packedGroup 6 0x21b438741378a3e140a08fc057005612bc71a85068233027c5724085874a062a02bc08500ad021e49d8c3e80af015c116822903de062404340f9801e0352043c197010d02ee2da8664814b1c4c22f40898a4e1d343bf405780ae0216113822904d1015e02b8085010f3d7c03980892081021602b8087023207d404280bb0dce1bac0418167121a3c940ca86bd033a41043ad884f058603e438d892109e223a482840578232119c0fa8085017601c403e8077032e059c48680571f523c64321875b05363f0470c8fb480af021403880770232065c0b381f50176243405281910a5e063c03e8509026e015c22b822d044e1bac22d844904561af40dc811f0a8e15ac0e387d7125a0a841c781bb03aa05d40f4837d04f62daa0eac0851e9e0a6c88c419780fa01c40ea418f80ee01f4038811903ea021405d86e70db21bac0c7819703ab02247b741978022230a0c7c11903ea021405d8f571f2a059c48686bd1e3a0a6c7f741198232021c0c741198112090a042c0850c76089c11482310231063e0fa86e70db2089c37586e103aa14f208cc1ad208902160438137032e3dd40fa8085043a24340048f3100223fac0ba86e70db2089c11486eb045607545af8b41031e4112042c08521ca04648228231811201f48594197810a439437086eb03ea020c29e8119032d03ae2e983730fe9021637086eb03ea03ac041853d0a8a1d342d380570dce1b6411886bd21b6181c63681370bd608b411484f918f2021458e423181d601bc7d740eb8dce1b6411386eb1eea08cc07581d52089087610e824e81d703ac11842338dc203ac2d386d9044e08a417e40eb9eea089c1148087046606b40754233810e119c2d3813700ae1b9c36c822d0dd608ac35e90db0c0e17ac58e8bd70aa23cc427480371d1908c603f90de83eb07bc3ab80870a0907be044824e838b1cb440e41a18e0a37020cbc071208906467d08f270d7a0a6c83840f988b6112435e80f8826f015c09b808910dd04de02b81a1203e08b411480830312405c0c8813720361af47cc8057010e01dc0cb4191845a08a40c841678012059c11f41b9845a089c070800112190686044805703e9065e14c9002832302ac0b3c0bb121904de02b8f5b202e002414d8f20814b08b411480131bbe029208cc65f053103e62b2832881d7071482240918ba216d2047c3d306b9022604381ee80af03ac02b88f307a6023c1ae837701f20244a31808906021b92048c6d90dc2119c234866481132444044805707a60d6c6c28ded0592518c1af80eb0122116c2248007004e0ca436f8f43046a24c479340f981d60244044805707a60d741bb835b06be3614a3182c9048a0c044338f268113015c1e98089096e24440108249050a000c6c2946309fa1d12075c091011212dc488805711e63cac81d8249001203e2048c91100ae23cc048903b02ce022422d891108ae00cc08c82a100ae23cc048903b026e00dc0754137811208c4488805711e640ec113822b169606441e98b6c8233244402b88f3012240ec11682291bbe03e60388f68812303e408c80330112244402b88f30db208b4375845b089208ac203904708621304048904520a23e740dc90590afa0ca42a98309172600dc56e411981f2015c479811881f300cc0448227045604dc0b381970462068401b80f8846308b4114822b14fa00dc596419788ca244402b845708b6065a0d0c13702ce089c23280331222015c22b822d08b6063c54d819785420aa438987032919059e0448057045a089c114822b02cd04de0448057045a089c114822b026e059e01c803b14b2296c0c883d314c904de22d891108ae00cc09b82a100ae08b41148ddf02ce115c019891108b604dc1508057045a08a46ef88f30122264209bc0eb0112089c114822b006e2cb407cc18f169503ae043822d045229f40cb8ac48123089c115826c811303ac20380f9026e03ac01784650112024400341198342413207cc08900ae23cc55e40eb8466022607c803301d6015c4798089208e08c4234811f0232001a08fc0830dce1bac00a811e8463015c47990470dce1b64113822b0c0a05ac08cc02700ee3ed2044c057010623cc113822b08ca00bc0b580070112126c118811920ba01dc7e7411980ae101c47981190fba413208cc22b044e00bc0b5808308ca001c044849b0462101c08c41c580ee3eba08cc7dd19c903e607581c501f2002408c8f34838b0714119c0eb1ef6015c4798071208d071602b88f31bb62644048c227045600bc0b5840708ca015c11686eb0dc208c42f1849b094e022435e826b056e0af404886fb090614f208cc40704ad03e602b822d045202ac48682e90232001ca1a802f1e6903ae0758077044e08ac07c837702d2009c00080451e3224447d1816d0bc2125c492942706b20d7c02b822d045209c46ef890d04663e820cfc5d30b6903e648881c501d603e403b8fa281f303ac07c82bb1222071485084690066123c02b8027033e001c04380710b6e11bc6f88088838b0aec113822b049a17840b58027038a3ef404385b8849b03e415c827b049a015c479822d045207141608fa083731d540dc40f9838a123c15d82511222089c11580f91e323cac136c0271102093207cc469091e244402b8227089208ac010816b0bc209b400482711f46067c1e980f884e3015c479824d1321)))) (q (q (ReplayFast.packedGroup 6 0xac7c14627803e04045e04559924635fc48e93f307c709741bdd4e104710de62f9817509822004130433780621c6c139421b8cbe14042b185590b6e16e410d86270d0e03c218cce33103903be29f83950632166c31a84e8807f09fc26085eb130a0ae4492837b06f221fca13896f007e39c411c8729066e03bc1f189128cef210caad442381c2108c07142d58e160b5233ac27b05064a62320cbad029a2d9a2edd2810c824a221c0c80b081a0e4c0a585db12020e022edc80b0bb519b62c789148cd705240a58cca86571244195464797aa2f444058ba68c8730f4638880b18ed19062f492848c7f08941108a8c8c7b282406e8a408c67001437b841510bd18962318465066a18941b091c88c4b00e401d89d08c47214440e84550fb118862078386866b185c19a84c3097e4d7230ec331006a429a30bd19f26ae09fc9a04357a2e60d5c8b44333a29a45648a9827d097a453c19991548c1f1a6434d8d62875f18e41d7881c8c07346c20684091a5504762f7811d15f917be01c8035177917b658d8aab14da2ba42088147070d179e13d827d237d176e20685e681470fdc05145d18b4a0d4ca6687110fad16fe016838d078116ce357856c8b63240caa6876e8abf157c01584cd095d13863ab8a431c3e40e42ca84e08b5b1c146ca457d84fa12a22b7c6310fc625ac1ac456d8e96374212bc4ff04ae53921e0c3c106b104de2ac813684ef51cc4b581d08143028413b8da707710dae1b58eb088ef14541688e2b08ed15762d881a7027d021604285b4815702ac3c480ac8aaf1d4c38b84ad0856140a1b4c82706d114de2ca85a301c1126e25e849b0edd14b631485b487e753e42bc83f30d8105462f78150894b009c43c431b8ada0c6a172c279095103ce23280f285c321fc44f41e586e60d62089c4bd1fed02c61708759094a0b0c37980b1000d033627681130b3e1e0a058c86b05ca25a406683450162044c36e81e48a4b11a409e4523810201f456841db8706076a18ac207062a01b40cb8ef8862b0c5408185e28a2f16e4288c5b50a1f53944a686a70cf6341407844fd87e6069c5f8424f87de093a27bc6a70b2603c227ac4651cf513be3018563095d13863ab822b08f2196428244d388c62bb2265c31104dd110e221844f064105761e9835b09960d72025c70b0fe6118c00c82a702820d641d7800702ba012a268c5151619132e1d0839f12a224fc02644c986aa3d62099c0170265131626284bd1ff9131675d9322896b22d4aa68b0c895354a411c421b835a086c0d8449b8bc224dc23a4497897e09ec782449389860a0c782448d84fa08e2074d3f911a61254074847282cf18040b3448b897a347c57b448989860a0c4c3876682cf16e4017816689071da469844818de20d543f3447186b62194026446faa0e098c367446d868a3182216c42708590ff634d83fc86271d5c189445d872209541c0445b844619cc08d848a88b321dc01c872316150e1e35180c90f2621ea0fbc1f70192103c1c344578b0a1e440fb94530aad11461e5883508420d72226c40b0d420812225c0370726188c0bc443f80fe01c48f342fb8e2e119437d41e9882a07a206bcd7901ae0bea21bc0051b6d015e02b947282f710dc21d843f0c1e05ea224c88d2a4a222c4b6843b02f110f634f858311dd10e611086791c2612e221ac723099510ce40c80f08863051c1c98178885f1a842df421b8832086a0acc159085b1adc10b404b809651c2215c683080f166c07844058b3e04621fec80b10950fee1fd83fd16ea05345b543fd828e052469a43fb993a2d2c0a58c9487cf218472842fb8b220bea1e2c3e7078a4ea4168920a87cf4d7c8fd82cf26950f6e9d393a90f7e4eaa1e2c2cd0596486a1e1c59329810f0613b80a11b4e0d741dcc3ef082e01b21dac2d10a1e1efc3b5439d8506229c747415f82be1412135c5cf04d50e5638886fd1b490e1ea8e820486df46148bc827d22f50da62d887f486c74a3c13f929486c309f48d684bd235d0d5e13e916a866b4684565919e86574b6c97384c322fd0ca613d9166864f4b3496885e9259d0c6e2ae80f08627193c282430d86921e02183c74110390bfe01c80fe85fb1b6c40e42fb867e03f217bc71b080a253435380f0810b05ac0b8863301090bce013820702d504ae1aa812a85e30204039920285df1aac35885b885cf097ca268154852b0a4414a806c85ab173c13842c188d2117a0fcc01703f10af631386048577497c15bc7dd24c50ad69a987dd269d0aa63ab8d3884e309c42da429b87de01b202bc0570ec50a6602b8e54850b015c685427180ae12320f8c05703e1077e02b81de80a7015c029426d80ae389a135c0571c9d09a602b84d284c7015c478425780ae38d2128c05709a1093e02b852c8257015c095424d80ae098a124c0571289091602b8c808487015c2b7423f80ae245a11ac0570e3d08ce02b85228463015c3d5422d80ae0bca115c057159d08a602b8982844f015c5e3421d80ae19b20fdc05705dd07e602b862483eb015c68741ef80ae25e20f4c0571295075602b8524809b015c02641c780ae11720ddc05708b106e602b844a833b015c1e2419780ae0e720cac05703f5064602b866a831f015c0fc415f80ae057a0c4c05729d504b602b812c81e3015c078406d80ae01b20b3c0570dde5394353894d0b6a) (q (ReplayFast.packedGroup 6 0x1fb42d683ad00860fd4046877f0dee1b8c299859b013a20bc1eb8318813b1d2c3bf859b0a661b8c37b83ad013a04b418340f78722033612a8458813b0eb4212881d10b238ca046c74b10860d340cb806d106620bc42988550ca2023437187d11039023621987d880871c1442187ed0b5a0eb43a5875d03421e042ce808d08ce000c2328463000a11a4133809d02d60a141f286b7084e0cac41988450a7a03c433280830c2218e431a818d05e606940b7887301521f3c066806d0066010c1ec842d10fa29045268a4b149e280407b86730d32160c08d843b136110b65068a15141e2824505836190ba19c441c86990b06384a195c09d034202342338469050a109c35b874b0e0a210c3c087ed0b5a0eb41f7806d0f9e367a142c74b108620bc2b6867d0d5606a4332416b813a1d2c421816b105e1ee42b6416b8b5a027438288430e961e0421695070e96210c1aa841f106620bc35482851b3d027638288430fda06843a587810b3a0234232846904ce00142d6816b013a0d54419882f0d52108442b82858f9e1af20b5c74b108605c40b586390d9210844b586c50f9a215a133c62b01da21042b640ed8cfa1a94078409d8b5a1c1442187ed075a06843a58781011a027413380ec813b11a423284670b3a1d2c4218285013a20bc19586a707d615d43e781968657001407380e1068a0ee204ec59d08ce118c33e853d08d200141f286a910520384332809d03550a16002856d124e0f941f7841b01ce03841a2806c84cf11a4232860a81db0234232846703421d2c38288430f0216742e18577011a11a4002846308ca000c23381a10e961c1442187810b3a14242d6835f0fda0db41b981fd2a0e0d741e58d85050a0ecc35e87d306a20d1c1a9896900c603b429e84eb0cfa0d8413384310bda1a44195862514911a465178a3304aa28aa312c46308ca0cac2d48a468bdb28f451d85a9147d099e23284630006001403184eb07f617b413389f68bdb118c2328625066a131403e85e686c311942318003000a018c275869107f6021c1b089f713d627fc312819309890d86232846309d6099c01d833506c246ca2e1c74b0e0a210c3c087ed0b5a0eb42e187d305361aa441783cb0d79170e369881c853715b44938855053502363a5870510861e043f6808d0e5a117a046c5ad10861c143f683ad011a2072293c5270b8633cc05e8dee8b8702fc0608cba8a4f2c442f68ade892f266c5358a5b019229820a5d237010248d2043c087126605340a58b2a829319c42e194a91071023638288430fda18ac31a86390c221b4c0d084970ada19f43a5882f011a169c3c085090b5a0d7c3ae835506e607f41ea83cb008e22f41f586650d7a05b4293832d06a20d1c1a9806b02921f7424e463fa4f64a1c93f849322cd05260358149010e18fc37082ff0fba19068ba92a72566124c94b46238dc20bfa24bc1a10e961c1442187810b3a1fb42d684970cfa1aa407888190db21bea24ed18725924bcc24992e0892f06843a5870510861e042ce83ad124e106c1f7806d0fa61f3c67086d30c450236382874b011a1bea218d2c7259e4b9496f8497230502363a5870510861e043f6872d011a20cc36c882e811b1b942d683ef0e0a210c3f6874b0f021cb404685e1034216741d6875d0dce19f441488bd0b6a0d541ea83d3079601b41a38353070e15740b683eb01ca10c496a8079247110c61fe881c8823046c33543fd8c2218d40a443eb8cfa1a9ca534387812618e41d98d170d5603c2197c32f115210c45a48b3110160e1a197c69d138654441fe8205019230d20a4c149029a052c5ac8b55165607145b2414992660cbc34e81490c822e8c5d28bab10b60fa62c18438865f33246638cd3038b1a642c1885d087102363a5870510861e043f685ad075a02340e2949a83334a7c04092ac811b06843a5870510861e042ce87ed0b5a2064046844f07de1f64417879f0df502362d6870510861fb43a587810dca1b9c37d870510861fb431586350c72206430881a10cfa1d2c3c0859d0b5a0eb43ae86d9105e22f4046806d0f42093c1dc87d908321e2c0cc8edb1dba36cc6fd8e8717a231c47618e4519f20fb4197867907d10666370819905fe31f463f8c57167e307c6168c6b187e2fec1f5832f07d3160c1c9849c85ff088408d8bbf17ba2f6c5e6885b107210f44df408d865a0d441a383530c7e1b8417f8e931b7a2f6c6b88b1f18fa0e6c01d808d07d2046c55b42ff90ba20e44dd89bd1382254ca9285c105fe2cfc60f8c13185a088c1f5839b1b8e104463f42ff82362efc5c38a6f16ea02342c782fe8c7f3b6c31f8edd1b6635946fd8bd118e221741f5839b082242e425c46e7875a1d2c2b6892708360fbc03687d30f9e20743698ce08dcb0dcc2d646e18ce619c463e41998b82253c4ab89c3137e20e468081991de51b663a5870510861e04414879f101d1b163a588430d8a1aa4364c355105d1b161aa89268d8700ec360c617239209f48d646bf811e098e131873e87a30f44a2e847105891af61b386b586da01b2358c0091bcd1a0633091351c120f54a8387e9205620c4210875100d115763558046827f0dcc1ad819f0ba612ec09f87690aba1a049f646a38eae197427f469b805608c20efcdf52a3216540ef4693801a015a348c469259e1f74968468d863a0b0c20280e28d0b) (ReplayFast.packedGroup 6 0x2a3c34c83ce865f046c58a8b1116322bf434c83e886572a4c08d8b1682f30e6c01a8179115222ac45794651fda24d44cc80db028e163c26382ff18de124463d42ff8972046c77041479cc237840a38c5a855f08140fdc1fb0bde00e45e28bbf17862eec33880b98d3202e2102ca6f14b229ac53381c514ed07ee0fd8bd917c22d0c5e98bcf1786217433884b90d323fb402a41fb8b221f1c4c9899d28ca242c21a8baf171e2cdc0a3c40307be0eda066c0370e0a210c2d687ed19620eb43a5877f0006033441984f90b6a1bec0fd87a91eb2541a066c0370e0a210c3f685ad075a207436980030836215c3d481be806f1c1442187ed0b5a0eb440e86e30db632c43a5877f008620bc2b6833f014e00dc27c82af07d500de2d6870510861fb41d680430e961dfc658881d0db61b4c417856d1c7e0cfc0d38611075e14241af875d040a0cac223832d05d60b7c1a08349069601ac2da835506e61574332816d01ca02240a3863f019a0bfc01b832f07ae046c24b87dd24710f5e08e87dd23050cbe1978d33101635aa197c60f02360e1c4058b6a806f190c1ec83d70c06303c53e8c0b17d22cb401b832e87b330ec4058c5e87af1c8c5ff8c6f1912087c35083cf8b06093a17fcde92579033617f8623167e304c6168a8f187e31ec62b839b01990bfe0358d65023a3a1c76c87232309051e30883fd010e0fec0a386e105fe0f3a0a3c1470c8d0f3e3ee82fda5264ac41419170840b16b438288430fda0eb4021874b0efe32c440e86db0da620bc2b68e3f067e069c1d7850907ea081417e835f088e0bac1a4834b00d616d41aa855d0cca05b4044849c867f210c3a58be2834f069c4b8420590861d2c417856d028a1ee438287ed0b5a0eb440e86d30db638fc65883af0efe1424021832b05da0bac1a0834906960d54035808707aa03941af87050b6a0dcc3328089040a1902195c8430e9620bc2d6804307ea1c143f683ad05fb0f2c036420585fa478c0db924c81f7184c07789b513865444abd895b109603ec195821f029a081404685f508ba15246fc432b90ba3014684832b19ed03ee42e8e43188e0cac72c40f7867e03da064c0ef01ba26f46358c2d151e2fec62b952501920cc42c780fa879b0fd41d6806d07fe0f3c1e68cf91db63b647228c71043e217425c833d07220fb485c43cf879e0e441eb884b18ee38047738ee307da117447e822107cd0f5e4e389c91fda23f422e8c2b097237fa1e7ce4b1996374c3108e38879b0fd41d6806d07fe05141d9811706ea0bd4041809f079a30f406e8e48879b05341c88aab17f233f467d833f131d0c661e68d651a66326c0a68318879b0e1c42589c7139a3fb446380ef1ae234ec65082131ac2053422643879ae635f46b18d771832184c42e832b8b0a10e218ccd6b193634843108d58860f0e6c0e6866b028f33e40a38e4485e70394195814b092e149c18c811b05e60c1a195c0e5010e0cac17e8363903e06dc8f0808123bd0d5e043832b86562f34a618b588657104408d8ec28633125c293811b017b2fdc54580bd18510c1e5f680bf15010bf624b811b0a4d0bce24b85270192030408d8a7a8543457c8da8553235d099e1ab867506c5093e309808c8403186c21c40ef8ce220e2046c85d0ce203ba001c5ad00860fd438288430fda0eb43a5846708c611a4046800303f608041a682ed0efe207411ec6db0dc614f2100c3ad00da106c2b6881d0db637720fdc74b106620bc35482fd0cc905ae33e86650daa14f2053c3cb0459000e42185ad0e0a1fb41d6804307ea000c1a6806d0796029a077c9151fda20e2053c00310861f343a58f5906b9015611286150cd9000e42185ad0e0a1fb41d6804300ca118c23386f70e961dfc001805503f608043a0859b0a7a19f4422841b0ad901961fa874b05be01b41e6882f034a33b2001c8430e961c143bf87ed1032023423184670dee010c2d683ad014e03bc032874109c6000c116853d02b31b4433e8ce080071c1442187ed0e961dfc23484650b5a0eb4021881901de1bdc032874109c6099c04689710e3a001400183f50eba111c17a80830a72027c12480630d1e0a6c42a86a70d5620bc1278417070e056408b80dd149a294c52789e70c2605aa032c08d0086210c3a587050efe25c43f688190e3a11a40028465000616b41d6875d0e7604b41a49493010614e4299809f0492099c032868f0536215435386c50d560e1c4178117082e18f40ac80dd149a294c4f3861b02d719cc0e441599406284c5028a0b141e281c099c14d03ed03be3a5877f0dee03bc3a0812d0692524c15082490c66215441740ef88c611942cd84e8814f210c3a587050efe118c232846707ea04cc1699493014e03ba099c22d05da092424f86a70535029e019878b10861d2c382871d000a000c37b83f50eba0bd4a498447065a0d043a080630f6611fc2ca88511aaa062405a80df1782199c1798159028a20e44da89bd2af626643e28a35145a28c404ec39104aa10241bf408d88c6119c2d6804307ea1c1442187ed075a1d2c046877f013a05ac0d28859047a04cc053822d0a7a0f5442242f394a6035c4f3423d87ea04b411e80a6834b10940264133826607ec1008c1d0836109c0d540a7888e106c21382f5014e06aa0b5c46308ce1d2c421882f0ada0f3c33e822d0a790276421874b0e0a))) (q (ReplayFast.packedGroup 6 0x534405862081af0cf40bc87cb133a242c0ac80c18f2203040c480d724b20dd413d925081133a0c7208df7162603dc767405d806a1c1442187ed00061d2c37d872f0efe206404680650266012438e80891d2e2c847758ee11c1a186c2c180390676030402e815701f9022642185ad0e961c143f6803500061bec38a819b09921cbc27a877f10320234032813300921c743ae833d0b0a051c4ce890b02f205240448dd9054e02e400080e102b206263c880c1245905e65838b1f15de2b8424882550f224e220a4c33d028e2674485899328a216140a481599bfe381c6f28613007201720a4c5850f2203042aa828109e607120a3c5850f9504ce3a587050e621bea046c19b028d01962c984f7031215b2024c70510861fb401a88190e3a1d2c3bf80030b5a010c1fa83ad0eba012437d84f503361cbc2648147011a20bc2b681fb034e03b435285810b3e18340a2806502b61064036832d026605246b48d7d1a9e34ec60b8b7910b6186c1c98d610d3e116a0a4c0ef09723042099c9bb137a222c4cc87cb1a9a2ddc563844b1a6d023638e875d0be20694357884101e2183489a85810b3e05144b8806580ca1ae404689951fda20e46b086a11941023604686a1157e380c6ae408d993e259c649406580ca303c6a38abf1aba35646b086790c360722032c08d00ca35d469481f71941023664d8d2103ee359a032c15901de02344da861b2a22325c68e8d571575012601a80030e0a210c3f6874b00921cbc37d40498292210c2d6874b0e0a1fb41d68035072a132438e877f00861d7405c80650b02167c02481a502b204cc6ad8c9d1a9635946b886a103f904ce09986990d3a3262099c133049e35846ba8d4f1a52084c2488456826734cc64d8d211ab204cc6b34159843e089454d404980ca16040ac8035072a1c1405c88430b5a1d2c3f683ad09921c743bf80430eba20bc0fd81a70c060124307831902f22174124880b181634bc1008d3284930e1c6b540499ab635cc6a58d651ae235b4024869f03fb186c0464065806a0e5438280b900ca0564421874b0efe051c2d687ed075a206402180f10d5220bc053853c82f335f44058d3a80cb210c2d6874b0e0a1fb401a839509921dfc0218ec7054e10140324159806a0e5438280b910861d2c3bf81470b5a1fb41d684c9008615b44938ce108361b5414d822d069614f476382a700cb024c1fd8064828f1d2c0ac40b990861d2c382877f0be216d41424065829200d438287410e2632d4421874b0efe010c3f685ad075a1d740b68179105e15b433e81a70b6a07ec05c80e500ca052a05cc0b50afe051c3078497042602e430c885d0b0210e41b041fb882e013205cc57f092e084c05c8619022e0a9c1b080dd038b020c29e41798b6a16b438288430fda0eb402181a501ca05b40a480350e821c4c65a88190e961dfc1fa875d028e0714036841b10aa20cc42282490cca216417a8375085205e20e2c843006a1c1465a87410e2616b43f683ad00860694072816d028e05243a5877f00061d7422382ed05be2bfc36886d50a7a376415380a302f302e40a54149806a1c1442187ed10321d2c3bf85210a5603c432c85068173125c2bf86190bb60d8405c811b061234820a3d233064e15fa097d177229606dc8b340cd869252e2023cc6f1d9e222445984b8806f2a1c62d8c5318ae31740a48c54806b03342d6870510861fb41d68043006e069440e86110da638fc65883af0e961dfc00183f50eba16d41b981fd0df610a4097841b10520d541ea83d3014e04b442b804705a61e2c38c871700d602e41338147006a2cdc5438c5b18a6315c62e8c55044605262c88699049d051e0b6814700760524043836e829300ec08d81790e46052476c91a91cea46920bcd159036e465a0a4c72304fa3b7c67d81932315051e0728205092e00e48af916304fa4572097c8430e961c143bf80430b5a0dcc21480030df607f43f68cb10b6a03341d68037034a207430886d30dc61b6c71f83af0a120fd4164835f0eba20cc0bc852f01120e7c33182f529260b4c223832d00d621cc3c587190e2e051c05c8267025e0cd40a481b7066600ec01c820482932dc40a4820516762cfc59e858f0d32093c5a34149807601c4199412f806a2cdc5438c5b18a6315c62e8c55184e3124111839b10c2164434c8671080604ba01ac0db10ba12e401a832f14cd036e5e2811b1d1500d64dd89bd1116266406d8bc31d1200d444440b986c2052455d8d4f1a9635346a38679017105260a482af0b1e217425c8439137a266406d8d6d0d3235720a4cac3157e0714564414780d6051c0fd833f157613140a441fb84ce0edc08d820503f613142de94c925f50ede08e918f23121314a95414780d60d840a383b7107603bc1f08c4a876f2d1c1db8c5c828f26d44de94651332051c06d8877150d051e5a18147076f13143614361981e303453e8c111826305c34c8583044a02320bcc4290b6a06941fa874b0eba19940c6950710b21084264812d045a01b43c587190a7a0b4c196838f08d601ac0a281790292089419f8c0f181a30446098361182d0cfe157857b07da12e44da89bd28ca266419f80db02362dda19fcd411a42100c1db42af9ad235c46b08d750ce602e20a4ca7d14ba2b04564811b029105e613382af044605e41958861065e2a2c5438a97151a) (q (ReplayFast.packedGroup 6 0x3b1202cc2a100b202ec064825501b501664ce899500b23fb407e861d023202fc65f4087865602ec4ca8fed023205e404440378d9a1b2c3638087040a0cbc01d80371519021e2c785910b0e39fa02ec0c10b5a1c1442187ed075a010c02a8117014e1d2c3bf842907ea00d440c8003011a01940fd809f0df6066c264872f09ea04cc024871d0eba15b4077806b00ba160436380f101ae196c32c80e502da14f423583d305e6021c24b82050296161c1ab408782da1b3408b803b006e190c183812e806f1b3408d80370b1a160c023403b823a00ec08d803680bb541c1e5875d075a07ec08b8429017a0cf405c80b501ba125c05383f500da0b7c07b86d50cb214f402e846b010e05d418340f781e21484a6e40bd817a0cec198832b14c103be1d980930042038c0c880dd8d5610640d48218817b032405e80db81b630c205ec39104aa02f463d8c6f19162d0c3c98380817b02f44dd88df050e047408d8bd917c22f3c34c811081932ea4723811b188503062d6870510861fb41d6804300aa045c053874b0efe10a41fa80351032000c046806503f6027c37d819b09921cbc27a813300921c743ae809d0ada03b435285810a4218143069135028a0f2c036832d05be01740ad8d11016a02e406080bd136a55ec06d80c91752046c72340c98722032412a837e81b737f408d8b9a819310242068e0e818331bc6448c8b18b62a4c63a8c31168619c434f861b044a00e4224861c817b0bfc25c8be08173218406e80bb044226744ca8fed0972022407d80db0292046c339843d17cd017608b80e50172088402e811b0ce60304044836301de125c43081470126264c4ce899f006655ec02c80c9017a0e44110837f04aa371c57081c101fd03267178e5d0c3610f2060c22110ba0fb425c89b5137a27044e18999017603046e383911cb238f46eb869f286e2132060c0bd1cb2104c66740bd8812102c2068cc080bb03ec25c89b5137a54444cc80bb00b902e605c80bd18ba2a5c6448c3301ee311204ec6af19bd0156001803503361d2c02a809d0ada1abc670409d80aa1c1442187ed0b5a0eb402183f50e961dfc01a88190006023403281fb013e1bec38a819b09921cbc27a813300921c743ae80ed0d4a20a40d385810c0a18342d39135028a032404e808901f619cc060815b029217044ac89550802266405d8b211c1a18745f041498c3e186c5e240c181ca030207dce8b1dc2392458c80f71bfd0306110867301de0cf40a3899d12ae170430d8de501822c1a077cd071d2e2c847068f01081e02fc30d885b085d02760a2875d0cf212e44da89bb137a5444abd89531332027405d805d0b821aec30d8b031bc2355c673405d9d8a33ec723805d162d02760a2875d02b61064036832d0f9603bc6fe809d1c8d03be2e0861f0c362f0a064c1450192056c20c8d1100da02d419680dd18de32246458c5b152631d45a1869f0c3600e4338817a81bb1f2c4c9899d132a270c02c8fed01f603bc06e808881f72a3408e80fc81bb323c622840d0d3e1e3442640c981ca02e405e8089152e32240608c32817b20e407786b918ea31a461581f717f102e64da89bd2a22266405c80bb867a1f2a05ccc6f18862ffc549805d817e113202ac70510861fb42d683ad00860fd43a5877f006a2064001808d00ca07ec04f819b09921c743ae805d00aa160436a85210a66338441481a7017202ec32180ef137a2664a6e8197065a1f2c6458c43101631ea05dc8430e961c143bf87ed006a2064001808d00ca16b41d6804307ea07ec04f819b00aa148436a8ce100ba1d7405d40b990861d2c382877f0fda00d440c8003011a01942d683ad00860fd404f819b0172039467086fb0e2a13d43ae80dd019202f405dc57b031a02ea064d393010216d49be88590cc902f607280bd24d24f449e983090a9e30a205ec0e501924f8493c854d01790326064807524d9037606e922b240e48748f180c98612154c61440558e0a210c3f685ad075a010c1fa874b0efe00d440c8003011a01940fd809f00ba1bec0cd84c90e5e04cc024875d01e21a3c06b814d0d5219640d381491d8e01ac29e808305d208b417683ff00aa0f3407d80c880ab037442e8054829316b41b9814880ab190c0778671019226f47f683d9133221dc02a8a928293010c421874b0e0a1dfc0a681a7000600d404687ed103203c432c865b033a01942d683ad07ea07ec04f80d701ca017437d871503361324397813300921d74053809302d605b41cc814907a6021c0cc80dd0fba01bc917414d90861d2c382877f0fda00d440c8003011a01942d683ad00860fd40fd809f01e2035c02e86fb0e2a066c264872f026601243ae829b05da0bac0a6853d1bb23b1c15380010146024c0b88149010e10fc2bd414d8ada210c3a587050efe1fb401a8819000602341364149a4fa0ca493d4119839603bc25c8c728223088442e8439049e185474440d7833617c4355856c813f167c1a58119013e0444078806d0422007c073405d8b5a1c1442187ed075a010c0fd874b006a000c37d819b09921cbc3bf8819011a019409980490eba022406b80f10d1e017206bc75d10861d2c382877f0fda00d440c8003011a01942d680430266012437d872f075a1c540cd84c903f6022427a871d0b021b542908ce1017220a407280d71dd6383472b8d071e02) (ReplayFast.packedGroup 6 0xbc11a87530a060a6c078866f15c61a6c10a809f004a03dc01d80c5028e04743ee9276823b16f408e817500ee466208ecb5b03da30e2062c147016205642b287530462140c693864f0cb200bc11a829b01e200ec07b87170cde18ec571869b042a027c01281e7099e11ec25685e10fba031201dc03b01621f740a392b481ef15945718231005e02c434d80f7247648c4a14807123b903de2b28ae3046200bc0588077257e50a403791ea81631c5c2b282311a4e196401782350ea6140c571869b004a00c405880f70bc212b412681d502461f7408e819100ee499492b9161025e49ba0c8d303232a4cc498c812f86fa3a6a091c12f04ae048c0c8807724b6080c93a8b0f24cd0646982819126722c3c98e40f78aca1d4c11885031a4e193c32c802f046a0a6c07880b10e2e19bc31d8ae30d36085404f802501ee04bc0628257a47a01dc96040c595c60314091d19b00ee4592062c175018a4934101812316b5080e2de8ef124cd048e2d78949112a048a062c17500ee06445ad80c5179506462de8ef1263904be99b807724e503de2b28231046a00bc571869b01ee1f7408ecc87257503de05887170aca08d4571869b08ce064436f80f70fba4c6403b926481ef08c411a802500621594571869b0fba03dc08e837d1d36057412b411d9f2e01dc98140f7a2c201dc8ca40b1846a00ec38b80b103220a1c95240b18eba15941188d270c9e196401782350ea6140c14d80f10a12027c012803100761c5c23380b101ee12b431586df045e11ac3d8826710421fc41af82390c7e190446688d127e6234ca08847322d6130c94c40f7845e142438b84b7049a18d423987b104ce248c4108d7f1aa208e2058c46b0aca08c4693864f0ea6140c3ae802f046a196414d8545004a00c401d8ae303ce1c5c34d80f7049a02c423684ed0f6902c63d88853054e1ed415080b10406110c4b440f783ce1594571803b04621d4c281802f046a349c32c829b0eba11ac3278545023a009409782a705421c0c07b42a7a0462c8c2278968823b15941188d27046a1d4c018803b15c6079c38b869b0f6a0b6442988290542313c221811d06410a8694b87dd25250a6e38b86e30b361824256428d8fba47a2143c7dd254d00ee1b9803a850b01e403e924684af37a4998422984f6185a0a0c27f0e5103f613d823880773ac401d409f8e2e15948c8809e8077079c2b287170282464401d809f805e08d469386590c1203f201dc71703ce05042b28753096200ec09b847904ad00ee38b81e7028215948c8823f1b9212c45718e850ea6027c351825700760b5c1ac409f8e2e12c42cd8229013e1a0c357856d0a89079e00082308283159457187530282050c337823f03ce2c0434584fe85031364078426d953205d425b8fd502a507461b881d128e60d6c40d830e84bf0d0c9f542558fba488a128c1071781093e35680e081df00c40774249923a248c9f98d7f04fa08961bd94b084470464110cd7b1d7d087e14184c1108e3afa10cc5b70dfe0d6c41381c483d309f40f48559042724bc24d421184fa12f40f48559125e11d42d5876e840b09f41be84a884031af40d3404b86e6012a051c3d51c12310433180a3036107f614880da83df07bc1e381fe82cb16dc1ae835b036205943fe41f98fba489a0fbc0091bd507a6a208d7f07c5072ea70825c839300a405041c586b21fc41d380d083831bbc1e041bf875601320bdc44702f503360bb8c650ad62ae418e87b9184a101407240c7819a0d62061c0c305ce031c40140c3818624bc062849881875104061825e834f3ac41ac838300d906963ee934683331e5c31781978ad203c20c9c4b5234906463ab8e24831314a4632412591a2226c092417b869e2f020bcd23f00fe49520b8c7dd02db02049e3416b8fba4e820adc7dd263905663ee93cc82af106406f414d9b6a1cf20a5c64901e105262dd8002828f1c5c23281be82671fbc3fa863112d504be27683530b4a029c3eb411f84f612a208ec341068a25a2077c67b1a0a03ba08cc2830471044674f8002811302241ac403b8daa00ea07fc7550d1903f62b285568163004c05840fb8ace047a07bc75705f5012e2ee804a81df00c417b40dd882e094204bc719012d017e014805e819b0ea406640db8052132a06bc02f09dd032633e83c281830dd40fc40bf805239ba05ec3bb05b502ee006828c81730e8c0f440a78ae21a1204fc62f0855023638a89b68113008401385b51a2639b2016c02d071a05ba043c4631abd01962288d3e80bb01f4040932880b318ac078405585a23b2a024c59f0a8214ec04c94ba808f0b348eb40438c52168c078403581c215cc01a403b8dc605f426b860680730d4c72f4037833a16e201ac56101e1000e42185ad0e0a1fb41d6804307ea000c01a834d00da0f2c3a58705108620bc42980370e5a1bea01bc7d90dc6207201ac0030b5a210c3a58035033613241ae88430b5a1d2c38287ed075a00d400186fb0e2a066c264872f09ea1dfc40c808d00ca010c09980490e3a0fd43ae81fb013e015408b8429018201742f8841b10522bfc036868f065a06441d9806b006e00ec24b8047133200e405d8a72808f26f44b0811917be03ec5a38b6517b619a42d481930c8900e6a92899901fa02ec01c8bc2807700dc07282230076021c02c8089023226f44cc80bb008e))))) (q (q (q (ReplayFast.packedGroup 6 0x9f4993835906be00f498f870b0b9e09c400782390442464a076c35f0ede2494a13848d28e64be202ac0552601019645a8d7b01f9015699386ff00ca4c5c2e78ec700aa4be400d827080ab464c13d932704d611a4003801523e203b412e88d5284e015410a932a81db11a41358007002a47c41bb835d00e60f4c985406581da1bd4388806525f24cb42f0803d263e0a641b8805728e6077400983770882464c17184bf248a0ae412082790602092c06f80e70b322b92032c03d263e178408785bb2aa212fc8c984a3264e4cb4234806505c64914228855100d247c4416856d106e11dc9954065a65e178408784a3264e0ddc1be835925721fa42ff8064821f4cb401e931f264e11a40a79193021e0ddc17192450aa205368f8807305d5043e996835906ba0d7c1d88003011e4cac98582cd060a2392076c0ed25f21784993803d263e0dc402b81dd0036004c8c9931723e222d4492941909a20b0499540eda65e4c9c08793170b9e1bfc01e84690b6e1a94076860d0dbe085437184dd029903b60879317264e11a41358007002a47c42e785b71d8e464c13d86ff0bc200f498f85f904ae0ddc12e82b911aa12dca13848500aa03b4298932a84af173c2db846904ad043e37f932708d200f498f85e1029e464c08792b906fa030c922855123e25234133c0732615058637f84690d4a183436f82c10dc613940a6c62b0299043e01e931f0bc24c9c0a791930dfe11a408785bb2aa212dc36f948d265a4c2c0b0837705c601cc922855123e1058637f8359023a0d743f1836707961cf43a1835100d9043e993803d263e17840a791930b6e17e437f84690df609d4411819d06ba0d6c434838b02c20db4087806c84af09d41ae41ed83da0dcc0058e30829f22d425f8d9b124a0ddc02081e5251500f6993803d262e053c77d85f70bfa180405b86ef0956128425385cf04ce095c24280f123e2167c0378423248902de2fe85f70e16173c133800101e100f605b803d029e4c9c38d8031078211a4386945506e20316099882506b502de01e814f264e4c0405b80c50dde09da143cdcd115909de2da85b906e215bc1ad88270fdd031699485b50b7200bc2dd850f0cf64ae4012802b23264914261827f13720e5c16d830325162474184930b0b924fcc4ba932d0eaa0c6c06240b7829e00f499385f70c024c0495c932900ae09dc00680170b76464c587928a807b4be40a79329264e00f4377871b0e2e4c0499682df016e4ae430088b70b6a19542dd86bf0b8e03c4985830505b6464c26b8287048601e492242db872e323460140b7a65e4ca4102837d1b960d7c1ac873f02664c2c42182cd265500f6993814f265200bc95c803d01de00c42fb85fd07820b7c05b80f123260b6c26b8cf1102a0abc922807926163844240873e807b4c9c01792b9029e4ca4235930105ea16d42dc850f004a00f217ac02f257217dc2fe932f040a0d7c16f83590e7e03c405b930b232601e401284d7248a0bce15784b0816f0ddc2f0803305e60b5c441813f114602da179c0330506320c16b813f251500be300802f0a2222da0a7d327029e4c04389803107820e0c1c480ef0bfa1f040dd871d17e6071c7db82df01e2165c65a829306da3ac20b9c7d502e5053e993871308d2053c97c8703291a015c98580130a45053e993814f265d00f68c985d300790bae35f930a829f11a438988f50e3a2fcc0dd92b906fa52343a5930b26560b346c5807904f649148c986b115a102de6c8928a807b4a2c0ba9301262e4c9c13d82eb1132228c17a8e9b029e0bcc99488db11aa2214020803d097e02dc98f92450b6a16e4389802b0a1d0bd61bb85b506b216ec73b42f384f60972175d30104f62364a08932e85cf173c98b4137898604da170d3f10a961e6a16fc64b0b110b6e01280f10636135c7c142d981024bda169c7950ff21c9a153c305054d0b3e97e87dd25f61afc97b823501024be2165c809100a1fec72d42c98a0a24f466e426d84ba236c44288a504d90a4e0368293071d01663528058855f17dc12142a78982428c60142a180ba4ec2050c0a106b1061626b80f080b7016c0c2418b8756062a14dc78705361e12055c01501550a6e37e87a6832f156c0cb421b8cbe351428093f70435085e317852c837b009c6db4115869e167c04c80510229039607180e5004e06f410b4287804a12ba09bc7bf026d0a0601580e281ef03dc91282cb26d503de16780f723f902c626a80b101e211f4280421b8ace086a134c02b0846010c25842678e1632f433f947c84af005438585cf1e3e095c20394ba84af172c29a42319b220b8454c4137980603eea0f814080031334a5d84850002164c76840d78eae04dc01580b30ace34e4675869501f61a943318a430dde035c76a8230849b1c2c00a84e08463108c08a9111088e413a0c3c27d0ed501863f28061030d0386a078a5501c20d14a3f422999d619f405940d7805e159c06b851f095e17ec07842158b9e000a101c0f1033a17fc2dc41ed82fa04fa077c71b0b6a03bc2dc41e78e26253414084b28323197c134414b8d82185c11482832701051e03b930c82471ce43ed411d86ba0fbc1ac40f785a20b3490740c598061ef40a040b18ca6052a04fc52b0a4203c201dc03b0162159411a8ae30d36051c999807724e100ee05887170aca08c4693864f0cb2) (q (ReplayFast.packedGroup 6 0x20408f9306840b0884738420180520c4477241fb8fba1afc6dc41f58fba4c92091c031014e330c0918ccc83e30b44a9741ed8a965072035c6bf00d601842df800d03e200a40f641f1810201ec92041ed862207760bd8272812f0c6c04b41c186e6174c10c41af8bfa17dc0788031055e0c4408580e2831712f41304173820a108a0a7c0f109aa034a065c3770195053600f887882570204984408b84fa12f42a584950116516449240118022379a088c0030ab23632047c73f0902023a06ecc37260501ae035800d0222118c38580dc82231f74088806b001a3894385812b0b9e16dc2da882319790446035800d02221c0423180dc822301ac3ee8701001a0444095c463291a2ff2088c00d0e023844062c08105aa005403a91ee8003173c00081b8816f02dc77d40b9801203ca044c35f0af901ae044806b04c63004006408980d602241318db9001902263ee80b900d60ddc006808925fa4c1499c8081262a15f41af873e811302e403582cf04c60034088810f018a31640958081261e4c34044835f043209240a640c5818a04ae0408152818b020423286fb01120d7c06241119086526c382813308d20d5408840b980d602e400687dd0102098c98a40dda91a36e205cc00d01724c642348b29180102e603580dd001a02e4095808104c64c32095c6ff0a4a3844040811f88d24c4498493130a16152c566918d00ea24a42a891ee81731bf43a582c10006210c08884151c420efc03687d30cee1dfc05c822d1bc61d0206ec00d08ca1bfca468bfd08ca1bfca4681c705be24a4069c02b05e612ca035c00d01ba01ac006811f0fba0034095800d01a60b3c0a78081011e054e988930f2612142c13e85591205053ea4d800308d216ec990933129b61a5a098c4692935034e00680d30257023c60040d3801a034c0958469011e2ff2095c12b0102023c986931102620d744928275283216dc0a6c5bb280904c636f808f26124c34989835d27e209d42f085b882570b0422f932106b20d741e5835f00061af42dd87e30fa60c2c27d829d232901ae006806b0fba0372035c00d00d603760478db880d701ac00680d301ba047e047810f81024bfa06ec00d011e0204a6d808881a7023c16c4089a61e4c34102802f256d01ae232800d11ea1d6403587dd1b7101ae23288f50eb21b7c22f800d011234640068c0107ba1b5c00680810d5a119436f800d261a4c4498a92ff00d617dc28582df04860c9492085430612373a044c46511ea1d646dc846511ea1d640448081231a4bdc97f835901970d7c08f408988ca23d43ac808100d74c3497f81bb06fa4ada030d4990401016635e835a807b05f41c7400d801a1f74997402d8e1a0dc4a39835b104e04ca011c28f03b60dc402b829904960d6c00980dd1fb100360068057002647c41b8873f04cd005e13d8055061624741af93f319a1003600b932f25f24c9c00685b50b7600f498f819f1df6171c98b802d00460e341c187e5257217ccaa884b7097a4ca45f98715052e0774046402380464c9c0068efb262e16d42dd803d263e21241ac835d07824ca41af83670e3212f4065932d08ea09e448e826f27fa0ee46c480db248900b6993800d0b6a16ec01e931f232612fcaa885f3257200b40c587a2802f4be4980932f264e00342da85bb007a4c7c77d9317002e4ca413e84bd0ab211d200bc01700b2018413c829f053a12a41af835906b61054758806c80c3005c02c9327001a3bec98b819f0b6a171c2dd803d263e022495c80610be6554406184b7248a01ac08480368113005c04480090299022619c932680b34c9c00685b50b8e067c2dc867b06ee0df41ac835d25721f8c095841905de1af4078829d09c605ca00bd19304f6005c12e88db11a6003401e931f264e16d42dd82e700ab12fc23a4017801a4c9c1bb837d257202242da8359026205ba006c0d30d26464c99780d3029e003401e931f00aa015c16b838d002e016495c928b06f24ca2069c0d3262e054c99492f90bc200f498f93270b9e1c2c0878161843e34b411140d3801a178497c8153265205848c98023007a4c7c25e932700aa0e343b7955101a624942dd85b70d4a1834001862d2656122c4c391f104f23d120b0c03d03824c7a0a9c05502c2054a069c5e1096e085caa8860d0b76034a0b0c00d09a64c5c0468297007a4c7c38a93270b7e0e0c2f086ff03da05840d785b70b76554425b81dd80d61d0c0f887e31d61054e02a919305ae016601e931f001a1c5499385bf2572053c2f084690dfe23d409f928b02ea054c451892b116a4c5c2e7947d0d4a208c325860d0fda1b8c02c41c1897a087c24482232aa22034995835f0b761c143f9414f86ee0156a39805481db09940fd84e680ab4c9c0068055262e0d74135870b0b9e07d414480ec80ab015497c40a18b76554202ac35906be0d7400685e1007a4c7c02a93290446464c01181f50382028438c9327013a03b425187e9105903b62db8827197901561ae800d0bc200f498f87151092464c25f932708d200f498f95510b7609d42db400d81da015499493010bc2053c97c803d001a4c7a0a7d3270bc24c0402a932901da053a006c057001a006c8c99317098609fc15c414f807a4c7c13e8a3705724c5c260810fa326003c16a40ed86ee51cc01e931f0bc24c0402a932906ee0d64076931725f2) (ReplayFast.packedGroup 6 0x58e03c93ae82b7032c8dd4149807649aa07fc5c5040503f625d819f038251ec1b98368819f01fc0128077019d00063898701000103a63ee93d081bb1f748e940d784fa234446d8224819f01f435f925c81671d2c06b40ab8fba4ed2052c0a303ca0dcc38288430265028e23280a480771f749364025846a02ac012803b0332028c97d40ab804a00ec0ec816325f5009607e80a3046a03f4067803b0eae009498c80b326420574986807323e608cc2948a4303e602ac0c484df0a8e3b0499a9195054e4cc2012c0cf007603f405a875708ce0574986807323e6009499080dd0eae03a2012c69b03be159c0129335266250a48ca8305026e4cca07ec235019e00ec07e8163248d03f603c816302ba4c3206cc07323e502be0518162807700ec05181630077089c61780d9049a089c06c803b015e03f40ad40e9897e03a207ec4670aa203f412e40af844e056c06c803b0466089c3ab81cf03e900ee01d8227015d03a6074827b0396236c061c2b104b502be03c891e8077089c06c803b04ae09040ae80fd231a07ec07f85eb01860df498a403b815e00ec0a4807924864924166802522b609ec76594131d3900ee03c92430076492a0a4d4290a5e02bc3ab846700f2490c70c81a0815f02bc125803b04ae05240ae931284af0574920414984820c243ab8467004a05748c69311026e095a07fc15d256d02be3ae80af26124904983803b02924c4c0128309231a0b6c9878af50e263852066c0cd004e03fa0d9c0731c35036612c81b30147198c571846701460f5406c80068197382406595068367089c0d98e1a84bb1f748cd425982c6089c70d81b302c7198c571875702c506ce039815d044e30820b1c16307aa06cc35988348367541c1ea8e950365095e70c930e8497057498441638cc6119c051950707aa001c0b181b28483057498340ff8ad603fc6324199819e089c0cc423f897e03a2113c0cf00fa057408c41df8e2634e20ecc077019e057403e924e8333057447d41198fba4d4a06bc6bd0f9e19da067c23502ba035c11f80cf033208cc36986db0eae06341138a39002a14a452180ab10f2137c2eb84610a8e077c24381d9096e18dc24a848300fa24941af91bd176a509c08c422781fa092c11342338eae090428185070cb208ca120c569032e08cc189423f82ba033c11a8240819f057411f40ab8a52290c2828879019e02aa0d0c1a1293508fe06b824d047d092e2338550847f08fc12b87dd0495095e06b819908ce1f742a8807d01fa471211fc7dd047d092e03e93a0847f01f46b740d782ba01c406b823500fa483a0e5c4bf1d9603a446840fd8eae09ec25f80e911a2236c0e580fc84531f749df408986ee0222113c07d237907563ee9174807b002c01e41cf9a721c4c0e7419982ba01f40cc41cf804a159c675825704fa09ec0ea4199839e066411382a90495089e1148199047e073c3ab818d0dde1c4c113824b19d6159c01285e702d6095e284802b0da6379c04c828108460c042fd84af096e1794239837711ae2472125c077056d08a60e780d780fa035a0eac7dd23b1035e0388e1c81671d5c05986590452159c675802b01ae075425742498fba471201ec36b06e651ec0f28e8507960e9401e40af8eae02bc29794291a4652841748827053508863ab87ba8333073c03e815d043d057e0cc815e843f1f749d641f3802a06620afc6ef128e0054294815f1485066637789472072290c0f98198839f088411a81cf043e057403e822380e2483a10fc6ef02ba088c3ab8227047e1c5c124875719d6087a124c5090a5e09249dd93cb27c60b340128a8923a90926297850904fa1b4c0c682410056159c6f380990502108c18085fb095e12dc2f2837704b2236c46a88d312de11cc77693c8848301dc45f42238e262b9a0e7c2350445068642181a1039e0bb43d041f78cba07dc3ab8507127a129c2b1824483ef17dc56c4025804a07da110c2350442088e03e815d27490886154821f80fa01dc0ae925e83f700840fb416184fa130411194e10571054e18e8c24821f4cf438c9304802f031400b806b001a07ec37a92fb021e4c0c03d924701024c341e981fe821f043c998412ba64a1c6c982410f8a362ff206ed1950482491a062c6bf021e031400b806b001a037467f80810dde4c1c2e782d51df6003c2f0816123190376062810f002e01ac006808119fe04ac97f87192626152c0f680dd0a164c42095c4bd091e09f40888152821f0034095806b001a1c6c087800d00d61c5c0628017043e088468c827d01024c1c10a82d5262200541da91ee84434c6c98782d5002a01cc8fa421f801a01ac00b80c50e2e1bbc10f871719fe09f41108d19010209f498883b500f647bc358924084431bd43778843000616ec2b787ef06be132473e835d0a120f2c0d081cf069a1af210fc21f0102463210fccff043e346462684c312f63a4210fc843000616ec2b7952d121d037600185bb19d1031616c800c809b013416340178d7e037400680c5002e0376035871101ba4cf43ee933481bb1c5406e800d1b7208842a587dd261a0c1410f88dc848315448f942218e264c943ee9320843f202440382e08433210c2644017801a24a403586f7001a005c2a8811f80ea02048f74017801a01ac38a871305b204ac08f80030b76020498392ff002e463208fc7110e26))) (q (ReplayFast.packedGroup 6 0x1c067802500fe005c704950707aa21941af8377010217ac0a2939f00ca12a48df8279003e01d404a92108187021c00380cf004a01fc00b8e0906be02049d3939f00ea484400886b12542179c8df85bd024a08e2043c145000e033c01293b102c6007c0438e092a0e0f54432835f06ee01cc254922104f20256004810128f6295a043c007004a0a82019c6bf0066045c0038081045101060138086806700cc0678025012a01cc03e8017019607cc0204087810e030a019c03301d204440898117804a01fc0444113800e044c04092d682270094067800700fe005c0658113010246fa089c027091e3824a8383d510ca081c1af8377071615e4a7e84a90ca2196c1fb82790a2601b40fc940f020e093470584370a6e15d2088c07501d1022600b8e090112541a074c033004a045c074811104224b72088c025022208449cd91c70196077a088c0d727f2001c0678025022248542a893c704a617a47fb8499096e151c2c58e0b02fe361c151411181ae234c9fc827d097a044c48184950a12151c06780252446002408080ad0fc2508c0888ed6822f009407480732736009406b88d327f209f425e8af7022604449ef40e9800e00940a740338d7e00cc0748081027a36fc01280cf022e030c0e5413d827a033c015887900ea021c8f2413d80964a6a074c03301d201cc06780250fba07d2074c033012b033c01281fb25a6025406180b8812b033c0138086806700cc012817102d500ce019809501d2020404a80cf00e604f4358815a827b16f40b1827d027a130c16d82b1038504f6012813d019d058e0038025239a032c150415b804a0952074c0950102076204ac5bd019e087c0748075012a3874358824881d3001c067802525a64ec4074920d0d6246ec48794e1050d03a608b808301d202e60388016807b01d49044033806600f404ac0250196072a01ec033012a3a040408075019e094c10f8011007a454204ac03300ea033c56a828d0d62075202ac073242900ce02a8033012a033c01280cb002e01f403881cf274502560128189012a077a02ac0cf004a015400b815b01720f540b180111be6081c9714163a43237148ab415b81063a040f8414f8fba4f7202ac0cf004a306c02a813d8fba4f448e986b1244501560c6802504a6020c3ee803d23a5001e02a846f000d04d6a07813529f1049e38985fd029d0386a7c868707e5028e26d8232800f015434080068083455c2529180800f001c05180408187129407440a38102033c02a81f30e02118c0128e092a0e0f5409e80cb06be0ddc05191d1239e0c1416688668083033c02a800703e6010406591bc808301540658007019e07cc12440078082001a055c20701c101067408054800f001c055802500aa032c8de80812395001e055800700aa032c0208081236d010601291c701960152003c0ab00aa001c02080cb01020922020c02502b602542de812704f612fc02081c311aa030a093c02501b9028e0cd8162812b032c8b740078416020410580ab019e015412584650056001c00e84650056001c04a8257019616f4a8383771c120d7c05183d5005647048be8e73123a248c450889d024e06d4a7e81ad036207ac32881550bc2079a12bc0cb22d9092e06591b8841702ac02a80250fba032c8e9409587aa081c3cc857929fa194404a8243037907c60749282835b196c10581ac82731a0c2ef40b98172479a055c0551c120dcc0558055019e01d40f880812a0e0ddc704835f0272483a0f8c0ab00ea07c209cc2e5003e04e20f8c0cf00aa0204a8383771c120d7c00f82571c3902ae02a8e81004a033c02a80ab2a0e0ddc704835f003e07c412584a9243e09e409cc1392a91095eaa482e50273040400495071c120e841ea801f0271092ea8383771c120e841af83d5003e12a413c82552a92002408081399c16295c27284e3040e15e421b813929f907c670483d52a0e033c012808301d2095c039802506be092c1bb939b03e24b4c4c484a9096e09e41ca8162849701cc94e40e987aa38241038da307ee53f2055ce0906e63824055824b01d21ac412a921e81d303a49e7424daa0e38241d0838b0629092e1af824b0146093412bc073275d093603981f1a7364ecc2de851503e1092e03993a2815700cc94e80b900e6479a02ac6bf004a005c055805500fe01f4038920d0483005416a40558d7e01540128227802e009403f807d2735015635f8025002e01fc02a422580fa089202ac241044e009400b80cf08d201f4038920d0aa246ec25f827b01fa156494e8055008216ec49285b50bc222d2120c6bf0157009400b80ab1909071e38982df038e034a119c71305be034a113c025002e01fc35f82270156009400b80cf00fa46ec9d793a3014609ec0dd802b0e264ecc96993b506fa362c13682d1039e0622113c6bf004a005c067807d27461ac4112c071241907ee96984a5241907d697584a5244507ce23189a283bf01f400b40ab804a005c03e80aa83b30094074414da73648340a691ba839f004490640ab815600940e5c07f002d06860388199a74221e490940ab804a1afc05541898d7e4a7205cd16f01724aa20a4c081276d0276493809d0ad9033e0a48025019e005c03d8681010211bc15d41638e96210c7ac4149804a033c00b8681004a052401280cf002e11bc0b18025019e005c23780790155) (q (ReplayFast.packedGroup 6 0x14c058808b01464ed438980cb02a1028e02980b10e26032c0a6405ba6fa01cc90340538d7e034c045803100561194029851902e2057a029c0d30116014c96c805981024baa029c08b0246034c097805301460164152805b006200ac09e93b5255e474c9b493dd04f6130c4e281751d362dbc2dd8377042e13c429b85b706ba06a40a8413d8062022c09180d3025e014c0518059054a016c015808100fe4d4c9df92a3238a179c09e93151d36130c0ba85bb06ee2dbc2db835d042e13c40d48536827b4efc9518b0f238901660b693a080a704bc09180310056014c00e905280a70164029412f8d7e022c01886b101a604bc09dc171276904be04580310d62039e040813c81474df40409392811700c4015808b01461c4c28b80c3017f008c2e681d08147022c01880a3005a02fc2dc403d810200f205fc03100561a0435f837128e6388c16f835b082a1104157838f01ce115419140a3a012076ca4c806d0e3602fa045c6bf0062071c0458123014608d40038681044e0544948919d26a204bc96140a38146071c01840c5846a02aa051c0d301450166018802b0e360f041c4838301de02440d7821d00b1014e018802b0e360f041c480ef0276031402940a38156028a09dc031005617dc2fe82af02e603c2062c02b062203fc19b40ab8d020542051c031014602ac99f40a3846a00c405192cb015704ec07740a38146022c34080c500fe048c055413b85be06bc03040ab806200ac9b993b123764a7438d80ef0782130c14183770bc208c2051d36f0e3608d4340806b00fe4e6a045c08b046a02aa045c0a300621ac411a800701161a0429140a38062028c09d816101a600c435882f126e504ee01886b102c201d409d4161806200ac38d80ef0782026c0b1838900a71b7402986bd0b9a071209dc08123fd034e0698160816300c4015813b0e26159c6ce8fb70bfa02c20a8c08102a1034e04880310322197c10d816301a652042db416183ee058204ec09d0b71058e018802b02c5058601885671a72367437885fd04d219242e681610a01032e018802b019505c604080732445058e28b85fd0bee00c40c280d282c31a2465e415fa76a04f603a9212806304f43ab803108ca07dca2a413d827a00c40adc3710e7d054603e800c827b04d4340809782b60032047d26300fa4932018c235026a04f40a8808f048e00c44368096811f1a04062808f026a01dc0a8408f81de00c438d83c119e204d40ad808f1c21056e03e807724b905460679254829f006c16a413d8d0204f20a6c07f018904f603b80c482771b6c36985f703cd04d634086bf1251049e1c1838901d601b41fc84c8817b0a2c05e806c812f018416f809682271a0408941238ba6067c2fb8122824b1d5405c4123838207941b98d48822713cc089411f8506320a08bc01300ad044e03d817882230e8c14940f7855a03da07fc34302f5014e368805281d752640d340e98e36048a00ac01502bd039603f811e81c31d2c33b40d7838203aa003c22f000d032e0488517018717dc09340b9aa160f4420e945c80a719fc02985b6812319342c4408b8d7e47e202ec6bd06b1010600380810d7e4d3a01fce9d283e3bb2019ccf526c1001e0208025017200cc3408017019e1afc003808b01ae00fc08b888500e205349cd8161135a17840488188800f009405c80330d02005c00381e900ba1afc04440b9811600fc020802500661a0400b8469019e1afc045811700e24e8c906802b0022154443c818923764e6c09793b48067022c01f80330115029e03a920e8067009435f8033022e4eba045c08b0066001c01280a727a9021e09a80e0808300940208681002e01f40438041011607a40128681019e005c35f80b900fe07ec9cd40b9804a02ae34080b881171a04012801700fa009434080170d7e001c044c07f2761010601980250d7e0104974808125a9010604380890102022c05580cf0d7e00cc01293bb0082483c12681ca8083033c35f803301ae234c061939d0082009405c40c38a1a240a045c0810156022c06786bf006600949ce8041039502ae0198007014f1afc0a440898066001c01293d50d7e00fc9d74087810e022401280958d02072a044c0870102033c35f8095010e00cc01293bb01124b54053857108ca00ac03f8017040e093429b80aa812b009406180170d02021c04080250186005c0438033011211940678033000e1afc70483d5276e4b541038579012a032c0d5865102a246f2061c07f010d029645b864b0c02157c07f4095819e1afc019827d0022483c1da80a52771022635f93a4810f021c0198025019e022400b8681012a01cc35f93ae812b00cc067802501961a049e7921f0d62472a044c6bf00fa06349d793a325a611a430088b70b6a192c32a85bb00e2173c2e38245241a4e6c12181050aa203948dd830105b5021e0198025000e4f54032c6bf0d020a82019c6bf000e0094019803f0102053a01fc02500fa0222019c033022e001c1144033827601940198007019e02d401293b1217e07cc8dd80cb002e01c4906803f002a379c9d140658066019408b8033010e01942f58161000e033c01280d727f22fd44c289a12736471c25b854700e601f490a80171c16508ca8383d510ca097a043c03300ca033c012808900fa01c49d1939b241a00443588189142246ea032c0c3010e) (ReplayFast.packedGroup 6 0x4400c871b00620aa43ee815e8023020400880d50031004600c871b0552003c05b8031008a01642df802f00221f749e392eb255e28449ee40458e360aa406e400f808a006402580b7006200b40078059011a4edc9dd93b9237a0a0c1da9457241d0236040804b816e011400c802d0e360aa49eb93d900624ebc00793db239601649ea87bf073a0a0c74784b7119a20544ba898b0a8e0b4a022d4570fba006438d82a90062039c017c7dd027500660618019005e04dc666402f81b600660258019063e1c642df80c7005e4e949dc92d5277a4ebc2f98ef1273a142c25a85b1237a02349db402f8032031c0258093018e333438c85bf005e04b4091804500bb02049eb4045999a031c13c8045059a08dc46693fd01024f6c9ea818b2789011616680c7199a2f241c483770e3216fc08a811101d60efc1fb835f0476054446681ab114207ac04081550be64f6a017c7190b7e4d849b5936d258e17cc778806126aa0a4428581928033012c00c93bb274a4ee401793af0a9601d49079457273a142c0f68acd276e46f4a058148805f012c00c80b700521d5c0578149261a01749ce80610622011407f8107005d01163ab804b274a058402288d1047e46f202ed45704450066025801900ba024e04093ce80bb02bc03e93208033012c00c805d01024f6a02ec0af1a850066025805d028a17cc3058019028a00a4a4c80610622028c0818bc101c6037ca8385470125028e07b82f91b0605441ea82b31b2500660a28059293202bc00c802f00c200a41888250805f370c0578757005252640308311027a03fc5e086ef1cd6040c09940198be6051402c802928ae00bc17c8dc3003203e4a2b80af293200a4030844f08aa0c4407f81e103062f0468a8c1f170e042c17e811b014636ca02ec04b00ba03cc091c08125d1017602580b7015e1d5c02c802900c20c4402e80ff020e048a02ec0610622115401480b7071a01140a68e6903ca23341a7805d27fa049c2f1412382464bc2093c0e30be2151c165849880b30454030404b8096087c02587dd00b202049e840598fba018412980af027a01f4095404b8096333409b80b70096016438c85bf199a3bc4030811505221f749e093bf25b24e8454291c480b3012c05b8ccd04f21c642df80c70ea20c7c03083510f6a151c3ee805904720d7c097404b81b6012a083c029293239ac5e08107024d012e02581590fba4f0c9e08029276a018408a93bf00ea052c0cc416180c20c440a64159809602dc3ab81490fba4f0c9e093bf0f7e00a43ab8149277e02bc98a949900c20c440ac860b25b203fc5e085eb020e00e48e282831ad905660148045029a4714468823f034105363d189051cd1012e02580db8e960524a4c80610e0a000c421856f0fde13240fe80e901b505260148715022a049c1e0404b816e012c3ee80f3029202049ef414980520184188814902a1052e28581ec82930b34704835f047601642a380e3020605c202cc8cd27fa268402c40f39c5a0542025c061022a0c4422a844f0052526405b8757015e370c09e86ef0fba03cc30580ff178209bc085834b020e040c025813382660072025c0af08d6012c051818303c236b416681490bd636cc60f8b871a2a0e6c0e6811b040a26320a4d2f525e603ec8c340f38052018408a813d0dde0c4422a8e3b071a1e8c734804503ca01741af8279069e08e406f88cf041e25dc07987ed106e209c376850900e60524a2b814b27ca476c249815882970b343b64149a45648a44d7922682670dcca3d8133104e0b2209ec0af062200a42df81dc826f1d44030870510861f3c186412f9c120542096c7191de103be03f8224818f03bc6e140c3862e00a4061812d025e1bd438a81ff058629141e38bc1069601b41c18af1018e09ba097c12d01860c5c0148d0d0a3a26041c480ff00da0eec1ad83f5057d04b618b838d1cd234340eb86f5075207ba031c1010012018a091d2ef25da4b5407d9182822b1c5410040ef8e3215ac18f80ef18c903ee260839c81e70af45b9816e80bb1ba402e40ef8052038c08a827281d30ea4155812d06a2038206ac71b01a7026c03040cb80ee005a061c3170172542c3678e650dea0e24096851c817f142c56640b78d7e00ca020c02500824d82049c1eb15ad0176049816e806700cc02e868125ee08d4058c07f269902862e38748810f1c54160405f8b72017c2db404f88d2013a02ec05d015600ca02fc5e10141017611a8032809f021c2db4045871a03540fe8045041a0172022c021008a345c0c0804f049e1812019c2b50102017c0578032814b0f24a6240a38baa176411581970cb2349a02fcc910fba01f497e405380a600cc340805e80a70094029408b81f622b202fc1510d7e4d32029c235034a4d1201fd2a30022498a018c75908a500be43c80f6805b017c074400f801e03ca015c14900031afc00086010b7206ec016800102ce00bc37a86010b72192c2da85c7040600c40158243095e16842cd8db109ae12dc05280ef046a06ec6d580530116001c9b39365269a4d8c01f91a3060a04da045d38d26e646c49c89343073a4e3a029c0010c02415c11a814c807f052c9ab935926b600fc9a4400180a60004340808b0dde014c018802b0b9e0b7c77d81b9055e17f425084230b3e1212045c0b700a71afc029803100561c4c28b80c3017e)))) (q (q (ReplayFast.packedGroup 6 0xba022c02b00b600d4013c081005d007600d8469281e009c027801c80571a04009802b08d21b7c02280510087014c000804280a71afc000803500dd014600d8045002e01fc35f802f00a600d49cd81e92761011601d87191792333418f9053071203fc5e080510089018e3fd872a8093001403b404580762a42005d47b03ca03040078469007655140054043846a00bc04086bf26e100ee01480148023004474087050e961a04704950708de02bc1ea8067108620bc210803b0086063c1a6804500c6000a021c7870f0216744d2403baa0e1d2c1ea8e09108620bc21084c91c12541c1d0822d016500463408e092a0e1d2c38384630022086200dc057011a090411a85cf226a09aca3e85b505be195400d81950086038c035803b005d006e38582d528fa08d42e791350036005c16f821504d6121402480c901c601ac036c07f005d01ae1888060808f08e42f3827d04f6011a026c09926e901060e48014807701fc692402f811e4e2c004c6810d7e002200fc02f003100260a89372800b15443498469012201ac004801f000a02140808093071d0016004806b008202141ae811d06b2001405080ff088e00ec31381bf0149007e1b3845506b20d6c051801480130104004801f070a025c1ac40098df200241ae835b071601b402682c480db01ac01a806d00d600d423480a8801301ac01a804108d2002405380a9800e4d3a053c041001201ac01a806d8232001c0354009800a1be400483c7077601b408682dd12d20b0c0be81a2814b04040048ad3025225a2050c0a106b2028e05183a5074600ea051c415001203d403683f115a50286080800507de025c1dc815700d9025e1d583a9007501ae23386f7008201ac04b84690122119c03f938a812f119c37b804100d601fc04b4093800a024a04bc46708d202440474093883a107c06f406787aa249a020c46708d2024437c80b900ce024c020807681270214033c3d50126115400280670202037c1048eb508d2024441f4093800a019c08080df041200241ea835b10ca01b40e983f515a5019e03383d510c9019e05286f9017211a4048800900ce0c8403683bd03a611c45694067800a118c233800906860d1c086834100ce02b4054859b0d16038429d40918de61bdc05d800e80ef00fc03b9256811b053c00a403f846a023400a8681293200fc04b8681011a0054a4c803f12510236042823502264952042c013019d01be048937080b71c642df404180f2340c9b9401180225182010c22f046a003a00fc44500420e140bf816f17ca05a2008c0110026010400f805b006a046202dc013010a005200fc007002301043ee809300de007c04680110e32016a037c041011a024c00887190fba496c037920681271c64020808f008201fc040809281371bd43778dba80ef1f7492d40418e32010403b87190082023400892050dea026c9ba80b900e24c0a04dc71900820234008807324090106009800700810236046800701360234009804081371f740468013013600d435f93528137001c04640918026001c9a5408d811a024438c809b0fba02bc03e93048137023438c808f0102024204cc7dd26f90246048808c81271f7438c878b26fa049408740918e321f7435f937c811f1f749c9408d811a1c64047937e803f007c55c408f8e3205749ba8717270e1c449ca84bd272e1bdc0478903123a4ff413092cf00f2495c632856b281e01f40399303240a02640de408f8e321424632807924ad023638c8077a71601dc9ba871900f6495c042c3d3157101de38c80812715007e0668c650ad605dc18e81530442007c41487b701c61ddc2e8400b83ca01dc09f819f00160b5a012c013004901dea3d837301ae174c25d84fd0285015e0038013016d00d60038034809f02440274035855a00ce0098032804f009c23485510122081c04285ff0bf203c40828034809f013c10386570142007c0788109006901562a580be802702340ae808d00ee02bc02a805700261f7498a807124250156046807700aa02bc98680570026088a03bc08d00ee015c00980af00fa06ca03bc0570026015404680af00ed02360ad8e1700ae004c025407780fa036202ac11700aa0f54330816480ab056c08b8235009500f602a803d2735018e11e813880bb12f402e40558102015202ec4bf237d012e07780e5001901163a58db0807f076c05e403b803e018a018c22f0029003e0078014805b01f40584015802a1a04016802b82a200b401586bf12524972017c887023d00b611a80148057005434082350195005600a802f005a49ac03f924708de331200ac02f005a00ac00a402f806202043ee802f0d7e498a018c02f005a00ea017c07b00f21f7401686bf276900b6016802f02ba497c0578284805f02bc016828502ba02bc0a3402d805e02bc0ae802c805f01e40ae80af00ee3082016c7dd011d00ae23780ca8033248c109401580f201ec9d740118dea0052007c0191192006438d82a900620044007805d2771003e008800f016e006438d82a9006200b49d7939d0a1600bc35891bd00fe01ac0308e09022a0d7c249802a805f00c438d82a9014e4eba016c0b70022003c00c871b055200b404093d9278a018408a809b27aa28948e5401180321c6c06980190e3600c400780b7002216fc05a802f00b205ac3ee803f277e471450892d8805f) (q (ReplayFast.packedGroup 4 0xc00f801b27024e0c07d91ad00620014015401f806a004200bc01b0012004400b80b7006a4e1400cc6810042054200bc01b022e01cc90b40118012006c35f82350d024e6c03f930680131afc00480190022015c9bb401180121afc00c8011003e0054002805d00be19743308089002d007e35f802d0d7e11a4022807b24c10066004823501020192008c009001a1afc908868100fa47d2004c009046a1afc340804a801308d401b80390d7e045c05b81e9002200240a5937a8023045c05b86bf097a005400280190a16240c0f6891d0022470c4ba84b50506018a00cc01501fa1afc8dd929d003e00649698d7f02c100e625e811700fa017c3308016806f08d400186bf01564ecc3408c58801b01d403882350d020032016c2352761004635f93c28007006c0098002800f01e401f400380221afc0018235005a005a001c0390022001c01d800305be171c02780f1033a16cc01b404f8daa01b400185c7108611a4a4d865d013e026c04e403b846a005a01cd499002a021c09886ef0e32018422780390076075c14a80e8807308d401c834b0206525423e812080770044a4c801500c20c44734803b178101160148518803b004c00e402b8d7e4dbc0399200803b1afc022804f003a001c9a6401d826a03f4015801d0395013e015805b012a) (ReplayFast.packedGroup 3 0x435f806f000a001c35f8001002a045c004920a800b001c00086bf27564e9c9cc800327520f6c234800b241600148dc84c300224dc4014804526960a0c776897d00c201ac34094991afe040c0a68bc080231afc00093a72372130c00180130282022c9a5897d06ee22ec6bf835906be011a005c0070d7e00049cc93a700064ea41ed80830a2a00249b8801326960f140c34009846a1afc0008007275a000c9d493990a2a020c29f82df00c2002c340949908aa4a6c0f1930900d203440db8c630ff2319a003c011000e006c00b80110012006405b4009802e002423480450d7e08d401e40178d7e00cc00b80110012))) (q (ReplayFast.packedGroup 2 0xbc001950706b20dc40e54003846a006c003800b00ae00bc040800900061afc9bc937b26de01548d5400b800e015c0178081001601ec024400b8d7e00348ff40078002001c00a811501d60e241c18001000e005408a86b48013010c000800700b20052003c02300010016020836501d9000600d80c5000e) (q (ReplayFast.packedGroup 1 0x2bc013400580020204017807d015e4c0a001c003004a1afc3ee807d26f9000e0578c36800308d400e800100060d741ac80070e2a0012003c23500ae) (ReplayFast.packedGroup 0 0x570006004c000800e8007000435f804d000e05440018004800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41246 : (runProg 6 (evenMask 217) (s41246,get4 s41246 0) p41246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h73 h89 h122 h123 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41246 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3006,Z6218,(R u65 Z19 65)⟩,⟨Z747,Z4116,Z6961,Z747⟩,⟨(R u32 Z1573 32),Z5070,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2230,Z5571,Z2230,Z2230⟩⟩,⟨⟨(R u5 (R u1 Z213 1) 5),Z3352,Z6380,(R u5 (R u1 Z213 1) 5)⟩,⟨Z1003,Z4754,Z7179,Z1003⟩,⟨Z1756,Z5183,Z1756,Z1756⟩,⟨(R u112 Z2378 112),Z5765,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z380,Z3579,Z6572,Z380⟩,⟨Z1148,Z4863,Z7415,Z1148⟩,⟨(R Z1919 u69 69),Z5301,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2551 113),Z5871,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z600,Z3811,Z6771,Z600⟩,⟨Z1385,Z4957,Z7591,Z1385⟩,⟨Z2030,Z5423,Z2030,Z2030⟩,⟨Z2782,Z6074,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u125 Z3134 125),Z6264,(R u65 Z116 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4216,Z7010,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5097,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2259 48),Z5648,(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨Z290,Z3424,Z6422,Z290⟩,⟨Z1036,Z4771,Z7232,Z1036⟩,⟨Z1799,Z5206,Z1799,Z1799⟩,⟨(R u48 Z2410 48),Z5792,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3639,Z6604,(R (R Z480 u2 2) u9 9)⟩,⟨Z1195,Z4899,Z7454,Z1195⟩,⟨Z1953,Z5333,Z1953,Z1953⟩,⟨Z2646,Z5966,Z2646,Z2646⟩⟩,⟨⟨(R u5 Z638 5),Z3854,Z6797,(R u5 Z638 5)⟩,⟨(R u96 Z1440 96),Z4981,(R Z7650 u123 123),(R u96 Z1440 96)⟩,⟨(R u112 Z2073 112),Z5475,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2819,Z6114,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z3184 u58 58),Z6302,(R (R Z165 u2 2) u3 3)⟩,⟨Z922,Z4584,Z7070,Z922⟩,⟨(R u32 Z1642 32),Z5133,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2316 u61 61),Z5685,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨Z310,Z3460,Z6464,Z310⟩,⟨(R Z1090 u81 81),Z4792,(R Z7305 u123 123),(R Z1090 u81 81)⟩,⟨Z1828,Z5234,Z1828,Z1828⟩,⟨(R u48 Z2461 48),Z5816,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z509 u73 73),Z3672,Z6673,(R Z509 u73 73)⟩,⟨(R u96 Z1229 96),Z4916,Z7491,(R u96 Z1229 96)⟩,⟨Z1974,Z5366,Z1974,Z1974⟩,⟨Z2677,Z6005,Z2677,Z2677⟩⟩,⟨⟨Z688,Z3879,Z6824,Z688⟩,⟨Z1500,Z5016,(R Z7680 u123 123),Z1500⟩,⟨(R Z2159 u58 58),Z5501,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2843,Z6146,Z2843,Z2843⟩⟩⟩,⟨⟨⟨Z187,(R u48 (R u32 Z3284 32) 48),Z6349,Z187⟩,⟨Z967,Z4737,Z7112,Z967⟩,⟨(R u96 Z1658 96),Z5161,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u125 Z2340 125),Z5713,(R u125 Z2340 125),(R u125 Z2340 125)⟩⟩,⟨⟨(R Z348 u69 69),Z3512,Z6540,(R Z348 u69 69)⟩,⟨Z1127,Z4824,(R Z7360 u123 123),Z1127⟩,⟨Z1860,Z5269,Z1860,Z1860⟩,⟨(R u112 Z2480 112),Z5848,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z548,Z3738,Z6741,Z548⟩,⟨(R (R Z1330 u25 25) u58 58),Z4933,Z7539,(R (R Z1330 u25 25) u58 58)⟩,⟨Z2013,Z5395,Z2013,Z2013⟩,⟨Z2749,Z6044,Z2749,Z2749⟩⟩,⟨⟨Z718,Z4024,Z6893,Z718⟩,⟨(R u32 Z1523 32),Z5052,(R Z7813 u123 123),(R u32 Z1523 32)⟩,⟨Z2189,Z5547,Z2189,Z2189⟩,⟨(R u122 Z2985 122),Z6182,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u57 Z3015 57),Z6240,(R u65 Z62 65)⟩,⟨Z764,Z4152,Z6972,Z764⟩,⟨(R u32 Z1577 32),Z5074,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2238 u123 123),Z5576,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨(R u5 Z256 5),Z3392,Z6386,(R u5 Z256 5)⟩,⟨Z1015,Z4759,(R Z7186 u123 123),Z1015⟩,⟨Z1761,Z5188,Z1761,Z1761⟩,⟨(R u112 Z2388 112),Z5770,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z386,Z3596,Z6578,Z386⟩,⟨Z1167,Z4867,Z7425,Z1167⟩,⟨Z1924,Z5309,Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z5879,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z616,Z3818,Z6779,Z616⟩,⟨(R u89 Z1397 89),Z4961,Z7601,(R u89 Z1397 89)⟩,⟨(R u48 Z2044 48),Z5430,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2786,Z6080,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u125 Z3147 125),Z6272,(R u65 Z126 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4240,(R Z7029 u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1627 32),Z5107,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2273 112),Z5666,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3432,Z6429,(R Z294 u69 69)⟩,⟨Z1040,Z4776,Z7257,Z1040⟩,⟨Z1809,Z5215,Z1809,Z1809⟩,⟨(R u112 Z2430 112),Z5800,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z497,Z3645,Z6612,Z497⟩,⟨Z1199,Z4903,Z7462,Z1199⟩,⟨Z1957,Z5338,Z1957,Z1957⟩,⟨(R (R Z2651 u50 50) u51 51),Z5977,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z660,Z3861,(R Z6804 u123 123),Z660⟩,⟨(R u96 Z1450 96),Z4998,Z7655,(R u96 Z1450 96)⟩,⟨Z2084,Z5479,Z2084,Z2084⟩,⟨Z2830,Z6122,Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z175,Z3211,Z6318,Z175⟩,⟨(R Z930 u81 81),Z4632,Z7077,(R Z930 u81 81)⟩,⟨(R u96 Z1646 96),Z5138,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2326,Z5691,Z2326,Z2326⟩⟩,⟨⟨Z320,Z3467,Z6470,Z320⟩,⟨Z1095,Z4797,(R Z7318 u123 123),Z1095⟩,⟨Z1843,Z5250,Z1843,Z1843⟩,⟨(R u48 Z2467 48),Z5825,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z519,Z3697,(R Z6696 u123 123),Z519⟩,⟨(R u96 Z1238 96),Z4920,Z7502,(R u96 Z1238 96)⟩,⟨Z1984,Z5375,Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z694,Z3883,Z6842,Z694⟩,⟨(R u89 Z1504 89),Z5028,Z7749,(R u89 Z1504 89)⟩,⟨Z2166,Z5506,Z2166,Z2166⟩,⟨Z2865,Z6152,Z2865,Z2865⟩⟩⟩,⟨⟨⟨Z191,(R u112 (R u96 Z3310 96) 112),Z6361,Z191⟩,⟨Z972,Z4742,(R Z7143 u123 123),Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5165,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2349 48),Z5733,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z353,Z3528,Z6545,Z353⟩,⟨Z1131,Z4842,Z7370,Z1131⟩,⟨Z1866,Z5274,Z1866,Z1866⟩,⟨(R u112 Z2484 112),Z5857,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z559 u73 73),Z3758,Z6750,(R Z559 u73 73)⟩,⟨(R u89 Z1338 89),Z4938,(R Z7544 u123 123),(R u89 Z1338 89)⟩,⟨Z2018,Z5401,Z2018,Z2018⟩,⟨(R (R Z2756 u50 50) u53 53),Z6050,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z723,Z4052,(R Z6915 u123 123),Z723⟩,⟨(R u32 Z1533 32),Z5057,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2203,Z5555,Z2203,Z2203⟩,⟨(R u122 Z2991 122),Z6188,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z3074 u58 58),Z6246,(R u65 Z66 65)⟩,⟨Z770,Z4172,Z6976,Z770⟩,⟨(R u32 Z1581 32),Z5081,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2242,Z5584,Z2242,Z2242⟩⟩,⟨⟨Z263,Z3397,Z6404,Z263⟩,⟨Z1021,Z4763,Z7203,Z1021⟩,⟨Z1770,Z5193,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z5776,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z403,Z3616,Z6584,Z403⟩,⟨Z1180,Z4876,Z7429,Z1180⟩,⟨Z1936,Z5318,Z1936,Z1936⟩,⟨(R u113 Z2602 113),Z5930,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z621,Z3825,Z6784,Z621⟩,⟨(R u32 Z1418 32),Z4970,Z7608,(R u32 Z1418 32)⟩,⟨(R u48 Z2050 48),Z5455,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2797,Z6088,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u125 (R Z3154 u121 121) 125),(R Z6286 u123 123),(R u65 Z130 65)⟩,⟨Z894,Z4408,Z7053,Z894⟩,⟨(R u32 Z1632 32),Z5111,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2280 112),Z5671,(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3437,(R Z6444 u123 123),(R Z298 u69 69)⟩,⟨(R u5 Z1045 5),Z4780,Z7272,(R u5 Z1045 5)⟩,⟨Z1814,Z5219,Z1814,Z1814⟩,⟨(R u112 Z2434 112),Z5806,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z501,Z3652,Z6632,Z501⟩,⟨(R u32 Z1206 32),Z4907,Z7468,(R u32 Z1206 32)⟩,⟨Z1962,Z5355,Z1962,Z1962⟩,⟨Z2663,Z5990,Z2663,Z2663⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3866,Z6810,(R (R Z669 u69 69) u73 73)⟩,⟨Z1466,Z5004,Z7661,Z1466⟩,⟨Z2110,Z5487,Z2110,Z2110⟩,⟨Z2834,Z6132,Z2834,Z2834⟩⟩⟩,⟨⟨⟨Z179,(R u125 Z3251 125),Z6326,Z179⟩,⟨(R Z934 u81 81),Z4692,Z7091,(R Z934 u81 81)⟩,⟨(R u96 Z1650 96),Z5148,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u125 Z2331 125),Z5696,(R u125 Z2331 125),(R u125 Z2331 125)⟩⟩,⟨⟨Z334,Z3495,Z6478,Z334⟩,⟨Z1114,Z4804,(R Z7330 u123 123),Z1114⟩,⟨Z1847,Z5255,Z1847,Z1847⟩,⟨(R u112 Z2472 112),Z5834,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z535 u9 9),Z3708,Z6719,(R Z535 u9 9)⟩,⟨(R u96 Z1245 96),Z4924,Z7506,(R u96 Z1245 96)⟩,⟨Z1994,Z5381,Z1994,Z1994⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6024 u123 123),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z704,Z3976,Z6859,Z704⟩,⟨(R u89 Z1509 89),Z5036,(R Z7774 u123 123),(R u89 Z1509 89)⟩,⟨Z2171,Z5524,Z2171,Z2171⟩,⟨Z2878,(R Z6164 u123 123),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3328,Z6366,(R u5 (R u1 Z199 1) 5)⟩,⟨(R Z984 u81 81),Z4746,Z7153,(R Z984 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5172,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2360 48),Z5746,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z359,Z3536,Z6552,Z359⟩,⟨Z1140,Z4848,Z7379,Z1140⟩,⟨Z1870,Z5284,Z1870,Z1870⟩,⟨(R u113 Z2507 113),Z5861,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z564 u73 73),Z3762,Z6757,(R Z564 u73 73)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z4943,Z7569,(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2022,Z5406,Z2022,Z2022⟩,⟨Z2770,Z6056,Z2770,Z2770⟩⟩,⟨⟨Z737,Z4068,Z6938,Z737⟩,⟨(R u96 Z1547 96),Z5061,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2208,Z5560,Z2208,Z2208⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6200,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u122 Z3092 122),Z6256,(R u65 Z70 65)⟩,⟨Z774,Z4196,Z7001,Z774⟩,⟨(R u96 Z1601 96),Z5087,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2249 48),Z5603,(R u48 Z2249 48),(R u48 Z2249 48)⟩⟩,⟨⟨Z286,Z3417,Z6413,Z286⟩,⟨Z1029,Z4767,Z7221,Z1029⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5200,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z5785,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z471,Z3620,(R Z6594 u123 123),Z471⟩,⟨Z1187,Z4887,Z7446,Z1187⟩,⟨Z1946,Z5325,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z5958,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z628,Z3829,Z6788,Z628⟩,⟨(R u32 Z1426 32),Z4974,Z7643,(R u32 Z1426 32)⟩,⟨(R u112 Z2065 112),Z5469,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6106,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3179 u58 58) u61 61),Z6296,Z160⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4536,Z7061,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1637 32),Z5122,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2287 112),Z5680,(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨(R u5 Z303 5),Z3454,Z6460,(R u5 Z303 5)⟩,⟨Z1072,Z4785,Z7299,Z1072⟩,⟨Z1819,Z5226,Z1819,Z1819⟩,⟨(R u48 Z2456 48),Z5812,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z505,Z3660,(R Z6648 u123 123),Z505⟩,⟨(R u32 Z1216 32),Z4912,(R Z7477 u123 123),(R u32 Z1216 32)⟩,⟨Z1970,Z5360,Z1970,Z1970⟩,⟨Z2673,Z5998,Z2673,Z2673⟩⟩,⟨⟨Z677,Z3875,Z6820,Z677⟩,⟨(R Z1490 u61 61),Z5012,Z7668,(R Z1490 u61 61)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5495,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2838,Z6138,Z2838,Z2838⟩⟩⟩,⟨⟨⟨Z183,Z3264,Z6334,Z183⟩,⟨(R (R Z958 u17 17) u51 51),Z4733,Z7103,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5152,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u125 Z2335 125),Z5704,(R u125 Z2335 125),(R u125 Z2335 125)⟩⟩,⟨⟨Z344,Z3503,(R Z6488 u123 123),Z344⟩,⟨Z1121,Z4812,(R Z7341 u123 123),Z1121⟩,⟨Z1852,Z5259,Z1852,Z1852⟩,⟨(R u112 Z2476 112),Z5839,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z544,Z3715,Z6725,Z544⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4929,Z7526,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2004,Z5390,Z2004,Z2004⟩,⟨(R u125 (R u113 Z2725 113) 125),Z6036,(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨Z714,Z3992,(R Z6872 u123 123),Z714⟩,⟨Z1519,Z5043,Z7799,Z1519⟩,⟨(R u122 Z2179 122),Z5529,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z2891,Z6176,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3337,Z6372,(R u5 (R u1 Z206 1) 5)⟩,⟨Z989,Z4750,(R Z7168 u123 123),Z989⟩,⟨Z1749,Z5178,Z1749,Z1749⟩,⟨(R u48 Z2364 48),Z5758,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z374,Z3569,(R Z6562 u123 123),Z374⟩,⟨Z1144,Z4859,Z7403,Z1144⟩,⟨Z1899,Z5292,Z1899,Z1899⟩,⟨(R u113 Z2516 113),Z5865,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z590,Z3794,Z6765,Z590⟩,⟨Z1368,Z4950,Z7573,Z1368⟩,⟨Z2026,Z5415,Z2026,Z2026⟩,⟨Z2777,Z6065,Z2777,Z2777⟩⟩,⟨⟨Z741,Z4088,Z6947,Z741⟩,⟨(R u96 Z1558 96),Z5066,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2219,Z5565,Z2219,Z2219⟩,⟨(R u57 Z3000 57),Z6209,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3009,Z6234,(R u65 Z23 65)⟩,⟨Z748,Z4124,Z6963,Z748⟩,⟨(R u32 Z1574 32),Z5071,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2233,Z5573,Z2233,Z2233⟩⟩,⟨⟨Z247,Z3355,Z6381,Z247⟩,⟨Z1005,Z4755,Z7180,Z1005⟩,⟨Z1757,Z5184,Z1757,Z1757⟩,⟨(R u112 Z2385 112),Z5766,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z382,Z3589,Z6574,Z382⟩,⟨Z1160,Z4864,Z7416,Z1160⟩,⟨(R Z1920 u69 69),Z5303,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2552 113),Z5872,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z612,Z3813,Z6772,Z612⟩,⟨(R u89 Z1388 89),Z4958,Z7592,(R u89 Z1388 89)⟩,⟨(R u48 Z2035 48),Z5425,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2783,Z6076,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u125 Z3139 125),Z6268,(R u65 Z117 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4220,(R Z7014 u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5098,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2260 48),Z5649,(R u48 Z2260 48),(R u48 Z2260 48)⟩⟩,⟨⟨Z291,Z3427,Z6424,Z291⟩,⟨Z1037,Z4773,(R Z7236 u123 123),Z1037⟩,⟨Z1800,Z5208,Z1800,Z1800⟩,⟨(R u48 Z2411 48),Z5794,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3641,Z6606,(R (R Z481 u2 2) u9 9)⟩,⟨Z1196,Z4900,Z7455,Z1196⟩,⟨Z1954,Z5334,Z1954,Z1954⟩,⟨Z2647,Z5968,Z2647,Z2647⟩⟩,⟨⟨Z647,Z3858,Z6798,Z647⟩,⟨(R u96 Z1444 96),Z4992,Z7652,(R u96 Z1444 96)⟩,⟨(R u112 Z2074 112),Z5476,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2821,Z6118,Z2821,Z2821⟩⟩⟩,⟨⟨⟨Z172,(R u125 (R u122 Z3189 122) 125),Z6304,Z172⟩,⟨Z923,Z4612,Z7073,Z923⟩,⟨(R u96 Z1643 96),Z5134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2317,Z5686,Z2317,Z2317⟩⟩,⟨⟨(R u5 Z314 5),Z3462,Z6465,(R u5 Z314 5)⟩,⟨(R (R Z1091 u69 69) u81 81),Z4793,Z7308,(R (R Z1091 u69 69) u81 81)⟩,⟨Z1834,Z5237,Z1834,Z1834⟩,⟨(R u48 Z2462 48),Z5817,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z510 u73 73),Z3675,Z6674,(R Z510 u73 73)⟩,⟨(R u96 Z1232 96),Z4917,Z7493,(R u96 Z1232 96)⟩,⟨Z1975,Z5368,Z1975,Z1975⟩,⟨Z2678,Z6006,Z2678,Z2678⟩⟩,⟨⟨Z689,Z3880,Z6825,Z689⟩,⟨(R u125 Z1501 125),Z5017,(R Z7683 u123 123),(R u125 Z1501 125)⟩,⟨(R Z2162 u58 58),Z5503,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2861,Z6148,Z2861,Z2861⟩⟩⟩,⟨⟨⟨Z188,(R u112 (R u96 Z3300 96) 112),Z6352,Z188⟩,⟨Z968,Z4738,(R Z7116 u123 123),Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u125 Z2341 125),Z5721,(R u125 Z2341 125),(R u125 Z2341 125)⟩⟩,⟨⟨(R Z349 u69 69),Z3515,Z6541,(R Z349 u69 69)⟩,⟨Z1128,Z4827,Z7362,Z1128⟩,⟨Z1863,Z5271,Z1863,Z1863⟩,⟨(R u112 Z2481 112),Z5849,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z555,Z3739,Z6742,Z555⟩,⟨(R Z1333 u58 58),Z4934,Z7540,(R Z1333 u58 58)⟩,⟨Z2014,Z5396,Z2014,Z2014⟩,⟨Z2750,Z6045,Z2750,Z2750⟩⟩,⟨⟨Z719,Z4028,(R Z6899 u123 123),Z719⟩,⟨(R u32 Z1530 32),Z5053,Z7823,(R u32 Z1530 32)⟩,⟨Z2193,Z5548,Z2193,Z2193⟩,⟨(R u122 Z2988 122),Z6184,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3018,Z6242,(R u65 Z63 65)⟩,⟨Z765,Z4160,Z6973,Z765⟩,⟨(R u32 Z1578 32),Z5076,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2239 u123 123),Z5581,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u5 Z257 5),Z3393,Z6388,(R u5 Z257 5)⟩,⟨Z1016,Z4760,Z7194,Z1016⟩,⟨Z1762,Z5189,Z1762,Z1762⟩,⟨(R u112 Z2389 112),Z5772,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z389,Z3613,Z6580,Z389⟩,⟨Z1173,Z4871,Z7426,Z1173⟩,⟨Z1930,Z5311,Z1930,Z1930⟩,⟨(R u122 (R u113 Z2556 113) 122),Z5887,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z617,Z3820,Z6780,Z617⟩,⟨(R u89 Z1398 89),Z4962,Z7605,(R u89 Z1398 89)⟩,⟨(R u48 Z2045 48),Z5433,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2787,Z6081,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u125 Z3151 125),Z6276,(R u65 Z127 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4292,(R Z7032 u123 123),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5108,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2274 112),Z5668,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3433,Z6432,(R Z295 u69 69)⟩,⟨Z1041,Z4777,(R Z7263 u123 123),Z1041⟩,⟨Z1811,Z5216,Z1811,Z1811⟩,⟨(R u112 Z2431 112),Z5803,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z498,Z3647,Z6616,Z498⟩,⟨Z1200,Z4904,Z7463,Z1200⟩,⟨Z1958,Z5339,Z1958,Z1958⟩,⟨(R (R Z2652 u50 50) u51 51),Z5978,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3862,Z6806,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1451 96),Z5000,Z7656,(R u96 Z1451 96)⟩,⟨(R u57 Z2086 57),Z5480,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2831,Z6124,Z2831,Z2831⟩⟩⟩,⟨⟨⟨Z176,(R Z3234 u61 61),Z6320,Z176⟩,⟨(R Z931 u81 81),Z4644,Z7078,(R Z931 u81 81)⟩,⟨(R u96 Z1647 96),Z5141,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u125 Z2327 125),Z5692,(R u125 Z2327 125),(R u125 Z2327 125)⟩⟩,⟨⟨Z331,Z3488,Z6472,Z331⟩,⟨Z1101,Z4800,Z7320,Z1101⟩,⟨Z1844,Z5251,Z1844,Z1844⟩,⟨(R u48 Z2468 48),Z5827,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z522,Z3699,Z6715,Z522⟩,⟨(R u96 Z1241 96),Z4921,Z7503,(R u96 Z1241 96)⟩,⟨Z1989,Z5376,Z1989,Z1989⟩,⟨(R u125 (R u113 Z2712 113) 125),Z6014,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩⟩,⟨⟨Z695,Z3884,Z6856,Z695⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5029,Z7750,(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2167,Z5508,Z2167,Z2167⟩,⟨Z2866,Z6154,Z2866,Z2866⟩⟩⟩,⟨⟨⟨Z192,Z3318,Z6362,Z192⟩,⟨Z979,Z4743,Z7145,Z979⟩,⟨Z1712,Z5166,Z1712,Z1712⟩,⟨(R u48 Z2350 48),Z5743,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z354,Z3530,Z6546,Z354⟩,⟨Z1134,Z4843,(R Z7375 u123 123),Z1134⟩,⟨Z1867,Z5281,Z1867,Z1867⟩,⟨(R u112 Z2485 112),Z5858,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z560 u73 73),Z3759,Z6751,(R Z560 u73 73)⟩,⟨(R u89 Z1339 89),Z4940,Z7547,(R u89 Z1339 89)⟩,⟨Z2019,Z5402,Z2019,Z2019⟩,⟨(R (R Z2757 u50 50) u53 53),Z6052,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z724,Z4056,Z6917,Z724⟩,⟨(R u32 Z1534 32),Z5058,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2204,Z5557,Z2204,Z2204⟩,⟨(R u122 Z2992 122),Z6194,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z3075 u58 58),Z6248,(R u65 Z67 65)⟩,⟨Z771,Z4176,(R Z6980 u123 123),Z771⟩,⟨(R u32 Z1582 32),Z5082,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2243 48),Z5585,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨Z267,Z3399,Z6409,Z267⟩,⟨Z1022,Z4764,Z7208,Z1022⟩,⟨(R (R Z1787 u3 3) u33 33),Z5194,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2403 48),Z5777,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z404,Z3617,Z6585,Z404⟩,⟨Z1181,Z4881,Z7430,Z1181⟩,⟨Z1941,Z5320,Z1941,Z1941⟩,⟨(R u113 Z2604 113),Z5934,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z622,Z3826,Z6785,Z622⟩,⟨(R u32 Z1419 32),Z4971,(R Z7610 u123 123),(R u32 Z1419 32)⟩,⟨(R u112 Z2058 112),Z5458,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,(R Z6094 u123 123),Z2807,Z2807⟩⟩⟩,⟨⟨⟨Z141,(R u125 (R Z3156 u121 121) 125),(R Z6288 u123 123),Z141⟩,⟨(R (R Z904 u2 2) u17 17),Z4492,Z7055,(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1633 32),Z5113,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2281 112),Z5676,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨Z299,Z3439,Z6454,Z299⟩,⟨(R u5 Z1056 5),Z4781,(R Z7281 u123 123),(R u5 Z1056 5)⟩,⟨Z1815,Z5220,Z1815,Z1815⟩,⟨(R u112 Z2435 112),Z5807,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z502,Z3654,Z6633,Z502⟩,⟨(R u32 Z1209 32),Z4908,Z7469,(R u32 Z1209 32)⟩,⟨Z1966,Z5356,Z1966,Z1966⟩,⟨Z2664,Z5992,Z2664,Z2664⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3868,Z6812,(R (R Z670 u69 69) u73 73)⟩,⟨Z1474,Z5006,Z7662,Z1474⟩,⟨(R Z2130 u121 121),Z5488,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2835,Z6133,Z2835,Z2835⟩⟩⟩,⟨⟨⟨Z180,(R u125 Z3252 125),Z6328,Z180⟩,⟨Z936,Z4716,Z7095,Z936⟩,⟨(R u96 Z1651 96),Z5149,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2332,Z5697,Z2332,Z2332⟩⟩,⟨⟨Z335,Z3496,Z6480,Z335⟩,⟨Z1116,Z4806,Z7335,Z1116⟩,⟨Z1848,Z5256,Z1848,Z1848⟩,⟨(R u112 Z2473 112),Z5835,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3710,Z6721,(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1247 96),Z4926,(R Z7510 u123 123),(R u96 Z1247 96)⟩,⟨Z1996,Z5386,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6029,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z705,Z3980,(R Z6861 u123 123),Z705⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5038,(R Z7792 u123 123),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u122 Z2172 122),Z5525,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z2879,Z6170,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3331,Z6368,(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z985 u81 81),Z4747,(R Z7156 u123 123),(R Z985 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5173,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z5749,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z360,Z3564,Z6554,Z360⟩,⟨Z1141,Z4849,(R Z7386 u123 123),Z1141⟩,⟨Z1871,Z5285,Z1871,Z1871⟩,⟨(R u113 Z2509 113),Z5862,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z565,Z3763,Z6758,Z565⟩,⟨(R u122 (R u89 Z1343 89) 122),Z4945,Z7570,(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2023,Z5407,Z2023,Z2023⟩,⟨Z2774,Z6061,Z2774,Z2774⟩⟩,⟨⟨Z738,Z4072,Z6939,Z738⟩,⟨(R u96 Z1548 96),Z5062,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2209,Z5562,Z2209,Z2209⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6201,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R u122 Z3093 122),Z6258,(R u65 Z71 65)⟩,⟨Z775,Z4200,Z7004,Z775⟩,⟨(R u96 Z1602 96),Z5092,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2253 48),Z5610,(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨Z287,Z3418,Z6414,Z287⟩,⟨Z1031,Z4768,Z7229,Z1031⟩,⟨Z1796,Z5201,Z1796,Z1796⟩,⟨(R u48 Z2407 48),Z5786,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z472,Z3632,(R Z6596 u123 123),Z472⟩,⟨Z1188,Z4888,Z7447,Z1188⟩,⟨Z1948,Z5328,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z5960,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u5 Z632 5),Z3830,(R Z6791 u123 123),(R u5 Z632 5)⟩,⟨(R u32 Z1430 32),Z4975,Z7644,(R u32 Z1430 32)⟩,⟨(R u112 Z2067 112),Z5470,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6108,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3180 u58 58) u61 61),Z6298,Z161⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4564,Z7063,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z5128,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2295,Z5681,Z2295,Z2295⟩⟩,⟨⟨(R u5 Z304 5),Z3455,Z6461,(R u5 Z304 5)⟩,⟨Z1077,Z4789,Z7300,Z1077⟩,⟨Z1820,Z5228,Z1820,Z1820⟩,⟨(R u48 Z2457 48),Z5813,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z506 u73 73),Z3661,Z6656,(R Z506 u73 73)⟩,⟨(R u32 Z1218 32),Z4913,(R Z7481 u123 123),(R u32 Z1218 32)⟩,⟨Z1971,Z5361,Z1971,Z1971⟩,⟨Z2674,Z6000,Z2674,Z2674⟩⟩,⟨⟨Z678,Z3876,Z6821,Z678⟩,⟨(R u89 Z1497 89),Z5013,Z7669,(R u89 Z1497 89)⟩,⟨Z2136,Z5496,Z2136,Z2136⟩,⟨Z2839,Z6140,Z2839,Z2839⟩⟩⟩,⟨⟨⟨Z184,(R u48 (R u32 Z3274 32) 48),Z6336,Z184⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4734,(R Z7105 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5153,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u125 Z2337 125),Z5706,(R u125 Z2337 125),(R u125 Z2337 125)⟩⟩,⟨⟨Z345,Z3505,Z6534,Z345⟩,⟨Z1122,Z4816,Z7353,Z1122⟩,⟨Z1854,Z5261,Z1854,Z1854⟩,⟨(R u112 Z2477 112),Z5841,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z545,Z3716,Z6733,Z545⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4930,Z7527,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2007,Z5391,Z2007,Z2007⟩,⟨(R u113 Z2726 113),Z6038,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z715,Z3996,(R Z6876 u123 123),Z715⟩,⟨(R u32 Z1520 32),Z5045,(R Z7801 u123 123),(R u32 Z1520 32)⟩,⟨Z2180,Z5531,Z2180,Z2180⟩,⟨Z2892,Z6177,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3339,Z6373,(R u5 (R u1 Z207 1) 5)⟩,⟨Z992,Z4751,Z7174,Z992⟩,⟨Z1750,Z5179,Z1750,Z1750⟩,⟨(R u112 Z2375 112),Z5759,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z377,Z3572,(R Z6564 u123 123),Z377⟩,⟨Z1145,Z4860,Z7404,Z1145⟩,⟨Z1900,Z5294,Z1900,Z1900⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z5868,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z591,Z3799,Z6766,Z591⟩,⟨Z1377,Z4952,Z7574,Z1377⟩,⟨Z2027,Z5416,Z2027,Z2027⟩,⟨Z2779,Z6066,Z2779,Z2779⟩⟩,⟨⟨Z742,Z4092,Z6950,Z742⟩,⟨(R u96 Z1559 96),Z5067,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2224,Z5566,Z2224,Z2224⟩,⟨(R u57 Z3002 57),Z6210,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3011 57),Z6236,(R u65 Z27 65)⟩,⟨Z749,Z4136,Z6964,Z749⟩,⟨(R u32 Z1575 32),Z5072,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2236 u123 123),Z5574,(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨(R u5 Z249 5),Z3357,Z6384,(R u5 Z249 5)⟩,⟨Z1010,Z4757,Z7181,Z1010⟩,⟨Z1759,Z5185,Z1759,Z1759⟩,⟨(R u112 Z2386 112),Z5767,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z383,Z3591,Z6576,Z383⟩,⟨Z1161,Z4865,(R Z7421 u123 123),Z1161⟩,⟨(R Z1922 u69 69),Z5306,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z5874,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z613,Z3816,Z6773,Z613⟩,⟨(R u89 Z1389 89),Z4959,Z7593,(R u89 Z1389 89)⟩,⟨(R u48 Z2038 48),Z5427,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2784,Z6077,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u125 Z3140 125),Z6269,(R u65 Z118 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4224,Z7017,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5101,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2261 48),Z5652,(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨Z292,Z3428,Z6425,Z292⟩,⟨Z1038,Z4774,Z7250,Z1038⟩,⟨Z1801,Z5212,Z1801,Z1801⟩,⟨(R u112 Z2428 112),Z5795,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3642,Z6608,(R (R Z483 u2 2) u9 9)⟩,⟨Z1197,Z4901,(R Z7459 u123 123),Z1197⟩,⟨Z1955,Z5336,Z1955,Z1955⟩,⟨Z2648,Z5970,Z2648,Z2648⟩⟩,⟨⟨Z648,Z3859,Z6799,Z648⟩,⟨(R u96 Z1445 96),Z4994,Z7653,(R u96 Z1445 96)⟩,⟨(R u112 Z2076 112),Z5477,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2822,Z6120,Z2822,Z2822⟩⟩⟩,⟨⟨⟨Z173,(R u125 (R u122 Z3190 122) 125),Z6310,Z173⟩,⟨Z926,Z4620,Z7074,Z926⟩,⟨(R u96 Z1644 96),Z5136,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2318 u61 61),Z5687,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u5 Z315 5),Z3463,Z6466,(R u5 Z315 5)⟩,⟨(R (R Z1093 u69 69) u81 81),Z4794,Z7311,(R (R Z1093 u69 69) u81 81)⟩,⟨Z1839,Z5243,Z1839,Z1839⟩,⟨(R u48 Z2464 48),Z5819,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z512,Z3677,Z6676,Z512⟩,⟨(R u96 Z1235 96),Z4918,Z7494,(R u96 Z1235 96)⟩,⟨Z1976,Z5373,Z1976,Z1976⟩,⟨Z2679,Z6008,Z2679,Z2679⟩⟩,⟨⟨Z692,Z3881,(R Z6827 u123 123),Z692⟩,⟨(R u125 Z1502 125),Z5019,Z7741,(R u125 Z1502 125)⟩,⟨Z2164,Z5504,Z2164,Z2164⟩,⟨Z2862,Z6149,Z2862,Z2862⟩⟩⟩,⟨⟨⟨Z189,(R u112 (R u96 Z3306 96) 112),Z6354,Z189⟩,⟨Z969,Z4740,Z7130,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5163,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2343,Z5723,Z2343,Z2343⟩⟩,⟨⟨(R Z350 u69 69),Z3517,Z6542,(R Z350 u69 69)⟩,⟨Z1129,Z4828,Z7363,Z1129⟩,⟨Z1864,Z5272,Z1864,Z1864⟩,⟨(R u112 Z2482 112),Z5851,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z557,Z3741,(R Z6746 u123 123),Z557⟩,⟨(R u89 Z1335 89),Z4935,Z7541,(R u89 Z1335 89)⟩,⟨Z2015,Z5397,Z2015,Z2015⟩,⟨Z2754,Z6046,Z2754,Z2754⟩⟩,⟨⟨Z720,Z4032,Z6905,Z720⟩,⟨(R u32 Z1531 32),Z5055,(R Z7835 u123 123),(R u32 Z1531 32)⟩,⟨Z2201,Z5549,Z2201,Z2201⟩,⟨(R u122 Z2989 122),Z6185,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3052,Z6244,(R u65 Z64 65)⟩,⟨Z767,Z4164,Z6974,Z767⟩,⟨(R u32 Z1579 32),Z5078,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2240 u123 123),Z5582,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨Z261,Z3394,(R Z6396 u123 123),Z261⟩,⟨Z1018,Z4761,Z7196,Z1018⟩,⟨Z1763,Z5191,Z1763,Z1763⟩,⟨(R u112 Z2390 112),Z5774,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z391,Z3614,Z6581,Z391⟩,⟨Z1175,Z4874,Z7427,Z1175⟩,⟨Z1931,Z5312,Z1931,Z1931⟩,⟨(R u122 (R u113 Z2557 113) 122),Z5895,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z618,Z3821,Z6781,Z618⟩,⟨(R u89 Z1400 89),Z4964,Z7606,(R u89 Z1400 89)⟩,⟨(R u48 Z2047 48),Z5448,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,Z6084,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u125 (R Z3152 u121 121) 125),Z6278,(R u65 Z128 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4300,Z7049,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5109,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2275 112),Z5669,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3434,Z6436,(R Z296 u69 69)⟩,⟨Z1042,Z4778,Z7265,Z1042⟩,⟨Z1812,Z5217,Z1812,Z1812⟩,⟨(R u112 Z2432 112),Z5804,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z499,Z3649,(R Z6624 u123 123),Z499⟩,⟨Z1201,Z4905,Z7464,Z1201⟩,⟨Z1959,Z5342,Z1959,Z1959⟩,⟨Z2659,Z5980,Z2659,Z2659⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3863,Z6808,(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1452 96),Z5001,(R Z7658 u123 123),(R u96 Z1452 96)⟩,⟨(R u57 Z2095 57),Z5484,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2832,Z6129,Z2832,Z2832⟩⟩⟩,⟨⟨⟨Z177,(R Z3235 u61 61),Z6322,Z177⟩,⟨(R Z932 u81 81),Z4668,(R Z7080 u123 123),(R Z932 u81 81)⟩,⟨(R u96 Z1648 96),Z5143,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2328,Z5694,Z2328,Z2328⟩⟩,⟨⟨Z332,Z3489,Z6474,Z332⟩,⟨Z1102,Z4802,Z7323,Z1102⟩,⟨Z1845,Z5252,Z1845,Z1845⟩,⟨(R u48 Z2469 48),Z5832,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z531,Z3703,Z6717,Z531⟩,⟨(R u96 Z1242 96),Z4922,Z7504,(R u96 Z1242 96)⟩,⟨Z1990,Z5378,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z6016,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z697,Z3885,Z6857,Z697⟩,⟨(R u125 Z1507 125),Z5030,(R Z7761 u123 123),(R u125 Z1507 125)⟩,⟨(R u122 Z2168 122),Z5511,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2867,Z6156,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z193,Z3320,Z6364,Z193⟩,⟨Z980,Z4744,(R Z7150 u123 123),Z980⟩,⟨Z1723,Z5167,Z1723,Z1723⟩,⟨(R u48 Z2351 48),Z5744,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z356,Z3531,Z6548,Z356⟩,⟨Z1137,Z4846,Z7377,Z1137⟩,⟨Z1868,Z5282,Z1868,Z1868⟩,⟨(R u112 Z2487 112),Z5859,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z561 u73 73),Z3760,Z6752,(R Z561 u73 73)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z4941,(R Z7550 u123 123),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2020,Z5404,Z2020,Z2020⟩,⟨(R (R Z2759 u50 50) u53 53),Z6053,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z735,Z4060,Z6933,Z735⟩,⟨(R u32 Z1535 32),Z5059,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2205,Z5558,Z2205,Z2205⟩,⟨(R u122 (R Z2993 u121 121) 122),Z6196,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3077,Z6253,(R u65 Z68 65)⟩,⟨Z772,Z4184,Z6993,Z772⟩,⟨(R u96 Z1599 96),Z5083,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2247 48),Z5586,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨Z284,Z3412,Z6410,Z284⟩,⟨Z1023,Z4765,Z7209,Z1023⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5196,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2404 48),Z5778,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z405,Z3618,Z6586,Z405⟩,⟨Z1184,Z4883,(R Z7432 u123 123),Z1184⟩,⟨Z1943,Z5321,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z5954,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u5 Z626 5),Z3827,Z6786,(R u5 Z626 5)⟩,⟨(R u32 Z1420 32),Z4972,Z7612,(R u32 Z1420 32)⟩,⟨(R u112 Z2061 112),Z5459,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6102,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨Z158,(R u125 (R Z3157 u121 121) 125),Z6293,Z158⟩,⟨(R (R Z905 u17 17) u50 50),Z4500,Z7056,(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1634 32),Z5114,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2285 112),Z5678,(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨Z300,Z3451,Z6456,Z300⟩,⟨(R (R Z1064 u17 17) u53 53),Z4782,(R Z7285 u123 123),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1817,Z5221,Z1817,Z1817⟩,⟨(R u112 Z2436 112),Z5809,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z503,Z3656,Z6636,Z503⟩,⟨(R u32 Z1210 32),Z4909,Z7470,(R u32 Z1210 32)⟩,⟨Z1968,Z5357,Z1968,Z1968⟩,⟨Z2670,Z5994,Z2670,Z2670⟩⟩,⟨⟨Z671,Z3873,Z6814,Z671⟩,⟨(R Z1487 u25 25),Z5007,(R Z7665 u123 123),(R Z1487 u25 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5492,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2836,Z6134,Z2836,Z2836⟩⟩⟩,⟨⟨⟨Z181,(R u125 Z3253 125),Z6330,Z181⟩,⟨Z941,Z4720,Z7099,Z941⟩,⟨(R u96 Z1652 96),Z5150,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u125 Z2333 125),Z5702,(R u125 Z2333 125),(R u125 Z2333 125)⟩⟩,⟨⟨Z336,Z3498,(R Z6485 u123 123),Z336⟩,⟨Z1117,Z4807,Z7336,Z1117⟩,⟨Z1850,Z5257,Z1850,Z1850⟩,⟨(R u112 Z2474 112),Z5836,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3712,Z6722,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1281 89),Z4927,Z7524,(R u89 Z1281 89)⟩,⟨Z2001,Z5388,Z2001,Z2001⟩,⟨(R u113 Z2720 113),Z6030,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z706,Z3984,Z6865,Z706⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5041,Z7797,(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u122 Z2176 122),Z5526,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z2885,Z6172,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3333,Z6369,(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z986 u81 81),Z4748,(R Z7161 u123 123),(R Z986 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5174,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z5752,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z366,Z3566,Z6556,Z366⟩,⟨Z1142,Z4850,(R Z7393 u123 123),Z1142⟩,⟨Z1873,Z5288,Z1873,Z1873⟩,⟨(R u113 Z2511 113),Z5863,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z567,Z3764,(R Z6762 u123 123),Z567⟩,⟨(R u122 Z1353 122),Z4946,Z7571,(R u122 Z1353 122)⟩,⟨Z2024,Z5413,Z2024,Z2024⟩,⟨Z2775,Z6062,Z2775,Z2775⟩⟩,⟨⟨Z739,Z4080,Z6940,Z739⟩,⟨(R u96 Z1556 96),Z5063,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2214,Z5563,Z2214,Z2214⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6202,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z3103 u123 123),Z6260,Z87⟩,⟨Z777,Z4204,(R Z7007 u123 123),Z777⟩,⟨(R u96 Z1603 96),Z5093,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2254 48),Z5621,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨Z288,Z3420,Z6418,Z288⟩,⟨Z1034,Z4769,Z7230,Z1034⟩,⟨Z1797,Z5202,Z1797,Z1797⟩,⟨(R u48 Z2408 48),Z5787,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z475,Z3633,Z6601,Z475⟩,⟨Z1190,Z4889,(R Z7451 u123 123),Z1190⟩,⟨Z1950,Z5330,Z1950,Z1950⟩,⟨Z2628,Z5962,Z2628,Z2628⟩⟩,⟨⟨(R u5 Z633 5),Z3831,Z6794,(R u5 Z633 5)⟩,⟨(R u32 Z1431 32),Z4978,Z7645,(R u32 Z1431 32)⟩,⟨(R u112 Z2070 112),Z5473,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2817,Z6110,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z3181 u58 58) u61 61),Z6300,(R (R Z162 u2 2) u3 3)⟩,⟨Z920,Z4568,(R Z7066 u123 123),Z920⟩,⟨(R u32 Z1639 32),Z5131,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2300,Z5683,Z2300,Z2300⟩⟩,⟨⟨Z308,Z3456,Z6462,Z308⟩,⟨Z1083,Z4790,Z7301,Z1083⟩,⟨Z1821,Z5231,Z1821,Z1821⟩,⟨(R u48 Z2458 48),Z5814,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z507 u73 73),Z3663,Z6660,(R Z507 u73 73)⟩,⟨(R u32 Z1219 32),Z4914,(R Z7484 u123 123),(R u32 Z1219 32)⟩,⟨Z1972,Z5362,Z1972,Z1972⟩,⟨Z2675,Z6002,Z2675,Z2675⟩⟩,⟨⟨Z679,Z3877,Z6822,Z679⟩,⟨(R u89 Z1498 89),Z5014,(R Z7671 u123 123),(R u89 Z1498 89)⟩,⟨Z2145,Z5497,Z2145,Z2145⟩,⟨Z2840,Z6142,Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z185,(R u48 (R u32 Z3280 32) 48),(R Z6342 u123 123),Z185⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4735,Z7110,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5155,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u125 Z2338 125),Z5707,(R u125 Z2338 125),(R u125 Z2338 125)⟩⟩,⟨⟨Z346,Z3506,Z6536,Z346⟩,⟨Z1124,Z4818,Z7354,Z1124⟩,⟨Z1858,Z5263,Z1858,Z1858⟩,⟨(R u112 Z2478 112),Z5842,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z546,Z3733,Z6734,Z546⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4931,Z7533,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2009,Z5393,Z2009,Z2009⟩,⟨Z2734,Z6040,Z2734,Z2734⟩⟩,⟨⟨Z716,Z4000,Z6885,Z716⟩,⟨(R u32 Z1521 32),Z5046,(R Z7806 u123 123),(R u32 Z1521 32)⟩,⟨(R u122 Z2182 122),Z5537,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6178,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3341,Z6374,(R u5 (R u1 Z211 1) 5)⟩,⟨Z993,Z4752,Z7175,Z993⟩,⟨Z1751,Z5181,Z1751,Z1751⟩,⟨(R u112 Z2376 112),Z5760,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z378,Z3575,Z6569,Z378⟩,⟨Z1146,Z4861,(R Z7409 u123 123),Z1146⟩,⟨Z1911,Z5296,Z1911,Z1911⟩,⟨(R u113 Z2549 113),Z5869,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z593,Z3800,Z6767,Z593⟩,⟨Z1380,Z4955,(R Z7576 u123 123),Z1380⟩,⟨Z2028,Z5417,Z2028,Z2028⟩,⟨Z2780,Z6070,Z2780,Z2780⟩⟩,⟨⟨Z745,Z4100,Z6952,Z745⟩,⟨(R u96 Z1561 96),Z5068,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2226,Z5568,Z2226,Z2226⟩,⟨(R u57 Z3003 57),Z6212,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u57 Z3012 57),Z6238,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z761,Z4144,(R Z6969 u123 123),Z761⟩,⟨(R u32 Z1576 32),Z5073,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2237,Z5575,Z2237,Z2237⟩⟩,⟨⟨(R u5 Z251 5),Z3359,Z6385,(R u5 Z251 5)⟩,⟨Z1014,Z4758,Z7182,Z1014⟩,⟨Z1760,Z5186,Z1760,Z1760⟩,⟨(R u112 Z2387 112),Z5768,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z385,Z3595,Z6577,Z385⟩,⟨Z1164,Z4866,Z7424,Z1164⟩,⟨(R Z1923 u69 69),Z5308,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2554 113),Z5875,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z614,Z3817,(R Z6777 u123 123),Z614⟩,⟨Z1394,Z4960,Z7598,Z1394⟩,⟨(R u48 Z2039 48),Z5429,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2785,Z6078,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u125 Z3141 125),Z6270,(R u65 Z125 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4228,(R Z7025 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5105,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2269 112),Z5658,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z293,Z3430,Z6428,Z293⟩,⟨Z1039,Z4775,(R Z7255 u123 123),Z1039⟩,⟨Z1808,Z5213,Z1808,Z1808⟩,⟨(R u112 Z2429 112),Z5798,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3644,Z6609,(R (R Z484 u2 2) u9 9)⟩,⟨Z1198,Z4902,Z7461,Z1198⟩,⟨Z1956,Z5337,Z1956,Z1956⟩,⟨(R (R Z2650 u50 50) u51 51),Z5974,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z654,Z3860,Z6800,Z654⟩,⟨(R u96 Z1446 96),Z4995,Z7654,(R u96 Z1446 96)⟩,⟨Z2083,Z5478,Z2083,Z2083⟩,⟨Z2823,Z6121,Z2823,Z2823⟩⟩⟩,⟨⟨⟨Z174,(R u125 (R u122 Z3191 122) 125),Z6314,Z174⟩,⟨Z927,Z4624,Z7075,Z927⟩,⟨(R u96 Z1645 96),Z5137,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2319 u61 61),Z5689,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R u5 Z316 5),Z3465,Z6468,(R u5 Z316 5)⟩,⟨(R (R Z1094 u69 69) u81 81),Z4795,Z7313,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1840,Z5248,Z1840,Z1840⟩,⟨(R u48 Z2465 48),Z5824,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z518,Z3680,(R Z6684 u123 123),Z518⟩,⟨(R u96 Z1236 96),Z4919,(R Z7499 u123 123),(R u96 Z1236 96)⟩,⟨Z1977,Z5374,Z1977,Z1977⟩,⟨Z2680,Z6010,Z2680,Z2680⟩⟩,⟨⟨Z693,Z3882,Z6840,Z693⟩,⟨(R u89 Z1503 89),Z5020,(R Z7746 u123 123),(R u89 Z1503 89)⟩,⟨(R u122 Z2165 122),Z5505,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2864,Z6150,Z2864,Z2864⟩⟩⟩,⟨⟨⟨Z190,(R u112 (R u96 Z3309 96) 112),Z6356,Z190⟩,⟨Z971,Z4741,(R Z7135 u123 123),Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2348,Z5724,Z2348,Z2348⟩⟩,⟨⟨(R Z352 u69 69),Z3524,Z6544,(R Z352 u69 69)⟩,⟨Z1130,Z4839,Z7364,Z1130⟩,⟨Z1865,Z5273,Z1865,Z1865⟩,⟨(R u112 Z2483 112),Z5852,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z558,Z3756,Z6748,Z558⟩,⟨(R u122 (R u89 Z1337 89) 122),Z4936,Z7542,(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2016,Z5399,Z2016,Z2016⟩,⟨(R (R Z2755 u50 50) u53 53),Z6048,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z721,Z4044,Z6909,Z721⟩,⟨(R u32 Z1532 32),Z5056,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2202,Z5551,Z2202,Z2202⟩,⟨(R u122 Z2990 122),Z6186,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3073 u58 58),Z6245,(R u65 Z65 65)⟩,⟨Z768,Z4168,Z6975,Z768⟩,⟨(R u32 Z1580 32),Z5080,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2241 u123 123),Z5583,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨Z262,Z3395,Z6402,Z262⟩,⟨Z1019,Z4762,Z7202,Z1019⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨Z2401,Z5775,Z2401,Z2401⟩⟩,⟨⟨Z398,Z3615,Z6582,Z398⟩,⟨Z1177,Z4875,Z7428,Z1177⟩,⟨Z1934,Z5317,Z1934,Z1934⟩,⟨(R u113 Z2558 113),Z5922,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u5 Z620 5),Z3823,Z6783,(R u5 Z620 5)⟩,⟨(R Z1411 u123 123),Z4969,Z7607,(R Z1411 u123 123)⟩,⟨(R u48 Z2048 48),Z5453,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,Z6085,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u125 (R Z3153 u121 121) 125),Z6280,(R u65 Z129 65)⟩,⟨Z883,Z4400,(R Z7051 u123 123),Z883⟩,⟨(R u32 Z1630 32),Z5110,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2279 112),Z5670,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3436,(R Z6442 u123 123),(R Z297 u69 69)⟩,⟨Z1044,Z4779,(R Z7270 u123 123),Z1044⟩,⟨Z1813,Z5218,Z1813,Z1813⟩,⟨(R u112 Z2433 112),Z5805,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z500,Z3651,Z6629,Z500⟩,⟨(R u32 Z1203 32),Z4906,(R Z7466 u123 123),(R u32 Z1203 32)⟩,⟨Z1960,Z5353,Z1960,Z1960⟩,⟨Z2662,Z5982,Z2662,Z2662⟩⟩,⟨⟨(R Z668 u69 69),Z3864,Z6809,(R Z668 u69 69)⟩,⟨(R u96 Z1458 96),Z5002,Z7660,(R u96 Z1458 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5486,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2833,Z6130,Z2833,Z2833⟩⟩⟩,⟨⟨⟨Z178,Z3236,Z6324,Z178⟩,⟨(R Z933 u81 81),Z4688,Z7083,(R Z933 u81 81)⟩,⟨(R u96 Z1649 96),Z5147,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u125 Z2329 125),Z5695,(R u125 Z2329 125),(R u125 Z2329 125)⟩⟩,⟨⟨Z333,Z3491,Z6476,Z333⟩,⟨Z1105,Z4803,Z7325,Z1105⟩,⟨Z1846,Z5254,Z1846,Z1846⟩,⟨(R u48 Z2471 48),Z5833,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3707,Z6718,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1244 96),Z4923,Z7505,(R u96 Z1244 96)⟩,⟨Z1993,Z5380,Z1993,Z1993⟩,⟨(R u113 Z2714 113),(R Z6022 u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z702,Z3886,Z6858,Z702⟩,⟨(R u125 Z1508 125),Z5032,Z7769,(R u125 Z1508 125)⟩,⟨(R u122 Z2170 122),Z5523,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z2870,(R Z6162 u123 123),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3326,Z6365,(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z983 u81 81),Z4745,Z7152,(R Z983 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5168,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z5745,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z357,Z3533,Z6549,Z357⟩,⟨Z1139,Z4847,Z7378,Z1139⟩,⟨Z1869,Z5283,Z1869,Z1869⟩,⟨(R u113 Z2506 113),Z5860,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z562 u73 73),Z3761,Z6756,(R Z562 u73 73)⟩,⟨(R u89 Z1341 89),Z4942,Z7568,(R u89 Z1341 89)⟩,⟨Z2021,Z5405,Z2021,Z2021⟩,⟨Z2764,Z6054,Z2764,Z2764⟩⟩,⟨⟨Z736,Z4064,Z6934,Z736⟩,⟨(R u96 Z1546 96),Z5060,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2207,Z5559,Z2207,Z2207⟩,⟨(R u122 (R Z2994 u121 121) 122),Z6198,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z3078 u58 58),Z6254,(R u65 Z69 65)⟩,⟨Z773,Z4192,Z6997,Z773⟩,⟨(R u96 Z1600 96),Z5086,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2248 48),Z5597,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨Z285,Z3413,Z6412,Z285⟩,⟨Z1025,Z4766,(R Z7213 u123 123),Z1025⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5198,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z5784,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z459,Z3619,Z6588,Z459⟩,⟨Z1186,Z4885,Z7445,Z1186⟩,⟨Z1945,Z5323,Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z5956,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u5 Z627 5),Z3828,Z6787,(R u5 Z627 5)⟩,⟨(R u32 Z1425 32),Z4973,(R Z7616 u123 123),(R u32 Z1425 32)⟩,⟨(R u112 Z2064 112),Z5464,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6104,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨Z159,Z3158,Z6294,Z159⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4512,Z7060,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z5117,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2286 112),Z5679,(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R u5 Z302 5),Z3452,Z6458,(R u5 Z302 5)⟩,⟨Z1070,Z4783,Z7295,Z1070⟩,⟨Z1818,Z5225,Z1818,Z1818⟩,⟨(R u112 Z2437 112),Z5811,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z504,Z3658,Z6640,Z504⟩,⟨(R u32 Z1215 32),Z4911,(R Z7472 u123 123),(R u32 Z1215 32)⟩,⟨Z1969,Z5359,Z1969,Z1969⟩,⟨Z2672,Z5996,Z2672,Z2672⟩⟩,⟨⟨Z676,Z3874,Z6819,Z676⟩,⟨(R (R Z1489 u25 25) u61 61),Z5008,Z7667,(R (R Z1489 u25 25) u61 61)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5493,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2837,Z6136,Z2837,Z2837⟩⟩⟩,⟨⟨⟨Z182,(R Z3262 u123 123),Z6332,Z182⟩,⟨(R (R Z957 u3 3) u17 17),Z4732,Z7100,(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1653 96),Z5151,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2334,Z5703,Z2334,Z2334⟩⟩,⟨⟨Z343,Z3500,(R Z6486 u123 123),Z343⟩,⟨Z1119,Z4808,Z7337,Z1119⟩,⟨Z1851,Z5258,Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z5837,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z543,Z3713,Z6723,Z543⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4928,Z7525,(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2002,Z5389,Z2002,Z2002⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6034,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z707,Z3988,Z6869,Z707⟩,⟨(R u125 Z1512 125),Z5042,Z7798,(R u125 Z1512 125)⟩,⟨Z2177,Z5528,Z2177,Z2177⟩,⟨Z2890,Z6174,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3335,Z6370,(R u5 (R u1 Z205 1) 5)⟩,⟨(R Z988 u81 81),Z4749,(R Z7165 u123 123),(R Z988 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5177,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z5757,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z372,Z3568,(R Z6561 u123 123),Z372⟩,⟨Z1143,Z4854,Z7399,Z1143⟩,⟨(R (R Z1892 u33 33) u53 53),Z5291,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2513 113),Z5864,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z588,Z3793,Z6764,Z588⟩,⟨Z1360,Z4948,Z7572,Z1360⟩,⟨Z2025,Z5414,Z2025,Z2025⟩,⟨Z2776,Z6064,Z2776,Z2776⟩⟩,⟨⟨Z740,Z4084,(R Z6944 u123 123),Z740⟩,⟨(R u96 Z1557 96),Z5065,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2217,Z5564,Z2217,Z2217⟩,⟨(R u122 Z2998 122),Z6208,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R u125 Z3133 125),Z6262,(R u65 Z115 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4212,Z7009,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5096,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2255 48),Z5624,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨Z289,Z3422,Z6420,Z289⟩,⟨Z1035,Z4770,Z7231,Z1035⟩,⟨Z1798,Z5204,Z1798,Z1798⟩,⟨(R u48 Z2409 48),Z5788,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z478,Z3635,Z6602,Z478⟩,⟨Z1193,Z4892,Z7453,Z1193⟩,⟨Z1951,Z5332,Z1951,Z1951⟩,⟨Z2645,Z5964,Z2645,Z2645⟩⟩,⟨⟨Z634,Z3832,Z6796,Z634⟩,⟨(R u32 Z1432 32),Z4980,Z7646,(R u32 Z1432 32)⟩,⟨(R u112 Z2071 112),Z5474,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2818,Z6113,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z3182 u61 61),Z6301,(R (R Z164 u2 2) u3 3)⟩,⟨Z921,Z4572,Z7069,Z921⟩,⟨(R u32 Z1640 32),Z5132,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2313,Z5684,Z2313,Z2313⟩⟩,⟨⟨Z309,Z3458,Z6463,Z309⟩,⟨(R (R Z1089 u69 69) u81 81),Z4791,Z7302,(R (R Z1089 u69 69) u81 81)⟩,⟨Z1822,Z5233,Z1822,Z1822⟩,⟨(R u48 Z2460 48),Z5815,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z508 u73 73),Z3668,(R Z6668 u123 123),(R Z508 u73 73)⟩,⟨(R u32 Z1221 32),Z4915,Z7489,(R u32 Z1221 32)⟩,⟨Z1973,Z5363,Z1973,Z1973⟩,⟨Z2676,Z6004,Z2676,Z2676⟩⟩,⟨⟨Z680,Z3878,Z6823,Z680⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5015,(R Z7676 u123 123),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2154,Z5499,Z2154,Z2154⟩,⟨Z2841,Z6144,Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z186,(R u48 (R u32 Z3283 32) 48),(R Z6344 u123 123),Z186⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4736,Z7111,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5156,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2339,Z5712,Z2339,Z2339⟩⟩,⟨⟨(R Z347 u69 69),Z3510,Z6538,(R Z347 u69 69)⟩,⟨Z1125,Z4819,Z7355,Z1125⟩,⟨Z1859,Z5267,Z1859,Z1859⟩,⟨(R u112 Z2479 112),Z5843,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z547,Z3735,Z6735,Z547⟩,⟨Z1307,Z4932,Z7534,Z1307⟩,⟨Z2010,Z5394,Z2010,Z2010⟩,⟨Z2748,Z6042,Z2748,Z2748⟩⟩,⟨⟨Z717,Z4008,Z6889,Z717⟩,⟨(R u32 Z1522 32),Z5049,(R Z7810 u123 123),(R u32 Z1522 32)⟩,⟨Z2184,Z5543,Z2184,Z2184⟩,⟨(R u122 Z2984 122),Z6180,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3351,Z6376,(R u5 (R u1 Z212 1) 5)⟩,⟨Z999,Z4753,Z7178,Z999⟩,⟨Z1753,Z5182,Z1753,Z1753⟩,⟨(R u112 Z2377 112),Z5764,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z379,Z3578,Z6570,Z379⟩,⟨Z1147,Z4862,Z7411,Z1147⟩,⟨Z1918,Z5299,Z1918,Z1918⟩,⟨(R u122 (R u113 Z2550 113) 122),Z5870,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z599,Z3810,Z6770,Z599⟩,⟨(R Z1381 u25 25),Z4956,Z7590,(R Z1381 u25 25)⟩,⟨Z2029,Z5422,Z2029,Z2029⟩,⟨Z2781,Z6072,Z2781,Z2781⟩⟩,⟨⟨Z746,Z4104,Z6959,Z746⟩,⟨Z1572,Z5069,Z1572,Z1572⟩,⟨Z2228,Z5570,Z2228,Z2228⟩,⟨Z3005,Z6216,Z3005,Z3005⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41246 ok41246)
