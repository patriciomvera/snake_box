import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s27352 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 6715398548333900709904) (lf 1106053) (lf 1106053)) (node (lf 1053944578930204810) (lf 88520753250326) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 990904631520952460) (lf 1098989367538040852) (lf 990904631520952460) (lf 990904631520952460)) (lf 138554908508340)) (node (node (lf 95118293082253) (lf 6420178592157042720796) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855234388183685070992) (lf 909801896485748744) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854716100) (lf 9224443976037650251798) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3547567)) (node (node (lf 118209782210711) (lf 8855247890182446678046) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845856939) (lf 7748515293456293724172) (lf 16845856939) (lf 16845856939)) (node (lf 6241869909) (lf 8781397866791225835556) (lf 6241869909) (lf 6241869909)) (lf 3227975)) (node (node (lf 1319057) (lf 10805583898) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 891795194289242132) (lf 179225630408775) (lf 179225630408775)) (node (lf 16711999689) (lf 1125993373519151146) (lf 16711999689) (lf 16711999689)) (lf 981891931620196380))) (node (node (node (lf 11208302727) (lf 7527172381168909221904) (lf 11208302727) (lf 11208302727)) (node (lf 846773498580123788) (lf 765702107411333156) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405532717199) (lf 738672804676976662) (lf 131405532717199) (lf 131405532717199)) (lf 13872528070710125068344)) (node (node (lf 1216014783430770703) (lf 6420241642551826022428) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1499191) (lf 747672312182259720) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 91266713174042) (lf 135804653068439) (lf 135804653068439)) (lf 3408153)) (node (node (lf 828750302635278472) (lf 7600977379558972555294) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12684992669) (lf 909805195020632078) (lf 12684992669) (lf 12684992669)) (node (lf 9298154428528259072156) (lf 9002893903664964468772) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3539291)) (node (node (lf 161631296618535) (lf 1125988426656464904) (lf 161631296618535) (lf 161631296618535)) (node (lf 12101460473106039078920) (lf 135247849275412) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15772246187) (lf 1098986069003436100) (lf 15772246187) (lf 15772246187)) (lf 981891933633462330))) (node (node (node (lf 1188989886728962057) (lf 6198808653873847435288) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 105015105904807) (lf 945849391041364010) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948559) (lf 8781388851895389683734) (lf 16174948559) (lf 16174948559)) (lf 138004481663163)) (node (node (lf 82209907429036952849072140) (lf 8043618171436002656284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322647) (lf 738667307118788620) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384921) (lf 107759387836442) (lf 14564384921) (lf 14564384921)) (lf 3260711)) (node (node (lf 85837127663781805736280084) (lf 7379508369780556333096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 1071934784021938190) (lf 1564855) (lf 1564855)) (node (lf 106390194915959185433296928) (lf 7453367402570055188518) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408241)) (node (node (lf 89462576903014139050622984) (lf 88520215658510) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 181424653697099) (lf 909818389160312852) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507192090831) (lf 1108000964973789266) (lf 132507192090831) (lf 132507192090831)) (lf 6346382602065745772560))) (node (node (node (lf 13624500363) (lf 7379454317788934766616) (lf 13624500363) (lf 13624500363)) (node (lf 3288719405) (lf 630578715964833800) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158341) (lf 882787997585014806) (lf 64327135158341) (lf 64327135158341)) (lf 16846282943)) (node (node (lf 221207) (lf 6862963501421172195358) (lf 221207) (lf 221207)) (node (lf 16711622837) (lf 891789696731136012) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 1098993765584617498) (lf 67626072629275) (lf 67626072629275)) (lf 3391803)) (node (node (lf 86441664369572614550798350) (lf 7600959373956556062766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 891790798793261070) (lf 1450145) (lf 1450145)) (node (lf 958573) (lf 9002956955159259398182) (lf 958573) (lf 958573)) (lf 3219847)) (node (node (lf 11342749833) (lf 93469293232148) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710789) (lf 945863679390810132) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161132188794928) (lf 7526983229984559317008)))) (node (node (node (node (lf 1597575) (lf 7600842263873569800208) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 91270269943834) (lf 59926403964965) (lf 59926403964965)) (node (lf 43435743043599) (lf 1098993765584617492) (lf 43435743043599) (lf 43435743043599)) (lf 16712130791)) (node (node (lf 7526974222789667537028) (lf 7379409283991684235292) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1491124) (lf 1098953083653881864) (lf 1491124) (lf 1491124)) (node (lf 65426780905495) (lf 882795691481792538) (lf 65426780905495) (lf 65426780905495)) (lf 3326217)) (node (node (lf 963870386419859607) (lf 7379535385880762466334) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 945832894810177548) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 7305676355290286866468) (lf 6241755165) (lf 6241755165)) (lf 3424585)) (node (node (lf 3557105701) (lf 725157614459142152) (lf 3557105701) (lf 3557105701)) (node (lf 127007486189767) (lf 1071939182068416532) (lf 127007486189767) (lf 127007486189767)) (node (lf 16174882985) (lf 8781541999571487998020) (lf 16174882985) (lf 16174882985)) (lf 918841536971112478))) (node (node (node (lf 13355835527) (lf 8043681215233716191248) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743847) (lf 945846092506480676) (lf 34637770743847) (lf 34637770743847)) (node (lf 131406606491791) (lf 891795194289274902) (lf 131406606491791) (lf 131406606491791)) (lf 16712114393)) (node (node (lf 113810124972175) (lf 7379481341585722294300) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639143) (lf 7748542312855034740744) (lf 12416639143) (lf 12416639143)) (node (lf 9076798002144061571222) (lf 1125991174495322138) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522841)) (node (node (lf 2080612379) (lf 9298086841542593069086) (lf 2080612379) (lf 2080612379)) (node (lf 4228341815) (lf 1098956382188765198) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 9224263839749136498724) (lf 6376054815) (lf 6376054815)) (lf 3440993)) (node (node (lf 100616656707719) (lf 88520081489932) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 882795691481792532) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194605) (lf 9002956972751445442630) (lf 7584194605) (lf 7584194605)) (lf 5829855753602429288464))) (node (node (node (lf 110512261177481) (lf 8043483061248158040088) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746027) (lf 945863684692525124) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432081) (lf 7231871356900223533078) (lf 14027432081) (lf 14027432081)) (lf 68727732019293)) (node (node (lf 114908697059469) (lf 7527172387765978988572) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655833) (lf 945832893064839180) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1126007667169984538) (lf 16711885001) (lf 16711885001)) (lf 3424553)) (node (node (lf 120957017759884) (lf 7822320299542938452008) (lf 120957017759884) (lf 120957017759884)) (node (lf 516157) (lf 7305649321597894688782) (lf 516157) (lf 516157)) (node (lf 1826977) (lf 9002893904764476096550) (lf 1826977) (lf 1826977)) (lf 3211639)) (node (node (lf 101716168335525) (lf 747686058359308302) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813212455051) (lf 1098969576328445972) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194287) (lf 1099009158747635820) (lf 16175194287) (lf 16175194287)) (lf 7379400270195359711248))) (node (node (node (lf 42333143965709) (lf 7379481339386699038744) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 8781280757807751200776) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400518164) (lf 9224254824853300346902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 137455464071358)) (node (node (lf 3557007381) (lf 9297933719155262193694) (lf 3557007381) (lf 3557007381)) (node (lf 1531963) (lf 1098955282677186572) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 135247849947162) (lf 138003542139091) (lf 138003542139091)) (lf 3350935)) (node (node (lf 999887088878010510) (lf 8043618184630142189620) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1663171) (lf 945833994321805326) (lf 1663171) (lf 1663171)) (node (lf 958501) (lf 9003083055948826001446) (lf 958501) (lf 958501)) (lf 3375485)) (node (node (lf 1342104577880981547) (lf 115459526115348) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59928551661581) (lf 1107993268392067092) (lf 59928551661581) (lf 59928551661581)) (lf 132507124760752) (lf 9297870661063897497616)))) (node (node (node (node (lf 11074084997) (lf 7379508356586416799760) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 111061479538714) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967755) (lf 134148204101652) (lf 131405666967755) (lf 131405666967755)) (lf 16577781975)) (node (node (lf 7527046286980976582788) (lf 7895918118056491204636) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622757) (lf 747672307484540936) (lf 12416622757) (lf 12416622757)) (node (lf 119311441748119) (lf 90167201529882) (lf 119311441748119) (lf 119311441748119)) (lf 3211535)) (node (node (lf 13745439023113) (lf 7896044219945569435678) (lf 13745439023113) (lf 13745439023113)) (node (lf 95509714816837451367415836) (lf 1098955282677858316) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16980353243) (lf 9002776810074652622884) (lf 16980353243) (lf 16980353243)) (lf 3342667)) (node (node (lf 99517413499013) (lf 738678858701897736) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 91262015455252) (lf 127008023044231) (lf 127008023044231)) (node (lf 131956832010408) (lf 909834884116725828) (lf 131956832010408) (lf 131956832010408)) (lf 1135014319085289502))) (node (node (node (lf 7305658333200028598407) (lf 8043699229632225706000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 909818394999078950) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 1098960780235325462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 68727731871803)) (node (node (lf 7600770206283894702214) (lf 8043564128240474112028) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292327) (lf 9002956938666584981512) (lf 12819292327) (lf 12819292327)) (node (lf 5973401673) (lf 93465736462362) (lf 5973401673) (lf 5973401673)) (lf 3359007)) (node (node (lf 6107144219) (lf 9298140884738121613342) (lf 6107144219) (lf 6107144219)) (node (lf 4228309023) (lf 675618016679084046) (lf 4228309023) (lf 4228309023)) (node (lf 1827035) (lf 8781596025174830497828) (lf 1827035) (lf 1827035)) (lf 3539297)) (node (node (lf 1035927981531660455) (lf 882794047046451212) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13490512009) (lf 90167201529876) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 1126008766681940038) (lf 7315497005) (lf 7315497005)) (lf 6862873421732043227152))) (node (node (node (lf 7379454317793297612932) (lf 7379409281792660979736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 945864784204152902) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 7231889371298733047830) (lf 1728595) (lf 1728595)) (lf 114852675792886373586534460)) (node (node (lf 114908697043081) (lf 8855419025868775440412) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 1125976880844013580) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 1098987168514752538) (lf 51133398278219) (lf 51133398278219)) (lf 3195179)) (node (node (lf 17044242358287) (lf 7895990184446622285868) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 7231871352502177021966) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 8781541983078813581350) (lf 1777873) (lf 1777873)) (lf 3375481)) (node (node (lf 11879653543) (lf 909815644944941070) (lf 11879653543) (lf 11879653543)) (node (lf 120410416439435) (lf 909820588183601172) (lf 120410416439435) (lf 120410416439435)) (lf 131407411798191) (lf 7895909104260166680592))) (node (node (node (lf 1207006483456327693) (lf 7379535382582227583000) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879702673) (lf 7748272096877392019464) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206611) (lf 909809595349286934) (lf 134705007206611) (lf 134705007206611)) (lf 1056889)) (node (node (lf 46732801187861) (lf 7600842271570151194654) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924883483) (lf 9002749775282748817420) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356811) (lf 1108019656671526938) (lf 138003676356811) (lf 138003676356811)) (lf 3473729)) (node (node (lf 1318945) (lf 8043681238323460374586) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1071934784022609934) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892551) (lf 8781532978078582079530) (lf 1892551) (lf 1892551)) (lf 3539325)) (node (node (lf 102816082665643) (lf 88520752578582) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 108858899480596) (lf 112713566560397) (lf 112713566560397)) (lf 68727329169461) (lf 6420241635954756255760)))) (node (node (node (node (lf 13221798021) (lf 7822257235954015617040) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 134151224066074) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 1108016358136594452) (lf 122609439695047) (lf 122609439695047)) (lf 1117028512710705334)) (node (node (lf 43433863553039) (lf 9297870667660967264284) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154597) (lf 74774038659080) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631447) (lf 1125990074983677978) (lf 122609976631447) (lf 122609976631447)) (lf 3440913)) (node (node (lf 84628054252200188107210760) (lf 9297996769550045495326) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 747675606019375118) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 7453367401470543560740) (lf 14832803997) (lf 14832803997)) (lf 3424599)) (node (node (lf 98967590576260) (lf 891801246032773128) (lf 98967590576260) (lf 98967590576260)) (node (lf 8486466154191170060422) (lf 115454224056340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 8781596042767016542276) (lf 16040943819) (lf 16040943819)) (lf 981891932693938220))) (node (node (node (lf 40134926016521) (lf 9298086833846011674640) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510351) (lf 1107976778603741222) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 7305649325995941199894) (lf 5436416017) (lf 5436416017)) (lf 139105067163867)) (node (node (lf 7600842271574514024582) (lf 8043600157037493141532) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577388711) (lf 7231763265011608305676) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 1125993373518610458) (lf 8120901657) (lf 8120901657)) (lf 3195173)) (node (node (lf 50031738740763) (lf 7527046293573482151976) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 882783596853805070) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 7231889380094826070054) (lf 14967038111) (lf 14967038111)) (lf 3244399)) (node (node (lf 1384489) (lf 88520082161676) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 1125990074983677972) (lf 14027399305) (lf 14027399305)) (node (lf 1648379043718479918) (lf 9224317903835385970762) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 8043465042451602014224))) (node (node (node (lf 11476770955) (lf 8855148807692109463576) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 115459526328402) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 117661972979906) (lf 9002776802378071228438) (lf 117661972979906) (lf 117661972979906)) (lf 139105000128700)) (node (node (lf 7674638256168252833928) (lf 6862945487022662680606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 738667307118837772) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195803) (lf 111057922768922) (lf 67626341195803) (lf 67626341195803)) (lf 3326251)) (node (node (lf 52228882915343) (lf 7379508373079091216430) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 765690009226657806) (lf 1548465) (lf 1548465)) (node (lf 1925351) (lf 9002920926362240368678) (lf 1925351) (lf 1925351)) (lf 3473785)) (node (node (lf 97318121808009) (lf 88520752545812) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058123378647646346) (lf 1098971775351734292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040714415) (lf 6346391609265000529936))) (node (node (node (lf 112709673787531) (lf 8043681219631762702360) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686381) (lf 747672307484491784) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217476) (lf 9002956946363166375958) (lf 990910679573217476) (lf 990910679573217476)) (lf 3350935)) (node (node (lf 47830836387863) (lf 9297942726354516951070) (lf 47830836387863) (lf 47830836387863)) (node (lf 16845873339) (lf 747674511205515276) (lf 16845873339) (lf 16845873339)) (node (lf 1126021967399051474) (lf 7305658340891777351716) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3293509)) (node (node (lf 270353) (lf 8855419042361449857082) (lf 270353) (lf 270353)) (node (lf 954873085387358340) (lf 738672804676943892) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 945849387484594218) (lf 16040911015) (lf 16040911015)) (lf 981891930814890000)) (node (node (lf 129205167055019) (lf 882794047717539862) (lf 129205167055019) (lf 129205167055019)) (node (lf 990906280989769924) (lf 1126008766681628692) (lf 990906280989769924) (lf 990906280989769924)) (lf 139104664330421) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 1138821) (lf 6862972500923845558288) (lf 1138821) (lf 1138821)) (node (lf 1053944579064422538) (lf 1098966829831716886) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 990906280989720716) (lf 1126010965704917012) (lf 990906280989720716) (lf 990906280989720716)) (lf 2023543)) (node (node (lf 112711552868493) (lf 6641539521041959993372) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856885) (lf 945830694041583624) (lf 12550856885) (lf 12550856885)) (node (lf 1761367) (lf 9076897045045469675542) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 118209782145159) (lf 6863008537417445982238) (lf 118209782145159) (lf 118209782145159)) (node (lf 1126004373065261226) (lf 891789699281633292) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8389369947) (lf 9002758795676143108132) (lf 8389369947) (lf 8389369947)) (lf 3260743)) (node (node (lf 1351717) (lf 93469293944874) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 909809593067159572) (lf 179226167279687) (lf 179226167279687)) (node (lf 15503794345) (lf 7453376426261984362564) (lf 15503794345) (lf 15503794345)) (lf 878296495940796446))) (node (node (node (lf 13355786375) (lf 7600959357463881646096) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 882795697723179044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131406606491847) (lf 747680004065935382) (lf 131406606491847) (lf 131406606491847)) (lf 16712130805)) (node (node (lf 96216999387275) (lf 7379472334386467536924) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633159703) (lf 7231889363602151653384) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1071947978161569818) (lf 135804116066455) (lf 135804116066455)) (lf 3424537)) (node (node (lf 972865490711134344) (lf 8855355976573503766558) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091053) (lf 945833992576466958) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 7748524313849688014884) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 161631833489447) (lf 725157614727577612) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614661) (lf 137447140966420) (lf 114912455614661) (lf 114912455614661)) (node (lf 1126030764498567338) (lf 9003083072441500418116) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 954875284275494988))) (node (node (node (lf 92918464454791) (lf 6346382606463792283672) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 93469293772842) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 9002749780780306956310) (lf 14027448465) (lf 14027448465)) (lf 1135045110511911098)) (node (node (lf 82209907429036952849072136) (lf 8855274910680699322396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135801968320663) (lf 765688905285664780) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 1071964470836232218) (lf 14564368585) (lf 14564368585)) (lf 3309863)) (node (node (lf 85837127663781805736280076) (lf 7379517376979811090472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 1098956382188814350) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 7748515307749944885286) (lf 1827037) (lf 1827037)) (lf 3457393)) (node (node (lf 10920688686960707141640) (lf 725162012908371982) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 181425459003467) (lf 945847186716147732) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507192090799) (lf 1126015363751706706) (lf 132507192090799) (lf 132507192090799)) (lf 6420169578360718196752))) (node (node (node (lf 909820592747806859) (lf 6420241640352802766872) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3288719401) (lf 5534653800828964536328) (lf 3288719401) (lf 3288719401)) (node (lf 46734814781461) (lf 8781532967083465801750) (lf 46734814781461) (lf 46734814781461)) (lf 16577847487)) (node (node (lf 679959) (lf 7527046288075924013086) (lf 679959) (lf 679959)) (node (lf 12416524441) (lf 945832893064888332) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 1108000964973576218) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3506491)) (node (node (lf 105014031999119) (lf 8043708253324154880046) (lf 105014031999119) (lf 105014031999119)) (node (lf 855787295642878112) (lf 9002902898769591320590) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 892997) (lf 9224317884044176670758) (lf 892997) (lf 892997)) (lf 3244411)) (node (node (lf 6789194545579406164104) (lf 107762944606228) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336231399437) (lf 107759387836436) (lf 42336231399437) (lf 42336231399437)) (lf 16175194321) (lf 7600770206279531741200)))) (node (node (node (node (lf 1597579) (lf 7895990169053459496976) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 93469293232154) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 1108000964973576212) (lf 61028197556239) (lf 61028197556239)) (lf 16712130775)) (node (node (lf 7527046280383705464964) (lf 7526983236581629083676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1523892) (lf 1125974681820758024) (lf 1523892) (lf 1523892)) (node (lf 103367511432038939215151126) (lf 891802890870751258) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765)) (node (node (lf 963870386017198214) (lf 7527109338470707314718) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 9002956940865608237068) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 7453250307880231714852) (lf 8389369885) (lf 8389369885)) (lf 3195211)) (node (node (lf 1315079681447624741) (lf 88519813005320) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118210990497927) (lf 1098960780235292692) (lf 118210990497927) (lf 118210990497927)) (node (lf 16711753897) (lf 9002902928456405270596) (lf 16711753897) (lf 16711753897)) (lf 927848736225869854))) (node (node (node (lf 11208417415) (lf 9298059812248247402512) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 765703206922960934) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 945838390623027222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712114361)) (node (node (lf 113811198697607) (lf 7527055294175667142684) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639127) (lf 909801898767892488) (lf 12416639127) (lf 12416639127)) (node (lf 9076770979996205891734) (lf 882798990016725018) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375389)) (node (node (lf 32437673631771) (lf 8043744273325080887326) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 1125977980355641358) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 909817291930681380) (lf 6375989279) (lf 6375989279)) (lf 3473761)) (node (node (lf 127005875314855) (lf 738678858970333196) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 891802890870751252) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930637) (lf 9224317901636362715206) (lf 68727060930637) (lf 68727060930637)) (lf 6198790635077291409424))) (node (node (node (lf 6198790635083801870468) (lf 6198817661073102192664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384971407) (lf 107762944933956) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948553) (lf 747680008763654166) (lf 16174948553) (lf 16174948553)) (lf 68727732019261)) (node (node (lf 114908697059465) (lf 7822320292945868685340) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639449) (lf 76973061865484) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 945864778902454298) (lf 14564270233) (lf 14564270233)) (lf 3457321)) (node (node (lf 120958896832669) (lf 7527055302971760164908) (lf 120958896832669) (lf 120958896832669)) (node (lf 499761) (lf 7748371179367729233934) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 9224254833649393369126) (lf 1810649) (lf 1810649)) (lf 3252619)) (node (node (lf 92919941079177) (lf 765700456868823054) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 1125991174495322132) (lf 129207314784459) (lf 129207314784459)) (lf 132507191861423) (lf 7526974222785304559632))) (node (node (node (lf 42334217707533) (lf 7600842268271616311320) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703057) (lf 9076428662987640897544) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 7453376400973216923670) (lf 119311307530437) (lf 119311307530437)) (lf 137454927200446)) (node (node (lf 29139004497941) (lf 6715398556030482104350) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 7305649320498383061004) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139083) (lf 137447141638170) (lf 138003542139083) (lf 138003542139083)) (lf 3375425)) (node (node (lf 999903581619609750) (lf 7527172400960118521908) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1728707) (lf 8781596013080202592270) (lf 1728707) (lf 1728707)) (node (lf 565285) (lf 7453367404769078444074) (lf 565285) (lf 565285)) (lf 3391869)) (node (node (lf 163830319906859) (lf 10805411860) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912724082885) (lf 1126007667169984532) (lf 114912724082885) (lf 114912724082885)) (lf 2007157) (lf 6346436645261274316816)))) (node (node (node (node (lf 13221568645) (lf 7379517363785671557136) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 115459526115354) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 135247849947156) (lf 114912858300559) (lf 114912858300559)) (lf 16577781943)) (node (node (lf 1171471) (lf 8043492070646436053020) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 765686706262458376) (lf 16443187381) (lf 16443187381)) (node (lf 119311441649815) (lf 1071946878649925658) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 48929945346057) (lf 8043618172535514284062) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107381) (lf 675618010907705358) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 9076563786369625047076) (lf 14832853149) (lf 14832853149)) (lf 3293523)) (node (node (lf 98967590600869) (lf 747686057956655112) (lf 98967590600869) (lf 98967590600869)) (node (lf 8486466157489772093634) (lf 93461307146260) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136354878521512) (lf 9002920942854914785348) (lf 136354878521512) (lf 136354878521512)) (lf 927848736896958504))) (node (node (node (lf 1122313) (lf 9298077826646756917264) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 945847192018108454) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 6125057705276382412822) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 207815952777274)) (node (node (lf 7600842263877932630150) (lf 7379508363183486566428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292311) (lf 9224317867551502254088) (lf 12819292311) (lf 12819292311)) (node (lf 5973401625) (lf 1071950177184858138) (lf 5973401625) (lf 5973401625)) (lf 3408159)) (node (node (lf 50031738724379) (lf 9298239963929923944478) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 9002686725987477143566) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 1071946878650515492) (lf 14967070879) (lf 14967070879)) (lf 3309933)) (node (node (lf 1035923583082487942) (lf 891801246301208588) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399365) (lf 1071946878649925652) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 9003083073541012045894) (lf 68726792233005) (lf 68726792233005)) (lf 7379382255796850196496))) (node (node (node (lf 7379454317793767399558) (lf 7600770210677578252312) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458745999) (lf 1071965573770756166) (lf 131404458745999) (lf 131404458745999)) (node (lf 1522266157846528083) (lf 7748398205363540017174) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139105067245757)) (node (node (lf 7674566190327676371080) (lf 9150566931048665137180) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 675616911664529420) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978075) (lf 1107994367903711258) (lf 67626206978075) (lf 67626206978075)) (lf 3244331)) (node (node (lf 34636696870935) (lf 9297942734051098345516) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 7748380186566983991310) (lf 1564849) (lf 1564849)) (node (lf 1777825) (lf 7748542329347709157414) (lf 1777825) (lf 1777825)) (lf 3408249)) (node (node (lf 101716168335497) (lf 945844441963970574) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478226456770) (lf 945849385739436052) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16040911055) (lf 8043483056850111528976))) (node (node (node (lf 1207006484530069517) (lf 8043618169236979400728) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686383) (lf 639585921125171208) (lf 16174686383) (lf 16174686383)) (node (lf 134704470319301) (lf 8781559988681230073878) (lf 134704470319301) (lf 134704470319301)) (lf 1056881)) (node (node (lf 1237015) (lf 7895990176750040891422) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025091626) (lf 6272640659568023879692) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 138003407855819) (lf 1126034055449444378) (lf 138003407855819) (lf 138003407855819)) (lf 3506497)) (node (node (lf 270367) (lf 8043708259921224646714) (lf 270367) (lf 270367)) (node (lf 117111747289221) (lf 1098956382189486094) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892519) (lf 9002893906963499352106) (lf 1892519) (lf 1892519)) (lf 3383707)) (node (node (lf 129204361732267) (lf 738678859641421846) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 1071965570347876372) (lf 121509793849485) (lf 121509793849485)) (lf 139104933028053) (lf 6862963493724590800912)))) (node (node (node (node (lf 882795696314450053) (lf 7896044212248988041232) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 6936768500368374268044) (lf 135250735710234) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 1126030756914511892) (lf 113813078204559) (lf 113813078204559)) (lf 2039929)) (node (node (lf 43433863667727) (lf 6346436651858344083484) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 1071931485487054856) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 882796790993436698) (lf 135804116164807) (lf 135804116164807)) (lf 3457297)) (node (node (lf 84628054252200188107194376) (lf 7600959365160463040542) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 765690004797292558) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 7748515306650433257508) (lf 16980353229) (lf 16980353229)) (lf 3539287)) (node (node (lf 1368103) (lf 909815644542287880) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 7247970324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 9002956971651933814852) (lf 16040943787) (lf 16040943787)) (lf 927848737299611694))) (node (node (node (lf 40134926082057) (lf 9298113855443775946768) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221931) (lf 882798996258062378) (lf 131403519221931) (lf 131403519221931)) (node (lf 7583965201) (lf 7453223278585886048278) (lf 7583965201) (lf 7583965201)) (lf 139105067163835)) (node (node (lf 1187857) (lf 7600896313666168111132) (lf 1187857) (lf 1187857)) (node (lf 16577388695) (lf 7748272099076415275020) (lf 16577388695) (lf 16577388695)) (node (lf 14564384981) (lf 891820483057057818) (lf 14564384981) (lf 14564384981)) (lf 3162407)) (node (node (lf 6107389979) (lf 8043555127638289121320) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 891790796242763790) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 7748398214159633039398) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 26940786663461) (lf 1071945231396356108) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 765703198936973332) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648379043718479918) (lf 1098989367538319434) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 9297843639466133225488))) (node (node (node (lf 13624254603) (lf 9297870665461944008728) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1071972170840522834) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119860996235458) (lf 7305793441184017317910) (lf 119860996235458) (lf 119860996235458)) (lf 139104999932092)) (node (node (lf 188437) (lf 7379454321087469649950) (lf 188437) (lf 188437)) (node (lf 16711622839) (lf 747674506507796492) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 1098989367538040858) (lf 67626072694859) (lf 67626072694859)) (lf 3359031)) (node (node (lf 52231030431771) (lf 7600878309163263246382) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 7453367389375915655182) (lf 1548449) (lf 1548449)) (node (lf 1892547) (lf 9076707902657212792870) (lf 1892547) (lf 1892547)) (lf 3506553)) (node (node (lf 11879653541) (lf 10804740116) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478159274122) (lf 1125993373518610452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8855513644349823500462) (lf 6420178585559972954128))) (node (node (node (lf 112711552835723) (lf 7896134288639582126104) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879653521) (lf 765686706262409224) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 1071939182069121046) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3449251)) (node (node (lf 47832447000599) (lf 6862999530218191224862) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325099) (lf 9224119711366920847372) (lf 12819325099) (lf 12819325099)) (node (lf 1126021967399051466) (lf 7453232293481722200100) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3342661)) (node (node (lf 1319071) (lf 9150566947541339553850) (lf 1319071) (lf 1319071)) (node (lf 954875284410613892) (lf 747680004065902612) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 8781596028473365381162) (lf 16577781959) (lf 16577781959)) (lf 954870333587488792)) (node (node (lf 837765199746654346) (lf 891801246972297238) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8117504253868195217548) (lf 945866977925742612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 138555110105300) (lf 7895981161854204739600))))) (node (node (node (node (node (lf 1597573) (lf 7379481334988652527632) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1125988427595989014) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 115455969345556) (lf 1695823) (lf 1695823)) (lf 1684412239320891446)) (node (node (lf 112711552835717) (lf 6715326497336932417564) (lf 112711552835717) (lf 112711552835717)) (node (lf 12483739828) (lf 74774038609928) (lf 12483739828) (lf 12483739828)) (node (lf 65426781003847) (lf 747687700647411738) (lf 65426781003847) (lf 65426781003847)) (lf 3211529)) (node (node (lf 819742003801809030) (lf 8043600158137004769310) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094124085) (lf 9002902897670079692812) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 9224119724561060380708) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 29140078370853) (lf 137449759055994) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 945838390622994452) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712081609) (lf 7748524331441874059332) (lf 16712081609) (lf 16712081609)) (lf 878297595452440606))) (node (node (node (lf 10134610055) (lf 7822320286348798918672) (lf 10134610055) (lf 10134610055)) (node (lf 846773498580074636) (lf 891802896977936420) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 765694402843852822) (lf 122609439662223) (lf 122609439662223)) (lf 16712130777)) (node (node (lf 113809185431691) (lf 8043555121041219354652) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544570728470) (lf 7748398197666958622728) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9076798002144061571270) (lf 1098969576328445978) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473689)) (node (node (lf 972878685320454294) (lf 8043708244528061857822) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091037) (lf 78072573493262) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 891802893421166628) (lf 6376087631) (lf 6376087631)) (lf 3375457)) (node (node (lf 161631833538599) (lf 88520081440780) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125765) (lf 747687700647411732) (lf 119310502125765) (lf 119310502125765)) (node (lf 8389533805) (lf 9076707920249398837318) (lf 8389533805) (lf 8389533805)) (lf 1117009268907638868))) (node (node (node (lf 92918464454789) (lf 6862891440528599253016) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 1071950180607967274) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432137) (lf 9076536757075279380502) (lf 14027432137) (lf 14027432137)) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 9150422815860589019164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 882782497342128140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1098986069003108378) (lf 16711885013) (lf 16711885013)) (lf 3326247)) (node (node (lf 85837127663781805736230924) (lf 7379535391378320605224) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 6125057700878335901710) (lf 1564847) (lf 1564847)) (node (lf 1827033) (lf 882796793678037030) (lf 1827033) (lf 1827033)) (lf 3482023)) (node (node (lf 10920724719606218129416) (lf 88520215707662) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 181425459019851) (lf 91266713174036) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175194343) (lf 9003083080138081812562) (lf 16175194343) (lf 16175194343)) (lf 6641530507245635469328))) (node (node (node (lf 1155085) (lf 7527046284777389129752) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 630578716367486984) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158293) (lf 9002893895968383074326) (lf 64327135158293) (lf 64327135158293)) (lf 137455464202462)) (node (node (lf 679963) (lf 8043555122140730982430) (lf 679963) (lf 679963)) (node (lf 16711622825) (lf 76973061914636) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 130849266565146) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522875)) (node (node (lf 122606218043535) (lf 9298086850338686091310) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 909805197302775822) (lf 1614019) (lf 1614019)) (node (lf 892965) (lf 1071947978162143270) (lf 892965) (lf 892965)) (lf 3309947)) (node (node (lf 1400875) (lf 108862456250388) (lf 1400875) (lf 1400875)) (node (lf 59929625469003) (lf 1071964470836232212) (lf 59929625469003) (lf 59929625469003)) (lf 16175194289) (lf 7895918111459421437968)))) (node (node (node (node (lf 106661890015364) (lf 8043564121643404345360) (lf 106661890015364) (lf 106661890015364)) (node (lf 59926403915789) (lf 107762944606234) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 1126015363751493652) (lf 61028197523471) (lf 61028197523471)) (lf 16712130743)) (node (node (lf 7527046286980976582794) (lf 7600770212876601507868) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1523894) (lf 6051207670890045292552) (lf 1523894) (lf 1523894)) (node (lf 119311441748167) (lf 909817289648668698) (lf 119311441748167) (lf 119311441748167)) (lf 3293453)) (node (node (lf 963870386419851398) (lf 7600896314765679738910) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094009373) (lf 9224317869750525509644) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 7748398213060121411620) (lf 14832853205) (lf 14832853205)) (lf 3244363)) (node (node (lf 99517413531813) (lf 725162012505718792) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151111) (lf 1125982378402168852) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549855944) (lf 9076689904751377694788) (lf 136355549855944) (lf 136355549855944)) (lf 981891931754414110))) (node (node (node (lf 13355901063) (lf 7600977371862391160848) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 882796797234806822) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 82470620053526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1121531563521802424)) (node (node (lf 113811198828687) (lf 7600842270470639566876) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107859607) (lf 945830695786921992) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 891806189405683738) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773)) (node (node (lf 50029859676187) (lf 8855419026968287068190) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 6051207674188580175886) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 9002920925262728740900) (lf 14967070935) (lf 14967070935)) (lf 3490145)) (node (node (lf 127005875364007) (lf 747686058225090572) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 909817289648668692) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 1071965570348187718) (lf 68727060930605) (lf 68727060930605)) (lf 6346364587667236257808))) (node (node (node (lf 7379382255801213173892) (lf 6420178589958019465240) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015105872015) (lf 1071964474259128388) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 9002758787979561713686) (lf 14027399313) (lf 14027399313)) (lf 114852675792889672658288700)) (node (node (lf 114910844559503) (lf 8043708243428550230044) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639541) (lf 1071933684510261260) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 108858899480602) (lf 16711884953) (lf 16711884953)) (lf 3506473)) (node (node (lf 990895282853224588) (lf 7600842279266732589100) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 738668411462385678) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 7453376409769309945894) (lf 1810641) (lf 1810641)) (lf 3277175)) (node (node (lf 11342766245) (lf 882794047180668942) (lf 11342766245) (lf 11342766245)) (node (lf 120410282221707) (lf 882798990016725012) (lf 120410282221707) (lf 120410282221707)) (lf 16040943823) (lf 7600761199080276983824))) (node (node (node (lf 42334217805837) (lf 7379508360984463310872) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 639585915219591176) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 891795196839772182) (lf 134704738771155) (lf 134704738771155)) (lf 135255903944894)) (node (node (lf 46731190542357) (lf 6862972508620426952734) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450027) (lf 7453223273088327909388) (lf 67624193450027) (lf 67624193450027)) (node (lf 122610245066955) (lf 1099009158747635738) (lf 122610245066955) (lf 122610245066955)) (lf 3408193)) (node (node (lf 999903581619609742) (lf 7822320306140008218676) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 9002956941965119864846) (lf 1613893) (lf 1613893)) (node (lf 1958119) (lf 7748515309948968140842) (lf 1958119) (lf 1958119)) (lf 3416479)) (node (node (lf 163831125213227) (lf 130852689133588) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724082829) (lf 909835981346619412) (lf 114912724082829) (lf 114912724082829)) (lf 68727597867093) (lf 6420223621556246741008)))) (node (node (node (node (lf 11074117765) (lf 7527109330774125920272) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 10805411866) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 137447141638164) (lf 131405666967751) (lf 131405666967751)) (lf 16577650871)) (node (node (lf 25840603766799) (lf 8855148809891132719132) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058213) (lf 891787497707880456) (lf 12685058213) (lf 12685058213)) (node (lf 122609976631495) (lf 1098968476816801818) (lf 122609976631495) (lf 122609976631495)) (lf 3293455)) (node (node (lf 31337759285257) (lf 8855274911780210950174) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107373) (lf 78067070566414) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 9224137738959569895460) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 94569275629700) (lf 765700456466169864) (lf 94569275629700) (lf 94569275629700)) (node (lf 7896134315035445444742) (lf 107756703137812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136355549610152) (lf 9224281871739832057924) (lf 136355549610152) (lf 136355549610152)) (lf 954870334661230632))) (node (node (node (lf 22541666230281) (lf 7896134284241535614992) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 91270270517286) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 6272631657866327261206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980599019)) (node (node (lf 7600842271574581174410) (lf 6863008536317934354460) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577454263) (lf 1098953083654602760) (lf 16577454263) (lf 16577454263)) (node (lf 5973385241) (lf 1098971775351734298) (lf 5973385241) (lf 5973385241)) (lf 3490079)) (node (node (lf 3959676955) (lf 9298275992726942973982) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 738668406630465550) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1098968476817391652) (lf 14967038159) (lf 14967038159)) (lf 3342701)) (node (node (lf 1035927981128999046) (lf 909815644810723340) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270277) (lf 1098968476816801812) (lf 14564270277) (lf 14564270277)) (node (lf 13429788193594314162220) (lf 945866979670638666) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 7600743184681767469072))) (node (node (node (lf 7379454317793767399556) (lf 7895918115857467949080) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7010555477762724118670) (lf 945866983227408458) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 120410953392339) (lf 765694407273168918) (lf 120410953392339) (lf 120410953392339)) (lf 139104664395965)) (node (node (lf 7674638256168252850316) (lf 9298140883638609985564) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 6051207673089068548108) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 1126008766681628698) (lf 52232909905947) (lf 52232909905947)) (lf 3260715)) (node (node (lf 52228882915351) (lf 8043618180232095678508) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 747675610717143054) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 909818391442309158) (lf 1712289) (lf 1712289)) (lf 3424633)) (node (node (lf 12416524455) (lf 88520216379406) (lf 12416524455) (lf 12416524455)) (node (lf 8043708269824413548682) (lf 93465736462356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040911023) (lf 9297861653864642740240))) (node (node (node (lf 1207006484530167821) (lf 7822320290746845429784) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879686313) (lf 675614712372822024) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 9076707893861119770646) (lf 134704738771141) (lf 134704738771141)) (lf 3219847)) (node (node (lf 2080579607) (lf 8043564129339985739806) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751533025091610) (lf 7231871351402665394188) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029675210) (lf 1126035154961088538) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522881)) (node (node (lf 270365) (lf 8043735281518988918842) (lf 270365) (lf 270365)) (node (lf 954875284611965122) (lf 9003083042754686468110) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16577847527) (lf 9076689890457726533674) (lf 16577847527) (lf 16577847527)) (lf 878288798419763216)) (node (node (lf 102815948431499) (lf 747686058896179222) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724033677) (lf 1098987168514752532) (lf 114912724033677) (lf 114912724033677)) (lf 139104933028021) (lf 7379472327789397770256)))) (node (node (node (node (lf 9597689991) (lf 8043618164838932889616) (lf 9597689991) (lf 9597689991)) (node (lf 846773498580123812) (lf 137449758998554) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131406606491851) (lf 1108019656671526932) (lf 131406606491851) (lf 131406606491851)) (lf 113643749955258445950812216)) (node (node (lf 1215997190170869775) (lf 6420223628153316507676) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 134702859460773) (lf 1098953083653931016) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211661586583) (lf 891803990382395418) (lf 118211661586583) (lf 118211661586583)) (lf 3490065)) (node (node (lf 101715094462601) (lf 7896107270340352737310) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 882783596853755918) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 882795694166409252) (lf 14832738461) (lf 14832738461)) (lf 3359067)) (node (node (lf 30239724216359) (lf 945844441561317384) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 130849265893396) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 9224317900536851087428) (lf 16846250187) (lf 16846250187)) (lf 981891933230809140))) (node (node (node (lf 1188989885655154697) (lf 9298140877041540218896) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318524477583) (lf 891806195512819754) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 7748371183765775745046) (lf 14027448525) (lf 14027448525)) (lf 16846250171)) (node (node (lf 9346855575561) (lf 7822257242551085383708) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 639588120148426764) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 909834881834975258) (lf 14564384969) (lf 14564384969)) (lf 3211559)) (node (node (lf 15944730714125) (lf 7600842277067709333544) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 945833992576516110) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 765703203366191142) (lf 14966972575) (lf 14966972575)) (lf 3309935)) (node (node (lf 31338833174565) (lf 1098966829160628236) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 882796790993436692) (lf 1663051) (lf 1663051)) (node (lf 201218077605934) (lf 1071972167417954386) (lf 201218077605934) (lf 201218077605934)) (lf 5829873768000938803216))) (node (node (node (lf 11476787339) (lf 6346436649659320827928) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 137449758998636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119861130453186) (lf 7453367393773962166294) (lf 119861130453186) (lf 119861130453186)) (lf 139104597278908)) (node (node (lf 221205) (lf 8043537107742221467678) (lf 221205) (lf 221205)) (node (lf 12416622761) (lf 765688905285713932) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 115455969345562) (lf 50033349713947) (lf 50033349713947)) (lf 3506487)) (node (node (lf 86441664234464075638292494) (lf 7600896323561772761134) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 882783599538503694) (lf 1515697) (lf 1515697)) (node (lf 1925315) (lf 945847188461338662) (lf 1925315) (lf 1925315)) (lf 3539321)) (node (node (lf 101716168319113) (lf 90170758299668) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 891820483057057812) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 6862900443329807499280))) (node (node (node (lf 95117487743109) (lf 6198817663272125448220) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686377) (lf 882780298318872584) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070630109380) (lf 1098960780235997206) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3482023)) (node (node (lf 47832447049751) (lf 7379508364282998194206) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845889723) (lf 7231889365801174908940) (lf 16845889723) (lf 16845889723)) (node (lf 1126020867820241098) (lf 7748380198661611896868) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162439)) (node (node (lf 1319069) (lf 9298140900131284402234) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 765694402843820052) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9002956957358282653738) (lf 16577781927) (lf 16577781927)) (lf 878288799225069596)) (node (node (lf 1053944579064430763) (lf 909815645481811990) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 936861435992506508) (lf 111057922768916) (lf 936861435992506508) (lf 936861435992506508)) (lf 138555110105268) (lf 8043555114444149587984))))) (node (node (node (node (node (lf 1138823) (lf 7527055287578597376016) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 90170758299674) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 1071972167417741332) (lf 61028197556295) (lf 61028197556295)) (lf 205616661053494)) (node (node (lf 6346382602072256233604) (lf 6862900449926877265948) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12483739828) (lf 1071931485487005704) (lf 12483739828) (lf 12483739828)) (node (lf 65426781003799) (lf 765702099425329178) (lf 65426781003799) (lf 65426781003799)) (lf 3293449)) (node (node (lf 963857191877664902) (lf 9297978755151535980574) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124061) (lf 909804097791148044) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 7231889378995314442276) (lf 8389369933) (lf 8389369933)) (lf 3342663)) (node (node (lf 3020234789) (lf 725156514947497992) (lf 3020234789) (lf 3020234789)) (node (lf 118211393167559) (lf 82470620020756) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 891820485607211076) (lf 16712081577) (lf 16712081577)) (lf 878304192522305566))) (node (node (node (lf 11208351879) (lf 7896107262643771342864) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 909817295487451172) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 882787994900316182) (lf 131405532684431) (lf 131405532684431)) (lf 16712130745)) (node (node (lf 113809185431687) (lf 6715398554930970476572) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407757334) (lf 7748515291257270468616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 1107976775717404698) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490073)) (node (node (lf 972878685320454280) (lf 8855364983772758523934) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1564735) (lf 1071934784021889038) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 9002902910864219226148) (lf 6376087583) (lf 6376087583)) (lf 3408225)) (node (node (lf 100617059377319) (lf 725162012774154252) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512069) (lf 765702099425329172) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 945864780647383110) (lf 7584194637) (lf 7584194637)) (lf 5756068777307456864272))) (node (node (node (lf 110510650499205) (lf 7379400274593406222360) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105904783) (lf 891820489163980868) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948557) (lf 9224110709665224228886) (lf 16174948557) (lf 16174948557)) (lf 68727732084845)) (node (node (lf 79724190736521) (lf 9297996768450533867548) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655849) (lf 891789696731086860) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 1107993268392067098) (lf 14564368537) (lf 14564368537)) (lf 3375401)) (node (node (lf 103364831715468) (lf 8043618178033072422952) (lf 103364831715468) (lf 103364831715468)) (node (lf 1564831) (lf 7231862345302922264590) (lf 1564831) (lf 1564831)) (node (lf 1827025) (lf 8781532975879558823974) (lf 1827025) (lf 1827025)) (lf 3506545)) (node (node (lf 97318121824421) (lf 738678859104550926) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 1071947978161569812) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 9224471030620763357266) (lf 16175194319) (lf 16175194319)) (lf 6862891436130552741904))) (node (node (node (lf 24740957921293) (lf 7895981166252251250712) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 7748263089678137262088) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 9076680872263355498518) (lf 64327135043605) (lf 64327135043605)) (lf 137455464202430)) (node (node (lf 1946361877) (lf 8855211861385427648542) (lf 1946361877) (lf 1946361877)) (node (lf 16711622809) (lf 1071933684510310412) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 134148204101658) (lf 121510733439179) (lf 121510733439179)) (lf 3277117)) (node (node (lf 855771900802154638) (lf 9298140893534214635566) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630403) (lf 9002920913168100835342) (lf 1630403) (lf 1630403)) (node (lf 958533) (lf 1125991174495895590) (lf 958533) (lf 958533)) (lf 3342715)) (node (node (lf 32438747504683) (lf 111061479538708) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 1098986069003108372) (lf 59928551710733) (lf 59928551710733)) (lf 16174948529) (lf 8043492064049366286352)))) (node (node (node (node (lf 9463472261) (lf 6862999522521609830416) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 108862456250394) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 130849266565140) (lf 114912858300615) (lf 114912858300615)) (lf 136905775308983)) (node (node (lf 7527046286980775231620) (lf 7822131141761518780444) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 738665108095582216) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 945846087204503578) (lf 135804250415315) (lf 135804250415315)) (lf 3326221)) (node (node (lf 1253401) (lf 7822257243650597011486) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 1071933684510982156) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 765702103854563364) (lf 14832853197) (lf 14832853197)) (lf 3293515)) (node (node (lf 99517145063557) (lf 88519813054472) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486173319) (lf 90162369609748) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355549855912) (lf 7748542345840383574084) (lf 136355549855912) (lf 136355549855912)) (lf 1080971123556745246))) (node (node (node (lf 13356032135) (lf 7896125277042280857616) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 891803996489564198) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781587041621250719886) (lf 1071939182068449302) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056315)) (node (node (lf 6420178585566483398790) (lf 7895990175650529263644) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 8781596009781667708936) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 945849385739436058) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473693)) (node (node (lf 3959660571) (lf 9150566932148176764958) (lf 3959660571) (lf 3959660571)) (node (lf 4228309039) (lf 7231799294908138962958) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 945846088949710884) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 819750800968704134) (lf 765700456734605324) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14564270279) (lf 945846087204503572) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 1098987168515063878) (lf 62129722466349) (lf 62129722466349)) (lf 6420151563962208682000))) (node (node (node (lf 7379454313395251101828) (lf 6862900447727854010392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458746023) (lf 909835987185123398) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948497) (lf 9224119716864478986262) (lf 16174948497) (lf 16174948497)) (lf 114852675792889672121417788)) (node (node (lf 97316510998665) (lf 8043744272225569259548) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 1098955282677137420) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1071965570347876378) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 1302559) (lf 7822203208151649861676) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 9002749776382260445198) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 891803992932794406) (lf 1810593) (lf 1810593)) (lf 3309943)) (node (node (lf 97318121824393) (lf 891801246435426318) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314800843) (lf 891806189405683732) (lf 129207314800843) (lf 129207314800843)) (lf 16040943791) (lf 7822122127965194256400))) (node (node (node (lf 1206988891270283277) (lf 7379517368183718068248) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879702697) (lf 7231763262812585050120) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 9076689879462610255894) (lf 121510330785989) (lf 121510330785989)) (lf 1056893)) (node (node (lf 46732801155093) (lf 7379481342685233922078) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450011) (lf 7748371178268217606156) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356819) (lf 1108016358136594458) (lf 138003676356819) (lf 138003676356819)) (lf 3440961)) (node (node (lf 8191210140627843072142) (lf 8043618185729653817398) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459212463857270853) (lf 9224317870850037137422) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2023655) (lf 882798992701292586) (lf 2023655) (lf 2023655)) (lf 3506557)) (node (node (lf 163831125229611) (lf 135250735710228) (lf 163831125229611) (lf 163831125229611)) (node (lf 121509793849541) (lf 945864778902454292) (lf 121509793849541) (lf 121509793849541)) (lf 68727597867061) (lf 8043537100045640073232)))) (node (node (node (node (lf 13221601413) (lf 7600896307069098344464) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 130852689133594) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 1099009158747635732) (lf 114912858267791) (lf 114912858267791)) (lf 135805189939383)) (node (node (lf 43432789811215) (lf 9150296715071022415900) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443220149) (lf 945830694041632776) (lf 16443220149) (lf 16443220149)) (node (lf 135804653068499) (lf 1107975676205760538) (lf 135804653068499) (lf 135804653068499)) (lf 3375377)) (node (node (lf 84628054252200188107210772) (lf 9150422816960100646942) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 738668406630416398) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 7305793448880598712356) (lf 16980353237) (lf 16980353237)) (lf 3359063)) (node (node (lf 98967322140804) (lf 882794046778015752) (lf 98967322140804) (lf 98967322140804)) (node (lf 8486430125394151096454) (lf 108856348983316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 945863681135755332) (lf 16846282987) (lf 16846282987)) (lf 981891932425502760))) (node (node (node (lf 40133852274697) (lf 8043708236831480463376) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524510375) (lf 1071947981584711718) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465169) (lf 7231862349700968775702) (lf 5436465169) (lf 5436465169)) (lf 16980599003)) (node (node (lf 7600842271574581174406) (lf 7379517370382741323804) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282290327) (lf 6051171644292049518604) (lf 12282290327) (lf 12282290327)) (node (lf 5973286937) (lf 1107978974740693018) (lf 5973286937) (lf 5973286937)) (lf 3178789)) (node (node (lf 6107160603) (lf 6420241649148895789096) (lf 6107160603) (lf 6107160603)) (node (lf 12819325103) (lf 747675606019424270) (lf 12819325103) (lf 12819325103)) (node (lf 1827031) (lf 9224443983734231646244) (lf 1827031) (lf 1827031)) (lf 3211631)) (node (node (lf 1035927981531652230) (lf 945844441829752844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 1107975676205760532) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 9002956974950468698186) (lf 1957999) (lf 1957999)) (lf 7895891089861657165840))) (node (node (node (lf 9597722763) (lf 8043492068447412797464) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1071967772794011722) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380739748034) (lf 8781415873493153955862) (lf 981902380739748034) (lf 981902380739748034)) (lf 139105000128732)) (node (node (lf 7674638256168252850312) (lf 6346436652957855711262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 9002686724887965515788) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 945866977925742618) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 34636696870927) (lf 7527172396562072010796) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 9002758783581515202574) (lf 1548473) (lf 1548473)) (node (lf 999920078052524192) (lf 8781559997477323096102) (lf 999920078052524192) (lf 999920078052524192)) (lf 3449251)) (node (node (lf 11342766217) (lf 1071945231530573838) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 1071950177184858132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 131407143362735) (lf 6198817656675055681552))) (node (node (node (lf 95117487743115) (lf 7896107267041817853976) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 74768535683080) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 945838392368316438) (lf 134705007206597) (lf 134705007206597)) (lf 3252619)) (node (node (lf 30238650343447) (lf 8855220868584682405918) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107371) (lf 7305658327697637818380) (lf 12685107371) (lf 12685107371)) (node (lf 999920078253867210) (lf 7231871364596804927524) (lf 999920078253867210) (lf 999920078253867210)) (lf 3547567)) (node (node (lf 270361) (lf 8043744288718243676218) (lf 270361) (lf 270361)) (node (lf 918844288368394372) (lf 82465117093908) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 909820590465564714) (lf 16040911047) (lf 16040911047)) (lf 878304191582781456)) (node (node (lf 129205167038635) (lf 765700457405693974) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 1107994367903711252) (lf 121509793800333) (lf 121509793800333)) (lf 136905641074869) (lf 7527046280379342618640)))) (node (node (node (node (lf 10134560903) (lf 9297996761853464100880) (lf 10134560903) (lf 10134560903)) (node (lf 792728653582860428) (lf 747687708901818404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609439694991) (lf 1126034055449444372) (lf 122609439694991) (lf 122609439694991)) (lf 13872528070710259286072)) (node (node (lf 1216014783430656015) (lf 7379454319987958022172) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1098981675520925860) (lf 7453223270889304653832) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164759) (lf 945847186716147738) (lf 135804116164759) (lf 135804116164759)) (lf 3522833)) (node (node (lf 119307280507017) (lf 8043681222930297585694) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 891790796242714638) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 8781532974780047196196) (lf 16980353181) (lf 16980353181)) (lf 3490139)) (node (node (lf 1324087980348211239) (lf 1071945231127920648) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 134148203429908) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 1071964470836559940) (lf 16846250155) (lf 16846250155)) (lf 927848737836482614))) (node (node (node (lf 1188989886728896521) (lf 5829873772398985314328) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 131403519221927) (lf 909820594022334506) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 738672809508896790) (lf 14027448521) (lf 14027448521)) (lf 16846119099)) (node (node (lf 44533509398537) (lf 7896044218846057807900) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322663) (lf 76967558938636) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 945863679390810138) (lf 16711885015) (lf 16711885015)) (lf 3227943)) (node (node (lf 85835946946058649289785356) (lf 7822203205952626606120) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292319) (lf 78072573542414) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 7305793449980110340134) (lf 1826975) (lf 1826975)) (lf 3342703)) (node (node (lf 22542605918217) (lf 1107974028415385612) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 891803990382395412) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 1098993765584830546) (lf 16175194347) (lf 16175194347)) (lf 6198808649475800924176))) (node (node (node (lf 13624270987) (lf 6420223625954293252120) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1099009161767583854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 7748515298953851863062) (lf 1744981) (lf 1744981)) (lf 16846348527)) (node (node (lf 679957) (lf 6420241643651337650206) (lf 679957) (lf 679957)) (node (lf 12416622745) (lf 882782497342177292) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 1071972167417741338) (lf 67626072694811) (lf 67626072694811)) (lf 3359035)) (node (node (lf 86441664369572614550798358) (lf 8043618181331607306286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 9002893891570336563214) (lf 1515681) (lf 1515681)) (node (lf 15705358530) (lf 8781596026274342125606) (lf 15705358530) (lf 15705358530)) (lf 3187075)) (node (node (lf 12416524453) (lf 91270269943828) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162635) (lf 909834881834975252) (lf 59928820162635) (lf 59928820162635)) (lf 13577380161132323012656) (lf 7379409277394614468624))) (node (node (node (lf 112709673787525) (lf 6346391615862070296604) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686353) (lf 891787497707831304) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269653364932) (lf 9003083047152732979222) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3514795)) (node (node (lf 118209782161559) (lf 8043591150937750011934) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001528610987) (lf 7748398199865981878284) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021967331868874) (lf 747687705345048612) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211591)) (node (node (lf 1319065) (lf 88520216551438) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 882787994900283412) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15503777959) (lf 1098971775352274986) (lf 15503777959) (lf 15503777959)) (lf 954870333855924252)) (node (node (lf 1053937981860438154) (lf 945844442500841494) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990906280989769868) (lf 1071967769371164692) (lf 990906280989769868) (lf 990906280989769868)) (lf 136355885252788) (lf 9297933711458680799248))))))
set_option maxRecDepth 524288 in
private def p27352 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc420b9c3651bfd05760b9815c82bf05cc0af416182e60582061c17901853ae60c08ec29d6f060475b46b1802e1ac21bcc01906f13ad618a8eb48d3705e434d4e0f8ce6383a73fc02d1cfd39b61b28e6c9ce7130c7394e7d85ba39f2712c0151c4903660c080d881a7060406940d78302035a1bbc36506ed03560c080d4829305f40a4414782fa051a1ebc36907ad05be0bd816e82d705ec0b5445986d6116222bc36b08ad0dd61b2837487330d9c1cc439586ce0e521cbc367072d116e1b5845a88bb0dac22e43d386d20f4a1edc36907b5049e0bf8126824705fc091412582fe04921eac36907a90f661b483d882d305ec0b4416d82f605b271ac1811d711a7e1b2869e81ff05fc07f475580c238d2364c7570d911bd61a685410eaa1bd2375c6eb06993bb61a686f70de93bae0148e7a886b015c063808a885f121426d8df084bf10d42a3842e84b309641a9825e9da319d41bf4ea580ba3a923b2c02b1da11c3e31987650e1d3ba61218027036d3b9e02e80b88d2b1c8c34a4ee589120e12771c3690abd3b862fe84809dbf0854201474d8e761d3276ec09901361f9276dc3851db337743684ed5870a16e439c87008dff1bfc0d2474b9daa0e1239cc74b0e713b5e27083c49dab1c04769c74b0e7216f2768c2b702191d9e38283848db31b6431986e90ecd3b3e2de87378ec21cda766ce1103493b2e24183849d93156c00b83769d8f0f9c105882c9c43072c0ca482d9c4207b23f0c807105a026c3f0480d90461f9c04d880c9047025c04c88f480ab23bc411405380aa00040294ec582ea03b4167811a9d8709dc06a4ec18b720f046fa873c9d7f14c43364ebd8a6e129275dc2b3051a0ce40824eb9889e09fc06b4445888a143c2ab45df8ce6177a75bc44d01a905360be814c9d6b07c473a4eb384ee0882754c30f0c9d1da63a487688d3f004c34f40ff81fe0b647544eb18a86151c1ff4eaf897a14d4756c43f0aad3aae01280ae9d0b0b4c25c85411d0a045a754c4c102493a9e00f800c8d8b1b140d14ea58486080a3a2c05900190b4616881c48d630fc402d80888d3b1cbc34e469b84d610ec060413f82f2025c29580c10d2e1a6c3b987450d621abc0b08349027d3a8e24e81069d430d9c00983a906ed0e6e1b3857107353a7e1b385710abd3a762b58e5e9c530dc42014dd986ce37622f0ce290bc13a6e17881ec9d330d9c1d383789d2f0ea40264e95860213e2749c45508f13a462b7855e9d1f01840064e8d82ee142c07581448383070435286cb8e8a1b2a350c1770d411a8e3ab86a28ddf1bbc1a64e8b8ada163a744c1770236031435187570d311b6e3b986da8d4f1cbc3534e8780be009c0064145861e0512742c6a30eae1ca233ec67d0d351d263b986b08d43046c35081448d5b1d843a4407780ee003234fc3b706ed1a06340869e8d431ab43b686a08e8719f43a14e8383060a7a740c1e10329383e135843b0bc11dae3b6876a8df31c8c37c45838b06157a354c6810d511d7e01f86bb8d761a0e3af86828d8b1b1470783829cff127473d4e7d84ea06340f14e7b86ce0e6a739c4451ce5052e0be814a8e5b15043968728862f05f418b8e79866a0d8a73bc099012e213273ac26d044139ce1b883ba9c37130c23d49618456386a1bdc365087e14bc73689610aae0f1c261837a9ce326c41b14e6f8a920d8a736c50d0a1e0dea732c9dd06c5214e429809510d51bb6376834c92c310fc732855692370f1c1ff48ef9236026404b88ee9237246c04a89609cd715cc0db4e6986ca0de2733c36506f539961d2842c9cc7074416247558d021cc2396c61f0cf719ec3aa47158eda1c5233fc67f0e5a1502730c2fd05620a3272fc9ab06c539762cf855e9cb715fc2af4e59863609d41b1412182fe048272bc9df06c5395651583629ca715cc2af4e5197aa15845ec4e4f87ba0f02726c9e106c5392e1e08df703d93926158836282cf05ec19c81668d231a443b0870a9c8f0d942af47658e461d92722c0a11c871a4c3804e419b9e1c2a71fc5770abd38f62d0855e9c77166c2af4e398b3638ca71bc0a10d7e1a4e3a586929c6b0da42d083da9c6715d42af4e318b3e38c236fc7730dbd38c618082029c5f165c2af46778d2619dc35f81a087270d9c1c94e2d8eda1ab2715c6730bbe38a61a687430e8a1bc23b1c74b0ec5389e1b283a70725389602c8215010d388e5608299159d1c5e3b987169c4337dc1e14e1f8da207aa70ec6bd03d5386e35e8e188dff1bfc1c047058e461c1270cc22b03dd385e00e80b09bff015c6ff4e1583de19e633c86d89bdb37b41c04e138cf21b12708c6c5070a383e33c87069c1b1d843484e0b893a00b408646ff8e0a1c8c36146758dfe19d438583c49c1315b42af470d8e961c32703c369002e0fc41bd47138e461c4a702c3a70b19380e11681ea9c0308d40d24dff802e00320fac00d03ea066235bc75f0d6d1a2e3af868a9bfb031c00e8057016537ee6fa83c49bf30dac2af4df78dae37d6391870e9be7101c6f8c3c51bdf0e146f6cddd0e1537ae0dc81a09bd308b46e586bd8da219d435e81a09bcf00940064de5841a0f9c6f1c13d00e9378602b801d0019377e02b800c9bbb1d8437f46d38e961b4a6edcdd303dd376624e845c9baf08b46eacdcb1ba706946e8c6d11b9f1d8435e4dcd880e0e126e5c22d03dd) (q (ReplayFast.packedGroup 6 0xf04725870b05d237743568af11dca39dc2398e59188539de22c84831b992bc61b58d270ae611cc0db855f08b6116415086390906181430d85fa95d733e4681840708e60f0422c870b09063d1255bca23080e0f043858ddd156e05cc57884731d96116255bcab7169e005c2398381073a39a24d5c56107ba0f9c575817313562bc42398f7306e92bae55b8f25169d16be1e085af0b71288e5a4817315d5024672785651ee23d0c2bf8e770122158c2b085a7144634842028f48812339dc7a1857f1c9e15947b882310ac615845118b471a4202447a4cf65072d0246212841714463e0c04884bb1ec539de7b88e771e8615fc7278f710b6e180c11381b3036e0a847a483a71e163ce40e88483080a0f0438586ad1e953d261ee83a71e160dd422a8f390afe116c22e846b08e60e1c7bd81d11e913d0e72785651ee2158c7a18cf7045a15c42d384051cfe3e4e61b8f8581b62ea27a1c5611c9e15947b88f431f093e46388820b1e813e1650f8d03074e3ce42398f849e8708b473bce770b4d393e2b28f7108a6393c69184070ac6346c2d38227045a08c467e8b4b0ae606dc7a183c10e16377477282b718793d0e1f3817315dd169e7a185a70b6216e40f58f8f8cf21cfa727c5651ee2114c7c78cfd0afe158c68d83a7072e10147c88e4f03d616c47a14f91890e15fc1d383970a6a10142418a290b6e089c11881b3036e2d2c0e882a1082e17a4783858d15de186c1f38605078237d43a74f8f8aca3dc4229822d1c9e07ac2b185b11a363d0c73bc571074e39da7c6c571072d393e36b8df50ac6346c2b883a71c9e0e5c00b840515de0f9c7a14f8b880e3d9e7b38dcc9e9b116c22e864308de11cc32e85371e993cbe1db8f2e9f130a841444f87893a39fc1cc843f01213e167c0843d06e902461cc845d075e3d52046c091000602327c1ca231f03116c22c848d1ea913be22d84591cd213bc1da84ac9eff3dcc7b74f7d8c860d0475f4f7b85b618b27bcc41507560e5a727c3a71c9e0e5a7bbc4090e753dc62b28f711ed6324c06e8bb29eeb165c6fc4f7388b6116425e83b31ea93dc62b1856508a634c478b8d1a8e771cec1c04f6f88b60dd426783dd07853db62b08c429ed7165c7b4c36b1c113d9e7ae83c49ecb0eac1d78f5508ba116c24a8f6388e2155a792c4731e493d861d383769ebf11cc7334f5d899e3d6e241845c9eb30b943164f57873a0dda7aac4e909de155a727c4051c9e0dda7a9c6430cba3d361a7866c9e7f11cc22c44538ac6114a78fc2f906c50ab62b982ac88a715942298f18855b075415681b488a73d3479f8f1f08a63d4620383c10e163d166ee8dcc88a7039422985651e3e3d146454f4f888e17a27a6cf3f08a6159478f8f451e9a1b5c2d881ed05d203940718e5918413d3638280e51b9a322a79fc4530aca3c7c79f8f458ae616dc01783a7090e0e5c24184051e8a0f0438586ad1e86089c0d981b703a20a847a5c6050c363d262c68f47888217a27a2c3dd07ce0ddc00b80df15813cde2a884a89e6315845a74f2781be038c5bc4f1f88a615942b980e51c8e165c6494f1d8b2e391a760c573047e1c4e0e881b28b531a5436b4487805e3c2a229cf1d1e3e3cc42b28f37090e3d1422980e50b521b5c6fa8713078116a6072822d03d616a47608713880e322a229c22d07ba0f9c2d885a703d61b4436b87370e2616e420383bf15d63c9c2294f45890e3cfe2428f3b81be2eaa243c22d090e3cec79f8f4387823b0438885a91e8319e40f54f3f874e15c4202840b072e038c7914f3d87460e5a79dc3dd0b62169c0f586d10dae1cdc38985b9077e114c22f83a706e93ce62b883a7072d121e24184871e1600b406f8b789e6f159479ac0df17653cce11881ea9e6315947964f2f802639a2796c0df17493cae21e83769e5311d41ff83749e1715c47854f2788be3c9600b8e6686ff101c1bf4f23805200b45964f218546069278fcf171e3b15942b18f189e371ad41a64f1981ca322278bc5971e2b15b47234f13880a37c2788c6ad0c0d3c3e11581a49e1b374c0f54f0b874e0e62784c5611a053c1e00b8f059cd20ddc25d85150aad3c0e1728f01897e18b277fc56319ed3bf636981ea9df70ba4150828c9df308ac0f54ef7837206526f7c4091bde0f0277ac33d06c53bce17c828a9de3165c32186610ca60d8a777c29b0392065a762c44901ad3b0e17481ec8ea71d4c3b5864c9d53071c0d943f787ee399a039c0bd00e53a1612881b29cef10141cb4e59856e0a326ffc59706ce38fa429c31504411dce15086048edb0ba40f747618032399a3abc01903311cee1e0839d07ba0dda398c3a900460132397c3e707811cae20483848e531d0c393413f886e04fa0bbc1771d091c8e73b8852896b12d4762471f8cde3aa20a2c17502891bde16e8e588c4319c4310461f8ce2187a0a1c175028505060ba81408c3b19c430e40c582f20312060c1790181046e0bb811a822f05dc08b411982ee0462326c66f0c99194633786508c9f19bc32746e58dee1b92374c72f0e3d1ad639786b48d1f1ba434746898dd21a22346c7230d191a1e39186868e331d5c38c47098eae1c22370c76d0dc11c763b9871c86231cec18846858ec21a122a0c7310a811c9e39585408e4b1ca42a046f38e4e1502378c7250a810d36379834c8dcf1bc41a643118dce) (ReplayFast.packedGroup 6 0x2c1402b8b6295d7024400c81e515d606640728f6f166d351e2b08019032e2bac11685a7080e039414c8cd095d7039414c8ca494bf14ec2154a4d80323dc2347c68f0e211dce20582310b4d1ba626081268d5b1ce438686d3081608c42d781ea8c6f02446ef85b10032158c30dcbe501ba330a2d8c0911bbe16c4301861b0ab2158c2b086ad0c6e368c57582990da2065c1448dcf1d8518de37482e9051a3d3431b8f7c8d5b15842b1861b0ae6377c2d8836b012228dc6a38e591ad1186e0488ddf0b620dac2af8e490ac6158452686e91dee368c320863b15d60a642fe845d0da20a2430d84830d5a1dca374c3bd03ca1ba452f8e6f0532305c06e8cec9cdf3c7c0cc8197051609d47b781df05fa275c1b14a5f9c3208ac36886d71bba373c6fa81a51eee0a8477a8288949b0dac2af83bd149a1ba452f864108b611cc6b481cd032e0a0c0da4e499bbe024417485611de20a2c14c8e489cb311cc7b983789c93037460b4a5f9f3a39bc1ee8e5905160a4414682991ad22dd452f8af1047a392272cc36b081237bc1e084890e1637741c0839d06f211cc6b48e5918fd39be73383771ebe11ac23783b31ad2297c2ab8f1f05160a4414682b1039a2bc47658e6e9def3c946d14ef185160a646764b4581ba03845c44a4d9a8e073452646e986d63ce478583a70a6a0de41bb846f16891b8e17a84e30dd21b8a765c26d0329392678f8e489bbf3dac2d84d5f8b2e382252dc2051ded16c60488ddf0b623bc47658a5b1abe00642b08dc51e2206e40d086bf0da607ac1028eef8532066252dca5b0ae6073457881b5067a158c2b08d991b8a00647778197032a3d0e18d826d06c53bc62d88ddf0122165c7a1856d1e2e158c73b8a491de13d262bb83969e87165c2d88091077a079478b856d1e963b04578824f1f4239da693c9b706c5181650983628b63377c7a18d270c0a024400c8b490ac23d240dc81a10d861afc6fa86d303d608142d8819907823bd42048f7e9e93024400c8b490ac206540cb820503d61b446ee8ef5090a1cac7bf4ef5853236ca302c5630c0a348a526c197149a0652302c0910c0a07347a4460580322d247ce8485032a065c102831b03d61b4435680e51ec609b46518573036a0a8419e82d50c0a0d8c30d85550bd2163a526c31b149a351c57881b504da3bd27ceca531aa23e6e2b981cd15e206540cb8f45836a09b418d8ef585aa3bd27a1cddf0b2e3d0c2b68f171f0602442b085631e8a06e40d086bf0da603940f582051f3606627a2cf45032d3e6e14c8cc49e873e6c6ef80911e2e158c7ce8f43039a3d027cec56d0b2e3e0a7a1cf170ac2158c0488485032a08140f586d11bba1cac7a18f111a9209445af4f9b8b2e377c0488f9b0ada3c5c6ff85630ac2291c6c58ef18abe001478881b903be076c0d086c30d7e37d436981eb03de16c417483c3099e3bc27cdc59701220ef40f2856d1f3a3c5c7cd8ec1039a093c7c18197032a0a4418d8e7506c6157c2a7855502fa06040058f9e9f4307342af800b000a065c0ca8eef063639d41b1854f0aaa05f40c08f9f87f202227cec09115e23c5c7cdcdff0ac634fa230c46117913e661f383e115e93c7e14a8ef29bbf377c78f8ecb1bbe3c7c048822715e2357c1158b6b03ca00642b08f711b893e5e16f8f95898e04927c8c2790bd13c7e04885970ada3c5c2b185611492366c2af80050532065c14581df03b60bf478f4f83800a157a7a5c5631a85377e048822715e2377c7a58d271eff02440f280190ac203945a08ced1ee30a640cc819703b63dbe0b9828b05f208827b1caf11e913d2e1158f4981ca328a788c299032d2bc62b98af09bbf02442cb856d0ac615846ef84851e2e3c447a2c2991e893c462af800505160a240cc82e90542081478886d103d93d1606f8be69e87158c048856d15e23d060728c9a9e4b0a641454ddf8ac615b42cb8ddf1c8e3c8e06f8bdc95d70a645754ec383720a840d14ddf844e02441de857115e2377c6ff8a5b1abe08ac5b58ec31d97158c6cc4ec386ce006479c8f0b074e105c212837906ee3c1c75cc51507fd39de2b18e4f8ac2366a6efc0911bfe2d24693c5631a47037c5f24d0388820e5a5a7c5631a8d2d261b383bd00323ce478583a70a6a0de41bb8515168b10f41ff817308612bc60e681b295d7066414582051d852ade14c828885370a6c0cb4a2388923ae23a7c0151bbd13be0f083b10b21114e51985568123114c7b8856501222adc27785630e9e169c203840b1a2e00a45a3474f845a08c467b8027168d13be2b080010c061d3c2d384070816288c5a48d27004a13ba511c02914462d3c36183a708e637d47b7474f800208b4118874f15d6009c0158b4f09df11cc2774aeb9a062bac23983dd1ccd2ade55b85a7080e102c691802916952ade116823119fa009c5a54a238e9e3c84791474f805e00a45a240918aca158c048874f1a2e3dc420385a7045a33dc1138573036e393c51183c10e16377477282b7186d288e2b184070b4e08b467b85b117522adc7c587010da607b406d8a22956f1c2c3888ddd0cf23b940f68a23986e0ba472c474f8ac2024472785651ee21d3c2d384070816349c2398a2514463e447bf49ab9e821c423a7cf710aca393c0488227045a08c44d58561156e082c5758e77080e28946938af108e61d3c6fa8f7e9cef))) (q (q (ReplayFast.packedGroup 6 0x21840f18fa901b6269a829c361000a00042aa85730b2206cc2e1855e9f6f0b7416a81b4816f14342968fb6816b02d400380b68fcb0ec401183968f6f1f9407b87b6a0a30a24111c3130519087e10f8359044512be135843b0bbd12ae25785450955413e25e84a4a09b0d941b4851b07f1059e00f810c820304041468167067205b424c904c82030cfc080816d209b14cc22e4ec987e23b22825c559209306dc0da8289051a0cdc13782dd052e0d8a823c4c309760e6210cc5430a9a10c210bc21704320d8a822c05f08360f5a2edce7b0bb6165c7e94e85804e15e4742504387ce0f0a820c59908420f5a15ec02b057a06da81fc57303693d160e58011004215cc57881971e8a388281ec65d0a8619b229fc3470a7e05b281dc5110cb540e6000818f036540de0ff8003032940ce1079032a06b08041018213041e09041b150038ae6073417082db2006065a819c2130ae607340f88af10362000419a819705aa0d8a7e4c2151f91406e2b78e5c9f9307fc1008fc9203540c6298863f0cd140be26484c506f140b62d0833d066a3e72815c01900c2168480c8199032a0804189901ea05314ec1a08668a04f0cec334502580c216842008ead8032399c1ec8a6f098614bc2868eac888b14b422250238a721dca80dc015042a3d8c809901b033140760038001040207fc0ca819920320c4c80e501b8626406a810c59b03fd407e2d08f9f03fe407619b901b84de0d8a80cc19905ba065280bc01103ba065280ac01103ba065a809c215002a3d8c16e8198a023117422d84bb0959403e29c816c9fc700bc7f1500d8022072c804500b804e15e412881b6a013065418d8196a00f128c0855005839a15cc0ca9003800206d2800c02f1cf5100603083d687fb10042a683fc9fff14ec3354ffd8042074c0d748658afe21927f9c05d0486009c2cd85791fe63a927fdc4f308b93fe60eb8b62888b12f42224ff788160f127f8c57f005e06cc7f882029feb01842d0857f005e3e747f9c1b31fe307fc19a8fef85ae3fb20b7c2031fda07fa080c33f020214e40b74691878a1a440504f9f8b423e7a7f6c275062a0d8a7f5c1cd0ae6164a7f2c18102fe00847f24fe9935a3ea44d34fe7941204f44ef4fe580223f927d4c17b02fe3ea27f2c1cb00953f3e0c0817b048602ba43dc57b1f9d21560c0817b02fe21ec3db809710a93f8e2bf83969fc312ec342c5350aad043e0008ddd0d0a373c1c180410346120c08782a102153f7e27983d89fbb0ce4299816a9fb70a64143443580ae031c007843501120c86190814a9f4f036406982711f4d3f663078f7a9faf12ec22a84a88c3b127c22c42cd859a17bc30e4fd38a6e3f4a7eac0b70a72040419f816a9fa70d0430a86689fa30c8c32d48a3899a0b9c09347f5914601a403687f49147228c03587c88b87170c2f44fcf805a128c73d4fcd863e157c2cb865a9f9713cc22d4fc980b207fc19b82009f8f143c28a845a9f8b023c044827701ad1b760ea82af03691ad635a86dc918f04b44634fc38b32157a7e0c3cb0abd3efe1f8869e9f7b106c1ed4fbb87fe005c1fc4faf880a3eba7dcc20b03d523961058e4a91c321fc472813311c13ede22a84f69f6b025c04a89aa8d5f050c34d867d0d5d3ece00c81948ceb138433a4fb1803200327d7c22713553eb61ce83809f5725f409588d49f530adc0824435801e10d27d3c05d03fd3e9601781b49f4700840064fa18b520282481c911120603ec4274f9f80c208027cec06104053dfe02d83f107ad3dce1ce8f71881237b22d9c5b303d53dbe01783989ec7085400a81949c4300447104f4d86ea005c1ff4f4b880a3b324d5c9ab07813c8e1ee83748db31b640f74ef7846a068277ac023073137ee6fd86d69de30f745374ecb815e10c2761c4071bdb37b41e04e779bba0e02737ced903d5396601381729c930a0c0cc4d8583962d8e01081b2960b143427d4ab980be0032537c01906ed24e62ac83af073212fc2c64865805e06da3b9c34302d9114e26184bb072503fe31b809108a62d8c2b180fe8b4f0e742c840ff95e2089c2d384070ee603fc6c247738ac62bc411380ff0b4e101c79140ff95e215cc0e681b5067a089c2db86030ee62c142d38003002a004420283971cf60eac1d780ff10ca08f406c80b10a7204042544865877a0ff40f28a6f04b62ae4069826d04160f9c3fb8865006a24e25b1c4530c6e02442b18b631cee350c6a3c22d053237525b1c6370ac6114c5b185a7080e351c7914dd585160a2417482a11ba9351e31b8b630ee615842b1809108a60d9c6a380e5167233143a78adf041607ac3688dcf034a0a8455b4e1d81be2e526efc0b90162368e13880d89ad3037c53e4d478ac63d025b1c637045a158c2298f4095d7312406d8bbc949b101c1e044538c6e024400c85610ee62c14575845316c606640cb8205037229345a9c22d1c3929360f28b53149a35825b1c56116c608b42d38407053236a25b1c2991ac12d2611684070b4d114e00c8b0506ca3ce478583a7080a14d41bc83770b4e12ec28a843d045a114a575c0910c6e00645758b058b6e07942b981cd15e206d40ca8197044e09b416a833d0636169c12d8363044210140bd818100ae02c2575c0910c6e15843b985b7169200641b28d470372076c575822d0b4e101c35e81eb040a082c0cc800d0532) (ReplayFast.packedGroup 6 0x9942ec8615114d41662db818102f61f9c2578265125a172447a4a438b6e06040bd8a4302561f9c2578437125a171c4924a438b6e06040be87d3095e10dc46885c711991926178854f06b618bc32d817b02fa215c3c088d50c9238e452148578256142c498484982f605f40bf885702562122396c67105a612e439646e78b6e06040bd817102fa05fc489881d12fa2304439897b0cde142c16984b90c3e1d643ad8743095e25e42e389730a5610dc33f40c3818619f437348c7918e246282ac18102fa0d6c1b0821d044a016400b8088a0a728444d483e714293fbe146828b06823fa616a82c49fc303740728bae9faf09b41124fa18a26052a190c513064105d60ba817900dd3d5e16f84c7024d3bd612181b29d4719a46af866c88031684200427784ee036223bc47508ee155a74ec59b0496080a348c40b046a1a42749c399087e39ea732cfa103dd397e1ec843d07b5385e14a828a9bc30d4c1814a5987523bd2523c2990c0127e6123823906c50fde00b83f693e70b5414649bd87e20f524d8c33503323fbc0cb4675880e19d46e649a7887a3f1c22e8fe108b525b62358e6892b316641ed437986ca0de24a4c2fd056a0a324a2c00f1bc1250e2b78e46928300a405848fd8ae20e9c2c848db839a1642465c18102fa0d6c2aa854f06c20fe404688a9043922de7ab8380915306040be80150111227e0e681b490f3158c5064877830205ec1b08355016a02c4013825690eb120c0834871820a042401684a490df0094058486d830205ec70b48698e0a3eb2430ca0d0ac62852428ca0f073e263a414c56b145920960bd817f1d45204631185fc8f67158c52c4141804e02ba077c14102be1d243554041830205ec0be817f0002414c020801501de1f243d987df102203b4412885112da20a409687b78f6e2832428c18102f61f7c0bf87b3020e209c07c89f30ad627e2423c6a30ddd2046020801520a61aee4f1835b06be0d841aa86ba81df010400a905306be0d6c1b0835501de278c35dc56b1cc903c6187864c81df010482980ef02fe05ec428817d108e005400086bb01e221c409587b681e3000400a86bb02fe05ec428817d108e03c443c812d0f6f15ac50340f18d7603c406d856b13e51aee35d87b701e2036c4fc40f182fe05f4423817b020e04144b6887501e20a0c43647b782fe05ec428817d108e21c40958a0c8d7705fc0bd885102fa211c43c812d141903be020800f002a414c000817b02fe03bc4cb8111006a27e4083810505423ea42418997022227e42a9835f02fa153c1b08a2d03c61b1444f8a4701da127423c894881df000c0008041002a003c2b5835f030205ec0be836102fe2644088803513e604140778889113e078c0d380af0d7622a2077c17f02f6264408889f3020a00d41af818106c203ac077894111fa078c0d380af12b21aee04a89c681df05fc0bd810506be0d847d4828303c6251446d812b140d0106020905313620d7c1ad836106aa26942b58e5f0022261c07380ee835b06040bf81b9006a014c4c3404182fa05fc42380410f6e05fc43781810f6605ec42886bb10d206b44a1819b000215247d48fe9057226fc4308fd7102121860bf8877073212244d94811830205fc02087b710de1ecc0bd88510d7621a40d3805320a626c443a89a508ce03c44de801a8f6f010400085530a9206040bd817f054204144d388110372014c0da89870afa15fc4df84ad136612243db803510ed2046000817f02f60a8408289a7102201040e6905313620d7c1ad836106aa3a72408c17b02fe236c07b8860808301044d246bb8002000c0c0817b0d7501060c0817f0082014c4c390531362154c1af854f06aa006c465881310223a4c162856f0b26188c45b4e939022250c020818102fe014c829801b136200040bd810712da21d423380f1137b26f414c886c92db154c2a78e92928705fc0bd885110f204b44d44811808206040bf8053130e26b4829801b119600042a9817b0a9e03b40758111134e041c2418811006a25243628479093a26ca408c5530302153c412881105321202409c18102fe250c43780351025232e82989b10002154c0bd854f02fe0a8408289a702220a2414c88b7890226f42338874808326b400280010a920d7c0bd835b06aa05fc4d28041054204144d382a3137e0a24146818f053e15bc74886230b1a16fc459c63d0cd501060dc8001000606040bd817f11661ecc42880410d77089c04a80af1345010682989b106be0d6c1b083550082261c0088e9c8083010435d819e916706e482989b10002154c1af817b06b6153c1b0835502fe03b4075856b1cbe00440c7898712da044423c89a7020e120c24e86c5136503be01990530002154c1af818102f605f42a7836102fe1f244238035113e415411388b70542069c0f189ad031e067c4d288b30d8604440778705134e232c0838479090612741c189b2916f05fc0be884702f622240008105116e03dc4d3505582fa05ec44481810f92000400180af20a9414e000800306be06040bd817d06c205fc00c8013002e26944c390530f9222244238111006a269c44f810503c6069c7559055a0b222a2829c013002e261c1aa836106be0d6c00c8e5f20aa06e40df90531359415600b89a501ce415282cc0951345415e6e781a2a0ab004c00b89a5003200041af836102fe)) (q (ReplayFast.packedGroup 6 0x1e1c05f866f130a099c48c433382f603dc3c380c30a5212cc179c2ef122107160bd81810fba05f444385550a9e01940348e29121505160bd81810fba10ec21c89150b0a2422078c0c302f605f407b88870a0a06043ee852902e219fc37985410ede1b3471687150d021aa407889150b0e161446c890904d20b3c26c40f1818605ec0be80f7110e14140c087dd0a5202fc2a9835f06b615542a785dd04d603c42f5865d0c5a1b9c2b7871f0b5616b448588e1028a243c0bb88fb05963a3426c80651c5224220bbc17b03021f741af835b02ee01940628035053e063446c417786b615542a78361044a100c0c683710b2105160bd81810fba05f4443835b06c203b42f8814511f601941128183031a236401a82cf038903c60bd817d110e0d6c2a780f1123219742f9890f01da11a408bc56313d503de09b80c382f6030c489811712f203dc199848b12bd03de0be80c3118205ec48987a10aaa0d8408b89790bd2054c7d5830f0a1605fc43980f712f612e416982f30aaa0d842f48181103a05ec48981710916171c4af897304ca14ac21b86f482b71d4c310415386b6153c6af865a822f05fc061887301ee25ec179817d1182060440e817b122605c41ad854f022e3eac0a9865a82ab15cc72e41538f42099a08bc26b09720b4c187815302b605640aa834d0d3a1a9c08b4153861e142c21d826b09720b4c37a854102ae054c340869b027a05da07bc2f301861e840bf887301ee0b2430542f381861e840bd8913017e05f42aa83610ce619bc4c289791f5618d42f485c50abd03de061864b0b9203dc0bf887302fa23040c0881d02f6244c05f817106b6153c1b0834d0dda1bbc34e86a709a61dac36489710bea251c01a84b512ea0bcc32e8fab0b0a142c38f81c512f2060c21d85ad018a255403282248beb030c32585c901ee17d2325c7a102f6244c198860b8b4a25ba2e4c17d018623040bd891306b6153c185830f12d217247d545f582fe21cc0be88c1030220740b8834d09a6162c4b844d38d4e1a7425b84d885e717ac2f98fab0a16193207bc181103a09a413589470b0e25e2061c17b109203dc095878d018612cc25c892b125e0bbe2a483550c163a8a061c17b01ee04ac0c087e70f1a0c1c424835f02e20d6c17988dd006a09a416780c3125a19cc21d82ef065224142d2892f09a63a2406280eb0d3223fc33d86c90c420b442f58e8289a70b3c134803502f605f41ad836100ca019c09e88e10236089435281830d960b42177c2cf04d200d41a682ef0d3a134a061c18102f61f9c0b8855506c217a42e3848b124a02d447a843710460cac4bf80c285e705ec07b812b0f1a212417982c905a624142d2892e8b9317d432e45a58a920d543068ea285e703dc095817b0f1a02fc179832b065223d448281a7091624b432489310b92173c2d2854906aa190c33445a58cbe169452e45c98a920d841aa85c88c930d6c2a782670cb5172633582570b3e190a245c55506c2122a179c0f7025606040bd87e70aaa0d84179826504d623d4496848b8b9217a2179c0f70256122c0c0817b0fce0c1c42481710dde0d34351869d09b2247c179858b125d0bce07b812b02f621240c087e702e2122c18386ef0d460d3434e84d9123e162449686eb0dbe3bb43b8875d06b6153c179865d0bd61882179c0f7060e04ac05f817b02fa0d6c1b0885712621c7c32685ef0b5a23fc470818d043a079417944d9806e10e408d84d3827a0312245c17b0ce619c44968587125d0bbe01a8269108e046a07bc17d01ee23540be854f06b6196c3c082678a920d5431a8e911d4503de0bd817d11260cb40c087d31092155418480f711a60b4c25c82ef04ce191425c82d30cde15240b883551dda1d7430f8603023219b2177c54906aa19a4337817d03021f4c0b885550c06187c3ae8eed04cf099c132826b114a22c446885c91f210bae146861508b903de322854906aa03dc33686690233165c32140f7861219bc0bd817d11260cb40c087d3109202fc0b8855506c205fc301860d0c1622e408480f70592281432f85e911a209ac37586db054902fe2a4817b02fa0d540bf862f0cd219ac2ba82eb0c1a182c08480bf02320bc4424848b02561e0446788b901fa0bba245c17b02fe04243c68905125603ec177ce3b13ed04660bd817f0212153c1ad862f0cb6244c4be897712de03f450086470c46280a05fc62f0a920d5433486030cd6153c1ad865b02f605c40bf84d309be136417785290dce19bc05f812d0c92240c48884b30e4a1c6424540bf8cde05ec0bf8109030205c40be88870f8e22d445f80f705920cc4259848b14021c6c38b864b0d521bac37880bf02310bbe0bd817d0eb10bae2a7835b0c5e196c0bd817d05d60bbc3acc139026618c444c42ef8c5e15241aa86690c0619ac0c0817d0e860bbc324812d0f8e10ec21b88c30b8e22ea177c2ef0a511d460c0817b0fba09ac48a474382f605f448b812d11891b9e0bd817d118d19260c0817b0fba10ec21b89150b8e2432294c17b02fa05fc422812d109d0bbe26c84d302e21cb208bc69b027a045a175c62f0a920d5433486030cd6153c1ad865b02f605f437382eb05de192429488d3025624ba294c8490c0606040b8817d0ce20b4c25c861f0ea21d643ae86db0e863bb4521872d20b204ac295852902aa1f4c46688cf054a) (ReplayFast.packedGroup 6 0x96a08cc11901ed04ce07b81330b2e190c099817b0f0e054a099c0c102f6244c28281810fba1e1c07b80c3017e28542a485550a9e0d5450b866d1d2216742cf86351422282c48c830f0b5616b44858e4b07fe102c03286ae81ef15241aa866b02f602fc50e80f70266056c3c3814511d9056e0bd86310f1a23d40a2c5d50b9e157a099c17b017e287407b8181028a18c43c687e701e204cc492414582f602fc0c087870fba03c448681338ba617342af40f782f602fc50e854f06b6196c06180c10a920d7c1b0835512622464183866b0cd216dc09980f706560ca417688f9120e282c2ec861508ba1d5430284db142103de0bd818101ee1fa2099c17f02f6216c3c882c905a6241c2d2893481e3089c0c0817b080a03c2061c0bf02f606041ad85550a9e0d84061865b143a04cc2f481450fd2122c2e3826501e223e20a2c3610aaa05ec2a7835b0186196c05f8a1d026617a42a4835502b61e1c0a2415b8a9205ec1aa86310f1a051633485bf1d2104ce48a892d0c6224ca061c17b017e285409980c3044e122c49385d9142e05dc32285bb0c861cf439f859d0b3e37d433c8a11141616cc1e040c3826605ec06188f1028a23da061c133018202fc0bd854f02fe0714061826510b21e3c49389330ba6056a132c17b0b8e1e2c0a98928838b04cc05f817b0a9206041ad855506c217a448a892702ee1914321859d0b3e297c2188a0b005207120bbc17b0aaa0d842f48176838b02bc0f380570442239a099c0bf026610140c0817b0aaa0d840e285e9091602d44e282650fd2026447c4265830205ec13280990eea054a132c7851abd07160bd81778f1e099c49940f1816a03c20adcfcd120203ac4ed4133880a02fc0bd85550a9e0d8432280c30bd2285c49686430b3a167c50883bf0816248c4e283ff00ae21da061c6450231030605f817b02fa06042aa83610f7a030444a85e90916171c09940c182f605f44498887017e28542aa854f0182285c06188990c6216ac2d68a1d111621fc321859d0b3e28441ff8a0b00f6056c202840b10ee27120adc549030205ec0be8555111a26ac52f84310273089c01480ae818705ec0be877d0c9103060be818102f61ef405f80c11132030c2ea85d30267220405a888d01e302644e240c38a9e0d6c32d859702fa05ec3be855e818305ec0be8893110e02fc32286310232287205fc0bf0b6e056c0be80c3018204e40c0817b02661ef40788895087619cc3be817106b6153c132856d095e1d1c33f8503113205dc32d40bf82f605f406180c1027204cc3be854906aa02fc2ac80c59d2219b205fc1c502fa030c060813902f604cc16588830a9e0d6c32e88990612140c0ad81810f7a03c444a843b04d619cc0bf883f017e15240b8855506c20d5433582650c861bcc393859d0b3e1dac33e864f0b5616b444588e107fe0874032818d018a00d443e42cb818205ec0618139026605f42a7835b0cba2264184850302b606043de80f1112a10ec13586730efa05fc41f854902e20d54165866d0c06099439286f50cf60ca416688850b4a225a132c17d02f61df40bf8265107d07160ad817d0186030409c818102f604cc3de80f1112a10ec339877d02fe20fc05f81710bd6071444c8503061219343b7867f04cb12cc25c889105de225a0e2c0c3018204e4099817d02f6153c1ad865b0efa05de31a855e82b7030c060813902fa05ec099877d0a920d5429184d709aa1494448888d05e605f406180c1026604e40bd8525111a1df42a785d302b60c2418288991f9a220a0adc0c1018604e4099817b02fa149444685d911020cac2db817f107e1df4291889105de225c16981810f7a03c444a80f7887609ac0b88e2a81e3030c0608133027205ec0be855506c217a407885250b8e2232078c0c3018204e409980f701e205ec0be877d0aaa0d842f4815311320c24281866f03021ef40bf883f017e154c1af81710cfe1c943b786cd0e1219342f5815b111200dc1d0836d02ee225c2c3862d00a6197c4d041778bd605ec0be85530a9e17b4240888e82b717ac0bd817d0efa15541b085e902a622640c087bd02fe20fc1af835b0b0a162444b887d0bde00d413482d11d06220a07bc17b02fe05f441f84b7097222242c2889681e303040bd80c3027204cc0be81810f7a10dc0a2888c818306040bd80f70fba030421d8437122a051448640c1818614a4078874302f605f407b88870a0a15240b8835502ee030433686030e5903061a680c30a5203c43a184b902f605f407b88870a0a05c40bb85410d521a0433f875b05a606043ee8787087224340ad848b02a623b431086e704ca02642f684d90182243c0e28908887316dc1a680c30a5203c43a184b902f605f407b88870a0a05c40bb867f0e8e051448a87510bbd0bce336866b0c220bcc199c59d0abd0bce2a485550856126c52a417781ee05ec0618525121a05143a88523122214a4078874309720b4c0c087dd02fa221c3c385490aaa0d540ad866d0cd6180c30f875b09a624241c38a5f0b3a3a420adc0f70ea205ec48a80c30a5203c43a184b905a605f4443850503021f743c380bf0b6e15b40a984af0dce1d1c3a0830f0d3a1dac0ad871f0bd617b42f785ab0b5a243c47d890b02ee23820a2c55506c2171c2f440f1869a05ec07b87870186051419980f10a460bca1a6c17b01ee)))) (q (q (q (ReplayFast.packedGroup 6 0x19a20a0c5550a9e0da41b283f8827f15d407880bf02fa28542a981810a9e05fc09f8a190c8e1f543dd82eb13b611ec076883a827f0d7c1ad85550a9e0d841aa855f0b3228441fc84db0c0a11cc2fd82ef08ad03ae05f8a1d0a9e0d6c32d80f1142a06043bc883d0c8e286414c8fdb0b4a17f2062c133027201ec075813f01e206043bc854906aa16741ed80c50b3a03c40c087790ba6157a09fc0eb01e20604099813900f602ac05f8a15141603042a4855514220f0c388867903d6089c09f8a170cbe286c0a089c501363be441b8a09085a00bc31b41418cbe05ec0c080af1d56009c7f7413f844e06040bd815b045a27140a08a0881d704cc09c80ab06b60d8410e806501e202fc060813f030205f43e387770c5e03ac1878267103d03ae0c0817d0f8e14140bf87b10a4e154c2a781430d561c74271845113b603ac076880f10320a6423d413f818218bc09c806501e202fc0be818102fe0cb409f81450f4d04fe09c80bf02fa060409f8a110d62218209fc0ab06b60d84099821d01e202fc0be835f030215542a78355077a0fe40ae8161027e140c28084d10faa1f3c30284730cb905860c0817d06b6153c18483050faa1f1414c865c827f0574060832d0a4e18bc05f86e301820cb431780bf08a204fc35986e105e904fe07880bf02fa02ac50580c10aa615240c0816102be056c07980f9142e04fc3e8415d81820cb4317813900ca02fc0a2c505060e050c35586df05e904ce09c806501e202fc0be80ab141603042a98549030205fc04687ad0fe61ff43e083dd065a149c0998505060e050c31786ab0e921c740b0815f09ca138c0ad80f301f2114450b87fb027f197c254413981e202fc0558a0b142a06041ad85550a9e0d844d48221041604e41ff90530fed04e60be80bf01e202ac1b0835b0442285450589a9041606043f987fd026618bc3e083070a0a0304293832d077a139439086e505e904ce0c0835b0a9e196c50e86310ffd03c605f80ab1416030450a818102fe03c40998a11027e000c003805b00be04e44d489c5131e082c1f48095012e013450681eb073a3a5c3688e77141d04fe1ee835507b20f542ce85991ffd04e602d805f135202f44e2413387ba2854505818102fa0ef41f09053141a023400b82050112015c1bb89c5012a07ac36886d71bba37d402b89c5002e0e9c7bb8a0e81e305f405f8a150156282c060818101e20814104820b140e26a400a808700ae016c4e28a11012a025c0ca83c10e16373c0e681b903422822078c0bf02f602ac50580c1142a06042aa854f026604e450883ff07f23ed403289c500ae03c44c7801d10da3ebc05740f194163ed44e2818102f604fc1e1870b0e2237746e7867903d6089c07880af1d5600a401389f1141e28241c08385007203f40d1413f941605747da85270ac228640a285b50a0604fc19683090c6205843b4864c827f282c7da89c5030205ec0be817f1c9607b420280f10da202d443b80b11b9e09440128a0913e2068406d803504d204fc42241458a4e26041af817d06b60d841aa869b028a1a5c282850109a21d24302816108e60cb445e415d8e661cd46fa8679078203c40f5414582e205f40bf843b0d361a5c33e87490e4e05740b0811306920cb43578844827305f405f8a15015606041ad836102720514110415383c2012a09cc0bf142a04e40c0817d028b1ac443c4139826602fc50a85550a9e100c2b085651432281c00c8eee826702fc50a85611432158c5068565140e1d844ed835506b60d7c1b08473026502ae05f8a1506be0d6c1b08355015615842b1856514322834503876108e6276c099c0df0c0903de0c0835b0a9e18bc318865b1065030e311858c815705f405f8a15015606042aa854f028a0ffa055c0bf0eaa01842d083d9018628547cf85a11f3a01841b485490aaa02ac5048243086600bc09c85550a9e04ca055c55506c216847ce8f9f00c20da42a783550336097405580f702673ec476f40f7830205f41ad8361140e08943588118818716847ce875506d2175c2af40c181ee0304061836904cd04662b58a0c818702fc06180f7018204645058133142228540c0817d07ba414c1f0808d1c4a4154506413382fa02fc07b80c3018204645058a15030204cc0a2ce250273159450341338a9e05ec2aa83ff0f12099a08cca11142a079408c85b70cbe286c09c813320a605da099ca1506b6284408c85b70cbe286c09c81e506c2051410e801502a60f7409988a882a737fc507863502f615540a9855f209a1e220a9c18102f615e42ea85d3141202d44e28409045626aa0a2ca15142204642db865f143604e40bd878304cd04e60c0817d040a08241058a07135200540438133800e16c208cc6350a9e0d6c32e85dd142a15240c0817d0aaa0d54336856f0c4616340998119040a082c4d4855f209a0232099ca11142a0f847238a0c8233285c0f28a110aaa056c0bb89c500ae21dc46583a714bd03060608133060e03dc061817b017e28540c085550232285c321859d0b3e2844505814502a616ac0ad89c502ee015c43b840514be04e44d5417782f60d6c2aa854f06c20ffc11088e282b7102c11889aa82a715240c0817b06b615541b089310fd223a4282822100ca1abc049840b086224a20a2c307030205ec1b083550b5a079c10589310fd223e428286af0126) (ReplayFast.packedGroup 6 0x2eea3b7c3e307851dae16a82db0bf91116733844508b51da629785568ebb0eac681858c8eb70fc41bb46738ac636b20bcc061190d04ce0bc8132827319cc09c44e5805a139217fc05d05fd072e01081ca8d3715c434d44398b3a10e215fc57d057d138e01384e28e630dac72e45ed8af217b22f9c59f0be5148e009873089ff15c429144fd8ae213fa245c57b09f910de2458027086d1d660158fa88ea7003c063801d009d1d461b48e8e8e9309142bc81b28e8f158c692433386d20cca11dc23b06c50c8e13a832304411946017843700ba19423a1c40307a91d06035803e8e6b112c7c84733832640e40ca472d86d215cc19945b18ae6075c2d842ff8b3e15cc17f472980b23f22393c1e10022065a392c05d04011c8600280091f351c7e1b48e868dd7106c77545a78dd6169a38ec56317a9169e6ee8dcf0702169c0d042ff886e090c75284b503fe0bfc0ea8fec8e37073481f42bf857e09340db4717888e1c5a38cc5930e2f09f42f447158b3238ca384c5631afd1bd631185fa8de716642f446f18ade0bca06bc27b01ad1bbe29b86648b4f06e42d346ed84562daa375c5dd0b711b9e2b38bb48dcb158c5fe46e387c62be2370c1cd03291b7e2b1856b19fd1b7611881ee8d9b159c6df46cb8ace2dca364c56718211ace2b38cb48d5f1cfc2de46ab8ac6159c63e46a98ace2f22353c56718991a961168efc8d4714dc335469d8542042234dc3af0c52163234cc6230c6a17f234bc5191f891a3e1188e6483973f940e544d7848a166c26b46858c4617fa340c22d03d6296c0d0467f842a066233ec59f040519ee27083c285db17fc17685fc839740346c281cb1c4206d40cb826d067a3edc1b14671867619b2271c42704a2138c80546518486135a327c20903d5109621284170aad193622880fe8c973f7477346498c320d047ff464587ce379434783c28c630ce40b54621881237c230fc20b03d9185629e816a8c2334f41068af28c1708c42068ed4810f031c04345f5873e0e022f9c301040117c62a1854d085517be1a1816a8bdb09140db45e1890a0e12090c121024a132c027451d810e022c28e814a8bbf14bc58243ed80b60fb42ab840f07ad176e0438ec5011d17660be8181010d174e25d84808b9f0ae40d845c986360c4c7cf45c788920fe22e2c29f060227ca1f9c33d1e850fb61f683f28b870e7c1c145bb87b6397c34245b58a86151424045b38a9a154424045b1804206d22d6c2d90249169622c845d0a1a12021a4c48d075e0d222c3c5110cad1616216852f0a6a11722a0c2b7051114a615c82888a4b0bc46e54523805a0ebc24983988a17143428a83d88a070c04145443989e610e4280c9a707b513fe01183b1073113f6251847f805a0e6223ec47f0a9611f21f9c3f30aad13be1168dd4826719cc099413982f204e2272c5711f0d138e2bb85da89b3018480f44d79fe2219226acead07ad0b3621e82cc828b16dc0a244d38b2e38ca268c2771f4d12de7fa8864818715bc06144b5804e3bd2259c3b512d912be02d89bc89173fcc805446984da170a21dc56f0db910e62ce8fde886f01747e743e98ae213ba1f2c5771ef109a6015826882ef0cec0bb43df80ba3a721dfc02d10490e862bf9000869b15c43f243498afe3dba196cfe51e890cae1b2902e865312fc7ec4309867640c2182c51b1fa10bd62d08f9c855b00ac15642f386d238f2177c3dd07ad0bb619182eb8a2e196a169c3671cb50b4614e8192859b10fc1bb42cb881a08d476642c985ee27e2135c4ff0a8613f2134c57d058606da133c2bb051109961368254838b15641f58377087e0f5a0bbc63f02c314c4335415d8a920d542b7856d0cd905160cd817b02fa0d841aa8093046a097444041438a16194209fc5cb086104e6135843b0bc104ce21d87291c1d044e0bd817f0002041a07bc05b07b103c66f5819481d706040bd8925106e02544b140c589361172060c42112b102fe239845a815705f40c080bf142a02ac505813901820814104808d140e04fc2aa817d027206040608205017e28540558a0b0412281c00a808700b6284402b80070a9203140ae817d0182081409c8181017e28540558a0b0412281c00a808700b6284404683dd07821c2c7068057138a03c440b81e7013d03160be80bf027203041028181142a02ac5058209140e00540438057138a016c50880070816051450b40c18272019407880ab018205f405f8a15130206040b8835b06c205fc099821d018a0f74454805b00ae28444e283df07ca0f8450680f70fa61ee440e80eb060e0cb40b08143106e1aac716852b08121d243798a0f02be3a84089898e81ef03141ee80ab06b60d84099821d017e285409c88a900b628441f08a0d0ec2002c078854906be06042a78355077e03dc31784db0cb61814239866b0cd228642ba86470abe173441c40f7817e05f409c80ab06b60d84099821d018a0f74454805b14220efc50a83e500ca03c4060818102fe28740b087cd0f6a03dc40b416181560d6c1b08133043a02fc0628a1502720f74454805b1422015c0038a0b0a9215540aec4310b6e051632f8637143503de1968527060e050c355874901ea057a062c0f1017e05f40c080c5102a20c407b87cb02ba2872062c0ab06b60d84099821d018a04fe0a080eb017e28742a7835b0cb615241aa866b027e)) (q (ReplayFast.packedGroup 6 0x6040bd817f0da237746e78f0f03420a840dc80fb133603f40848483070600ec01c87ae81fb22e44fe40fb830205ec0bf801100a6012c1ce801f070627f407d80fd109903d610e887b06aa09942a48555085a230c07a8307938a06b606e89c081eb08140c0817d01ea10245178ef904561b5c6fa83070f861c8c0d683c28e470d6c1b083dd11520882183cef90dae37d4115840902f605f404b8881035a0f0c1ee8069115226ca0d6c131141d03d610280f5045e06b472589ab045604bc50441ad845e05fc0bd8723040a0f744548069135a26cc77c822b0da237746e781ac845f05ec0be88ad012a223207ac205030205ec0be817f10121f8c3da87cd045608bc51788c507ba142445489ad07c628b400c8377073a0e0438086d30e1a07b41e280e701ea04a4183852701dd2316725812b1411230e43d85490aaa10b41aa8265043a0d7c0c0817b02fa0d6c1b0817f147e395451e89cb0812230c3f187b510ee005404483dd1ee237bc1e0839d090603e438589f71b9e042415081a3037200ec0298994918705ec1ad836102fe1c8c1108409030205f40bf801501120f747b88def07820e7401b870b132a373c0268053003e06e44fb80fb034521e600f804c90ef0d6c1b08220835b06847d681ac90db15242aa887b085621dc1b0835504ae0874102818102f605f41ad817f0442232c00a808906ca0f74006887902b6293c5188a5713a2103411a8ef910d6202447886d101ea37744fe8381003e00dc4cd415b90da273c0ad8a5290f30d841aa82570a921554215835f03020d6c0bf8a3f148a395451e89cb111e21e411a8f71003e21ac40480371329067e3688dcf033d21ee453887b1bfe230650b80dd13d9229e2a4835b0a9e0d5445348bd81b6278245cc0db13cd20064ad8801012e23aa45ac18102f6109c4a048a58a92153c27a861690f70d6c1b088a510f622c602b8220914f0c0c27d80aa90f721ec45348a590f622941b083550b6e095c0c0817b015e229e4e080db13860efc06f89d2914b00b401488999386224e06d89c090f716dc2a48555012610c4449887b111215ec24d83931cf6001c1ad8361074e232c11048978542224410e8205030205fc0c8818d009620340f586d10dae373c6fa82831c0202ac5188895899e3fda449c3550a9216dc336489186be0d6c1b08355112120362a485550b6e024c218836106aa095c1af835b147e265472a840b046a2032448c231046a3952406c18102fe21ac4048035127903ae0c0817b101a03aa447c4070816273a445cdfb03d505060a089d901c2276a441c40d070921be0c0817b10dd216e1b482f51c720c221c7c5490aaa0e3c2ba843280ab06040bd80548f670da442d43918842095a1c6c22b0341050606d80dd13e1021610e807b06da232c4418141010a154c2a787b307220f6c22d845d0902003414c838d05123a44081865c8c2f02ac1ad835506050e461b688cb0aa615241ad835509e60c0c145828d053200342af85a50206185c1c884ac8f671ecc06f81169113222c44489d89117222406f89fe9113038c06d89e891070d6c1aa83cb0b3a220a02ac8ef00aa201404d87de80ab06040bd8054843b0d6c1b0821c910b15240c0817b0aaa009c05780b104a210aa441c303015521f61cf8dec90f321e452989cf02b628f243cc35f02f60d6c1b0835502fe21b45228e55139627dc20582351bde21ac07c88f090db21b44eb89c910e708b420389aa90db10240ad89ab045628da430c02d200d216e00e8ab890b30cec18148578a2a11ea427c291051112a629a84a8835706ac1444849853217fa3c6c3390f190ca6194858e824b1304092484780321f1c7f6819884470ae41118528908b14c422e45cf8afa173a32ec45d08b612ec29a84ac8cb3196432e84e90a2e116a41fc4ad0b4920f602f80b8907706d413781b69073196481d87ff0cb520de3368ebf0a6e1172260c4c1098e1162419c27b01b120c625d85170aad209602d84fa82d30cfc08581689047007c082481f903e36ac2708cca903f137426d8cd4903b016c006481980220652227c335058909fe227827e902f016410a81fa902b083c0ec81948f070a643c1480f8a3211ea0a6c31d02991ffe238845a8ffb0b5473c47f78ab6002482447f3845a0682078c00101e11fa611e8ea887e70b542f983f31c610af612782bc85870b0c01581b48fcb0ecc2c842498a1a14c42ab423f847e07440d8423b849208ea26fc7e509ba137c6ca47e59b3a13846c747dd886e1104215857f096a07442f447d58b42018417d824104051f3e01581048f97174c22d47c78032065a2ddc50b0b751f1628783c709f51eee03085a103fd1e8628784fa8f230a640c9478f8c3a127c15d82670e67059c7ab810888cf0aa4015878f0511119611b873288c70a347f4828a88c311846a18d4908ca2ef2230c46308c22f0a231c46708c635823c7c2ab05be04123c6c33f05191cce0e387328c2b02bc30a80b28f0f009c0d7451f8a3e05320a5c51902951cce10787870ab21cca13fc27f01a91e2e0b580b48f130bec18086688f0f083c11b90368f0b000414c82890f0726c4145478188b20004222477d867a09cc1b14469839a065c0c9800108d22bc23bcc1cd0ae6401423481b08eef00b42498127020914062ac850107b116ee25d85ba888b1114734477581be) (ReplayFast.packedGroup 6 0x1fec036882e83cf0da43ac818102f6019c1e6800d1d4e040c4c988a5017a3b7441a409782fe154c2a4817b10e20d841aa875904aa01341b48097001a0f341e881e70fc3274c07289c483cf019c04cc9b701ca26a2033c18102f605f410e87e10132252c03388aa8133025404c8920812f0d841aa875904aa01340c0817b02fa00b400f8103012e272c4d78995114a02f476e87d10ff620d403683c7105d025e0c08097139e268c4c488a511521fec0f38207103639244e348a982fe22a44338037006a1b12454c17d03ce081c03389c71c9222fa452c18102fa22bc405806712a1025e0c0817b02fa08ac45788f31016254404b80671d9a26ca27bc0e5143501362a4854f009a13da44fca3301be277a026c04d1133284406e89e6809b013444bca0b01ba2782026c3bf009a224e507808d81ba2792026c87f02f605fc0468025020a0a84083845509060efc26781810d3a000c02b804d11263c4c05a4893844e069436186bf0e0a37d4369838307860e7473480f91f720f8c525469d804a06040bd8eab0d3a02c243fc7590fc7277c06e8a08811b0efc0bd807b0eb2133c0c0817d0aaa0d841aa817f0b0a0954183808d145e282420486210906044c0838007003e17644c989ad017a1f3409487e2811b0efc267818102fa08ac43f888f07860f7410e808d1365223e38587111b9e222633c88859e1e3bec70c488185d20a3243fc4cf08120f1407d870a90f728bc0adc15b1c3102160c0817d0bb202140444879830205fc43c486f808220860c0817d0fea2324410806712ad05561b5815490db0ddc1e5894286e70dcc22d48258ae6391a33bc677013d20360c0817f02a7007c00881528ff32624206899e828b28bc5298549030205f42aa836106aa273c219825d046a05143e1809711591ed61d3837889170e9c245404d830205fc025804d03720e743624723830205fc00983b70099185e6ff88a68b7f27444e58ec713a916ae2ba83298b7e1632117c17b02fe185a10ec18102f60874117832900da1f6404d87f0865306040bd817d0f86026c3de422f82f605f4035809700d221fa10ec1b500d208ba0dac18102fa1fe403687cc81f30d7c1ad836106aa261c4d9839f1ce101ee03d80f90afa08740e68329057206d2194c32901f2002426988a686530ca403d80f9043a15242aa836106aa10ac2d5825b039a173a2d5c07b030205ec1ad8361004e22c4058432980f600bc07c857d043a0ae444f40f980f603e410e832901f201ec1ad836111622212194c02706b60d841b3874f044103e603d80f90afe00bc1b3821d06b60d841aa85ab0366096c1108015065200322d5c07b039a08720d5c40b046216f207cc07b0eb2222403d87590f6a08742a9807b0eb21524256845d0e4606ac2d5880d091203e2406c07b0eb2280c2b08a008b57154c03d87590a9212b422e84cf0b56270c31089fc8b5708742a9807b0eb21524256845d0aaa10b42678fe511262154310899b0222279a0d5c36b00f608747888299051606ac2d5855e8e470d6c1b08015044103d601780f4836307342b981b08653002c19440f981b627ba07ac57f113d01ee07a807b01f2002c2b68e2f11490ca6194855e8c2f0aec082407b80f615b407c418d837206347c481a28c1728c45158a350c6e28e207cc0f510f6081407c40fd8456291207cc00701fa05ec0bf80f9020e182c2418a31145628dc517872b112239ba07cc18102f615242aa842b06c20d5412b80b501fa185c39187b501f208ac1188a3681f3001c001818102f605fc0f5886b101223c43688ddd07020e141ce803701f201344c646178c2e293c4478a528c2f10242068a568c1705ec0bf8105020e0a8424185d1148a0b2c51e45d19df2056e6e88f0e81fb06040bd85490aaa10ac1b0835504ae02d44e789d7139627444e4888f045a03f444c407b843a03d4003800310f608142a98549030205ec2aa854f06c20d540bf85d1065210ac12b80b502b60414144828d031a0a6402585ab08ba116c241848100f629bc1ce889906be0d6c1b083550c16185c72b80db13e9185e77c86d11bba0e0c3da460b901a291203dc35b06c201ec11045ab8c82229a0adc0f50ba20ca41b0835b02b61174110835501ea001c0bf817b020e06042a4855510f610ac1b08257016a08742a788250bd21904145818d0b220e742d589c9112e28da2d5c18102f615242aa887b08560d841aa8257016a03d40038899112e294c2d582a101ea001c44b8409148a08ac37f45ab830205ec2a4855510f610ac1b0835504ae02d407a800714ae225c4e843298a920d6c2a783610b2e0884412861682b7060407a800706c20d5412b85490aaa21ec2158fd509060a842e88003043a081445383290506056c2eb8a3f149e28c452b822b081a3b32194c55506c217a4145818d05320ca20adc36106aa095c15082830c76065c0dc85d710da28ac51b8a2f146a056c447860b112216ac4b2486d83461b0c35f87050da61cac77c8a3c8baf275c4e584ef1391174607a800b0abd03d643d85530a9206040bd817f10da03d40a080251d5621bc2e885d7020a041c15d884d9bf212923dac9fb01b62792391c8bd13ed1a761138f4a81fb387c07dc17b02fe37746e78385034a120c34e40f581ea27444618a31045608140f580f513a2230c518822b10f6293c1aa8265043a))) (q (q (ReplayFast.packedGroup 6 0x3ae4c7809b81ba262a01ac18102fa05fc0df8fe70f8200d4421406981560ba40c0817b02fa24ec46b889b0fd601a40968e4b1421019e026808500f600f405582e901e60d7c0bd817d06c20d540bf80eb00ce26244e389cb0eb2081c12a81e3139207b40df86cf1276235c44d885d126e1adc29381370a0a08a4073818b061603ba033c0eb010a013403d803d01e60d7c0c0817b02e205f41ad836106aa05fc3ac825503c6019c4c18e55132a28840df80bd0fde1efc3d587d70fda1fac282830d025a149c130823301de057c08a8f1a80cf0d84042835f01d61d640f1835504aa03e4033804d00f600f405582e9030205fc04d8a1f132201b411580bd144a1fb43d7803b074e201204dc18102f605f410381ed0dae1a3404d899304561fc446f88a100d23ed204dc2070a9206040bd855502fe02f419880730fb21eb43f5809b07ba06d401d842d074e2082075c0eb00cd03e60338085009a01ec0c0836106aa28fc4e88a270eb20954518822b0662266c075c013076e21e2033c085043a01341b083550eb209542a7855500ca0fec03d854900ce10b430b8430810b1d640c0817f02a60134042807b0aa615242aa854f06c20d5407d80eb06fa0eec09e8001004a176412a842d07f6051407c8067060d05164108055134504f604285550aa605ec026803d01f603ac1be83bb01560d54453807b0a9206042a7836102fe041c082822f050612941b5800d002a0fec4378d5f01f2095c21580af00ce175a07dc04d00f600f4055817b02fe000c0038e49020903ae075803d01560d5402688a705120a84133808500f60ba42a4818102f615542a783610332000c0008005002a357c1fd8257015e10c407683bf01f6019c4e889d30b7e13744e240fb936e26d44df89af0c9a26e2076ca3d10f6273a075c03d01560d5402680850aa615241af817b0aaa153c1b0817f05060a6408481050eee1204012842d149e273c507845b04aa03ac26e8a50810b013403d803d01560d7c0bd817f06ca00640ca8199039a3a041418109020a1ddc00380250bb2229c6af8085028a283c04bc9e5027a26ca042c019009a01ec0ca81cd1d0205ec0bf8199007a02ac1418105004a0c1c17480851336264c0368994810b225c026807b003206540e6817b02fe066401e80ab1d020a0c0828025000e17642a4855502120d7c3bb842d05d222640c0817d081201b44d68fe7017a1f32036c4090456386407d86d0809b00f4055835506b60c0c2ce836902ba157a01ec18102f60d841aa8759009a00f4012805f1d560e44058403d809a00f40bd878f06aa13cc2a48668807b1d640bd817f007a120c0848107057600b40368a3314721214517406d82fe05ec01e8483020e007c00381090542044c3ac804d00da05fc0bd8483020e00b408482bb09ee12140728a0e80db0d841aa8255030205f452089d3133a08ac78786bf0da607bc15286b1010a292201ec36106aa1d6412a85530a920d7c0c0817d06b6153c0bf803d0002044c11784a5012e148c008800f08f2086c03681e71482274c69389e9145208ac103894f10c603b4450421d938e15ac4e64097807a154c026875906be06040be835b0a9e0d841aa821d0d62005423c809706c20d7c0f1835504aa0f341c781e713d228a40df852b0456274a295c17d02fe24fc42f80ed113908763ac889f071e08741e6c99d01ca263a1c7c35f06b60d841aa8a4101be393210ec03d06c20d543ac8255043a079c1524331817a081c3f842a586be06040bd817d06b60d841aa89d31a4e181411580bd0f8604ac3ed421d82f605fc0008105045e0d7c0c0835b06c20d5410e89d31a4e08ac05e83091005087615080df02b62702036c829143d00f63ac889f009a05fc2a9854902f601b415088711046042425187e1051a0ba401e8995133208741c285750ff1087638086d31c3100f63ac804d02fe154c2a4817b00da0a8443888230212128c082836106aa095400383cd0fc206041ad8555007a28f44d9822b017a0a9440283bb0ade1f444a18807079e088410e42a586c20d5412a8330807b1d64026817f0aa615240bd806d054221c44118109094604141b0835504aa1f8401e8331070500f6150817f0aa615240bd8871051a0ba4026836106aa1d6412a81090946208c0828007079a180c152803d06630e74436838e854b1c043698e19135d00f638086930dfa1a0c079818102fa02f401e803f059e067404e809f0f8614ac198812902be1ad415240fd837e062a036c759009a05ec0bf806d057608bc4308823051a0ba407e89c9139615d46eb89d68aeb0da438a40fd86c20d5412a8007079a154c1ad855501fa0eec2b789430fa216641e782211002019c44889ba81fb0d841aa8255071e0ddc3fd83c70aea200444880fd146d20060c0817b10011fee1b4855f07960dda1c7c007079a0da43fd838f079e157a3fdc35b06c2015407c856f0fa2088403347d186d23f021e6c36902fa15547e283cb1d2101b61b083550eb2095402683690aa615240c0817b02fa15540bf887100da016c3588089001a3a9c04283c7005a040c51d8a2d139a265c1dd88550456015401b880a80db21dc03641e781be03944ed40979466037c72b406d82fe154c2a4817b10e20d841aa875904aa01341b4818102fa025c4e489ad03ce0f1c1e8800d1d4e040c4c980bd0fa2) (ReplayFast.packedGroup 6 0x17ea026c0111d0100f602f9040807709148104039840e07aa01ac035028100de180828c806b00dc0bd817f006a0aec3c78823079900d601b803d073a00d40898879131600dc01e839d10f2013201ac037006a007c0754035890600d450d80dd13dd00d601a80391182166c01e839d0076015443c80051c11015601b804d81ba263a01dc0350b3600dc01d898f01ca3da44ce403b807a0e7443c801100261aea01cc17b02fe0414150803902f605fc08282a110fe00dc01e839d006a06040d18e01034a06e411380531312017405740398d821d3430340378eb21f8c01c803b006600f43ac80350a9206042aa836106aa05fc1df8a0f10a2015450689c50132285c219825d081a08d44358037101100ee0268039806600f403683bf007201a40bd817f005a04141df8367007a0e743ac80350a920d7c0c085550a9e0d840f18571072e397427c80ab050607d4179855f000607e42cd8eca807300f401a8549030205ec0be854f02fe00e401d87a70f5204b409587b91d2a1ec2036c03d006a15240c0817b02fa153c0bf806d007200ec3d387a9025a04ac3dc87b1060213e43c7878880db01bc1b0875906be00cc03681e3006a06040be8e25011a015406e89a5017a2702037c08d00f60d843ac835f006601b40f1803d073e021401a818102fa389401e839d00de1b0c06e868d134a278c7788070810b06040bd817d00f61ef409b87d280f70d843ac835f006601b40f18035030205f4712803d02f6025c1cf807b025204c43f3407b80aa01bc361869501ba04a44f189c1013a08d404d406f806a15240bd854f02fe06340d181a10542089c082828d000e0c040ff85a109f501b601e806982f605f40bf8069006e2104094884a80d306040bd817d0f7e04a43eb405582f605fc04240418ebe068a01ec03d077e0104026c1e71425010601e83bf01ba079c4f4403d912601b401e804d0eb205ec0bf804105420414084848307061c1c70987010d261bf435b868b0d060a241478001000e00d41af835b06c20d5406e8e5700d201544ee80bd007e06e40ce809d02520654102806e80d306fc0d08ef70316089c4f68205204101560c0817d134a38944ee404d807a05ec0bf80410542041401281ac80831d64020807b13bd010601e817b02fe01042418107004a06b4020848300da00f40f3804d0e0e0e04206805501ba026a02ac06d0eb2079c01e80410906013438383810812101437d817f02f6041c012800700660df401a85530aaa0d841aa83bb00aa09742cd80dd13d201a422f845880d3278c4f382ef06dd013608985531c2603740d18e01037206fc4f4809b13ba3c442d2404180da00cc01e837d0aa615541c187071c260694020804d05960374034809b077501a60c0817b104e025448e404d80d206b2020c069007a06b42a9837d0a92013425283830e0e384c0d2822700da1b140348033007a00d40c0817b02fa155416580ed0206037404d83bb00aa16143a88041017a1f2409487de8137026c01a40ed837201b4019803d06fa00d42a9855510260eec06e809b93da02662cd8f14810b009443a806880f7037401e406d807a01b400f809a80db00f406e898b0e46045c4f1403d807a263c00f880d140e1c8c08c403d83ce00d4509836b06fa06040bd817d06b605fc019803d0906042408384590542009422f89c500da1b0c38286f9070210142048a1108023fec1ee8e73143a0dbc50686b108e626a450a8839143202f4323882a80db1d6401a8a091c0201b201ec17b02fe01ec150803d000e041203dc0350eb2282403489c503ce284c1b582cb00db285c033c59b1c1100f601a8759141201a44e283830e0e384c38086930dfa1adc341817b02fe0a841448105051a0a3c000803d135202f401f81bf033a281c04f8405081210340788a11142e07c40334069806a05ec0bf802500ba1a74150810480cf216c3aa404d82f61e3c1af835b06c20d540f380ee807b00d40c0817d1c4a1764503820501f900d602688990eb20d7c1ad836106aa00d450480dd1cad00d601a806700ae00f40bd80ab02fe001c08282a10eb20ba403483bf01da225c036830680d3225c0ad87e0806b00d44d2803501ba26a2033c759006a013403d803d01560ba40bf8067057608bc4308001004a17644d189b3135a26d403689ae80cf1d6401a804d00f600f405582e90aa615240bd817f00d2019c2ec89b3135a26d44d7806d13460094083800d06d61292033c069009a05ec01e8759006a02ac174817f0002044c08284830542019c00b88ca80d300d40428367077e00b40068099002e0d7c1ad836106aa01a4077c60501ba27a2034c0e50f6d019e4d989ad136a26bc036869d134500d602685530a9206040bd836106aa05fc0338025020e229c3ac822f006a3aac12b856d0b2e22d44264035807a02ac02680670eb200d40bd817f004a0414141822f114e041c2a985490302153c001800b10f2012c1d883b70b06162c252863b1dc2116a01ac17b02fe019c0128105054200f405582e9006a089c44b80691bb6264a034c36106aa00d412b804d00ce0094034822f0b6e182c4534069912e00d4113808502f605fc0338025020a0a8401e80ab05d201a410381bf033e07a201ac04d00ce021403d803d112e06040bd80b5080a0d841af81e3006a01a650380dd13b900d61038069006a)) (q (ReplayFast.packedGroup 6 0x210e07e845c8db714cc19c816c8ce314dc33843378a62190a197c3370231067636d832f033921062bd849b072520d60bb80aa906314a415c857d0fbd20be32f8858905714b4256854b09f520a601b82298452140a2e6c02d06ce02ac2bd85cd0abd209e0168e9290430a4c14b80ec888b08d4222481b8b3a13cc1e946358c6a391a409c419081e03bc262848e901b111c7c8480b8dba08c476786d09007200c62488098d3e3cbc1db804d0e4e078404188079f2e014a402c2050099200e2b18c4a900315ac619454f898a153a0ffc24b00ba07fc04d80b28ffb00a47a447fb803a015c06386148d7b08ac35e8ef88ff311341bb469b805e15fc0d942e58ae20e9c2c6869b0c4a131417247f789120a8c16547cd874e1f322f7c0b10bde02ca3f8c003071102a61b38369015210b23f7c02b0fdb0adc3f047eb81f60dda3adc3eb01dd03562ce8f7f0eb6381c21f80d48fcf0004001852f0a6602e23f1c6230ab2030c2c9827d03c51f8614487df8fb20a323a1c4ed0a8e150c22e85350e85030620780c08fb7186419d86a28fb320ec0db8fb70a551f5e02f81b48fa71274016809508b11f4624a832188de03ba044c0890642022a0cfce690186111c0cf47cd87321f261d8839689530e64254839684ef111c13b47c3802e1d6a089c01702250dce239837506e639a23e0c02b03e91efe00c81f48257016c09547bd804a05ca3dcc10b1146186220ac42308291ede144828b05d21ec6150815a8f5f133c31042bf804e0afa3d6c0ed0302076c0ca47ab858a071c07647a999c6337407f8cd68f4f159c65547899af215846be478581ba03845c247838552213a03cc1d700f11e06299878109f209ac02f80ad0a1e0f5a3c0c5330ee5053e0a7848302191df602f8fbc8eef00043b4c57b09361d7e22e875988b239ec749852f0a1a411c07745cd8af639ec29d833b0b9a22ca265c49b0b490fee26584c70aa2152c73483fa84370c4c10d44c9899218b2394c01309fa3cbc750834d0976145429a82cd01dd1c8e1d3857109360e641c980011d3210e422e41f983f2394a390c05b036903562ce819f06e213c41ec40798ae62d8c0108365076e004c34f804f08923e8c051807901a91bee11e81ae8def0c0435dc28b0d760a32247c45b08b2139c24780ee8d9f3ccc2068ed907011b061f183c08d770b5417a8f9f205a0462141c2831ef91ade15982fb05091ad60288f9506f11a762bf8fa48d2731e42b08c768d171a5404f467780c206d230bc02d072d171e7e385c68c1f183c63a849d1b49183e24d849f18d5092622e824908b50b1e080878e854f0adc432419d858e0674153460b85fa18161a0828c8bbf001c000808e8bb30d3c1ac825a81ab09c406a45d7805a0e9c79c8f0b09fe14d4207819f01de0fbc1ba45bf8a5e10c21a2c3450cd116ee237845a8b0b159466c45838aca339a2bacb9f0aaf15845cd455587aa000c73342e59d32381447e800105ca3c047854553897a03ba01ac035156d050e18781428a9f0ed4734448189022b64643820b1921133609380ef05b214d4086409b8892026a173c4cd05ce18b22a4c209040e2c0a29cc43d1235125e24b845c8a570c4c19b80ec859315cc01582b702e20b242af4527855239aa1cdc4230735148e23580ee8a0b3c0c2c8412b8b320fc4095423388e608ca280c40d046a19da27bc43f01dd105620a80ee89cb125407744df887a022a0b4c16902d913765d8820b158113660728b9289af081c57c44d58ad62ef2252c4a51a1d12de77f8cfe894b158c6834481890208341038cb089032b941048adc88f315ac26f44778ad636421d0c57f07423a4c29780ee888b3c840a88e36887314bc286846b03ce03bc07c8f2a812b041c08684c701291096141873287e7036c5e243ed8ae239fc24e811507210f36299853908b90efe2cf859b0cd5074e0e781d301d90ec629a8377087a09da1c8c4590bbe11721c7c56b1c390e2623982a480ef008c1b3800f009a078403b837a82270ddc1fa811286f70ec4011804e86c712ec25243618aca32221afc5631a5d0d6e686856b1ad90d561158e64861b158c673430b899e115a152c2a508b10c1e7338e6907ba3dca0d0ce11034100d601a878285df00d43c242c9806a1fda152c035088908ee01a823a84ef00d47824261806a20c212ac0350ef9092601a85ba846700d43c0422f806a1402114c03507e5087601a8248843700d43fe4217806a211a0fcc0350e4107d601a8f9a83e300d426b41e9806a1ca20f3c035084906d601a8438835b00d41f6419f806a11da0c6c0350591060601a821682ff00d481a417d806a27e20bdc035136105c601a904a82df00d4819415f806a05ba0aec03509b1054e01a8fec828b00d480e4141806a40aa09ec035204904b601a84b6825700d426a4119806a3d0a08bc0351ec9045601a84e4822700d47834103806a3e0207ec0351ea903ee01a8eae81f300d41bd40f1806a1bda077c0350aad03b601a836281830fac06080eb80060f5a060c3a307d60dda055c2bb0519027602f80c08137020c13b4097820e025616c812680f700d400983a9093a0e541cc807b1cd237647e3843d08d61da2046c0011e1502162b88e2680f70e241bb407180523c2a037c0130f6501b62b88e4680ab3cfc239845b0c8218e402a828c80d3101c76b40558c1e) (ReplayFast.packedGroup 6 0x44011800d002207841a6807707d20dec052827e91c7004401a48098e4e3cbc7cb81e10d3e0edc4048eb10a2a1124029478f839a0a6401a82ef0f220a2c00a8eb515e1147e22e8459106a1e3c32f851e8c731e0c197c1b1065e40122c2c58519b6158466c45858b0a323401a8019197a158c66c43bf867618f41df8858872f1bd422d85110c7213ea0f3c1e7072d1d6624e802d0eb237623c3c5b5160913a627487fe83a7017459a41cf804e05cc0e781d300263e8c076878705be028a431ce6301d91fe629688628aa714b42a946578ace320a0f3c48d03cd16ee10388c08a7714ec332416982d2041a04ac1690129161e10386bc8a67343461a8dd91a11147e1e68b048747195c2c385ba864300b424e83951bb20e8c299832108b1123e093812305b2382a046c08d1ec10c96192851e87af0e8c20783d706ed107624784ed08b5022600b80888823378432443d38b320f4c208841c85d70c64175408f802e023a3f5c05b0fd60c7c3fc80888fd711bc22e87eb095d22761d983748827104c44e452391c6148a1ebc00100060f5c2ac839682cb12640128165012912f626184bd08b111ee2a1854508f523e627385ba908711bc43f80ef11f611721c9c7d110860e441c948e388d60e941ba45238a460304471887f083223e2291c38708b2148c1d1831f08b9148e2ac890b0731025e04b810c87ff0ffc2df8dd88a2b145429148138bfe204c2fd491381de12fc262404584f6112403f804501b1244605980b5004a196e3c6816a863f11ac43f4305860a196c18f875690270c7c32d4649863608822bdc57b102619222a7cf0b120600042a74051803e01422aac4bb06410e1e2aa8495091a1d6c20783870fa20dd22aac495091a1d6c47185590aaa0e8c4858f3c8aab1254246875b0fa221fc2aa48e3818221fc1e9438b80b6005c006838b0f85214e4298b09040e34ba429c20b11c62bba40ec27510a509f613e85891e8e3e3230cc3ab00be21fc0778fc707a9057600a881c82a71aec30c82f705f6054c0ae490f8a2217ea485c00106ed0fde077846f07ed24262a6855108f6241e1d18e6906ea000421e8f3c920b19c47a949038ae20e9c38c44f78eb611bc40d84f706ed24061d383728cfb087c7eb867c81ab005c06a48ff8dae1a346f1475b87de1d6a47dc52d0a6a0f4a47cc5bb01dd03ae1ba8e67087e03aa47bd0450a1e1df207ec0ef01fa126422e45c58b8a00dc18f8282874315fc22c83a108b9230e2b88e9311860e6247ac57d018a126c1d084589113384c44448f38ac632421b0c361198123be2cc8ee291db3314475c561198123a622888cc91cf037460f48e3841a082457f46cd8ac61b32470c5631ab90c362b3830c90ff13b443f48df81ba2f8246ec59906d238fa46dc0dd197d236654b80dd1505235e6cb80df17c5235606e8c0491a7039470e48d181be2f32467c5630ac2159469044d981be1362466c0df0f0a038c5bb48cb9ada158c6bc48c78ad230c2462c5631a1d230e1d780ee918308b46e98e02838f071c0e480ec917f0e9c2134171856e05c2280c0bd0a011a1614c8849156e0a2c342862b089d22f601781711d820aa415880ed10420a2c18c86008fbf001c3ef46538ca617f207fcc0b01fe301245cce6910ae0dda45ac26701560a44459c2fb01d91c9602f803d013a108428788ad02ca13e211cc239048e046429587248c630f343184225844a07f211bc23705ee03b2262c4c508b10e8601783a085ab0a2c146846305aa0d3c14f48b189da139c29184588df7018412442719042227a051c0070006014402580a304e23ada32cc659063e3bca2f6c2b91c7200242f641cf839e1bea457cfd3205239ea36ec40d1db61b723d7c409085d144e79f80bf09061eba0a4c1490a261ffa3ecc0270fb122b601280b891570b7429548a98106288a453c2df0231011e023844d01b1186616b82dd0511078e16b81e2894f156415681d50c4e18644368593097a129a449c3531125026e030809d007a10841ef824b1fba408404d80b4903b0da440e48a5881a3b9244fcef305120aa4076450b8a16130c44ec41f01dd226e2b18c3e9133158c5d8480b85e2202a44bc3a5091a0e6220ec41d01dd16a62d4809e912709ec30a4891845a1cdc2dc4339867202ba38bc5930e2e163238cc7190b1921fe27380ee82c3188c30c834102c11f7e15c87de90f717947454879800e042a43bc50f1d6213ea0f1c26f034e078a3e4c26d04e214721d0c50d208e0e820bdc28b02f60a221d4ca5907521f2235ac0130d6907fe2cd81fe81ab016c06a47ab85ae1eaa1d0c02f074121d62b988da815314f4054478581ca1e1237dc0270df514e6287853880f7008c03d47e9804e1fa23e2c52f0f8908fe2b9823e902b004440a47fd85ee385a17fc02705fd072e00881ca884f109c3fe48718ae63fe215ec579057921be31185fb063e1a12436c5370c310876261849b0756087422e4049889a012406b47cd81da06040ed8fb2833f15c43e640c386ee15bc0cf80c30c46151c38c486b96ba15945a348658aca3302431c4bf01dd21862b28b5c90bf18ac076447f8ac234b21ffc57708fd0fe622483ff07f201fc734485d86860cf4082485b8aca2d6242ac56516a921462208430909f12f422680ee909b06fc425c20716a5137626e820704122b2a423c5651895))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b42b8828f06c2220423a84818ad233b223ac4730d0602fc79f83b30b02243c2a9428f999e32b4147847307123cbc00b8a95109a2b8221bcc85190e322c4408c92872f15cc2b7831b123215bc2b6857112420c6a1b0c9290fb50c6e643886d192d05c664c8c97191e322c2178c9280ab1614023856d0ae215bc2b9805502e215ac64d8cc7198632ec6558cbf080e08b424281a19b9a068438081870d4905c602a80a5917a323a02ac585008e01540b8856b0ada15c42b98c9b198632ec65580a5167105c62b685710ae632146438c8b19262cd4052c889111e1c1c2678f5b1b99015643280470ab601544a285710ada15cc2c28c89190a321c6458c9315b20f8c240887280ab1614023856d0ae215cc4328c89190a321c6458c93151e08b4203839f0dfe17d2023c055008e05c431380a4855b004c00641f197461ae45cb41b799d6339466e842f1999011e02a8941014a05c402381f100aa05c40528585063610dc1cb81b70ad20d8467041b780560ab415b81b7048208dc1464397859215941cb8cdc886f326464b8c8b166a1ebc647431b928201540b885270b0624c2121c62d1ef60b8414441f180aa02940e8c4b51dd207540e8805d04860ac407682f703f60c6c1454047805e067c00181f11e72121c29a8047086e10c42d887c51e6d011e0178f39090e14d43ee80470f8a24d221bc02f126a121c0cf8f390882000c29a81f1086105c64a080a506ca3972052c1711282015415c80a485a711cc48f4171886e0b4c0b8847509c6161402a858906c200ac15b81b7051e15a467987af085e2d0c1288cec8b13161402a8c8b19321ebc2178b351926402c15b876c88eb05c4228894106ca015423a855e82e301540b8893b0fde15a461880db173d05c6169843712820d9402a855f02e2149c2d78b988a4f11cc4a544e399e215a464b447582e22332169c4e305a6160c45e42d3886e2504271845100aa0b4c2d182d302e200bc1d3866b08ea12a2271c4371282138c2c1893a89c71f144918c8e886f240402a87ef0b0a138c06d843689c72e4c0488b9a886f30b40488c2484fb00bc3f1407d804e08f43894047805e0d9c21b86510486017425a8ee90a4e0a9c00681d104fa0ac443189390c2a0bdc25481fb00fa011a213c42709c6162474245b1805e0ab427f82b7054e16c409382c28c4f0ae411185ed051a1cf417d862701da08dc0e885ce929f0ae401b494b8fde247a078c0f103f9251e06d8b9c9283219449d493f8b3e19642818283006d24ee02a87ef123924b638783c4918f03bc1d581e680ab0154496488f88121cae44783c48b9b3d74395436181c6231a0c5c029033d01560c5836100aa11442e688cc90d31594616439781c630b2028c3b700a101560c5836100aa0e5c2c147db8ad232d21cbc3650abe01541cb89228e7b1f6c14645af81b630aa1cbc473017e3cfc296839680ab01541d48c8e80ab0d942c28e5d09a616bc39e886900aa160a052c289014a0a3202ac36500aa3a42434ccaf19be337449d8cca8e7b1ca43918a97195e337c66e81bf0e5f08245a945af86ca39742698c8f190e324c6488723045a322c2d384070da21c2c39783c11c062b641ee85af002e0ddc434873c927b373c0c387f28edb038c61045a7845a101c2d3451f893e147a37fc6ff0e020a843b64399873200da49dc22d080e193c36885a78e6e169a49bcc9f1267037c5c8418b831624b664289198aca3282485c5691949240648c8c968f43338c06f8ba08e83037c5cf46fd87ba1a7a0c5c933125a062a35cc42f1739062e499890b03160d82341c47306e63cfc1ba852d0f41062e0c58582851f15a4668418b9202248c23980bf1e7e3cbc415818b0aca2a620c5c4731e7e02fc29684fb0a2218041478fc706ea0e7424184cf0712005c2c281bf0aca33345728383021e1bf435c870b0d06062c3a083c29203160c49187c5874e08cc23989011e721f141ba4933917a24ca49ac8fd1c0a0b947ac442f880e10ba499cc8f12160d841d4c3a9126332542b08c908753161423983891e7e02fc00b8483099e14b427d8ad91f8e0dd41ce83a719160e0c380870d20863242011c01300460ea2497c56919e124662b28ce892170d84485892d1231160e2b48582925b1594495c0df1735246648c89238aca337248cc5851232248a494c473195a32cc493c45b08b2249626784831be5248e1b28e2f0e6224862b48565199a339c6728cb108e6101c1168f2f15323cfc0df84830341040e4838102923304542b28b9b01b630b2485c361192e16141b28e5d121522061168919080e0a842de88811c2a1cfa2fbc5f70b1d247e22d882b08b124661168918923b308406d8b8e923733742b08ce0922b24546574919834a101c48bced30d7d1db614686d30ed924563ac8c24873308a40058e5c83cf00a40f38398921721b464348658ad6219245ec0df171d0d861b0856b11e521b60488c9085870414811810a82e300ac0b842698afa0b0c13482670156074445542719cc209c23f1c2b90fc119ae1b38579117a157a31ac821051501460098051023e22e22d5c56f06ca188c74887e30b260d4416b82dd10da16ac40886350cd5173605582670576029682889430ade0efc31180a4877f21b41df44a38946173247dc02d033d0fa600c803484ff103411a81a0814b189c14f407786ce) (ReplayFast.packedGroup 6 0x56607c80c1011213cc03a845d090605645a383a51ed6347a0acc0891ed601d40ac818981ba2c5a0acc08909e601d407c845d090603041d285631a6503e61ec807501ba2eaa060c08900ea19dc06e8ba6812b0ed43e1408980ea02542858c8e80eb03043eb80c100ea02542ce856b197e1bdc65780f901122b8a07cc59d01f23c5466f40f9909606fc0378a9681830304390809500ea03042b5859d01f232fa060c56b00ea0254060859d031213cc0ac8b39017e0a3a0acc4f30b3a056456f845d08b606d40ab84bb00060b320acc4f30b3a081c0f8845d08b606d424184bb000605641c78157059b206c1668842871f0da411acd5f198507c6279823503e2148c1c3815708ad08d61ec8cba83132cf465f822b00da3c546658cdf081a222435740c18ad601d40cd8095071e0624060823501b62e4a0c4c4f308ba116c0da85b1092206221ecc57106650e3e11a8cae827315ac09c40958b0222f404a859d071e005c23a8e46878f226c61b40958b02025445e41ff8aca31b204dc09b004a07fa04ac581012a0e5e06f8abe812b02541c7806f072e16042ce80df14ee06fc4258f1517390e5e37b8581072d025604a80df0b022afa1d2c40d0ece141a04ac0df0b0202540f28588812b037c2c08b150b0202541c7859d12863c541cb820701be2e845ce848502b10a3e2b48b42812b025447440c1846a309204ac38f0b020a3c04a800311f502562ce809507b60f6420c84ff0eb50256016859d018213ac27880ef09260e941ca83c706ea3a842638094871f16041c745b18dee32aa2c4c6f7172507fe21081ff00791606228850a86ab3cc45a6414f881a1b740a783548aab004c75345278ac62d32285c0751fc1141e36186d711090f262b584b080eb01d402d81b500ea0f24072859d01ba15ac0448be0896315946cb43c980ea03942b5859d01f21c8446f43118ad6159463040f786a205b2044c05b07e23dfc07b8173014e022203ac6f700ea0c4407287d701ba2b22188c075062203941e487d70b3a3c5406e8c07109606fc0378a8287931f5c0db43b18dae1b0c1168dcb1df60692188c07501ca1f5c2b588de84db16741b48e9080eb066c03a823580c20ccc71885d504d906de2b28d7882af0fac11a40758ad61674072807502ae06dc4308f151286138c55d8a71109a2daa0dbc56b01ca01d40d0869f07d63cbc06e82351645068606e8b1c82af037458d407581ca068403a815704560c441d881b7037e0e3406e86bf0da6193c56541b78b3a250c78a8e4714ce29ac53484f3017e3f2c3fb846f036e298a1d8c20d01ba038454181b51ff63f2c235818914e90c462b580dd158a29f4106c1bf0b0d05662068edb1c05055e03a80e50ad606842ce80dd01c2055c78a8159036a3fec7e5846b16fa0626001849909ed056655281bf0a15055e1b48aa315fa06fc2808d5f1ae104e62b28d6e80eb039410680dd00ea1a7c79783eb046a04ce2b28c0480eb06842b580dd158a081c06e822b06d215942c381eb0ba2357c0de81890da21b5c36a82a117ca377470687370d1a0a3420686cf070a028404f85b905d212c40ac8157025204cc09c80750a0e0c4211acffb0a6e1552106c0e50ad606840cd859d01ba03845e68f1504b2087c5ea83b1041a2f5c2068235129908361068ac287630edc34f801306d20ec41e48ffb1d4e314a285caff0a0235ea271c60b106d12d62b5856916bd03e600b83f11efe03dc07c8376890f15a42b28dae869f1594581426d80c20c042f98e3104da09741a7867c834303940d0447588ea3b2400b83f11efe03e407b447580b63b247038f7f059a142a21bc5651b5910be2b582ca860f15945b042cb8aca361a0d0c3330ae20682124c0dd17dd06860d081d38aca369a0dbcffb093215b42b784f30b3a24120d0c3330ae20ccc0d084f30b3a092400181b7071215b43398d88836f06842b685691b65068630585b70ade20da0b8c0130711015602385850ae615bc2b6857100aa06840b88919008e15bc0d080550b0a15cc2b6857102e2074c0db80470ade06843d041b78ada15cc2b7857102e215940db41198232080a114c8210511074e2b8856d0ade07c42b4856510ca339467483010ab200dc14582a104523df4001805d03a633845a184850595074e2c285f9060e2cfa0b8cc85192e323c6458c9302e212146e687071c2600dc15082291c02074a1d4c2350b7906861d481a1008e219423a8582875323cc64483a90343011c02a856d0ade156418d81a086c33cfc49280be8343011c02a886503410c6e41485030fe217120f8c565199906862b7856d0ab206842e28502834323cc64487f11051015602385710ada15bc2b9858500aa06840b881f1194e328c64e8c9f085e32a20f8c56d0ae215bc0f88cb719ea33bc6698ce309b6101c11683c5111624f438541f18ada15c418d83611102337c06f81f086c332cc657842f19710c6e2b8881f199615c46568cd50ada333c11686d905d215bc0718c29051a0acc33341a180aa011c2b98937008e15bc02a87a10b0a011c2b7856d00aa0c6c1b084370342337c06f8b9c834316142b281a1090a33720d0c22d080e068221bccaf072f037c5c94361808e01542b88ccb051f037c5cb40558b0a011c2b9856d0ae201541cb8437051e11d4485428f8b0a011c2b9856d0ae201541cb84370b0a)) (q (ReplayFast.packedGroup 6 0x189e2b986268a9f0b5c4314543802e1faa253c1e510a50fae2a8854e855f0abc253426f84de224a1acc3590f9109862a18260874719641d142418ae224d2075c3eb01d508de12082368a3711ac3e843058a360c12194c56d0651193e730889e827f110409f4475802e11d21c5c3670715190e2be87de8be70dac00645c58b421bea1ebc3eb07ad16fe13788aa8153110c0544039830600e2266c4cd0245169e15d87b8851f123414742778e4615c42128935092a09da212c5710466109213bc2770002214479c4277874e09dc7b045158ae224d44818f4706ba18b2211c5a7189d02367858085011a000421185151d3116f607088008b7315c43ae45b19ae615846b745558aaa10c61de83ed00aa10c407088468b4f036c5e545898ad616062b28d448aab15c401788f5115e1f82288c0e1186d0fce1f98c4a84c31444130845a8a7f168c2af44eb81b62c72242cc4508ef036c5db443181c230ca0eac62d1ef6075434e41ab83563e3c79944259e163ce42398495120e10c2060ce010182121220bc4171e7910561d6839487a715bc2d343c58ad22f9a1a7c56508ed0a3e2b88495118d079e63b80db180906de06f80e3170d04ee06f8bfc826f037c08bc56517c5018e06f80e316f900e603184bb0072045c09d8f6b00ea01540db813703ce037413f4137836e3dac06e8bd7124e11cc09b41b781ba15945fe4039822e04ec7b58075020613ac02a806301c203745c08bf3082a1ef401c8ac7109a29fa01cc69f07ba004c1c48365128a040c11681b7069e081c47f8038836f040c2b48bf48277045c275807500aa0a3c06e83651abe2fec0db8bd3180e037420383b11bea0f1409d8de9037e2a0a0dbc3651abe1a7c5e983dd180e06dc526428f822e13ac03a805501ba0f4c1b28d5f051d0f4e3948088851f2f4c54181bf051d045e03184bb0ad614fc08b807500aa037421283d303ce2f321e9c5651ed6367a0f3c40707621c146fa8f66822f018c1e9853f022e045403a80550ad6038416641178ae213a408b81e68a7f13ac1e443d380ea0f4c02a453581ba2f72285c6710c8513f62b18dae855b0d9400e82ac89e315942b58d9e81870edc00980c289d701d4263c0e500a912ee02e882888af15945c3444796da15845b44415979e2f4c1f68b7c87eb037c59243db8aca15a46e443c18aca15a46bf43258aca037c5ea406380ea018c02a427f8aca303a068c40b0781018e03180d101ba0f6a068c56b064a09fc03180d106d6357c06e8b2706c22c721edc56916510c96031807501ba2c8218dcb670ac22d9213fc0d100ea018c13f810302f109fe06e8b1e825f158c5984129882a2102031c0d11ed601d406883250252037407084090142018c0df856b025e2e245eb8be50a3e0f6a097cef704fe1b0c2418df5112a1172031c0d100c60c94094807501ba038420480a1150a29d453d85630a3e167c18d812e826f15a45ec412981a23dac03a80d1064a03740708b830a3e0df409b8bff081a04a2192c0d100ea0c941fa810301c203742b58b7e820715c40368723074e165c081847308d624d41c985e7088e3d1c7b080011e71106624d80c5099611642a885bf08a50fd619280e101ba2e02192c07501a20c941f683d31ed60fd406e851f17ed0fd6068860301ba115c1edc59f06350f4e06e83da859b15a463240fd89063cfa031c0d107a6018c16688290006140c2cf856b01fa04be068840901ba03845bf837d06d601d428f8d5f025320a402c83010a0604042cf825f0b8a0524094888d025e2432166c5031052000c2cf80750ad6109407ec3891e2a250c2e2406387a6034403a84bb1ed6018c20c80dd026d018e34f8fc7002612cc1b5855501fa0fd40314137826e0b3220cc4090142037420c44bb87a601d42b5842508120284258c0dd1799109606e8bde826f2f44115810106fa066c12f825917fe04dc20684ef090623c422c8135084a2572249ce01090b39047fb43d381a201d41e98f6b090a167c4a1831a890b3dac394832501ba115e5e78bf308160282192c0dd06490f4e06e83d30b3e3a7c1ed43d380ea03441e983db07da0d3420280a1083303845be43db8ad62f721e9c56b1b060fb41c7c0e118b90c965f683ed059b03845c141b79bea0ec209bc3a517fd034607280d101ba2c8a068c13701a201d407281f108120374050856f07322f4a09bc0d100ea03940f8840906fa04dc2cf8829060200dc00580591abe030406e825f1efa0c940948691180d04a609a8129117504de20481b7014308ac28386951bea028409b83c483e303745fd41318aca35da068c07501ca034409841d38aca0b32068c1f103a6037406881b686f7159463b42cd8ad236fa068c3671abe0344147cc050e5e301a068c1b9037e2a0c007834d09fa0dec29a80d1086109262b2856916e507c602c882882f315ac43041598aca15a46dd413181ca04c40e983650e5215c46af8e5d0aca2c245568dbd109a35e20abc56516c904c62b580e5096103e62b48da08183133c09d81370262190c29f8325110d0226072824880eb02243eb80c100ea2cd403a80f9191601d404481b502f213cc22e8483074a3dac64940f980ea02240da817909e6066c6ec80c51842325c151815b0c160ba423140c18112056407c80c100ea13cc22e845b090611ac237815707a603745d983a5162d) (ReplayFast.packedGroup 6 0x4b606d8b9f0ace2e5208ac3ad02290316062806c822b01b41c380e101ba16e426640f58b62159c384408580da237407b857f005e04b41d088f50fc21e0c0e68af10f1e176412a8f010b1d01ee1ec806d80f61c8c07b8019071201b4042407b822a03dc07a857100f608643ac832918ba16cc3554219822a03dc07a807b01e60ca42d98107820e159c2b18dba822b01ec08a83ff00f603842c241079b2215846c940f7820e08bc07b88dd075601d41ca40f78432041c03d857101ee0f4210cc22f020e00e410c88dd07560e5210cc22f0072041c391821887a330ec06d8bac845f041c1c3807b06fa08bc3918d5b074210c4307438787ae0e1c458845c845f180c083822f043302143e2806c810b109404240f781ee08621d5c3870a463fec1f783d70af621041b8841c872b1f14042422f8206041e083840f035b149c5a34107835a103c1d58395020e0f440808415188a0fb41178d12882b03140d643ed988a0fb464b43d1818a11da1d6c5710eb10e560d688dd075601d40b4c603071d041e20781ad075601d40808c9901c2311c24e802d1bb208bc0b4810708b217cc68a84c107a21edc43f8395075a3d5a1d5c40f096e06b41d0848d092a0eac07c80ef10fe1ffa207c5710eb2118a062c3d90ae2126c062845909ce15ec42084530b810eae20783ab1fc50fb670582f10f610e3e37788450cc908be0d6802d02d21d42096c02f0afe1f8415486bb046e04b20d6c3ed00f601540d680e1187506b603d80550ad60e3a0b4c0030eb2156411784ed09ce000424e8169098221fc0d6801b081e10522e0c3ab10fd132e264858e8927346420cc5631a550ffe62e856318e10e6e7e9828c8727089419a82c506ae0c0a112c28920a20a7c1a8830283eb15846a2412f88ba1e1c22c40a18ac232c2046cbb50ac22ec203dc08d077a1064249808d077a028403d83ff006a0a6400885c105150286050808d03ea04bc3408b2e81ef15dc24e802d073603da0fac4cb077a023433985e31e3e03cc0fa819b044a0e4c01a8ab70532005414582fd058a1eac1ae82210f2119ce04683bd083219ca1c9c0a1077a023420c83928d0300641c480848ce707d4050819b011a03cc1de85b307270e4c2a245b3956e0a6414583350b65132e1de808d0832132a286cb290ac22c92265c08d077a0e4c0fa819b011a03cc265850c8cb31b0c36b86808a8b15145ae856116bd15162b186ca81430ef404685450142178e0818328854730c42b38c26814315141518493014207d2222cb7d01ba3092050c3bd08a215c41f681030732111420584cd0bc602842b18c268bc7245406e8b7c888b2e2406e8c2e854707d42a28493054508962cf8225127d0a8e2b883990546036c0708ba085470a8c2f1840b01b638042228b930d7e1ab45cd45e381c2251a2dcc56316fd030635580c08a8b02341de8419011a07d42a280350532004414585b90b83376436d87d28b732adc14c828b066a066c2d9c2c506ae169641c876a8a8b124c042850d877a0ffc261c3c70a190ffe24e802d08b216942d984c307fe0e52299c56701b63072249c08d077a10642bb8759011a07d40cd84cb011a124c2bb8759077a0e4c286451b98aa158462c450d8182036c10e44e581b62f52266cb8701ba30b2249c5770eb20f1e2b385630d560c8606d8c1080f700b424e801900f6117419082a4843301ec016849d104e39fc07b8897043214f42668106843b2f8c2b08be68253158c36440c198ca1584630408d83ea023401c80c102c2045459640c1825207d40468161043a05840468101077a07d402a803908a20df420580a1018230d42998e0b099e0a8424940c18b3e00dc180882905420164060421d807204546204161877a10c2094c659011b0234062849b08b21c8c07c850d0936058410e846d025102361e3808c890b12142b5848f98ce036c5f443c7877a0fb43e28463091e036c1e3448f91322ea2231c56b088315945f180db18c10236046808501f1023607c806d8482023403683a7000217047c643eb81ba015213bc2770ad60b3213bcc430ace30da07bc02d093a01ec44b8169091e03dc093408584ee09041f580850882145221cc54b0a8a1234461443181c20152046c2411d3202342f1851a811b09042f1808c81f3233c21880f91a3910c62b3856b1a690ebe23287fd01d908962818037060220a414c829708c601641a9833d04490c8621c846b0642025a185c45f061507d61de8431083210c42b88759077a03d40fa8aeb072715c41d380190f6a19cc11984b307260ebc2f1824086930d245bd80dd18450d2606d80e1172107d62b884310eb203d42b183f283ab036c62540f58ae20d9c0e68349005e03d40d981f50eee1e3c3c1855f03aa16e42c78469052a0952265c57105de1a14238846d0ebe0f9427243af8ae20eba20cc72306510ebe1d3801914de19cc11984b304861c5a194c3671d221ddc2b880350996106431283af065119f600a80348ce700640cf455587c619ea218c555086223d4339867d0d220ef408181150ae2319c398809118a11a462b186728cfb0ef4338c5710ce119ce1de81150ae219cc02a80dd170d19ce1de867181c2011a335cd3d0ac634e2333c56316a119662b88f7489ef11ac27b465188d6210a1ffc49d07fd15ee46e857a82c315bc0b04277870e09da13ec57f04f9))) (q (q (ReplayFast.packedGroup 6 0x10741f78c6a883b074c036841d08ee0fbc62d447783a601b40ff8463839e11da20ec06d0b42057c4128c5a87cb073c15b876508ce118c3e742c384661072153c1d300da038406d8b96835f158c6da415f8b4200ac15b86bb0a820b0c0af82dd035d057e15b802b00c21f54161815f035d08de15c857d00c21f542d0873d05120a34170823702be173a0e9c2a7124603842b281d3059231da161c2b7005608dc16f82c2855f0ae44a182af047e0a34828833b01d90a9e07180df0aca0a9c1648b86854f15942b48c10833f00bc2bc83a71e72067c25482a70592172c120419f833e0e9c1f288dd0a96411c7a640f19052001c7308597048a0c043a480f10a0518961f388e489ef3fec29b84f6870b188c2fd886f107108c62b48624826b08c420686dd070a04d472245a9881a08c42d48f32855b19dc156462986d215e47e144758ab211d2312c565156918662b28c108c03102476b451186ca14422bfcb8501c22e62282c0170711109e2d98bb285ff133c319410386d6394a07bc5791ee902161e5889d10fd01c603880f70c0203e2038c10304fa03dc08184270afe0214013807d074e01c479c89031e8e09c4282410381ee0bfc081460f8af23c72143cf7d050d180603e82708bc716cc69845e18b6634da21dc56915ad0116022871e857f0afc013807d087621bc07640f781ee07462b981d081ef009c081857f084e20c407b45d981c62e0a2ebc5b31e69173606f8bce8753037c0718b808207040c2e680550752037409943ff880e0ffa2e6c103098d170607280468b7b2f4c06d8c5286f70dec06d81328b5b037c0718b8c8997031c007804a8957101405943b981ba2f62081c0271062040a0dbc2071d35040e08181b70112332a0dbc1b711d1040e0db84ab02061c7c022828f11d20f22081c71f008a15cc01380931cb201bc474821f020506de2b980270fd9048e67280dd181d01f62b9807c8223132c2c84103851e15940e98c771af230146e08aad076a122408181110246219a065c565036d01162bc805f08420944022803c80a715441dc80cb0b5a014a27cc5690aca31f214ec6f30b2106ce14e8600808b009c05980450365107e27c805f0a8e107c6ef414b8296116a2dbc06d0b6e2eaa2dcc7471a2d16de06e8c8a8b6716dc147451586be346a27fc2e90c65122e6858aed041634aa016c02d07ae3ce42eb848b09fe1452252c35109490f1606d83c48b6311cc2bdc0bf10de40ec37a454381b6023229dc59f104914ce1cf837d87c63b0a156c2ad06f913061b58484855b1684156437d8b4213041be45238766154a288c0170e890df61be8473017e3cfc47c84ed095a12fc40944c188e602fc79f88f901d613b424880ee894b0d741558228893f037c58b449d8ae60bca24dc8890e561c1c2e644958e0e17d21ffc4e107fd123e0138830891b0384479448580be379a21cc2b70eca0a34241843887270e4c642447780560adc080876508ce0414231c491024d0086010883084b7000c00087e70cb602e20e7c17106ca150415b9051053e0d441ae8ffd039e096a21cc2e90db910964188529044615f415c82330e7a1076170829e882f222420ac7070e223dda207c0db175d0ffe178892c87df15cc3f7409f9c86027a1f6c40d04621d2a1ecc0df17590ed62a883b50c521c621e8c56119fd069611681a4878f0eb468743c59eda30fa1d6c5611a210a3e14780a48757037c5dc43a99fc2323a052cfe10149030e2b78013076e1a7c06187170c4a22e21d0c0df176d0e6e206880a851f0a3c30184e3071d0e565d380dd190d0ca620683a8851f0ca412a828f12390e4e06e8ba48313062459a4387881a1782112c22505190ca65db80dd192d0b561f885431c0d0ab623980eb08390a3e07080dd16f109de7848cfe84ab127c41a845c845f15ac6a141038412129c0b98b6880db0eb403640919f321b8a036c06d00521da4048838700da22fc081409184aa01b401480910ae21d7c147854d08723a7c1178277091e14cc32b4255890a0246156819b04aa01b401480910ae21d7c1478277078d0b360708b9e855b0954036802906ce02442b884390ebe157c147854d045e09dc35380db0d5109de238868484ab09dc06d80e11729093606e8c9a845f1e0c0e68af10fd21e3c316858f049a03b414a846884331e0c15883ae825b13841788ec6812302440968055043215ac2b180e1187d0866048812d00aa14442b280e118c104b6036802900ba17cc20d84010eaa1aec27686310bde20f403f84490432368a048c091025a15ac33883eb16f1024603680290ae21d7c147812d04aa066c048822e84ef2dfc06e8c26812300e468e8d190122341a117c22f0ffe0c241cd425584aa09dc09685bd00a909de575825580da00a42b8875f051e153413087e10562095415182ad0ace15ac13b80db17690ab67c982cd01b60f12151c471052e180212ac57100521f84154854f01da08f434d422f87260b5210cc06d00ba0864014841b0b4241143be88f709da100c06585ee83b3005433f41038206076210cc2ad00d907663e2806d005210e42b880850a2a3ce2096c06d005210e42b8841b0dd63e3424a8618822b158c55040f78dde14ec73d40c583b22062042c029082d01ee09c84a480db0eb4042807b022a01b41c382a3022a01b41c3812c80f7031403d85b301ed) (ReplayFast.packedGroup 6 0x1384416427584ea16741b4855f0442182432943bf8cb21c146fa8f8a813f103404f43af83020652129c25302c602ba1d5c56719a10e867278d9687370e6c27e8d8a8737159c2b08d86871b163c39a859286ab08b437643219b5215846d343118ac23392153c051054d0a8e20a8e130cf20a8c1c643079b6e15846da42d38ac23332161c561167d0af6144844f05150abe32c84070e0a37d439d42a783c20edc00e86b480a3078402842a394b63be2048c36d012109f62ac83be84ef01b4484426984920d52130c06d202108fe32a82a2846f1e0c1d7422980da1972111c01d0995074e1b484848313153413040a599fa01c6038802080e7062403980a4839f166470441ad851e067e2b688ee82bf15b42cd8ee282ab15b41b28fc2826b1024098c4db0e55027e2fa80bd013d01ce03985b681e30dac38a40eb88e602fc07588f910261fe479f4073851e01cc2cc8f1501e101ce078807301320a3a039c02101e201cc6858d0f0a260eb2039c131005e34ac28387050d1a158469684731e7e05c42828483153e122c576838300e60e74791413199f6144c13b41238b363da2078c28f01e215b41b58e3b00f503c6147802100da16e41b5856d01e23f0c24940f1896e00be204849a80430084091802f026a09f4157828e805f048c147813102460a3c07b8123051e18a4017812300420a3c5a685790fde0554798402f82460a3c010802f026a09f4157402f82460a3c0368021024600bc09880f102be3422098c5ed0261057e2bc87ef01e230d43148d0b0a26150a017c5790fde0084091802f187e057c3148c3a82bf11440af85131ed900be0f2802f02630ae40e7402f804215e4091802f1e3a18a42bc87ef1a56055423f402f8042048c07b83bd0af21fbc0aa85428043048c0d6812302621454010812300da16e2010c12300420a3c2bc87ef1f2500860918021051e15e43f7889a8043048c010802f01b62edc2448def07c22ec2017c28f0c521062010c12300422d1c0918526804304c40918021005e346c0368d1682bf30f40368c38805f00840918831005e1d1a010c2b904d2048c14785ed02be30dc61a883100420a34314800700022a341748c3b073e102424a86890cf207bc0f68227040a173c0dc803f017602f456a808b07ba3dc20afc1231f0a048c2464157847e03b2098c4510262048c78c8f27057a0adc2bc802b107608a406f86e6826b048c09a8b4b0246127a09ac1310af2048c09a81570fde30f20abc123081d04d609183a1026a04c4091860f02be055c1ec87af0755057e314813082af048c79d4135833e04c609185e30bae048e091817903a604c4418812304660922098c131024604d42b584b505922cba09ac123026215ac275413182ae074c09a85790fde048c09886290269055e0e980f7026b04d409181d302be055c2b2824903ff0d845b8415f80da0c1a09ac12303a609242b98825076a02fc239808481e318a4078815e826305541244123826a0ae4091813103ca073e111882f051906a62a884bd1e5105a62b485650641055603682d282a31f2c22e413183a6048c09a85ed0c52054403d81310a260f0209ac1d3024604d40aa815f8af21fbc036815f105611642988b0482bf01b422e8537202105563148122826b074c07b8123824605440e98135058e0ae40d4828d09060ba40aa86dd02bd05560e981350352120c15c85290afa20c411182c7024605440b4805502aa1cf416181cf0c4e315a0e7c56b18ba19d46344155929e111209ac15503a6048c0a884e3026a0fbc0afc56518f504d608084390ad621a409a848303fe0e6c634415583a60404091815102be01540aa81cf07de320463984e10c42120c2b483111e7e31fa0e7c1d302a2048c080815f00aa05541f78311039e120c0ffcf3f09f1073e441870101ba1c345c68601170505562b581cf02aa315c1f28d70839f15ac0aa84450fde0adc3b284670f9e12442ac81cf1ad6249c25484550a15073e0e7812682bf15ac091815103a604040af84830eca12740ff8c5082bf074c271856b024605440e98237054e318c0af8d70854f0a9c2318c56854f057c1568c7f0ac231ea11bc12302a2074c44187010ec607fc11b83ef18a108de0af85c50d7631a426784fe83ff074c2b4856503fe118c62a41ff82be0ab463e412383a605440ff81230352120c15c828d05d21b7421882b90a52190c2be81b50e7a188c1ed41ff8ad6048c0a881d303fe120c24480e1198e3cfc49741ff87da03842b28ce483530ae4146817708b9048e21881d3024605a6294857d0572190c0da873d046e188c1e04123824615940708ce8824715ac2b2843102a2074c2718123093a35ba091c48902d2048c45287010e0615a43b1874d0c0e0a8414682e90c66133c2e280bf1afd05a60708cea82a3074c0a885790fde01b415381fe82c30ac415481a910f603b20a8c56b03a605440b08169083a109403683ef18dd1076036847682d3074c0a8816882c3058420e415183a601b420e810102a2145c21b82c703fd10de21b806d1b1a0f9463745178a2e074a21bc06d006e0adc29d8c5a82a30ef402a8e6100da054428b8541106e0ae414682e9086e102c347454180da15044a780db179d150603681551ae9145e7308603106d10762b5841c8953145c2a085f90ba511de6c682c718b5107615381d300da)) (q (ReplayFast.packedGroup 6 0x43e1b5806717ce2fac5f2829901760a2c36186bf05d237d43b1806917be041e17f85c482030a6404f40bb956e0a64150828b0ffa068c17d81b9013f1e44107885f05d900fe03687270022205414a829101da0bec14686bb05660ad4097882b08a900461b58067203624fa001c00311c6004423b80110006238c01f83b88023000c471806d017600441d58cba802302ec00188e300220dac08081071abe33b404f83bf0b09041e00188e301760404008836b020e16143d98b4311121cfc0e7832919d9041e00188e3008602ec0808ae9198a0ef401783e3025e2d0c241801d1ea233b447180110e4e07840268295044204841ed887b02960b9a080c0030176159c47188ec8177000c471806d017609ec04b80bb8006238c1b5803f017603740808c011abe027a080c8e300220dac6af83bf182d02ee471801106d6037460f82f1017630043d98b2902b603841508b8b003e053c0e78c168177238c02180bb01ba307c08083e3100a0f62080c0dd159d02ee06e8be6813f0dac279859d1ff6054474881890a1500fe2b3800311c6041a001c04300da0dac01f8003013e2b746568cab15260e7c2b38cb5006a06d42c2837d1abe32ca04fc00300da044c001803f00860dac04f8d5f096204041cf80bb01ba2f645eb803506fa06d45e840bb81ba2b0a04fc39b000700fc036836b0176000c04f8cd1156e0a64150828b05d2357c6eb8cce813f01b42b38cba800702ec01f810f03663c7c021836b1abe08d41cf836f013e00d414c8003036a0a2c2c282fd005e0df41f18b411bda10141d88b9d01b603b42528c2e87630bbc0ed87911d6639d4059409f873e33b4116837d013e16143eb8b4286df010c5748d4715cd08d654e8d4707d906ce01f80bb0ace043e1b588eb198a351c11a40bb807e01b41b580bb021e03745fa829909de357c5f9410f812e02ee01f80410176043c1cf80dd06de03840d9436f873e010c0c183b109de351c3828e230b860df42418ffb180106ce1b58d5f1e3e010c60b8acd171200d4177847f094a000c0da80ed17fe076c01783e30f222c9c6f68eb31cea12aa087c36b01ba2a2414c84ef1abe2a1a05dc041007e0dac06e8be7053213bc6af8be48083159c242403f808601b401f810f15ba32b46558a930d660e7c0218ab705320524150828b066a0c0c18a831905a206cc2fe81b908be162c0d180410d8602ec37c87f506dd044e06e8bce821f00fc25880dd0e39040606e8a7a807f01b401f81011976158c6664101807e025c080806d01ba13bc14c8bf4820301b408080dd17f10406021806d06d603745638bf3039e2fb40968bf0812f159c035c06d0a6900fe089803f00d6159c0cd8097091a122c5cf4097800212241cf8003061a2adc14c82a105660a2c1748303062a0c6416881b3037211b40d1810f0d8a010436186d1090602ec38281ef012e17d411384ab020112360cd848b01b630c2244c563153101ae01f804315be01ac6628ab705320a8414582e9066a0c0c18a82d10372068c35f86d30c3e3302035c8eb007f044c00080030912159c06e819b01c21234021825d156e0a6415082b305161edc1748303062a0c641688a470372117c0d186c30d7e1c1434386f90da607bc0f6822709260e7c2fa803f06de101405d856300d602cc55e449394c2187c542448d9716122e55b829905160cd418183570632204416244898086121406e8beb17ce2b1414c84ef0c36103c5ef812d17c512162f5810688ef1e9c65a439b8ace12c213dc0dd17e9044e0898035061a044c01a80dd025109762b18c108297147c26082c6822700d44768035020f037410e4043802a09740bd82950522052c083821500b23d8c2888e25008609ec07685db05f6091c40b410784ba041c00a817b05220a5415281130f99041e00a8107006a146c272856101b62f6212ec015033611dc02d839b03b21aec10a87bb0b920a4417d817d04760d6412e4445888a036c0708b9288ff0acc17e828c88ef00541cd81d9042a016414a85f30a3a052c2e385de8737041c00a803501e90a762ac829c820f00540bd82950736181400a817b052a041c39081e510b10b3642c828c820f041c78f82cd073700540bd82910f590b363058107859a005401a81070a3e130a0a5cfa10295041e00a806d059a00d423b839b0a8a00bc0834477802a0dac166803500ae379c233c45500da20ac097445588b616d413043f780da20fa166c01502f60a4414a82a5006a1f3408983f70ac211541668b8a88ab158406d80dd18610fde00a82a502f60a5414887cd02261154233847f01b611da089c78d08d60acc399849907ee0ecc089447f966200bc6384467802a0dac02b8de708ce2e1c23bc0e11735119e06d801500ae0dac6f384cc88c703b40c080c488ab005401a806d084a005401a806d01ba0b4c0368cd0889f0acc146444380ae379a090c01103c20134393900907b63acc16f8120876f07840268727076e1a7c79788a9100d013e00881e1009a0edc8048eb3009d10e632c840d0d1510de27b8fca88631584602442597ea15845f8441d8ac22f5220cce7d10f61922207c5991ed1100600c8388836b000c0da43ed9ed62a6a185c3e30ede0c2c1b743e58ac62b2a1f0cf471e9e10021edc19520123acc0254163817a16a202ec17d01da058c02e88ad1d56110c26843d985e2) (ReplayFast.packedGroup 6 0xc03180a101b6010c001809f0176366c6df8c790416074c0aa8b6d02c6371205dc0030086036c04f85610d26365c0e98b69045602f40aa84391b79028600c83a080c702ec55840438086018c0a9871c8087018c0218bcd0006037c6b640638086018c05086e50086018c05080df000606ba050cbdf0006037c6c7406380c6010c0a981650142062c3c881a501ca2e8a0d2cab7054206e401a84db01ca06943b790570e15069600a8abe83172adc14c828b066a0c5418140a18006303433e8003159202845cc416597d619f40018be109b60a64562828b05d23b1c5f1415381be054c001815b81ba158c66e415381be010c00188da80c7010c031814f829604a606f81288297037c10e413f8ade169a096c2912029018e021800300c6366c2b18dbe80c7159c00185611b2d014614881df032d010e00c803500a204b4021801911f6018a028c12d008601442e64043803200d4021814b00a2006447d80df0849010e0a5804301be1762021c14f029616b400c800309b6038c0c58571074e1ed47b080df17162e1c58988b908f60c14323822b08a60b94021813f12cd054600c85710f6a3d8413b8eb8829f01441d4814b803200d4096412f8006013a096c051020e000c00c88fb0641041e001812d0225014600c803500a2394406f8019006a0144080c0030f11014600c8035020e0144080801906ca0a8c06f812f08861432097c0e3170e15845c54107803200d40288003060e000c083811388623022083c1070006044c096c0db00061a4a089c7bd088d02ee2b08aac80a3006401a80bb1ca2037c00180bb0f11013e028804f003a0eda087c051076d041e00c82a28177000c05d858501ca07c205dc1070176043c072892a821f15840728740820f027c083856101ca2ba2083c0e515c9040609d856101be300205dc91b0142371c2b08dc2814304b446a409f9616158458440978eae20743e340439cda13d2020c47b1d62399a01fc2431e021312008c54f058a064c1ae8220800700440018019006a01b401f827b19a100fe008806d05a600440368003003200d406e84248023000c00c8035012e004401f80030032025c04f8585006a010c0208ae919ce0f9c087809919d9027e08382a480830a94020846b08de161404c8311080e043c1ee83e706ee2e6c1ce83810e02036c26687390d3e0ecc19480ef02ca0b0a04bc03f0006006401a8097086e16140508f17013d028605d803f0142000c00c8097086e00fc2c283bf005e2d046728b9d01b630bc28f80250c6e33ba05dc0031e2e025a04fc0190175025e01f8003003200d4021809702aa040465a8b9f15d2027c6764101807e04042ab4097807e000c00c80350086066c2c28097022602ee65a82af19d9025e04b801902f60a4414a82a508d600d405d4101807e010c080811300820c44050809f8006006401f809f01b6081410584cd1f66013454c81d30372140459f4113807e000c00c80430b0a010418882af021e0f9c6584101800600640bd8291052a0a9423580350086066c0aa8097017702ec12184191f66076c076801902f60a5442c8604817700640bd8291052a216414682b501da076c306887a80831584572403f8006006401a80410022000c020803f003200d421b80bb1e2e03745ec82af182d00fe001804101ba107400c84370202158401f410181ba3c5c00c8437055e00bc6078b2701c22e2428f80250c6e3062020c00300320a940208101020f01842e282f3038a0c7a080c003003200d408388e7020e000c00c8035008203745ec810102aa305a083c0030082010c08380dd17b62b4460a820b013e055460d409f800600640bd829500862d4c04f88c0820f000c2b0804101ba2f540808155181d0406001801902f60a5402185250da2373c3f981a5013f06e41508fb308220a32020c003003200d40218041013e239c05d810101ba026460b409f8006010400c8043020e027c06e8ad1182a0f9c08780991835043e7618f51073a120c1bb887708b9041e2b080dd007e15840808099181d040627084071be601a4241870b08ba377443b88b681770374600409f81ba300a020c0430006006401a80970082239c06e8bd9159e30440968c00812f013c00f88088083010c001801902f60a4414a82a508d600d40cd8561007e010414680dd17aa0abc60780971f66076c1a080ec812f106407082430a3e2e1a020c003003205ec14a8858807f03745fe400380da000c020803f1976025c28182990755025e01f806d008232ec001856719a22adc14c828b0ffa0bec03585a501d901ae10781db0f2100fe001810f000600fc03580410006025c2c286bb02a61ff417d81010619025e04b836b0006019c03580430082027c05d86c30e0a1be46fa8107073e17d42e1840709060c2c57341079536299420386c0813f33b454e853315d1025e2b3806b80823324001836b00ce330c4758cc5053202ec14586c30d7e0ba43828df50ec63e2c08385848083000c08780410006025c035804300da03745638bf505320a2c3fe82e905f6044c5f68153013d044e0368bf909c21c3c2aa404180060104087c50305320042020c003008200fe471803e8083000c02080dd021e044c09786bb02a61ff417d810104b904be1b58067025e02ec3618df50dca0f8c33d8a4d183504be60b8a890a663002089c04307c9)))) (q (q (q (ReplayFast.packedGroup 6 0x20ac2a584a5024e3aec334406380c6025c1b58089000201d403781e5044a0a8416a8583014208c204bc00100aa025c2b4856501ba3042050c1bf034615a435f80dd0da62b3c0db8c1e812f0004046808780020faa035c06b010e0dac04480f104aa1102044c001039e0a3a043c08708e6000403a857a810f0004078807505aa00040f282250542095414780890b7600041478087157e036c569408980020a3c5a2848080d701ac01c836b0002134c147408781c210ea035c0870a3e01aa043c5b10a3e021c0b484f8810f00041e2808c80d711040008f9280c7000407c404980b60fc43e18049011501062b18b5a806f060406282568023077414d400786d600943a7400380ae021a000c00700021bdc00184d9000e0004020806b011204ac001c00700820a640cd806b006e000c0318015156e0a2c78f82a105fa004425280ed03b61e4410280df01ca02f2031c0350081000e020829900d6000c55b828b05420ba46eb806281130a642ce80d50eae1f1c04b832304ea0a1a035c00700620102026c6cd0741010602080a101be0106001891b01ba044a01bc00704da0006003800106023c9400380010b3e1ff41808037009a0104336903d066d0106003800100820e62026c04d073100de1a08036809b167c18087fd0baa140c0fe8291041e0132020c613006d0006001800100821364465404187d2010202cc015075d0106020800109b101060808001800e00040208059000e0bbc06f80e5173616143268ba0808300040208019029d01060448007000a0004001805100d611fc78f80ed03b606540c0814f08fe01043364089800201ac055814f0ade001c31e8e4680d723a400040058cbe0012000c007000201640188299033600d455b828b1e3e005415082fd0022129407681db0f2208140018f0d045a018e603805d81ba337a02cc2990ade017434c855e806315b40354001800e00c4001805900021ea418380dd01fd01660188003060e001c78f8051000a000c031847f01da01dc2b88059064203746028b49180d018e001806280ef076c0ca8279022100166af800500a23c7c021804d8cc203b2021c56d03b621ec2f284c90b2100c600389490062001c026812d0cbe000c10280770302010c04480ab05d207b406b86d0811301341028077024200741aa81eb0da21e1405340318006041c0218003000e005432f80191e3e051c1fe847d129215bc7c1800100c6099c15d80ab094604fc1488191031e00c4174863b0c82120c25f84a101da228c290810501de05b42f380cd0b220a041ce822703de1b446ee80a707060222083c051000e000c78f894901da076c02180070cbe000c0ca81070156018a083c20500060ba40f686d100c6128c06bc0a701ba02241e98c06814f337c1e98cca80d7165c7c1803480c715fc3c285ae80bb00140bd405999ba332c5a48cde808707c42c2403184fa0a32003c007008600360358299156e0a2c17d82f701da1dac31582eb1091001e003800302521b32003c007000600340a783a0801b000c087812d00060a9a003c00d000e00644694007800e003401888d2809f1ff43dd82f5041e22ca018c0430ffa0504107805101da23a403186b6800f00340a5804300060064003821500b23d8c80987fd014e035a003c0190086000c02080311f661d5c80c829500ba05440ed80ed000e0d0c19e88e9116a041a003c2fb03f6001c75d88e8806300640218213041e014407680310d6e23a2018c043041e084c00c805101da000c0a8804100ba013c0f98343067a250c018810911d1013e00c805100ba010c00181510082013c474410780620422027c20f042603b417d80190156013c159803110f2080a02ecf57024e0fec7334031a09e0d8c734400d80ba000c1d0804300c21ff41b4819b003204f40a0820f00a21bc407682fb205a0bd411d817d101a0904006828500c600c202ec00307420064021800300a2029c02e81d91ec6085402c829501af1f3417d851d102e091c06b405d80320144021805d0f8e1d5c0ed821301da0bec14540a78aa20ecc45c405d852a000c00c804100a2010c053810700c63ecc0a281db01da017417d82b303fa1dcc42e86e90219018e14a801900a2083c03140a7852a00640288043020e013c7d981db00c703b417d844e809f083c0fb844f01d9010e03182ef00860574027812f014e037c38e40a7809e018c05388d1025f018c053804f0257000c46540a78532029a031c04f1ca2037c080804f80c604ac027829900862adc14582a105d2067c0978ab705320a2c17482a10ac6375c607412f9bae2f92095c3e9009d02f64608b9c8177166404e803d0e4a143c3c0841e814f025c145404f809e018c050c0e50ae9018e06f804f809e0a64021800300c62adc14582a105d2375c0cf8c0680c7000c0ad8062813f037466e4063809e0a64021800300c62f843ab87c7040a06e45a98155180d018e0278003006a006446d404f809e000c366404f8086013c03180770006027c46d8be0813f016c00a8e0707ae0e2c23a83f10f86386c375869680c7013c0218003074200541b480031c0e04ac3e1847b1c3615347368519095e1ac421980a70e9d013e0318003013e013c5f0409f8006018c09788da80c7010c03180030742000c46e801907ae1ed47b089030656215a031c0030226018c001832080c7) (ReplayFast.packedGroup 6 0x1de2b98077022209cc81c40638aa218b47f540258082036c0658025000201cc03180cd01ae1bc41c284730201018e06d80630197032c01040db81b603fc066805d00c7018c01240ff81b6238c0b880fe820301542b581a081b70dac06d8025000201cc2b585690aca033406b806700da2dc45b08b5d055a0d845b240ff82f201ca07ec4731e7e02fc1d985fb0312154a06dc06d00421e0c06d8573039a07e4088803f1fd612f422583bb08d21de43df8fb3052a05847c840db8042035c10c8ab681af035401280130002216c03940d58f1e0082069c2b7156d033659480dd1685031610d819281870bf417c81c6804b2d543338b5510aa01cc2008024808301040368b1f01ba2cea05ec4010041017619680208083031405e802101860064020805d07122dd202ec0c5008215845b84041817a0084062804101860064066856101a603547af850d0f82017206ac39d07ba3b0a069c02100320ddc370880d10e9033605e80210186006459280210f82036c59840c3817a00843c785448083030c05e802116ca03342008040819b030c18d40cb8f060ae4294832f0519031607b80bc81871cb405ec0ab01772c6406e8b368157000401c807281430114010409b8af21fba04bc7bf0041025606e8bba811f039406e8bc281170b7c17181968077018401d4089836a10da00fc351003e0aac08e810b201e041201dc087007609140b78202810f074401040758b663402037c1cb00e1016e2b5807280933ad47d985bf0ead007612583df0092026c210809d0e4a007432540498c7e0272016c40710f900a65a78d64804b15845ab4023800201ea009c0250ad600940098023005200b400b80e301be159447d8b868053008c012801300521ca4016c56500da235a014c0291ad206fc01680491096348a024c0e515bd00b646e80a68053012401681bf0052016c425858701be2c9a02dc0e5072d00a60248028805b012401c80290ae20e9c07180df14ea29b4545802d0c2e2a042028130805300e41b381e5005215c479c841b0a7d01262b28049037e22fc02d858707e9016e2b2806d00022af404386bc8093037c542402380260094011806d079200942b280490025008e011806d00de016c10387291b3208b4701834d0da21014767406f804601b40378d99154e2134580406f8aca01b40f28001033601bc12c835500ea0f5c0698b09155a087c1988b6880eb01b403a81bf030e2abc55481ab14e101d6036800107d601d2037c0290aca01b403781b9037e061c47e8aaf1c063ce42ee86d1080a2242037c02900de08b479c87f3080a245a037c06d1b79008e03680230aca0f24024c06d002e23ec0f340238aee01b402485650046365a02dc06d0e522c02024c04900da159402d81bf00de161c5b4406f80da2c2202dc06d1559012603688bf0791009602480250002175a017c0010bc1009602480250002158c01740258026012400080251e310126000801300da178c009806d0002012468d806d06bd01260098025800222fc0394013802615ac00081ad002615ac0128012805f037c5d840258ac600041f58bb080270094017801300020b2c0394013804a004c017800100e6025c444873f033e0ca4278402f802600040128073005e01bc044800100e605542b280a1040a061c0438961002e11d41f8805b1f7e0254703808f01160ba4024880f1c6a17dc14540a19df21af436881bf1bba02845428c0f180a030c1c38c128143037406f8cdc810f137406f84a680df0004039806f05aa15242b286bd090e2fc40df817101ba2a52037c8f904560004039803903ca066c28387b70d1a15942b4815505aa096410f814d00de081c2c381750ba222840de81bb05420a34828883912a6050c1878771010e19bc7764087864e0c0a037cb0f162203f41d2402f80de021c000807302aa0b545b88abd109606fc124817114e5004e0128013005e00041a78072805f000403980970596159401788d6812f00044354087800215940394013804a004c0434089811215945f840898aca037c6d34087800201cc2b2808717e1018e000856900e5004e0128063000201cc00980970aca022401c80a101ca037c5d140a1845600e46dc8b0d0812081c10689ab0dfa2aca04bc00100e600e45b780df1655004e000807300de15940098089802e222420a813b1b69004e2b28087002604d45fe401395922fec106841700262a0a037c00100e61594592800100e6159406f8b6880c70004039806300de1414017815880df1414000826880c700040398063005e15945838159041a05c45554063800201cc124856516ca2c9406e81ff0ada011a02ec0db16650096031802500ba04dc1e4405d800200940318d1b00023c62012c0630112025c055805d00de02ec06f802504fe212c0df85651509009601c8025014102ee06f856515950176099806f017602f401c837b004a017205ec84b037e236205dc565161102ae0538565010e3012044c36500c6022403540a78002131a012c025017502860718456812f1ef4065837a80eb301c4258ac880d7000402a80011fc1018e031806b00ea025c43280dd022d025e1b58001051e073c00083eb175101d605f8473012e00e403a80eb0ab216641da808480eb00e479f80bf0a5a08cc0b88074812f00040b88f3f017e14b4119836b01120a3c78b807589f6)) (q (ReplayFast.packedGroup 6 0x34034800b012901d600f8d3e80d301b40068d3f00da007c006c12300ea003c005800d0012025c05480691936238c33e8a910a662b6a034c00b0132003400484070532238c281807700d21c2c06e8ddd0bea29e2054cca301ba2f1a04bc28f001a015403a800f0016037426a40758096158404180dd1941003624e800d19421274024400d893a00342b08563001e002c030c24d17790036006849d010100ee23685ff097e1162006c03b0019005e0e48573002d00ee228803b00e100360068075009f1594650804981ba2f12006c061105201242b3800c8093018441480970b4207a400c8051009e012435d407588a201cc00e8074813303745de4077815602a404c8d4a8063073403b400580620012021c35d008502b624780ca80bb002c1d1400380060172055c0ab1ac502660058099001d02ae06f8bca8153158c6b340998ac2359a01cc00100720a3a046c001013215a40464099800218645da40979a8a15940258cf7001b0034007403b88ca01842d081cd00760f8404b9005018a3e7a04bc573039a163c0b7900302fd025600785611a9d023e07289328117009c010408580020a7a041cbc50016011a020c019096615bc14a82a501da11bc0ed819504f21f940778531092d00be2b08bc4802f400c2c7400b802e11cc22c861d046612440b884a5024e3aec239845908b6002c317852d0cd1005e239845b08b214b4200800b0c5e08cc036801710620084081807d0ae612b42a884bd097e1a0c379858c802f11cc22d84590a5a0e240368365005e12b42a58551097a005c1ba81cf1f7500be20081710b56188c07e401788e6116c00b847308b611642968505001618bc0368385095a152c0d44017801618bc07580410ab20ed2005c47300da002c00b802f010602fc22c840110560afc0104083801603ac47c802f002e1fc42398233017e116420083cb09da0f3c0108375109e17ba017c2c9002f002c01784731796005c05f84590a0a1004267849115f634140208009195219146b3404188e602140754017805e108c005c02f011e11cc036800b0082005c1ce837906e6015401084cf0a0a00242898082802f005c1ee808a802f002c020808f08e601b47af8f3f017e1d8400b8483099e0154010800901061024768408b801601040458f7100da002c04a80bd1ed63542045c00b011e022a04ac00b011e022c0058041011e11cc03680d10e16377405f84590a0a1004267848300aa00841bf8082811f11cc7e5408b8466025c004400b8a0a11cc05f845909d2148c00540839a9e2bdc5df864519f1002e1c480190fe21f5c239837509d20fe411980bf0a7202cc045822707ba133c02a80830976002400583c30e2219e40f58094811708f41384083851e09441c9402f800200bc01c8f6b051d00be036802f000234a42b28db0805f020c0098001005e026468a4083802615946c08001055a015406e8c148103023c64f406f8ac23572032c00f0097159c0fa40478ac2003a01bc7d9004100ce2b4800e802301a46fb8e9a801f329406e8bc88017184410484d68013002c004800f1a8100260048d548017002c6a9400f8ac63552005c0df178100262b28cfb003215841c48d5880072514007806500660d94004836b00de000c0c18001001607740459017002240540258081010611f423082e10efe1dec3d187950f4a142425c80e70199002e1b2836b00de000c000800b1006038c4708d42803f158c6a7400b800602bc1a3800b06d60d9c056400b8012002c00f80c7006e094c001800f0302118c0828198806f007c02380ab06d20d9c00f80470be2031c2ae800303d20dac037800f015200dc06d816701f607843a940378aba000c0f4836b00de00da023c55d000607a4023401f86ce0da4067825f06d601bc2ae800303d2096400080bb003e1e6c30180f3030600cc0f080590f260b0413181c30f3e067436340cf8006198c057c1e100b102b61a080ad02ce047c75e40ad868e0d0441140a986ce002c1b48343015202b429e826509be10b2055c36706d2097c06385f10012002c057853d085610f421a404786d601bc004800b001e031c6fe80b106860d6412b401f803e35342058d50803f10342048d5680070dac004800b06d2156c02381010026007c00180ab019e031c06d861501fe03840728c5281ff157411c818d0515033e039856b06d2156c023836b06ca03840728c5e8157000c00f810100260da42ad80470156033c039856b06d60d940728d6c819f0a3482882890012002c084826f06a6088c3fd88a7021502ae14690510016003c17d80ce8007000c149836501f1000e1ae810106d2156c023836b06ca0a2414582d705b6000c03980ab04d603fc23c879d0f2e06143cc40ff81560d9417680f8803f03fc00f82ab020e0a2207fc00b0aba03fc146828b0566043408c8200821b0da42ad804701ca0404009836b06ca0d6a07fc10100260dac1b2810d01fe0d6a086c00b001e0bec17b80cf81da033c108851c8217031c007851c82130424144800380060b6416b822280070cd4007831701da0c540014109818e00240058313020e14ac19c80ec820f0b7c16e822282030dac07f81010149041618e800282030dac0378365045d036e004800b01b503fe1b4855b0b81036e19e833f015d035e7a08d4280df156c03740cd859e1a8408d834b0381) (ReplayFast.packedGroup 6 0x1622001c0030022001c039800100c2004400380730002012c0038073003205ec14882950016000c04c8005002e0b1c02180ed05660b3200bc011000e01cc00080830016009400740078036005c0038001003e02642b18d0700160eb200fc0070132000400d80131a1d006e04c80170036002c1e0401b8132005c0118006802f004c003c0070013002c0088009178a037404f40098022011a003c0030022005c004803d000e02742738403089213b43eb842100be006c1a289108037000c008801701e2002200bc01100060ef400f8064800f006c001801f002e001c3de80f8802f006c001801f0022005c0108001001e020c012c56100220752010c01b0006007c0088021001e15a41e840218036000c00f80990026009a00bc01b0006007c07c801b002e000a00dc40f0005005e00f801b002301fc15880030af21fbc05680ab002e0284010808b1d0a0944012809b002221c402b402581ee000a00bc07f05520ac400185790fde02b400b828b042e00a401280451d0a007c06184668053024c06a8017000615e43f7807f05620aa41458217015a0c2422a401780fe0ac4154829501da02b414c8030802315342a384fb04c1000e001828d051200442b980368023004400b809e8023004401c8049002f004401c8047002200e400b401180060a24008800b053202dc00b8011802200a4032401180060a2404c801105220a3c0168003051200441488033051d0046008800320a20a240298099010a002403b800f0ac234f46b283ff013d00a604c80010165004604c80110002004c014800b00f500a60088001051e004c04c83c0802300446b280470022002c01440118022000c043828c802f000c144800b053200ea008c003051a0ba402987d71ff6009424186dd0112018a001c003006a004400b803b8b120a3a01ac099002202cc00bc011051e02640058017005b004c1e0401780220a3c00580030065004600180530132000400b800b00ba0064152800f00a205ec14a802d01da01040ed803f032a08141c682790ab2165414183b306e201dc3288561001234f46b28011194100b60018001002e020c005800f056615840ea40178006005c00d800100a6002433e829911c600a4031828b080e0ba40168d450c4a2bd2016c02900a602440168114802f005c01d8035036a0e3a031c0990cd500ee001801b8002019200bc001000615bc15a82550666005c007856107e5005e04c8299051602a41814003813201b41f780ad05620aa400b8021011601f407680750516193c03480630016040c001823f0076168c38f805f0826006c058883d0192069c1dd829c80c702b4154801700c501d615882a9015a005c010807d01da0a5c031c0f9015a0aa401f8017004201f404582b107de15cc036807900c5014e029807500ff15cc04b405380ea02b403a82a9002e008403f807901f2000e0eb887100f2000c15882a900fa03b41f780990206208411f8271024a014c01d85a301461d0c077407f80ea0ac41548017004201f4076808b07de0264040800b0206208411f8271015600ec2d1871f00be104c00d80b1019201fc43f83d4810301d41548017004201f404582b107de15cc036803f0102018e0b9806303c6025406c80ab0c2a015c02f82290a5e10aa04ac5470766098438b858d06ee3d1c12d408180ea0aa41588017004201f41f785730101015e05a80b900ae20ca040c03f00c6078c04a80810e31025603684bd077610fc22685470f15018e08880630b25005e2b9806d065a07343c78111007e005c7f58fb30896025204bc28d051200de31c8036812b12f41dd4075812a025c005806d00e9025604a80978002025c147409580da025204fc0991962004c650409b815e0e42042c00b010901a61e68fdd04c10186007819f003d015600b86e0804f0f041e3401f804e015447180d30002002403082990516002c04c867d156e0acc1b58d5f07fa05241818069062a0b4418c85fd0b160244036801f073e158c464896b01d22f12030c0010016034c0304055804e026c04f80bb0016026402a40bb801602de04c80b3802601ea04fc09f013215ac462409f804e004c04d86de80ab160405b402780aa02cc000809f004e002c64d85631941027e0598055013e009e013825115e102ce02a800101aa0d2204fc055000202ea02ac055013e008405980130177038406e8b7a81670264222409f8016026404f80b3016e01ec0098580816f33dc0098d068167027c005809900f615ac2b1801319fd02be036882b045102ae1e6816a81530d5c189831910220af204fc36b1abe01b4045900b091e3a1403e82510562247c0eb88210c6a11c417586310bfa027c05480b5045202dc1c840a981b2151c813409f80ae185405c80c90852244a04cc123011d025e0368487001610ba047c08f001a0004147808d01ba2192047c08f011a0034000828f01ba160a047c08f001a0004147808d0016159404f408f81be02360068001084e02342b280e517350236046800d000204cc213408d801a0004213856b011a00340008117084d0236005808d0019021e0bb833b0d461172040c5470aa20fda031c44b0bd10036031800d046e0ac417d828c80c7021c0064017802e07342b981110e6a018c7c84017802e400c39a8fea801b023c00640699522037453c402f81be00ba006c08100da))) (q (q (ReplayFast.packedGroup 3 0xc00a800d002e00040048019802a029c0064017802a005c2b5800300d6003200bc00d0002001c02d4015802e00541ca4017802e0db400c878f01e9006600087750006005468680011a76002c2de40178006005426c8d0d1ada000400c8d3b0f8216f2002c00300e2073400c90090f8e3ecc3c180ad07d200140188220802b000c2b283251af1001600a81cd20120fa43c180ad00aa001402c400b8056002a008c15f011d002e15b871a80130f2468d40078006007404740058562000c03881b1049e055a001c0030aca000c04c80070012002c09c8013000900260028099002635fa003c5690005001600880030012) (ReplayFast.packedGroup 2 0x34001800101ad0046006856300022f14001800101be3572006c007000602940388f2c800f004c003400983ca001e00a800d0002001c1b2801100ce0fac0464007800e006400a808f02be0052003c003000e00540068001079201ca003c01500120d94033800d0002023400383ea8013002400380148013)) (q (ReplayFast.packedGroup 1 0x60c000c00b001a000400283e9001e00bc0018001000a0fa4037800e800b0024002400b801a0044009878f00160302009c0030f1e038c02640118022) (ReplayFast.packedGroup 0 0xe000c0278000800700140018070800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27352 : (runProg 6 (evenMask 217) (s27352,get4 s27352 0) p27352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h74 h77 h89 h116 h118 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27352 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1093 u81 81),(R Z6274 u118 118),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1975 u118 118),(R Z7269 u74 74),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z287,Z5059,Z287,Z287⟩,⟨Z1250,(R Z6756 u74 74),Z1250,Z1250⟩,⟨(R Z2188 u74 74),Z7394,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3339⟩,⟨⟨Z557,Z5243,Z557,Z557⟩,⟨(R u89 Z1510 89),Z6994,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2349 48),Z7497,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3645⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5895 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7179 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2662 116),(R Z7681 u118 118),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u118 118),Z6354,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2019,(R Z7293 u77 77),Z2019,Z2019⟩,(R Z3078 u52 52)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5088,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,(R Z6813 u118 118),Z1360,Z1360⟩,⟨Z2234,(R (R Z7418 u77 77) u118 118),Z2234,Z2234⟩,Z3433⟩,⟨⟨(R Z612 u74 74),Z5277,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1559 96),(R Z7045 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2399,Z7528,Z2399,Z2399⟩,Z3741⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6026,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u52 52),(R (R Z7200 u74 74) u77 77),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2726 113),(R Z7760 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4536⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4905,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1185,Z6466,Z1185,Z1185⟩,⟨(R u112 Z2064 112),Z7316,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3151⟩,⟨⟨Z377,Z5143,Z377,Z377⟩,⟨Z1405,(R Z6903 u74 74),Z1405,Z1405⟩,⟨(R u112 Z2275 112),(R (R Z7448 u77 77) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3503⟩,⟨⟨Z694,Z5342,Z694,Z694⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z7078 u77 77),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2471 48),Z7589,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3827⟩,⟨⟨Z1010,(R Z6102 u74 74),Z1010,Z1010⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7219 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2816,(R Z7825 u118 118),Z2816,Z2816⟩,Z4753⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4942,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1203 32),(R Z6714 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2144,(R Z7357 u118 118),Z2144,Z2144⟩,(R u127 Z3252 127)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5211,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1452 96),(R Z6937 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R Z7471 u77 77),Z2315,Z2315⟩,Z3591⟩,⟨⟨Z748,Z5543,Z748,Z748⟩,⟨(R u96 Z1655 96),(R Z7140 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7615,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3868⟩,⟨⟨(R u116 Z1031 116),(R Z6186 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1930,(R Z7250 u74 74),Z1930,Z1930⟩,(R Z2866 u52 52),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z6298 u77 77),Z1102,Z1102⟩,⟨Z1990,(R Z7275 u74 74),Z1990,Z1990⟩,(R u127 Z3030 127)⟩,⟨⟨Z295,Z5063,Z295,Z295⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6761 u74 74),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2209,(R Z7401 u77 77),Z2209,Z2209⟩,Z3359⟩,⟨⟨(R Z561 u73 73),Z5258,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),(R Z7017 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),Z7503,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3654⟩,⟨⟨(R u50 Z898 50),Z5958,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1797,(R Z7184 u74 74),Z1797,Z1797⟩,⟨(R u116 Z2673 116),Z7737,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1159,Z6374,Z1159,Z1159⟩,⟨Z2023,(R Z7298 u77 77),Z2023,Z2023⟩,(R u116 Z3092 116)⟩,⟨⟨Z335,Z5105,Z335,Z335⟩,⟨(R u89 Z1388 89),Z6856,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2238,(R Z7422 u77 77),Z2238,Z2238⟩,Z3439⟩,⟨⟨(R u9 Z619 9),Z5290,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1573 32),(R Z7050 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),Z7538,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3760⟩,⟨⟨Z970,(R Z6042 u77 77),Z970,Z970⟩,⟨Z1848,(R Z7205 u74 74),Z1848,Z1848⟩,⟨(R u50 Z2747 50),Z7779,(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z4734⟩⟩,⟨⟨⟨Z186,Z4916,Z186,Z186⟩,⟨Z1189,Z6542,Z1189,Z1189⟩,⟨(R u112 Z2071 112),Z7322,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3166⟩,⟨⟨Z383,Z5148,Z383,Z383⟩,⟨(R u32 Z1419 32),(R Z6910 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7452 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3510⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5375,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1627 32),Z7086,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2476 112),Z7594,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3852⟩,⟨⟨Z1017,Z6118,Z1017,Z1017⟩,⟨Z1901,(R Z7224 u74 74),Z1901,Z1901⟩,⟨(R u127 Z2822 127),(R Z7843 u118 118),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4758⟩⟩,⟨⟨⟨Z262,Z4969,Z262,Z262⟩,⟨(R u32 Z1218 32),Z6727,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2162,Z7361,Z2162,Z2162⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u9 Z465 9),Z5220,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1466,(R Z6943 u77 77),Z1466,Z1466⟩,⟨Z2327,(R (R Z7481 u77 77) u118 118),Z2327,Z2327⟩,Z3613⟩,⟨⟨(R Z772 u77 77),Z5603,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7153 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7627,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3873⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6206 u74 74),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1943,(R Z7255 u74 74),Z1943,Z1943⟩,(R (R Z2890 u118 118) u128 128),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,(R Z6318 u77 77),Z1124,Z1124⟩,⟨Z2006,(R (R Z7284 u74 74) u118 118),Z2006,Z2006⟩,(R u127 Z3042 127)⟩,⟨⟨Z299,Z5067,Z299,Z299⟩,⟨(R u89 Z1335 89),(R Z6780 u77 77),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2219,(R (R Z7406 u77 77) u118 118),Z2219,Z2219⟩,Z3384⟩,⟨⟨Z567,Z5262,Z567,Z567⟩,⟨Z1544,(R Z7028 u118 118),Z1544,Z1544⟩,⟨(R u112 Z2377 112),Z7509,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3670⟩,⟨⟨Z926,Z5974,Z926,Z926⟩,⟨Z1811,(R (R Z7189 u74 74) u77 77),Z1811,Z1811⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7743 u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z4248⟩⟩,⟨⟨⟨Z139,Z4871,Z139,Z139⟩,⟨Z1164,Z6418,Z1164,Z1164⟩,⟨Z2027,(R Z7304 u77 77),Z2027,Z2027⟩,Z3115⟩,⟨⟨Z348,Z5110,Z348,Z348⟩,⟨(R u89 Z1397 89),Z6866,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2247 48),(R (R Z7429 u77 77) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3460⟩,⟨⟨(R u9 Z625 9),Z5305,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1578 32),(R Z7063 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7548,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3764⟩,⟨⟨(R Z984 u81 81),Z6062,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u116 Z1854 116),(R (R Z7210 u74 74) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 Z2753 50),(R Z7790 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z4740⟩⟩,⟨⟨⟨Z191,Z4927,Z191,Z191⟩,⟨Z1193,Z6574,Z1193,Z1193⟩,⟨Z2083,Z7333,Z2083,Z2083⟩,Z3184⟩,⟨⟨Z392,Z5183,Z392,Z392⟩,⟨(R u32 Z1431 32),(R Z6916 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2300,(R Z7458 u77 77),Z2300,Z2300⟩,Z3519⟩,⟨⟨Z735,Z5425,Z735,Z735⟩,⟨(R u96 Z1644 96),Z7097,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),Z7601,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3858⟩,⟨⟨(R u116 Z1022 116),Z6138,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1912,(R Z7230 u74 74),Z1912,Z1912⟩,Z2829,Z4762⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5002,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1235 96),Z6741,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2168,(R Z7372 u118 118),Z2168,Z2168⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z478,Z5227,Z478,Z478⟩,⟨Z1486,Z6956,Z1486,Z1486⟩,⟨Z2335,(R Z7486 u77 77),Z2335,Z2335⟩,Z3617⟩,⟨⟨Z777,Z5712,Z777,Z777⟩,⟨Z1749,(R Z7163 u118 118),Z1749,Z1749⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7648,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3879⟩,⟨⟨Z1070,(R Z6234 u77 77),Z1070,Z1070⟩,⟨Z1957,(R (R Z7260 u74 74) u118 118),Z1957,Z1957⟩,Z2965,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4852,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R Z6338 u77 77),Z1138,Z1138⟩,⟨Z2014,(R Z7288 u74 74),Z2014,Z2014⟩,(R Z3049 u121 121)⟩,⟨⟨Z310,Z5071,Z310,Z310⟩,⟨(R u89 Z1342 89),(R (R Z6788 u77 77) u118 118),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2228,(R Z7410 u77 77),Z2228,Z2228⟩,Z3394⟩,⟨⟨Z590,Z5266,Z590,Z590⟩,⟨(R u96 Z1549 96),(R Z7040 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),Z7523,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3719⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5994,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1815,(R (R Z7195 u74 74) u77 77),Z1815,Z1815⟩,⟨(R u113 Z2719 113),Z7750,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4352⟩⟩,⟨⟨⟨Z160,Z4881,Z160,Z160⟩,⟨Z1177,Z6442,Z1177,Z1177⟩,⟨(R u48 Z2048 48),Z7311,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3139⟩,⟨⟨Z352,Z5133,Z352,Z352⟩,⟨(R u89 Z1401 89),Z6891,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2261 48),(R Z7433 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3489⟩,⟨⟨Z634,Z5318,Z634,Z634⟩,⟨(R u96 Z1601 96),(R Z7072 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z7568,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3821⟩,⟨⟨Z989,(R Z6082 u118 118),Z989,Z989⟩,⟨(R u116 Z1863 116),(R Z7214 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7802,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4933,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,(R Z6634 u118 118),Z1197,Z1197⟩,⟨(R (R Z2133 u73 73) u121 121),Z7340,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z405,Z5197,Z405,Z405⟩,⟨(R u96 Z1445 96),(R Z6932 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2311,(R (R Z7463 u77 77) u118 118),Z2311,Z2311⟩,Z3525⟩,⟨⟨Z739,Z5511,Z739,Z739⟩,⟨(R u96 Z1649 96),(R Z7113 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2511 113),Z7609,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3862⟩,⟨⟨Z1027,(R Z6170 u74 74),Z1027,Z1027⟩,⟨Z1922,(R Z7235 u74 74),Z1922,Z1922⟩,(R u127 Z2833 127),Z4769⟩⟩,⟨⟨⟨Z277,Z5016,Z277,Z277⟩,⟨(R u96 Z1242 96),(R Z6751 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2184 u74 74),Z7380,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3328⟩,⟨⟨Z519,Z5233,Z519,Z519⟩,⟨(R u89 Z1499 89),(R Z6966 u118 118),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2344 u77 77),Z7492,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3639⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5743,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1762 u114 114),(R Z7174 u74 74),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2614 113),(R Z7668 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4032⟩,⟨⟨Z1083,Z6254,Z1083,Z1083⟩,⟨(R Z1971 u118 118),(R Z7264 u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2991,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4815,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1094 u81 81),Z6282,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1976 u118 118),(R Z7271 u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2999⟩,⟨⟨Z289,Z5060,Z289,Z289⟩,⟨(R u89 Z1281 89),(R Z6757 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2189,Z7395,Z2189,Z2189⟩,Z3351⟩,⟨⟨Z558,Z5247,Z558,Z558⟩,⟨(R Z1516 u77 77),(R Z7004 u118 118),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2351 48),Z7498,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3647⟩,⟨⟨Z883,Z5907,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7180 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2664 116),Z7733,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1146 u118 118),Z6362,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2020,(R Z7294 u77 77),Z2020,Z2020⟩,(R u116 Z3080 116)⟩,⟨⟨Z329,Z5092,Z329,Z329⟩,⟨Z1380,Z6819,Z1380,Z1380⟩,⟨Z2235,(R Z7419 u77 77),Z2235,Z2235⟩,Z3434⟩,⟨⟨(R Z613 u74 74),Z5281,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1560 96),(R Z7046 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),Z7532,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3756⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6030,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,(R (R Z7201 u74 74) u77 77),Z1845,Z1845⟩,⟨(R Z2731 u118 118),Z7763,(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z4596⟩⟩,⟨⟨⟨Z173,Z4906,Z173,Z173⟩,⟨Z1186,(R Z6474 u118 118),Z1186,Z1186⟩,⟨(R u112 Z2065 112),Z7317,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3156 u121 121)⟩,⟨⟨Z378,Z5144,Z378,Z378⟩,⟨Z1406,(R Z6905 u74 74),Z1406,Z1406⟩,⟨(R u112 Z2279 112),(R Z7449 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3505⟩,⟨⟨Z695,Z5353,Z695,Z695⟩,⟨(R u96 Z1606 96),(R Z7079 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2472 112),Z7590,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3829⟩,⟨⟨(R Z1012 u52 52),Z6106,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7220 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2817,(R Z7826 u118 118),Z2817,Z2817⟩,Z4754⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4952,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u32 Z1206 32),Z6715,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2145,Z7358,Z2145,Z2145⟩,(R u127 Z3255 127)⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5213,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1456 96),(R Z6939 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,(R Z7472 u77 77),Z2318,Z2318⟩,Z3595⟩,⟨⟨Z767,Z5561,Z767,Z767⟩,⟨(R (R u96 Z1658 96) u128 128),Z7142,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7617,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3869⟩,⟨⟨Z1036,(R Z6194 u74 74),Z1036,Z1036⟩,⟨Z1931,(R (R Z7252 u74 74) u118 118),Z1931,Z1931⟩,(R u116 Z2872 116),Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z6302 u77 77),Z1105,Z1105⟩,⟨Z1993,(R Z7276 u74 74),Z1993,Z1993⟩,(R u127 Z3031 127)⟩,⟨⟨Z296,Z5064,Z296,Z296⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6763 u74 74),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2212,(R Z7402 u77 77),Z2212,Z2212⟩,Z3372⟩,⟨⟨(R Z562 u73 73),Z5259,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1531 32),Z7019,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),Z7504,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3663⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z5962 u74 74),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1800,(R Z7185 u74 74),Z1800,Z1800⟩,⟨(R u116 Z2674 116),Z7738,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,Z6402,Z1160,Z1160⟩,⟨Z2024,(R Z7300 u77 77),Z2024,Z2024⟩,(R u116 Z3093 116)⟩,⟨⟨Z345,Z5106,Z345,Z345⟩,⟨(R u89 Z1389 89),(R Z6858 u118 118),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2239,(R Z7424 u77 77),Z2239,Z2239⟩,Z3451⟩,⟨⟨Z621,Z5298,Z621,Z621⟩,⟨(R u32 Z1574 32),(R Z7052 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R Z7541 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3761⟩,⟨⟨Z971,Z6046,Z971,Z971⟩,⟨(R u116 Z1850 116),(R Z7206 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2748,Z7781,Z2748,Z2748⟩,Z4735⟩⟩,⟨⟨⟨Z188,Z4921,Z188,Z188⟩,⟨Z1190,(R Z6550 u118 118),Z1190,Z1190⟩,⟨(R u112 Z2073 112),(R Z7327 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3167⟩,⟨⟨Z386,Z5150,Z386,Z386⟩,⟨(R u32 Z1425 32),(R (R Z6912 u74 74) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7454 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3512⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5422,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1633 32),Z7088,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),Z7596,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3854⟩,⟨⟨Z1018,Z6122,Z1018,Z1018⟩,⟨Z1905,(R Z7226 u74 74),Z1905,Z1905⟩,Z2823,Z4759⟩⟩,⟨⟨⟨Z263,Z4971,Z263,Z263⟩,⟨(R u32 Z1221 32),Z6729,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2164,Z7362,Z2164,Z2164⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z471,Z5223,Z471,Z471⟩,⟨Z1476,Z6950,Z1476,Z1476⟩,⟨Z2329,(R (R Z7482 u77 77) u118 118),Z2329,Z2329⟩,Z3614⟩,⟨⟨(R Z773 u77 77),Z5608,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7154,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7644,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3874⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6214 u74 74) u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1951,(R Z7256 u74 74),Z1951,Z1951⟩,Z2946,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,(R Z6322 u77 77),Z1126,Z1126⟩,⟨Z2007,(R (R Z7285 u74 74) u118 118),Z2007,Z2007⟩,(R u127 Z3043 127)⟩,⟨⟨Z300,Z5068,Z300,Z300⟩,⟨(R u89 Z1337 89),(R Z6781 u77 77),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2224,(R Z7407 u77 77),Z2224,Z2224⟩,Z3385⟩,⟨⟨Z574,Z5263,Z574,Z574⟩,⟨(R u96 Z1546 96),(R Z7037 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),Z7510,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3704⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5978,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1812,(R (R Z7190 u74 74) u77 77),Z1812,Z1812⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7745,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z4284⟩⟩,⟨⟨⟨Z141,Z4874,Z141,Z141⟩,⟨Z1165,Z6422,Z1165,Z1165⟩,⟨Z2028,Z7307,Z2028,Z2028⟩,(R (R (R Z3131 u53 53) u57 57) u63 63)⟩,⟨⟨Z349,Z5117,Z349,Z349⟩,⟨(R u89 Z1398 89),Z6868,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2249 48),(R Z7430 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3462⟩,⟨⟨Z628,Z5308,Z628,Z628⟩,⟨(R u32 Z1580 32),Z7065,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),(R Z7557 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3816⟩,⟨⟨(R Z985 u81 81),Z6066,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 Z1856 116),(R Z7211 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2754,Z7791,Z2754,Z2754⟩,Z4741⟩⟩,⟨⟨⟨Z192,Z4929,Z192,Z192⟩,⟨Z1194,Z6586,Z1194,Z1194⟩,⟨(R (R Z2104 u33 33) u57 57),Z7336,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3191⟩,⟨⟨Z401,Z5184,Z401,Z401⟩,⟨(R u32 Z1432 32),(R Z6917 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2305,(R Z7459 u77 77),Z2305,Z2305⟩,Z3521⟩,⟨⟨Z736,Z5429,Z736,Z736⟩,⟨(R u96 Z1645 96),Z7100,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2483 112),Z7605,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3859⟩,⟨⟨Z1023,Z6142,Z1023,Z1023⟩,⟨Z1918,(R Z7231 u74 74),Z1918,Z1918⟩,(R u127 Z2830 127),Z4763⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5007,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),(R Z6743 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2170,Z7373,Z2170,Z2170⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z512,Z5229,Z512,Z512⟩,⟨(R Z1488 u25 25),Z6959,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2338,(R Z7487 u77 77),Z2338,Z2338⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5727,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1756,(R Z7164 u118 118),Z1756,Z1756⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7649,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3881⟩,⟨⟨Z1072,Z6238,Z1072,Z1072⟩,⟨Z1959,(R Z7261 u74 74),Z1959,Z1959⟩,Z2984,Z4802⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4853,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1142,(R Z6342 u77 77),Z1142,Z1142⟩,⟨Z2016,(R Z7289 u74 74),Z2016,Z2016⟩,Z3052⟩,⟨⟨Z320,Z5073,Z320,Z320⟩,⟨Z1348,(R Z6789 u77 77),Z1348,Z1348⟩,⟨Z2229,(R Z7413 u77 77),Z2229,Z2229⟩,Z3395⟩,⟨⟨Z591,Z5269,Z591,Z591⟩,⟨(R u96 Z1556 96),(R Z7041 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),Z7524,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3724⟩,⟨⟨Z936,Z5998,Z936,Z936⟩,⟨Z1817,(R (R (R Z7197 u74 74) u77 77) u118 118),Z1817,Z1817⟩,⟨(R u113 Z2720 113),Z7751,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4392⟩⟩,⟨⟨⟨Z161,Z4887,Z161,Z161⟩,⟨Z1178,Z6454,Z1178,Z1178⟩,⟨(R u48 Z2050 48),Z7312,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3140⟩,⟨⟨Z353,Z5140,Z353,Z353⟩,⟨(R u89 Z1402 89),Z6894,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2269 112),(R Z7444 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3498⟩,⟨⟨(R u9 Z637 9),Z5322,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z7073 u77 77),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7571,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3823⟩,⟨⟨Z990,Z6086,Z990,Z990⟩,⟨Z1866,(R Z7215 u74 74),Z1866,Z1866⟩,⟨(R (R Z2811 u53 53) u63 63),(R Z7809 u118 118),(R (R Z2811 u53 53) u63 63),(R (R Z2811 u53 53) u63 63)⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4935,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,Z6638,Z1198,Z1198⟩,⟨(R (R Z2134 u73 73) u121 121),Z7353,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5198,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1446 96),(R Z6933 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,(R Z7465 u77 77),Z2312,Z2312⟩,Z3572⟩,⟨⟨Z740,Z5524,Z740,Z740⟩,⟨(R u96 Z1650 96),Z7129,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2513 113),Z7610,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3863⟩,⟨⟨(R u116 Z1028 116),(R (R Z6174 u74 74) u77 77),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1923,(R Z7237 u74 74),Z1923,Z1923⟩,Z2836,Z4770⟩⟩,⟨⟨⟨Z283,Z5030,Z283,Z283⟩,⟨(R u96 Z1244 96),(R Z6752 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2185 u74 74),(R Z7388 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3333⟩,⟨⟨Z522,Z5236,Z522,Z522⟩,⟨(R u89 Z1503 89),Z6970,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2345 u77 77),Z7493,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5744,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1763 u114 114),(R Z7175 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 Z2615 113),Z7669,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4096⟩,⟨⟨(R Z1089 u81 81),Z6258,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1972,(R Z7265 u74 74),Z1972,Z1972⟩,(R (R Z2993 u114 114) u121 121),Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z6290,Z1095,Z1095⟩,⟨Z1977,(R (R Z7273 u74 74) u118 118),Z1977,Z1977⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z292,Z5061,Z292,Z292⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R (R Z6759 u74 74) u118 118),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2203,(R Z7398 u77 77),Z2203,Z2203⟩,Z3352⟩,⟨⟨(R Z559 u73 73),Z5253,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1520 32),Z7006,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),Z7500,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3649⟩,⟨⟨Z894,Z5951,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7181 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),Z7734,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u118 118),Z6366,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2021,(R Z7295 u77 77),Z2021,Z2021⟩,(R u116 Z3086 116)⟩,⟨⟨Z330,Z5097,Z330,Z330⟩,⟨(R Z1383 u25 25),Z6822,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2236,(R Z7420 u77 77),Z2236,Z2236⟩,Z3436⟩,⟨⟨(R Z614 u74 74),Z5287,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1561 96),(R (R Z7048 u74 74) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),(R Z7534 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3758⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6034 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,(R Z7202 u74 74),Z1846,Z1846⟩,⟨(R u50 Z2745 50),Z7774,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z4664⟩⟩,⟨⟨⟨Z179,Z4910,Z179,Z179⟩,⟨Z1187,Z6478,Z1187,Z1187⟩,⟨(R u112 Z2067 112),Z7318,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3158⟩,⟨⟨Z379,Z5145,Z379,Z379⟩,⟨Z1411,(R Z6907 u74 74),Z1411,Z1411⟩,⟨(R u112 Z2280 112),(R Z7450 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3506⟩,⟨⟨Z697,Z5363,Z697,Z697⟩,⟨(R u127 (R u96 Z1607 96) 127),Z7082,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2473 112),(R Z7592 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3830⟩,⟨⟨(R Z1015 u52 52),(R Z6110 u77 77),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7222 u74 74) u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u127 Z2818 127),Z7827,(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z4755⟩⟩,⟨⟨⟨Z247,Z4957,Z247,Z247⟩,⟨(R u32 Z1209 32),(R Z6716 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2146,Z7359,Z2146,Z2146⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5217,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1457 96),(R (R Z6941 u77 77) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,(R (R Z7479 u77 77) u118 118),Z2319,Z2319⟩,Z3596⟩,⟨⟨Z768,Z5564,Z768,Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7147 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7623 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3871⟩,⟨⟨Z1042,(R Z6198 u74 74),Z1042,Z1042⟩,⟨Z1932,(R Z7253 u74 74),Z1932,Z1932⟩,(R u116 Z2873 116),Z4778⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4821,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1114,(R Z6310 u77 77),Z1114,Z1114⟩,⟨Z1996,(R Z7277 u74 74),Z1996,Z1996⟩,(R u127 Z3032 127)⟩,⟨⟨Z297,Z5065,Z297,Z297⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6765,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2217,(R Z7403 u77 77),Z2217,Z2217⟩,Z3378⟩,⟨⟨(R Z564 u73 73),Z5260,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1533 32),Z7021,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),Z7505,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3665⟩,⟨⟨Z920,Z5966,Z920,Z920⟩,⟨Z1809,(R Z7187 u74 74),Z1809,Z1809⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7739,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,Z6410,Z1161,Z1161⟩,⟨Z2025,(R (R Z7302 u77 77) u118 118),Z2025,Z2025⟩,(R Z3101 u128 128)⟩,⟨⟨Z346,Z5107,Z346,Z346⟩,⟨Z1394,(R Z6864 u118 118),Z1394,Z1394⟩,⟨Z2240,(R Z7425 u77 77),Z2240,Z2240⟩,Z3452⟩,⟨⟨Z622,Z5303,Z622,Z622⟩,⟨(R u32 Z1575 32),Z7054,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),Z7543,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3762⟩,⟨⟨Z980,Z6050,Z980,Z980⟩,⟨Z1851,(R Z7207 u74 74),Z1851,Z1851⟩,⟨Z2749,(R Z7787 u118 118),Z2749,Z2749⟩,Z4736⟩⟩,⟨⟨⟨Z189,Z4923,Z189,Z189⟩,⟨Z1191,Z6554,Z1191,Z1191⟩,⟨(R u112 Z2074 112),Z7329,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3181⟩,⟨⟨Z389,Z5167,Z389,Z389⟩,⟨(R u32 Z1426 32),(R Z6913 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R (R Z7456 u77 77) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3514⟩,⟨⟨(R Z723 u74 74),Z5423,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),(R Z7090 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),Z7597,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3855⟩,⟨⟨(R u116 Z1019 116),Z6130,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1906,(R Z7228 u74 74),Z1906,Z1906⟩,(R u127 Z2827 127),Z4760⟩⟩,⟨⟨⟨Z267,Z4981,Z267,Z267⟩,⟨(R u96 Z1229 96),(R Z6731 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,(R Z7365 u118 118),Z2165,Z2165⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z472,Z5224,Z472,Z472⟩,⟨Z1481,Z6951,Z1481,Z1481⟩,⟨Z2332,(R Z7483 u77 77),Z2332,Z2332⟩,Z3615⟩,⟨⟨(R Z774 u77 77),Z5610,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1712,Z7155,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7645,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3875⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6218 u74 74),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1954,(R Z7257 u74 74),Z1954,Z1954⟩,Z2958,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4850,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R (R Z6330 u77 77) u118 118),Z1127,Z1127⟩,⟨Z2009,(R (R Z7286 u74 74) u118 118),Z2009,Z2009⟩,(R u127 Z3044 127)⟩,⟨⟨Z308,Z5069,Z308,Z308⟩,⟨(R u89 Z1338 89),(R Z6784 u77 77),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2226,(R Z7408 u77 77),Z2226,Z2226⟩,Z3388⟩,⟨⟨Z579,Z5264,Z579,Z579⟩,⟨(R u96 Z1547 96),(R (R Z7038 u74 74) u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),Z7511,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3708⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5982,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1813,(R (R Z7192 u74 74) u77 77),Z1813,Z1813⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7747,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4288⟩⟩,⟨⟨⟨Z158,Z4877,Z158,Z158⟩,⟨Z1167,(R Z6430 u118 118),Z1167,Z1167⟩,⟨Z2029,Z7308,Z2029,Z2029⟩,(R u127 Z3133 127)⟩,⟨⟨Z350,Z5127,Z350,Z350⟩,⟨(R u89 Z1399 89),(R Z6875 u118 118),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2255 48),(R Z7431 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3465⟩,⟨⟨(R u9 Z630 9),Z5310,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1599 96),(R Z7068 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R Z7558 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3817⟩,⟨⟨(R Z986 u81 81),Z6070,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 Z1858 116),(R Z7212 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2758 u53 53),(R Z7798 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z4743⟩⟩,⟨⟨⟨Z193,Z4931,Z193,Z193⟩,⟨Z1195,Z6602,Z1195,Z1195⟩,⟨Z2110,(R Z7338 u118 118),Z2110,Z2110⟩,Z3203⟩,⟨⟨Z403,Z5185,Z403,Z403⟩,⟨(R u96 Z1440 96),Z6918,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,(R Z7460 u77 77),Z2308,Z2308⟩,Z3522⟩,⟨⟨Z737,Z5459,Z737,Z737⟩,⟨(R u96 Z1646 96),(R Z7102 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R Z7607 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860⟩,⟨⟨(R u116 Z1024 116),(R Z6150 u118 118),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1919,(R (R Z7233 u74 74) u118 118),Z1919,Z1919⟩,(R u127 Z2831 127),Z4766⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5014,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),(R Z6748 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,Z7375,Z2176,Z2176⟩,Z3320⟩,⟨⟨(R u9 Z513 9),Z5230,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R Z1489 u25 25),Z6961,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2342,(R Z7488 u77 77),Z2342,Z2342⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5733,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u114 114),Z7167,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2612 113),Z7658,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3984⟩,⟨⟨Z1076,Z6242,Z1076,Z1076⟩,⟨Z1963,(R Z7262 u74 74),Z1963,Z1963⟩,Z2985,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u118 118),(R Z6346 u77 77),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2017,(R Z7290 u74 74),Z2017,Z2017⟩,Z3075⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5074,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1351,(R Z6790 u77 77),Z1351,Z1351⟩,⟨Z2230,(R Z7414 u77 77),Z2230,Z2230⟩,Z3397⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨(R u96 Z1557 96),(R Z7043 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R Z7526 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3733⟩,⟨⟨Z941,Z6002,Z941,Z941⟩,⟨Z1818,(R (R Z7198 u74 74) u77 77),Z1818,Z1818⟩,⟨(R u113 Z2724 113),Z7753,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4452⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4896,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1180,Z6458,Z1180,Z1180⟩,⟨(R u112 Z2058 112),Z7313,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u127 Z3146 127)⟩,⟨⟨Z354,Z5141,Z354,Z354⟩,⟨Z1403,(R Z6896 u118 118),Z1403,Z1403⟩,⟨(R u112 Z2273 112),(R Z7445 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3500⟩,⟨⟨Z676,Z5332,Z676,Z676⟩,⟨(R u96 Z1603 96),(R Z7075 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R Z7573 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3824⟩,⟨⟨Z991,Z6090,Z991,Z991⟩,⟨Z1871,(R Z7217 u74 74),Z1871,Z1871⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R Z7823 u118 118),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,Z4751⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4937,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,(R Z6686 u118 118),Z1199,Z1199⟩,⟨(R (R Z2135 u73 73) u121 121),Z7354,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5203,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1450 96),(R Z6934 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,(R (R Z7469 u77 77) u118 118),Z2313,Z2313⟩,Z3578⟩,⟨⟨Z746,Z5534,Z746,Z746⟩,⟨(R u96 Z1652 96),(R Z7132 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2516 113),(R Z7613 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3864⟩,⟨⟨Z1029,(R Z6178 u74 74),Z1029,Z1029⟩,⟨Z1924,(R Z7248 u74 74),Z1924,Z1924⟩,Z2840,Z4773⟩⟩,⟨⟨⟨Z285,Z5057,Z285,Z285⟩,⟨(R u96 Z1245 96),(R Z6754 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2186 u74 74),(R Z7389 u118 118),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3335⟩,⟨⟨Z531,Z5237,Z531,Z531⟩,⟨(R u89 Z1505 89),Z6972,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2346 u77 77),Z7494,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3642⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5745,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,(R Z7176 u74 74),Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z7670,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4124⟩,⟨⟨(R Z1090 u81 81),Z6262,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1973 u118 118),(R (R Z7267 u74 74) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2994 u114 114) u121 121),Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z6294 u77 77),Z1101,Z1101⟩,⟨Z1989,(R Z7274 u74 74),Z1989,Z1989⟩,(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,⟨⟨Z294,Z5062,Z294,Z294⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6760 u74 74),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2205,(R Z7399 u77 77),Z2205,Z2205⟩,Z3357⟩,⟨⟨(R Z560 u73 73),Z5256,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1522 32),(R Z7011 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),Z7502,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3651⟩,⟨⟨(R u50 Z896 50),Z5954,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1796,(R (R Z7183 u74 74) u118 118),Z1796,Z1796⟩,⟨(R u116 Z2672 116),(R Z7736 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z6370,Z1148,Z1148⟩,⟨Z2022,(R Z7297 u77 77),Z2022,Z2022⟩,(R u116 Z3087 116)⟩,⟨⟨Z333,Z5103,Z333,Z333⟩,⟨Z1385,Z6841,Z1385,Z1385⟩,⟨Z2237,(R Z7421 u77 77),Z2237,Z2237⟩,Z3437⟩,⟨⟨(R Z617 u74 74),Z5288,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1572,(R Z7049 u74 74),Z1572,Z1572⟩,⟨(R u48 Z2405 48),Z7536,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3759⟩,⟨⟨Z967,Z6038,Z967,Z967⟩,⟨(R u116 Z1847 116),(R Z7203 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u50 Z2746 50),(R Z7777 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z4733⟩⟩,⟨⟨⟨Z180,Z4911,Z180,Z180⟩,⟨Z1188,Z6534,Z1188,Z1188⟩,⟨(R u112 Z2070 112),Z7319,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3163⟩,⟨⟨Z380,Z5146,Z380,Z380⟩,⟨(R u32 Z1418 32),(R Z6908 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),(R Z7451 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3508⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5368,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z7085,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2474 112),Z7593,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3831⟩,⟨⟨Z1016,Z6114,Z1016,Z1016⟩,⟨Z1899,(R Z7223 u74 74),Z1899,Z1899⟩,⟨(R u127 Z2821 127),Z7831,(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4757⟩⟩,⟨⟨⟨Z261,Z4960,Z261,Z261⟩,⟨(R u32 Z1215 32),Z6724,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2156,Z7360,Z2156,Z2156⟩,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R u9 Z460 9),Z5218,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1458 96),(R Z6942 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,(R (R Z7480 u77 77) u118 118),Z2326,Z2326⟩,Z3602⟩,⟨⟨(R Z771 u77 77),Z5579,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7149,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7626 u118 118),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3872⟩,⟨⟨Z1044,(R Z6202 u74 74),Z1044,Z1044⟩,⟨Z1934,(R Z7254 u74 74),Z1934,Z1934⟩,(R u116 Z2885 116),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,(R Z6314 u77 77),Z1122,Z1122⟩,⟨Z2004,(R (R Z7283 u74 74) u118 118),Z2004,Z2004⟩,Z3035⟩,⟨⟨Z298,Z5066,Z298,Z298⟩,⟨Z1307,(R Z6779 u77 77),Z1307,Z1307⟩,⟨Z2218,(R Z7404 u77 77),Z2218,Z2218⟩,Z3380⟩,⟨⟨Z565,Z5261,Z565,Z565⟩,⟨(R u32 Z1535 32),(R Z7027 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R Z7507 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3668⟩,⟨⟨Z923,(R Z5970 u77 77),Z923,Z923⟩,⟨Z1810,(R (R Z7188 u74 74) u77 77),Z1810,Z1810⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7741,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4870,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,Z6414,Z1162,Z1162⟩,⟨Z2026,(R Z7303 u77 77),Z2026,Z2026⟩,Z3105⟩,⟨⟨Z347,Z5109,Z347,Z347⟩,⟨Z1395,Z6865,Z1395,Z1395⟩,⟨Z2241,(R Z7427 u77 77),Z2241,Z2241⟩,Z3455⟩,⟨⟨(R u9 Z624 9),Z5304,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1577 32),Z7058,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R Z7547 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3763⟩,⟨⟨(R Z983 u81 81),Z6054,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u116 Z1852 116),(R Z7208 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2750,(R Z7788 u118 118),Z2750,Z2750⟩,Z4737⟩⟩,⟨⟨⟨Z190,Z4926,Z190,Z190⟩,⟨Z1192,Z6570,Z1192,Z1192⟩,⟨(R u112 Z2076 112),Z7331,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3182⟩,⟨⟨Z391,Z5178,Z391,Z391⟩,⟨(R u32 Z1430 32),(R Z6914 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z7457 u77 77),Z2295,Z2295⟩,Z3517⟩,⟨⟨Z724,Z5424,Z724,Z724⟩,⟨(R u96 Z1643 96),Z7092,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R Z7600 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3856⟩,⟨⟨Z1021,Z6134,Z1021,Z1021⟩,⟨Z1911,(R Z7229 u74 74),Z1911,Z1911⟩,(R u127 Z2828 127),Z4761⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4992,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1232 96),Z6738,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2167,Z7368,Z2167,Z2167⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z475,Z5225,Z475,Z475⟩,⟨Z1482,Z6952,Z1482,Z1482⟩,⟨Z2333,(R Z7484 u77 77),Z2333,Z2333⟩,Z3616⟩,⟨⟨Z775,Z5658,Z775,Z775⟩,⟨(R (R Z1734 u2 2) u33 33),Z7157,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7647 u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3878⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6226 u74 74),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1955,(R Z7258 u74 74),Z1955,Z1955⟩,Z2959,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4851,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,(R Z6334 u77 77),Z1133,Z1133⟩,⟨Z2010,(R Z7287 u74 74),Z2010,Z2010⟩,Z3045⟩,⟨⟨Z309,Z5070,Z309,Z309⟩,⟨(R u89 Z1340 89),(R Z6786 u77 77),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2227,(R Z7409 u77 77),Z2227,Z2227⟩,Z3392⟩,⟨⟨Z588,Z5265,Z588,Z588⟩,⟨(R u96 Z1548 96),(R Z7039 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),Z7522,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3716⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5990,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1814,(R (R Z7193 u74 74) u77 77),Z1814,Z1814⟩,⟨(R u113 Z2718 113),(R Z7749 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4296⟩⟩,⟨⟨⟨Z159,Z4878,Z159,Z159⟩,⟨Z1175,Z6434,Z1175,Z1175⟩,⟨(R u48 Z2039 48),Z7310,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3134 127)⟩,⟨⟨Z351,Z5128,Z351,Z351⟩,⟨(R u89 Z1400 89),Z6887,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2260 48),(R Z7432 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3488⟩,⟨⟨(R u9 Z631 9),Z5313,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1600 96),(R Z7069 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7563,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3820⟩,⟨⟨(R Z988 u81 81),Z6074,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u116 Z1860 116),(R Z7213 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2787,Z7800,Z2787,Z2787⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4932,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z6614,Z1196,Z1196⟩,⟨(R Z2130 u121 121),Z7339,(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z404,Z5193,Z404,Z404⟩,⟨(R u96 Z1444 96),Z6929,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,(R Z7461 u77 77),Z2310,Z2310⟩,Z3524⟩,⟨⟨Z738,Z5464,Z738,Z738⟩,⟨(R u96 Z1648 96),Z7104,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7608,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3861⟩,⟨⟨(R u116 Z1025 116),Z6154,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1920,(R Z7234 u74 74),Z1920,Z1920⟩,Z2832,Z4768⟩⟩,⟨⟨⟨Z276,Z5015,Z276,Z276⟩,⟨(R u96 Z1241 96),(R (R Z6749 u74 74) u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2179,(R Z7378 u118 118),Z2179,Z2179⟩,Z3322⟩,⟨⟨Z518,Z5231,Z518,Z518⟩,⟨(R u89 Z1497 89),Z6962,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2343 u77 77),Z7491,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5738,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1761 u114 114),(R (R Z7173 u74 74) u77 77),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2613 113),(R Z7662 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4008⟩,⟨⟨Z1077,Z6246,Z1077,Z1077⟩,⟨Z1968,(R Z7263 u74 74),Z1968,Z1968⟩,Z2988,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4857,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u118 118),Z6350,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2018,(R Z7291 u74 74),Z2018,Z2018⟩,(R Z3077 u52 52)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5078,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1359 u74 74),Z6798,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2231,(R Z7416 u77 77),Z2231,Z2231⟩,Z3399⟩,⟨⟨Z600,Z5272,Z600,Z600⟩,⟨(R u96 Z1558 96),(R Z7044 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),Z7527,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3739⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6014,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1822,(R (R Z7199 u74 74) u77 77),Z1822,Z1822⟩,⟨(R u113 Z2725 113),(R Z7759 u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4484⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4904,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1181,Z6462,Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z7315 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u127 Z3147 127)⟩,⟨⟨Z372,Z5142,Z372,Z372⟩,⟨Z1404,(R (R Z6902 u74 74) u77 77),Z1404,Z1404⟩,⟨(R u112 Z2274 112),(R Z7446 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3501⟩,⟨⟨Z692,Z5333,Z692,Z692⟩,⟨(R u96 Z1604 96),(R (R Z7077 u77 77) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7588,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3825⟩,⟨⟨Z992,Z6094,Z992,Z992⟩,⟨Z1873,(R Z7218 u74 74),Z1873,Z1873⟩,⟨(R u127 Z2815 127),(R Z7824 u118 118),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z4752⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4938,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,Z6690,Z1200,Z1200⟩,⟨Z2136,Z7355,Z2136,Z2136⟩,(R u127 Z3248 127)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5208,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1451 96),(R Z6936 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,(R Z7470 u77 77),Z2314,Z2314⟩,Z3589⟩,⟨⟨Z747,Z5537,Z747,Z747⟩,⟨(R u96 Z1653 96),Z7134,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z7614,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,Z3866⟩,⟨⟨(R u116 Z1030 116),(R Z6182 u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1927,(R Z7249 u74 74),Z1927,Z1927⟩,(R Z2865 u52 52),Z4774⟩⟩,⟨⟨⟨Z286,Z5058,Z286,Z286⟩,⟨(R u96 Z1247 96),(R Z6755 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2187 u74 74),Z7392,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3337⟩,⟨⟨Z548,Z5242,Z548,Z548⟩,⟨Z1507,Z6975,Z1507,Z1507⟩,⟨(R Z2347 u77 77),(R Z7496 u118 118),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5883,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7178 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2617 113),(R Z7679 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4164⟩,⟨⟨(R Z1091 u81 81),Z6266,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1974 u118 118),(R Z7268 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z2996 u114 114) u121 121),Z4811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27352 ok27352)
