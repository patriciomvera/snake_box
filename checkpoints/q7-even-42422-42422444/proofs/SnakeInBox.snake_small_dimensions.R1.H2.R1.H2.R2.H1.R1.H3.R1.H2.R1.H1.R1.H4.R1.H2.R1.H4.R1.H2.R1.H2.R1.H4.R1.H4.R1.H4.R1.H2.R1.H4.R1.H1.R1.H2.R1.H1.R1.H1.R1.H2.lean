import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29495 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3342703) (lf 137452510462026) (lf 2113540)) (node (lf 12684992683) (lf 7822176178857304195102) (lf 12684992683) (lf 12684992683)) (node (lf 61028197523471) (lf 141303619682324) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 765690009897746446) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1215997190170869775) (lf 7895990169053459496976) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 93091568025198314593337364) (lf 9371900844932887904296) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184283858) (lf 11408850977) (lf 134155184283858) (lf 134155184283858)) (node (lf 1702429936633724986) (lf 13556596756) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1270064576834289691) (lf 6641602569237720039448) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001394393259) (lf 9150512902146787754038) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003676356811) (lf 141301337997394) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 6272631660065350516762) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 6862900449926877265948) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105535) (lf 725164211529007112) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 945832893064839180) (lf 1827025) (lf 1827025)) (node (lf 3326259) (lf 891803990382493734) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1630375) (lf 3449251) (lf 9003083073541012045894) (lf 1630375)) (node (lf 61026049810447) (lf 7896026205547059920926) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781587041621250719886) (lf 1157555956185153558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974481) (lf 8781541969884674048014) (lf 1974481) (lf 1974481))) (node (node (lf 44531361882121) (lf 9298086833846011674640) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680295) (lf 9150404811357684154414) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748119) (lf 409633) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619420) (lf 134148338384916) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51131384569883) (lf 9371729699350954491928) (lf 51131384569883) (lf 51131384569883)) (node (lf 8389107771) (lf 8043681238323460374586) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 765686706262409224) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 10335731738) (lf 3178773) (lf 3178773))) (node (node (lf 15503581351) (lf 9297915703657241051164) (lf 15503581351) (lf 15503581351)) (node (lf 179226167328839) (lf 725157614727577612) (lf 179226167328839) (lf 179226167328839)) (node (lf 16242262246) (lf 111060070252556) (lf 16242262246) (lf 16242262246)) (node (lf 3260743) (lf 93466407616554) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490069641) (lf 3359103) (lf 13490069641) (lf 13490069641)) (node (lf 8781505959783715618958) (lf 9298140884738121613342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448521) (lf 1157562553523453978) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 945838390622994452) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981059645553156100) (lf 8855139800492854706200) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825655849) (lf 9298086850338686091310) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 14094180434) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 91269531746326) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 52231030431771) (lf 7379535382582227583000) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091037) (lf 9371873843126332932172) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 738665113598590984) (lf 16980353181) (lf 16980353181)) (node (lf 3293467) (lf 765702104525652004) (lf 3293467) (lf 3293467))) (node (node (lf 11879653541) (lf 8855256896282189807644) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360290627659) (lf 1125988426924900364) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174882985) (lf 1125977980355641358) (lf 16174882985) (lf 16174882985)) (node (lf 3227987) (lf 945849388155682858) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9887797121270329483268) (lf 7600761199080276983824) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879653521) (lf 9371765736944066543656) (lf 11879653521) (lf 11879653521)) (node (lf 133055538430163) (lf 11141390374) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684415537855774774) (lf 1125990074983677972) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210772) (lf 9371657641756916432920) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 8043618184630142189620) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 1157540566243360838) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105593) (lf 134150485868566) (lf 2105593) (lf 2105593))) (node (node (lf 270365) (lf 9150512885654113337368) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 9150666042126304673878) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 7453376393276635529224) (lf 14967038159) (lf 14967038159)) (node (lf 3424553) (lf 137449960325156) (lf 3424553) (lf 3424553))) (node (node (lf 128654538801323) (lf 7896161312436369653788) (lf 128654538801323) (lf 128654538801323)) (node (lf 114912724082829) (lf 1157536164438687758) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 738668407570071566) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 111058593857586) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1409392645) (lf 3457393) (lf 137453047332946) (lf 1409392645)) (node (lf 11879686285) (lf 9297915704756752678942) (lf 11879686285) (lf 11879686285)) (node (lf 131405666967755) (lf 1157516373765963798) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 945833992576712718) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11745239183) (lf 7527091316375616405520) (lf 11745239183) (lf 11745239183)) (node (lf 103366442524836) (lf 9298239969427482083368) (lf 103366442524836) (lf 103366442524836)) (node (lf 48934106587159) (lf 891806195512819754) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067229371) (lf 966676) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 120409073901723) (lf 6641611576436974796824) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 9371900852629469298742) (lf 138001528610971) (lf 138001528610971)) (node (lf 120410684874907) (lf 1157562559160598638) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 747682208457998362) (lf 3211529) (lf 3211529))) (node (node (lf 12081004709) (lf 7895918118056491204636) (lf 12081004709) (lf 12081004709)) (node (lf 2105533) (lf 10805641224) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 82472767504396) (lf 1810641) (lf 1810641)) (node (lf 3359035) (lf 130853024677926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541129293829) (lf 3219847) (lf 9224471024023693590598) (lf 22541129293829)) (node (lf 131403519221931) (lf 8855274911780210950174) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 1157562553255018518) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 909805197973864462) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 9298122862643030704144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307581975) (lf 7896044228741662457902) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 108862456250418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025498824769596) (lf 7748326147769501958166) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736280084) (lf 7896017195049270280216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 74774709698568) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927))) (node (node (lf 22542605918217) (lf 8043555121041219354652) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 1157507577001721868) (lf 15503794375) (lf 15503794375)) (node (lf 1892551) (lf 9396207628) (lf 1892551) (lf 1892551)) (node (lf 3490121) (lf 130853293113386) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703087) (lf 9372080983420424912926) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 891802896977936420) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 738675003700232212) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 47832447000599) (lf 6641539518842936737816) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 9150548926545760272430) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 17248927854) (lf 16711885015) (lf 16711885015)) (node (lf 140204578693311) (lf 93468555034646) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 86441664369572614550798350) (lf 7600959361861928157208) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 9002776794681489833992) (lf 8523604059) (lf 8523604059)) (node (lf 3473693) (lf 909817289648783396) (lf 3473693) (lf 3473693))) (node (node (lf 12416524425) (lf 7822257242551085383708) (lf 12416524425) (lf 12416524425)) (node (lf 120410416455883) (lf 1157509776159227918) (lf 120410416455883) (lf 120410416455883)) (node (lf 131956832010408) (lf 9224047654872394416142) (lf 131956832010408) (lf 131956832010408)) (node (lf 3375445) (lf 13288128562) (lf 3375445) (lf 3375445)))) (node (node (node (lf 112711552966797) (lf 9297861653864642740240) (lf 112711552966797) (lf 112711552966797)) (node (lf 168228903354419) (lf 7896107275837910876200) (lf 168228903354419) (lf 168228903354419)) (node (lf 51132995624981) (lf 1157533967026012198) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710125068344) (lf 1098969576328445972) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 972865490711134344) (lf 6862945483724127797272) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 33539064487979) (lf 9372080995515052818484) (lf 33539064487979) (lf 33539064487979)) (node (lf 50033349713947) (lf 108862456643654) (lf 50033349713947) (lf 50033349713947)) (node (lf 3219847) (lf 7748524306153106620438) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 8043744270026546003992) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9372026973210245202010) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 9002956938666584981512) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 7748542328248197529636) (lf 3244331) (lf 3244331))) (node (node (lf 26941055131661) (lf 8855401011470265925660) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832738445) (lf 1157559254183215118) (lf 14832738445) (lf 14832738445)) (node (lf 16980222125) (lf 7748371179367729233934) (lf 16980222125) (lf 16980222125)) (node (lf 3490145) (lf 1099009158747635762) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1237129) (lf 3211639) (lf 16375529588) (lf 1237129)) (node (lf 12684992653) (lf 6715398556030482104350) (lf 12684992653) (lf 12684992653)) (node (lf 113813078204559) (lf 141297310908438) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 108861181181966) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13892837519) (lf 8043618164838932889616) (lf 13892837519) (lf 13892837519)) (node (lf 134153036538020) (lf 9371765739143089799212) (lf 134153036538020) (lf 134153036538020)) (node (lf 47834326425623) (lf 1157536166317735978) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578660539) (lf 1098987168514752532) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119859250954395) (lf 7527055291976643887128) (lf 119859250954395) (lf 119859250954395)) (node (lf 1126004373065261210) (lf 9371909859828724056118) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8191345281055680184474) (lf 76974940848136) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211535) (lf 945840589646479386) (lf 3211535) (lf 3211535))) (node (node (lf 161631296618535) (lf 9297870667660967264284) (lf 161631296618535) (lf 161631296618535)) (node (lf 1450145) (lf 945830694041690120) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 84671790792716) (lf 2105561) (lf 2105561)) (node (lf 3408193) (lf 8781541983078813581350) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666230281) (lf 3342715) (lf 1098989367672602698) (lf 22541666230281)) (node (lf 131404458746027) (lf 8855337962174994251806) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436465169) (lf 1157518573057687578) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 9224443971639603740686) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252833928) (lf 5829873772398985314328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855785096552431766) (lf 9297996778346138517550) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401685) (lf 141303216980018) (lf 5973401685) (lf 5973401685)) (node (lf 16980549821) (lf 738672805616582678) (lf 16980549821) (lf 16980549821))) (node (node (lf 121506572230797) (lf 7600878297068635340824) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107373) (lf 9371927876426256826426) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 82472499068936) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 9002758795676143108132) (lf 3408153) (lf 3408153))) (node (node (lf 10920724719606218129416) (lf 8855220867485170778140) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1477229061658452038) (lf 765700456734605324) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15503777959) (lf 891789699952721932) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 7453376411968333201450) (lf 3260747) (lf 3260747)))) (node (node (node (lf 42332338626565) (lf 6420151563962208682000) (lf 42332338626565) (lf 42332338626565)) (node (lf 7583703081) (lf 9297942731852075089960) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 1157559255659610148) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 90163309215764) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1252047979033067543) (lf 7526983234382605828120) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 9371927869829187059758) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 17248977012) (lf 14564368537) (lf 14564368537)) (node (lf 1153061708313116862) (lf 10066739222) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 122608365592731) (lf 8855337958876459368472) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 9371909873022863589454) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 945830694041829384) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 90167872733220) (lf 3490079) (lf 3490079))) (node (node (lf 1342104577880981547) (lf 9297996768450533867548) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128657491869899) (lf 1157518572252381198) (lf 128657491869899) (lf 128657491869899)) (node (lf 2056427) (lf 84671925010446) (lf 2056427) (lf 2056427)) (node (lf 3490133) (lf 16375513138) (lf 3490133) (lf 3490133)))) (node (node (node (lf 918828892453732493) (lf 7526983229984559317008) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339638579221) (lf 7822347321140702724136) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879316) (lf 1071947981584711718) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 1071950177184858132) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 7822176175558769311768) (lf 1269787) (lf 1269787)) (node (lf 67624193450027) (lf 8855274924974350483510) (lf 67624193450027) (lf 67624193450027)) (node (lf 104576584825608357357895706) (lf 1157555959674814538) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 9002920917566147346454) (lf 3285391) (lf 3285391))) (node (node (lf 3020234789) (lf 9298239960631389061144) (lf 3020234789) (lf 3020234789)) (node (lf 1056825) (lf 9372081032898448162936) (lf 1056825) (lf 1056825)) (node (lf 778273) (lf 6272532573176966791180) (lf 778273) (lf 778273)) (node (lf 3391789) (lf 9002956954059747770404) (lf 3391789) (lf 3391789))) (node (node (lf 90671650296583557193433100) (lf 9371927859933582409756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523139599) (lf 88521021014036) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554170245292) (lf 9224110705267177717774) (lf 138554170245292) (lf 138554170245292)) (node (lf 3424613) (lf 130855172161606) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1368207) (lf 3342711) (lf 9002920943954426413126) (lf 1368207)) (node (lf 61026184060967) (lf 6862999530218191224862) (lf 61026184060967) (lf 61026184060967)) (node (lf 131406606491847) (lf 909815645481811990) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577380161132323012656) (lf 134149948997646) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1187857) (lf 9298059812248247402512) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 7379517380278345973806) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 1157559256062263338) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034554964132026) (lf 111058593857556) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025429) (lf 8043564126041450856472) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548349) (lf 9372026953419035902006) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 6051171642093026263048) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 111061009776666) (lf 3440913) (lf 3440913))) (node (node (lf 11745435815) (lf 7379454319987958022172) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1157555955245629448) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 93467883945996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522881) (lf 909820588183666730) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061028098951421956) (lf 3441021) (lf 1098993765719113810) (lf 9740061028098951421956)) (node (lf 7010555477762724118670) (lf 9371873817837565493278) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965257) (lf 1157555956453589018) (lf 7583965257) (lf 7583965257)) (node (lf 8389566517) (lf 82466727706644) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 7379400274593406222360) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552431766) (lf 9371864819434403758126) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973385289) (lf 141304022384690) (lf 5973385289) (lf 5973385289)) (node (lf 69827243728991) (lf 7748371183765775745046) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1302559) (lf 8855256894083166552088) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 9298113886230101524552) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 6272631650169745866760) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 7453250307880231714852) (lf 3522841) (lf 3522841))) (node (node (lf 11879653543) (lf 7527091322972686172188) (lf 11879653543) (lf 11879653543)) (node (lf 14564270217) (lf 17248124940) (lf 14564270217) (lf 14564270217)) (node (lf 16711999657) (lf 891790796242714638) (lf 16711999657) (lf 16711999657)) (node (lf 3457357) (lf 9002920928561263624234) (lf 3457357) (lf 3457357)))) (node (node (node (lf 24740957888517) (lf 7895891089861657165840) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702673) (lf 7822239234749645635624) (lf 11879702673) (lf 11879702673)) (node (lf 133605092925651) (lf 765703206922960934) (lf 133605092925651) (lf 133605092925651)) (node (lf 69826975031351) (lf 945846087204503572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429708439) (lf 8043492068447412797464) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 9372062977818008420398) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 17249026170) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 108861718052886) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 7822347312344609701912) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 9372081009808703979598) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 130851011411976) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 115459727441956) (lf 3227943) (lf 3227943))) (node (node (lf 163831125229611) (lf 8043699236229295472668) (lf 163831125229611) (lf 163831125229611)) (node (lf 12249052440094493458444) (lf 17248141326) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943819) (lf 9002704740385986658318) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 1071965570347876402) (lf 3539287) (lf 3539287)))) (node (node (node (lf 25840603766799) (lf 7600815242275805528080) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 9371873823335123632168) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716114) (lf 141298385207334) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 108856349179924) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50031738740763) (lf 9150341748868272947224) (lf 50031738740763) (lf 50031738740763)) (node (lf 67623924883483) (lf 9371864823832450269238) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733373595) (lf 1157562556744679498) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 1071939182606008342) (lf 3350935) (lf 3350935))) (node (node (lf 3557138469) (lf 6198817663272125448220) (lf 3557138469) (lf 3557138469)) (node (lf 1564861) (lf 1157503178686709768) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 8781289767206029213708) (lf 663585) (lf 663585)) (node (lf 3195187) (lf 1098968476951674916) (lf 3195187) (lf 3195187))) (node (node (lf 11879686315) (lf 6420223629252828135454) (lf 11879686315) (lf 11879686315)) (node (lf 43435743043599) (lf 1318932) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 8781397854696597929998) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211631) (lf 115462277578826) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 872488965) (lf 3375473) (lf 130855977467986) (lf 872488965)) (node (lf 11611234445) (lf 7895963155152276619294) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929465358) (lf 17247944724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 9529868302) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1216014782356914191) (lf 8855220860888101011472) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 93091568025198314593222676) (lf 8855401018067335692328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184308437) (lf 11409825834) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204713140467) (lf 14093533204) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 102815008792731) (lf 7379472332187444281368) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 9298086854736732602422) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245001371) (lf 1157562557281550418) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 90170288537626) (lf 3547567) (lf 3547567))) (node (node (lf 98967590600869) (lf 7526983236581629083676) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548473) (lf 747686057956655112) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 76973732954124) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 108862791794726) (lf 3391797) (lf 3391797)))) (node (node (node (lf 891803995751956616) (lf 3473785) (lf 1071965570885075014) (lf 891803995751956616)) (node (lf 61026049777679) (lf 7527109338470707314718) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 1157559254720086038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974449) (lf 9002902898769591320590) (lf 1974449) (lf 1974449))) (node (node (lf 82208726765350394861289480) (lf 9371873810140984098832) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 9297978763947629002798) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 1318962) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020102025499227619388) (lf 1126034055449444372) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51129237020685) (lf 6715425574329711493144) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074925) (lf 8043699252721969889338) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 9126969352) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 137449289236506) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981531660455) (lf 9371702679952213475356) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211393167559) (lf 88520081440780) (lf 118211393167559) (lf 118211393167559)) (node (lf 958501) (lf 115458116829196) (lf 958501) (lf 958501)) (node (lf 3293511) (lf 108863060230186) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342651529) (lf 3383707) (lf 11342651529) (lf 11342651529)) (node (lf 8781505959233624260750) (lf 9371927861033094037534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 141298250432548) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 1098960780235292692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237015) (lf 6198817661073102192664) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 9371873826633658515502) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 17248698450) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711701987074490430) (lf 7453232285785140805654) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 34636696838159) (lf 7600896311467144855576) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 9371927886321861476428) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6272640657369000624136) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 9224137738959569895460) (lf 3375389) (lf 3375389))) (node (node (lf 101716168319113) (lf 9297978754052024352796) (lf 101716168319113) (lf 101716168319113)) (node (lf 181424653697099) (lf 141296773791758) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711753897) (lf 5682272792713718054926) (lf 16711753897) (lf 16711753897)) (node (lf 3277139) (lf 1071950177722286122) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9887797121271134789636) (lf 7822122127965194256400) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174686353) (lf 8043618178033072422952) (lf 16174686353) (lf 16174686353)) (node (lf 133055538446547) (lf 11141128230) (lf 133055538446547) (lf 133055538446547)) (node (lf 2039929) (lf 765703198936973332) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210760) (lf 6420223625954293252120) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622825) (lf 9371783757939645825076) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 1071965573770756166) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105585) (lf 10067296278) (lf 2105585) (lf 2105585))) (node (node (lf 270361) (lf 9298086838244058185752) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 9298239994716249522262) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 9002902895471056437256) (lf 17114587351) (lf 17114587351)) (node (lf 3457321) (lf 7748524313849688014884) (lf 3457321) (lf 3457321))) (node (node (lf 128655344107691) (lf 8043735265026314502172) (lf 128655344107691) (lf 128655344107691)) (node (lf 14832738507) (lf 1157540562485264398) (lf 14832738507) (lf 14832738507)) (node (lf 16980517069) (lf 90169483231246) (lf 16980517069) (lf 16980517069)) (node (lf 3408225) (lf 1071972167417741362) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 2483134469) (lf 3482023) (lf 134156391448686) (lf 2483134469)) (node (lf 103915460010125) (lf 6862963501421172195358) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 765700457405693974) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 1071934784022134798) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892722831) (lf 7896026197850478526480) (lf 13892722831) (lf 13892722831)) (node (lf 1098981675520925860) (lf 9372026945722454507560) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470535) (lf 891806193365336106) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067032763) (lf 16778215444) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 102265185861787) (lf 6715398552731947221016) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001260044443) (lf 8855401025763917086774) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855771) (lf 141303619698804) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 765696602404110362) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 8043492070646436053020) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 891801246032773128) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 7305586270103599759372) (lf 2105565) (lf 2105565)) (node (lf 3506491) (lf 134151559610406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133315338245) (lf 3244411) (lf 1126008766682021958) (lf 40133315338245)) (node (lf 131403519221927) (lf 9150422816960100646942) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465229) (lf 1157515274522755098) (lf 5436465229) (lf 5436465229)) (node (lf 137455330025682) (lf 9002956941965119864846) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 79724190736521) (lf 9298239956233342550032) (lf 79724190736521) (lf 79724190736521)) (node (lf 65425170161687) (lf 8043618181331607306286) (lf 65425170161687) (lf 65425170161687)) (node (lf 999917878962176150) (lf 141300532297778) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16980599029) (lf 693636813906198550) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127663781805736280076) (lf 6863008534118911098904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 8855419042361449857082) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1125974681820758024) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 7453232293481722200100) (lf 3277079) (lf 3277079))) (node (node (lf 26940786663433) (lf 9297933718055750565916) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430101703) (lf 738678858970333196) (lf 14430101703) (lf 14430101703)) (node (lf 1892519) (lf 137448349712396) (lf 1892519) (lf 1892519)) (node (lf 3539273) (lf 134151828045866) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900812294652559497) (lf 3506559) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288702993) (lf 6715398561528040243240) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 1157536165915082788) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 10334978068) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 47832447049751) (lf 6715326495137909162008) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 9298122879135705120814) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 16375513121) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118554334) (lf 7305676347593705472022) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 86441664369572614550765582) (lf 7822320290746845429784) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 8855392031758801862734) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 765686711362863112) (lf 6376087583) (lf 6376087583)) (node (lf 3490077) (lf 945846087204618276) (lf 3490077) (lf 3490077))) (node (node (lf 6789194545579406164104) (lf 8043618171436002656284) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860593524939) (lf 747686058359308302) (lf 119860593524939) (lf 119860593524939)) (node (lf 136354878521512) (lf 6125012664882062114830) (lf 136354878521512) (lf 136354878521512)) (node (lf 3391829) (lf 13556596786) (lf 3391829) (lf 3391829)))) (node (node (node (lf 94568470151309) (lf 6198817656675055681552) (lf 94568470151309) (lf 94568470151309)) (node (lf 168229171789875) (lf 8855337967672552390696) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158293) (lf 909818394999078950) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114393) (lf 91267384262676) (lf 16712114393) (lf 16712114393))) (node (node (lf 972878685320454294) (lf 7379454317788934766616) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 67624059232307) (lf 7600896327959819272246) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626072694811) (lf 141300532691014) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227907) (lf 8781541974282720559126) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 8855401009271242670104) (lf 1319065) (lf 1319065)) (node (lf 516129) (lf 9298276037806919712880) (lf 516129) (lf 516129)) (node (lf 17114587295) (lf 1098953083788886024) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 9002920925262728740900) (lf 3260715) (lf 3260715))) (node (node (lf 33538124898341) (lf 8855419025868775440412) (lf 33538124898341) (lf 33538124898341)) (node (lf 990906280989769868) (lf 88520216461326) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138554573144268) (lf 8781388847497343172622) (lf 138554573144268) (lf 138554573144268)) (node (lf 3514795) (lf 130849803452466) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1368201) (lf 3252619) (lf 137455329034356) (lf 1368201)) (node (lf 6936768500368374268044) (lf 7379481342685233922078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491851) (lf 10805755926) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 111060204470286) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13892968591) (lf 7822320286348798918672) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675520925860) (lf 8043618180232095678508) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426781003799) (lf 945849391041364010) (lf 65426781003799) (lf 65426781003799)) (node (lf 138005018534075) (lf 1126008766681628692) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119859250970779) (lf 7600842268271616311320) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227824150619963546) (lf 9298140897932261146678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 7305541231908302716936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 1098962979258777626) (lf 3244303) (lf 3244303))) (node (node (lf 161631833489447) (lf 9371657643955939688476) (lf 161631833489447) (lf 161631833489447)) (node (lf 2105521) (lf 945844441561317384) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 6125057699778824273932) (lf 1777825) (lf 1777825)) (node (lf 3440961) (lf 1098969576463302694) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 9224471026222716846154) (lf 40133852274697)) (node (lf 131403384971407) (lf 9298059819944828796958) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 141297579343898) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 1098956382323769358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944596496389) (lf 6198808653873847435288) (lf 15944596496389) (lf 15944596496389)) (node (lf 104465954168998) (lf 9371783754641110941742) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973401673) (lf 141303619682354) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 90170020102166) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224602) (lf 7822239225953552613400) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12685107357) (lf 9372026955618059157562) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 6051225685288554807304) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 747687706016137252) (lf 3424537) (lf 3424537))) (node (node (lf 97318121824421) (lf 9297942725255005323292) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095304) (lf 9395511308) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081639) (lf 738668406630416398) (lf 16712081639) (lf 16712081639)) (node (lf 3293515) (lf 8781541985277836836906) (lf 3293515) (lf 3293515)))) (node (node (node (lf 24740957921293) (lf 6715299469142098378768) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 9371729708147047514152) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 141298250989604) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 11006148628) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047979033116695) (lf 7600770210677578252312) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 9298239972726016966702) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 1319030) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 891795194289471510) (lf 2105473) (lf 2105473))) (node (node (lf 7010483411371519295630) (lf 9150485864056349065240) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 9298239990318203011150) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 108860778528776) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 1125990074983792676) (lf 3522847) (lf 3522847))) (node (node (lf 1342104577880981547) (lf 9371783744745506291740) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 88520215904270) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 7305604285601620901902) (lf 1925323) (lf 1925323)) (node (lf 3539285) (lf 966706) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112161730035853) (lf 7895918111459421437968) (lf 112161730035853) (lf 112161730035853)) (node (lf 33538661834789) (lf 7896134297435675148328) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230484) (lf 1157555957258895398) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827377979483) (lf 1098971775351734292) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673631771) (lf 7895963151853741735960) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 9297996782744185028662) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 1157559258209747018) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293443) (lf 909809596020375574) (lf 3293443) (lf 3293443))) (node (node (lf 29139809902597) (lf 9372026936926361485336) (lf 29139809902597) (lf 29139809902597)) (node (lf 401441) (lf 725156514947497992) (lf 401441) (lf 401441)) (node (lf 761937) (lf 78074720927756) (lf 761937) (lf 761937)) (node (lf 3457325) (lf 945846089620799524) (lf 3457325) (lf 3457325))) (node (node (lf 11068316686594672508940) (lf 9298239962830412316700) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 44535523106831) (lf 141297579147284) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554572898476) (lf 91268994875406) (lf 138554572898476) (lf 138554572898476)) (node (lf 3457381) (lf 134153707094086) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1630351) (lf 3375481) (lf 909835984299442246) (lf 1630351)) (node (lf 34637770743847) (lf 7896017198347805163550) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532684431) (lf 1157536164975558678) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200477232) (lf 9530425358) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 9346855575561) (lf 9371864802941729341456) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508531) (lf 7600878309163263246382) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151126) (lf 93469293854762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 1071972167417741332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069845) (lf 8855220865286147522584) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124085) (lf 9298276005921082507318) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 78074452492296) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 115459056353306) (lf 3457297) (lf 3457297))) (node (node (lf 12282306727) (lf 7600815248872875294748) (lf 12282306727) (lf 12282306727)) (node (lf 47834058006599) (lf 1157559253780561928) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 9395650572) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 945849385739501610) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277828) (lf 3473789) (lf 1099009158881902702) (lf 9740205143287027277828)) (node (lf 8781505959783715651750) (lf 8855392005370522796062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436416017) (lf 1157559254988521498) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 10066509844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004465157) (lf 7600761203478323494936) (lf 29139004465157) (lf 29139004465157)) (node (lf 104465886920854) (lf 7896134300734210031662) (lf 104465886920854) (lf 104465886920854)) (node (lf 8120901717) (lf 13288874054) (lf 8120901717) (lf 8120901717)) (node (lf 69827243728959) (lf 8781388851895389683734) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 17044242358287) (lf 9150404799263056248856) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 9298239987019668127816) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 90169080578056) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7748398213060121411620) (lf 3195163) (lf 3195163))) (node (node (lf 12416524455) (lf 7600878299267658596380) (lf 12416524455) (lf 12416524455)) (node (lf 972891882211819656) (lf 891801246301208588) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503794345) (lf 909805195020632078) (lf 15503794345) (lf 15503794345)) (node (lf 3490125) (lf 909820591136653354) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42333143932933) (lf 5829873768000938803216) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174686383) (lf 7896026211044618059816) (lf 16174686383) (lf 16174686383)) (node (lf 133605361377491) (lf 1157518573862993958) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537923154006) (lf 1071946878649925652) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963870386419859607) (lf 8855148807692109463576) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622761) (lf 9372080992216517935150) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278171) (lf 909835987185123398) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056881) (lf 111060741341206) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843072142) (lf 7896134288639582126104) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 9298239993616737894484) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 134149546344456) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 130852890460196) (lf 3260711) (lf 3260711))) (node (node (lf 102816082665643) (lf 9371864809538799108124) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493458444) (lf 891801246435426318) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943787) (lf 9224065669270903930894) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 1098987168514752562) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43432789811215) (lf 8855193839290336739344) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412501) (lf 7896161319033439420456) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960776315090) (lf 1157562554328760358) (lf 120960776315090) (lf 120960776315090)) (node (lf 1702429936701104218) (lf 111055640870932) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1270046982769180699) (lf 9297915701458217795608) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 7896134305132256542774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 1157555960211685458) (lf 138003542139035) (lf 138003542139035)) (node (lf 3416479) (lf 9224443976037650251798) (lf 3416479) (lf 3416479))) (node (node (lf 3020201989) (lf 6346391615862070296604) (lf 3020201989) (lf 3020201989)) (node (lf 1564857) (lf 141296371138568) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 738667307118788620) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227955) (lf 1125990074984349732) (lf 3227955) (lf 3227955))) (node (node (lf 103915460059301) (lf 6862945487022662680606) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104534031) (lf 2105364) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856700463) (lf 765690005334343694) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244399) (lf 130855440597066) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 1409359877) (lf 3408241) (lf 134154512400466) (lf 1409359877)) (node (lf 97318390243469) (lf 8043537107742221467678) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 137449758998548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058031) (lf 891790796242960398) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1216014783430656015) (lf 9297942718657935556624) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 134702591025317) (lf 9298122875837170237480) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 11409563690) (lf 1761367) (lf 1761367)) (node (lf 140204713140443) (lf 15972810772) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120407194837147) (lf 7600833261072361553944) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 8855392018564662329398) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003676356763) (lf 1157559260625666158) (lf 138003676356763) (lf 138003676356763)) (node (lf 3383707) (lf 7748371185964799000602) (lf 3383707) (lf 3383707))) (node (node (lf 11544101029) (lf 7600770212876601507868) (lf 11544101029) (lf 11544101029)) (node (lf 1548465) (lf 765700456466169864) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 6124994649384040972300) (lf 1826977) (lf 1826977)) (node (lf 3424565) (lf 111061815083046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3506553) (lf 9224444002425929318470) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 7822257243650597011486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 88520753332246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 891790799464349710) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072140) (lf 8855391997673941401616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 9371765740242601426990) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1056818) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 6125012669280108625942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85835946946058649289785356) (lf 7379508360984463310872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074909) (lf 9371864826031473524794) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 891787497707831304) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 747687701452734500) (lf 3326229) (lf 3326229))) (node (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 76974471151628) (lf 13893181639) (lf 13893181639)) (node (lf 23891705892) (lf 130851279847436) (lf 23891705892) (lf 23891705892)) (node (lf 3342663) (lf 111062083518506) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490135177) (lf 3408255) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 9298239963929923944478) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 11007172644) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 82471291109396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 30238650343447) (lf 6346391613663047041048) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 8855392014166615818286) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 15972810785) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824415) (lf 9224119716864478986262) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52228882882575) (lf 7896044216647034552344) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341815) (lf 9372026965513663807564) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 91268592222216) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 11006263332) (lf 3391773) (lf 3391773))) (node (node (lf 12416524453) (lf 9371765730346996776988) (lf 12416524453) (lf 12416524453)) (node (lf 181425459003467) (lf 725162012908371982) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549855944) (lf 6051207674188580175886) (lf 136355549855944) (lf 136355549855944)) (node (lf 3293523) (lf 9224471008630530801706) (lf 3293523) (lf 3293523)))) (node (node (node (lf 95118293082253) (lf 8043483056850111528976) (lf 95118293082253) (lf 95118293082253)) (node (lf 32439284441139) (lf 7600959370658021179432) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 17248337958) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 91262820859924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 6641584554839210524696) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 9371864822732938641460) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 1157555959406379078) (lf 67626341195803) (lf 67626341195803)) (node (lf 3162371) (lf 137449020801046) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 9371873814539030609944) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9372026971011221946454) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 891787500929466376) (lf 14967038111) (lf 14967038111)) (node (lf 3522857) (lf 8781541981979301953572) (lf 3522857) (lf 3522857))) (node (node (lf 128655344124075) (lf 8855392004271011168284) (lf 128655344124075) (lf 128655344124075)) (node (lf 13758980237) (lf 1071945231530573838) (lf 13758980237) (lf 13758980237)) (node (lf 16980517037) (lf 7305649321597894688782) (lf 16980517037) (lf 16980517037)) (node (lf 3440993) (lf 1098993765584617522) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 2483200005) (lf 3506545) (lf 15972876398) (lf 2483200005)) (node (lf 12684992677) (lf 7527046288075924013086) (lf 12684992677) (lf 12684992677)) (node (lf 122609439695047) (lf 1157518572789252118) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 1098956382189010958) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113811198713999) (lf 9297978747454954586128) (lf 113811198713999) (lf 113811198713999)) (node (lf 134153036562613) (lf 9372080988917983051816) (lf 134153036562613) (lf 134153036562613)) (node (lf 52232641470487) (lf 1157533967294447658) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578857179) (lf 945864778902454292) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 119857371906203) (lf 6862972505321892069400) (lf 119857371906203) (lf 119857371906203)) (node (lf 855787295844155546) (lf 9150548930943806783542) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003407790235) (lf 1157562559563251828) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 93468823470106) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 1157533965012746248) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 8781325796003048243212) (lf 1810593) (lf 1810593)) (node (lf 3350935) (lf 11141038118) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666164741) (lf 3277179) (lf 9003083075740035301450) (lf 22541666164741)) (node (lf 131403384971431) (lf 9297996769550045495326) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465225) (lf 747686059164614682) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9003083042754686468110) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 9372026932528314974224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633159703) (lf 8855274920576303972398) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962077846) (lf 111061479538738) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980599005) (lf 6125057705276382412822) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663781805736230924) (lf 7379517368183718068248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 9150566947541339553850) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 6051207670890045292552) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 7748380198661611896868) (lf 3293463) (lf 3293463))) (node (node (lf 31338833174537) (lf 7600842270470639566876) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 1157515273583230988) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8781541968785162420236) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 11409473578) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 1098968476816801825) (lf 16174948497) (lf 16174948497)) (node (lf 1117027414004367540) (lf 747687700647411732) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1252030385236410391) (lf 6862900447727854010392) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825541145) (lf 9371909855430677545006) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 16375881844) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118423230) (lf 8781415873493153955862) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 87421577519247) (lf 7896107267041817853976) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228309023) (lf 8855401038958056620110) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 9127215112) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 1071946878650040356) (lf 3522845) (lf 3522845))) (node (node (lf 1400875) (lf 8855274910680699322396) (lf 1400875) (lf 1400875)) (node (lf 128656686547147) (lf 1157516373229092878) (lf 128656686547147) (lf 128656686547147)) (node (lf 136355549610152) (lf 6272586617472006963214) (lf 136355549610152) (lf 136355549610152)) (node (lf 3424597) (lf 14093533234) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112160656195725) (lf 6346391609265000529936) (lf 112160656195725) (lf 112160656195725)) (node (lf 168229171806259) (lf 9150485872852442087464) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544200349672429731860) (lf 1157536166049300518) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712114361) (lf 11408850964) (lf 16712114361) (lf 16712114361))) (node (node (lf 7969822190145161576584) (lf 7527028270378879615000) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67624059232283) (lf 7896044233139708969014) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072629275) (lf 1157562556476244038) (lf 67626072629275) (lf 67626072629275)) (node (lf 3252619) (lf 891795197510860822) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 9150548914451132366872) (lf 1319057) (lf 1319057)) (node (lf 1056829) (lf 9372063014101892137072) (lf 1056829) (lf 1056829)) (node (lf 778333) (lf 5534662810227242549260) (lf 778333) (lf 778333)) (node (lf 3309867) (lf 909817292601770020) (lf 3309867) (lf 3309867))) (node (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 141296774594574) (lf 1695823) (lf 1695823)) (node (lf 138554573144236) (lf 9002749776382260445198) (lf 138554573144236) (lf 138554573144236)) (node (lf 3539297) (lf 111063962566726) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1630345) (lf 3277175) (lf 16778215542) (lf 1630345)) (node (lf 1433647) (lf 7600842271570151194654) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 891801246972297238) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 115458251046926) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113811198828687) (lf 8043681215233716191248) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 7822230230848925761582) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1071950180607967274) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372081034555501134042) (lf 1071967769371164692) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1286173) (lf 7822203197156533583896) (lf 1286173) (lf 1286173)) (node (lf 1126003273486385306) (lf 9150666024534118629430) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9224362949183415074970) (lf 7748263089678137262088) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 84670314594330) (lf 3293455) (lf 3293455))) (node (node (lf 161631833538599) (lf 6715371533333206204444) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105505) (lf 945830697196208136) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 90169349013516) (lf 2105553) (lf 2105553)) (node (lf 3473729) (lf 11408916522) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 9003083080138081812562) (lf 40134926016521)) (node (lf 131404458746023) (lf 8043699237328807100446) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965261) (lf 10805788698) (lf 7583965261) (lf 7583965261)) (node (lf 8121131061) (lf 9224470993237368012814) (lf 8121131061) (lf 8121131061))) (node (node (lf 29139004497941) (lf 6420169582758764707864) (lf 29139004497941) (lf 29139004497941)) (node (lf 104465954168982) (lf 8855337970971087274030) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901719) (lf 10805493810) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 7305649325995941199894) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939724) (lf 7896026202248525037592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091067) (lf 9298086864632337252424) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 84671522357256) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 765702099962249252) (lf 3473689) (lf 3473689))) (node (node (lf 101716168335525) (lf 6862999529118679597084) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027399367) (lf 10805673996) (lf 14027399367) (lf 14027399367)) (node (lf 16175128745) (lf 765690004797292558) (lf 16175128745) (lf 16175128745)) (node (lf 3342667) (lf 9002902914162754109482) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42333143965709) (lf 7600743184681767469072) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 7379508369780556333096) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 1125990077601628196) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 891802890870751252) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171548823) (lf 7822131139562495524888) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639145) (lf 9372026949020989390894) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 2105462) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 909809593067388950) (lf 1056895) (lf 1056895))) (node (node (lf 8191075032088930599054) (lf 9298059816646293913624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 9372026966613175435342) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 111059801817096) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 108862657576996) (lf 3309861) (lf 3309861))) (node (node (lf 163830319906859) (lf 8855337961075482624028) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535388921869) (lf 141296774037518) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925291) (lf 7453178238191565750286) (lf 1925291) (lf 1925291)) (node (lf 3424599) (lf 16778215474) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828892453732493) (lf 8043492064049366286352) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 33538661834773) (lf 8855364989270316662824) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771155) (lf 1157559255793827878) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979451) (lf 93466407550996) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859676187) (lf 8043537104443686584344) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949035) (lf 9371783759039157452854) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139091) (lf 111061479899210) (lf 138003542139091) (lf 138003542139091)) (node (lf 3318163) (lf 9224281846451064619030) (lf 3318163) (lf 3318163))) (node (node (lf 3557105701) (lf 9372062965723380514840) (lf 3557105701) (lf 3557105701)) (node (lf 1056817) (lf 1157502079175065608) (lf 1056817) (lf 1056817)) (node (lf 1056861) (lf 7305550241306580729868) (lf 1056861) (lf 1056861)) (node (lf 3506477) (lf 9224317882944665042980) (lf 3506477) (lf 3506477))) (node (node (lf 11068316686594672459788) (lf 9372026939125384740892) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104534087) (lf 90170758299668) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 7305658328797149446158) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 13288521798) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1368215) (lf 3408249) (lf 9224281872839343685702) (lf 1368215)) (node (lf 25841409253391) (lf 8043591150937750011934) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 945844442500841494) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974511) (lf 137448483930126) (lf 1974511) (lf 1974511))) (node (node (lf 26939175854089) (lf 7896134284241535614992) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772698647) (lf 7822239238048180518958) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 141298653642794) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372076526007534436538) (lf 115456640434196) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 33537051025421) (lf 9150368770466037219352) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124077) (lf 9372062982216054931510) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 738665108095533064) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 130852219371546) (lf 3490065) (lf 3490065))) (node (node (lf 15503532199) (lf 7822176177757792567324) (lf 15503532199) (lf 15503532199)) (node (lf 179225630408775) (lf 88519813808136) (lf 179225630408775) (lf 179225630408775)) (node (lf 1990887) (lf 945832893065084940) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 1071950177184923690) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152083120300036) (lf 3506557) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781442908838841073806) (lf 8855419026968287068190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965201) (lf 141297579900954) (lf 7583965201) (lf 7583965201)) (node (lf 7852433461) (lf 891795194289242132) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981046451145187332) (lf 7895909108658213191704) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515577) (lf 8043708253324154880046) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 17248600134) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227999) (lf 738672810179985430) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 52228882915351) (lf 9297978751853001097240) (lf 52228882915351) (lf 52228882915351)) (node (lf 12684992669) (lf 9372026963314640552008) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 7305649318299359805448) (lf 16980353229) (lf 16980353229)) (node (lf 3244315) (lf 8781415881189735350308) (lf 3244315) (lf 3244315))) (node (node (lf 11342766217) (lf 7822239228152575868956) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 1071945231396356108) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 1071934784021889038) (lf 16712081609) (lf 16712081609)) (node (lf 3359055) (lf 9224281857446180896810) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217805837) (lf 6715317483540607893520) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 8855256902879259574312) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 91270270042150) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537923153974) (lf 1098968476816801812) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1253401) (lf 9150296712871999160344) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7896026217641687826484) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978123) (lf 1157536168196784198) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105599) (lf 115458787917846) (lf 2105599) (lf 2105599))) (node (node (lf 1318945) (lf 8043708241229526974488) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9372026969911710318676) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 9127772168) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 134151425392676) (lf 3309863) (lf 3309863))) (node (node (lf 102266259734699) (lf 7822347314543632957468) (lf 102266259734699) (lf 102266259734699)) (node (lf 1495245659191222284) (lf 1157533965415399438) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16846250187) (lf 6125057700878335901710) (lf 16846250187) (lf 16846250187)) (node (lf 3473755) (lf 1071967769371164722) (lf 3473755) (lf 3473755)))) (node (node (node (lf 43433863553039) (lf 6715398548333900709904) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 8855392010868080934952) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716114) (lf 93469293297706) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936701104186) (lf 115454224252948) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1270064574955225115) (lf 9371702677753190219800) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 94905178124558541550600218) (lf 8043708257722201391158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245066955) (lf 1157559258746617938) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 9224470997635414523926) (lf 3449251) (lf 3449251))) (node (node (lf 3557072901) (lf 6420178592157042720796) (lf 3557072901) (lf 3557072901)) (node (lf 1564849) (lf 725162012505718792) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 747674506507747340) (lf 1827037) (lf 1827037)) (node (lf 3277107) (lf 93469628776486) (lf 3277107) (lf 3277107))) (node (node (lf 95119232770189) (lf 7379454321087469649950) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 108862456250388) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 93468018163726) (lf 69826438094895) (lf 69826438094895)) (node (lf 3285391) (lf 134153975529546) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 2483101701) (lf 3441009) (lf 14093828178) (lf 2483101701)) (node (lf 11879686309) (lf 8855193846986918133790) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300615) (lf 747686058896179222) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 909805195020877838) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1216014783430770703) (lf 7379517363785671557136) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702859460773) (lf 9371909852132142661672) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 17248370730) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067229403) (lf 16375513108) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 120409073885339) (lf 7895981166252251250712) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001528610987) (lf 9298113876334496874550) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003407855819) (lf 141303217045614) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 91269800181786) (lf 3178761) (lf 3178761))) (node (node (lf 12080971941) (lf 7822131141761518780444) (lf 12080971941) (lf 12080971941)) (node (lf 1548449) (lf 88519813251080) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 6272568601973985820684) (lf 1810649) (lf 1810649)) (node (lf 3522871) (lf 115459861659686) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 1098987168649347142) (lf 13745036271621)) (node (lf 97318524510351) (lf 8043618172535514284062) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 141297311465494) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 9002920913168100835342) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072136) (lf 9298113855443775946768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 7600896323561772761134) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962176198) (lf 2105394) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14020102025499227422780) (lf 84672461881366) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127537679366701088780) (lf 7600869289869380583448) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107765) (lf 9371873833230728282170) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 945830694041583624) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 91270471270436) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 6862963500321660567580) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430052551) (lf 141296639574028) (lf 14430052551) (lf 14430052551)) (node (lf 1958119) (lf 134149814779916) (lf 1958119) (lf 1958119)) (node (lf 3457353) (lf 115460130095146) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13490266249) (lf 3441023) (lf 13490266249) (lf 13490266249)) (node (lf 3288719401) (lf 9372026940224896368670) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 17248321572) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 1125982378402168852) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836387863) (lf 6420178589958019465240) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 9298113871936450363438) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 15973228654) (lf 14564384969) (lf 14564384969)) (node (lf 140204578824383) (lf 765694403380854806) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572614550798358) (lf 8043618169236979400728) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 9372062994310682837068) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 93467615510536) (lf 6376087631) (lf 6376087631)) (node (lf 3440925) (lf 891802890870865956) (lf 3440925) (lf 3440925))) (node (node (lf 11342749833) (lf 7527109337371195686940) (lf 11342749833) (lf 11342749833)) (node (lf 181425459019851) (lf 1157507577135939598) (lf 181425459019851) (lf 181425459019851)) (node (lf 136355549855912) (lf 82472901722126) (lf 136355549855912) (lf 136355549855912)) (node (lf 3342675) (lf 1125993373519233066) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112711552868493) (lf 8855139796094808195088) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378133375436881971) (lf 7822320299542938452008) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 48933972369429) (lf 891803996489564198) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259286072) (lf 11140382740) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 828750302635278472) (lf 6715371531134182948888) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 1157559257941311558) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195139) (lf 7453376400973216923670) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 7896161310237346398232) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9372081014206750490710) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 909801899438981128) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 9002902910864219226148) (lf 3195179) (lf 3195179))) (node (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 1157555955648282638) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 7453223274187839537166) (lf 16174915757) (lf 16174915757)) (node (lf 3473761) (lf 115456640434226) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1171593) (lf 3539313) (lf 137454926381166) (lf 1171593)) (node (lf 11611185293) (lf 8043555122140730982430) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717255) (lf 88520752775190) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 78073244827662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745353871) (lf 9371765723749927010320) (lf 11745353871) (lf 11745353871)) (node (lf 134152768102564) (lf 7822230229749414133804) (lf 134152768102564) (lf 134152768102564)) (node (lf 65426781003847) (lf 909820594022334506) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578857147) (lf 1071965570347876372) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 981886983952629915) (lf 7379481339386699038744) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004373065261226) (lf 9298122883533751631926) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9224371956933029675210) (lf 141304022384758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 10335174682) (lf 3326221) (lf 3326221))) (node (node (lf 1324087980348211239) (lf 9150296715071022415900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105529) (lf 909815644542287880) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 6125012663782550487052) (lf 1777873) (lf 1777873)) (node (lf 3375425) (lf 137450094542886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209157) (lf 3309947) (lf 1071967769908330570) (lf 40133852209157)) (node (lf 105015105904783) (lf 9371783745845017919518) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965263) (lf 1157516374034399258) (lf 7583965263) (lf 7583965263)) (node (lf 8389599349) (lf 1071934784559497230) (lf 8389599349) (lf 8389599349))) (node (node (lf 7674638256168252850312) (lf 9372080975723843518480) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104730989123407757334) (lf 9150422825756193669166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 141301337702450) (lf 1777753) (lf 1777753)) (node (lf 16980549853) (lf 6272631657866327261206) (lf 16980549853) (lf 16980549853))) (node (node (lf 103914386186381) (lf 7527091320773662916632) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107381) (lf 9298140900131284402234) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 675614714251886600) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 8781397866791225835556) (lf 3326231) (lf 3326231))) (node (node (lf 10920724719606218145800) (lf 7822203199355556839452) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933166964745) (lf 747686058225090572) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 9002902897670079692812) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 137450362978346) (lf 3244363) (lf 3244363)))) (node (node (node (lf 15944059559941) (lf 5829855753602429288464) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288670225) (lf 7822203205952626606120) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 1098968477689872420) (lf 1728595) (lf 1728595)) (node (lf 1135041812513849524) (lf 765702099425329172) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1252047977422454807) (lf 7379409281792660979736) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639529) (lf 8855419035764380090414) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 16375619700) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099197104318) (lf 765694407944257558) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031895) (lf 8043681219631762702360) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341879) (lf 9150548944137946316878) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 909801896485994504) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 1098968476816916516) (lf 3359007) (lf 3359007))) (node (node (lf 32438747504683) (lf 9150422815860589019164) (lf 32438747504683) (lf 32438747504683)) (node (lf 128657491853515) (lf 765700456868823054) (lf 128657491853515) (lf 128657491853515)) (node (lf 1958123) (lf 693632411296284686) (lf 1958123) (lf 1958123)) (node (lf 3473749) (lf 15972810802) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112161729937549) (lf 6862900443329807499280) (lf 112161729937549) (lf 112161729937549)) (node (lf 1482805) (lf 9298059825442386935848) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1157540564095877158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153058410180837560) (lf 909820588183601172) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 972878685320454280) (lf 7600815246673852039192) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 34638576115755) (lf 8043618185729653817398) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961242) (lf 1071967772794011722) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 9224263832052555104278) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 9371909843336049639448) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 9372081028500401651824) (lf 466993) (lf 466993)) (node (lf 778329) (lf 6051171644292049518604) (lf 778329) (lf 778329)) (node (lf 3326251) (lf 9224281854147646013476) (lf 3326251) (lf 3326251))) (node (node (lf 33538124898317) (lf 9298140883638609985564) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523139655) (lf 1157562552718147598) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957100478636) (lf 738668412133474318) (lf 131957100478636) (lf 131957100478636)) (node (lf 3391845) (lf 115462009143366) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1237135) (lf 3309943) (lf 8781560015069509140550) (lf 1237135)) (node (lf 26941189349415) (lf 6715425577628246376478) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 1157533965952270358) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 130851414065166) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318991) (lf 8855337954478412857360) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772796967) (lf 6863008546213539004462) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907479) (lf 1157555957527330858) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372081034555501134010) (lf 1098989367538040852) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 15944730714125) (lf 7895990173451506008088) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998013082) (lf 9298239977124063477814) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956382669815962) (lf 630578722541502472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 108861986488346) (lf 3326223) (lf 3326223))) (node (node (lf 100617059377319) (lf 6862945485923151052828) (lf 100617059377319) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 1071945231127920648) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 91268860657676) (lf 1712289) (lf 1712289)) (node (lf 3506497) (lf 891806189405749290) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 1071972167954841682) (lf 40134926082057)) (node (lf 131403384938639) (lf 9150512888952648220702) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 1157533966220705818) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 738672804676943892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 6862891440528599253016) (lf 46731190542357) (lf 46731190542357)) (node (lf 101167352037526) (lf 9298059828740921819182) (lf 101167352037526) (lf 101167352037526)) (node (lf 5973401625) (lf 17247944754) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 7453223278585886048278) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 990895282853224588) (lf 8043600154838469885976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058221) (lf 8855392028460266979400) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 93469494558756) (lf 3490073) (lf 3490073))) (node (node (lf 11342766245) (lf 8043591149838238384156) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 9396297740) (lf 14564270279) (lf 14564270279)) (node (lf 16711999689) (lf 9529622542) (lf 16711999689) (lf 16711999689)) (node (lf 3391821) (lf 891806192627138602) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217707533) (lf 7822104113566684741648) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 7379517376979811090472) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 1157562554194542628) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 909817289648668692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429659287) (lf 7895918115857467949080) (lf 14429659287) (lf 14429659287)) (node (lf 12416639129) (lf 9298276001523035996206) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 16778535034) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 945838390623223830) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104918) (lf 9371846792941266337816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325111) (lf 9372062995410194464846) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 115457848393736) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 111061680865316) (lf 3211559) (lf 3211559))) (node (node (lf 163831125213227) (lf 9298059818845317169180) (lf 163831125213227) (lf 163831125213227)) (node (lf 51132458688525) (lf 10805690382) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846282987) (lf 8781343811501069385742) (lf 16846282987) (lf 16846282987)) (node (lf 3490135) (lf 909835981346619442) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1171471) (lf 7379454313390888255504) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 9298086847040151207976) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206611) (lf 91270270599206) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727731871803) (lf 409620) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 8855193843688383250456) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924949019) (lf 9371846809433940754486) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439131) (lf 141300801126474) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 9003083047152732979222) (lf 3326211) (lf 3326211))) (node (node (lf 2751766533) (lf 9372080980121890029592) (lf 2751766533) (lf 2751766533)) (node (lf 96718788214909369626001440) (lf 725157614459142152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 7453124193896525578252) (lf 729169) (lf 729169)) (node (lf 3359023) (lf 1071946879187402788) (lf 3359023) (lf 3359023))) (node (node (lf 97318390292645) (lf 9372080982320913285148) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556295) (lf 141298250317844) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 7453232281387094294542) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539301) (lf 137452242026566) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1630359) (lf 3424633) (lf 945864781318471750) (lf 1630359)) (node (lf 61026049810471) (lf 7379517371482252951582) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 1157540563022135318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194289) (lf 7748524301755060109326) (lf 16175194289) (lf 16175194289))) (node (node (lf 44531361898505) (lf 9150512881256066826256) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508503) (lf 7896026214343152943150) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 1157562554597195818) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 130849803452436) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 9297942723055982067736) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124061) (lf 9372080996614564446262) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 747672307484491784) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 134150754304026) (lf 3522833) (lf 3522833))) (node (node (lf 12282355879) (lf 8043537106642709839900) (lf 12282355879) (lf 12282355879)) (node (lf 179226167279687) (lf 1125988426656464904) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 1098971775351799850) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342585993) (lf 3539325) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959783715651726) (lf 9150566932148176764958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 1125988427864424474) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 909809593067159572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981059645284720644) (lf 8043483061248158040088) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 9150512897748741242926) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 13557309514) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 9224110709665224228886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 9371765728147973521432) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 9002749773083725561864) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 9002776810074652622884) (lf 3277083) (lf 3277083))) (node (node (lf 97318121808009) (lf 7896026204447548293148) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 1157559254048997388) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081577) (lf 1098956382188765198) (lf 16712081577) (lf 16712081577)) (node (lf 3195219) (lf 9002956957358282653738) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9887652997286160605188) (lf 6862891436130552741904) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879686289) (lf 9297978760649094119464) (lf 11879686289) (lf 11879686289)) (node (lf 133055269994707) (lf 141298384650278) (lf 133055269994707) (lf 133055269994707)) (node (lf 1684412239320891446) (lf 90167872618516) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 13745439023113) (lf 9297870665461944008728) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 9371765743541136310324) (lf 16711622837) (lf 16711622837)) (node (lf 51133398212635) (lf 945864784204152902) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105597) (lf 130851950936086) (lf 2105597) (lf 2105597))) (node (node (lf 270367) (lf 8855364980474223640600) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9372081013107238862932) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 137448081276936) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 11006820388) (lf 3326247) (lf 3326247))) (node (node (lf 1053944579064430763) (lf 8855364982673246896156) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027432139) (lf 909815644944941070) (lf 14027432139) (lf 14027432139)) (node (lf 16846250155) (lf 6272631653468280750094) (lf 16846250155) (lf 16846250155)) (node (lf 3318163) (lf 1098989367538040882) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43433863667727) (lf 7600842263873569800208) (lf 43433863667727) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 9298113868637915480104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134154915848402) (lf 141298653085738) (lf 134154915848402) (lf 134154915848402)) (node (lf 1702428837122097210) (lf 13288128532) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1270064576834273307) (lf 6420241640352802766872) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 103916399583387) (lf 8855364996966898057270) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003676356819) (lf 115459526410322) (lf 138003676356819) (lf 138003676356819)) (node (lf 3482023) (lf 6125057707475405668378) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418941878276) (lf 6641539521041959993372) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564833) (lf 1157507576733286408) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 9395404812) (lf 1827033) (lf 1827033)) (node (lf 3309875) (lf 11140481062) (lf 3309875) (lf 3309875))) (node (node (lf 11611234469) (lf 7600815249972386922526) (lf 11611234469) (lf 11611234469)) (node (lf 52232104501263) (lf 111061479538708) (lf 52232104501263) (lf 52232104501263)) (node (lf 1648379043718479918) (lf 9002776797980024717326) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3309935) (lf 13556957258) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p29495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14733510391f643ac5375101a1fe054c1cb88c30b2243a287fc16702d6230a87ecc7f18fa0e5a363c6c70c1943ee62c8c5b072d43e62d585a0a1ef00147404a13942643ac46350f580d607f472950f3800a001c72950f18ffa1daa877c3d3078543b62d781a2a1d705ac26a80eca1d305ac07650e787f23fba872c16706b6054a871d09d0f8143863a090df8fbe20ba86ec08721b743443cf50d5800a000c6c1429d8052009c09d829d21a943662d685a0a1af17842d050d580060014395c72b1b05434e043875921a3204c38946c38bc20f42246c6d50a9e1b0a244c48d091215ea867c39d0f3a1ba43d683c2a19b0014736472b855a1caa865c5d70c15432636a85530d85431e36a86c2a1870ddc404880b0f290a7614e813b004e00a486182a30e55430e08a80070132430a378c1010e7e1bc43d883c6a18b20dc402482b902620aa861c06b041e080c79a506183fa01aa395c0cd0e561bc43ad8192a0af200c3dec8430f7915d683083c4853b0a7401482a9843a415c0ea429d813a05940028003000e0ca414e812d0e921bfc3b981f4853b04ec0138029043a430c14e82a90652001c0018165013a15d43c2c3770f221bec3b881f48e8f1e0c3c286fb0dfa1e443a383770aea04b2861c18f019a43063ad90bf8ffa1caa85ec21f04462f4285dc7df0f451be63af84570df21f1a85cc21d03b11cf60049055000241ac39e50b78df21dba37ac76d0de7000437a86f2a15f0f1c83081d8a1071be43af4d0b8ebe0e84673c6f90f4932be09d8101010e1cec388c8290e21314e841819484cf099c2eb86e30dba42bc657838104ce175c37186df0dba0e241f68ce70d321a54173830d0b3a1894314860d042a076c82790b51a0230f46758d0b081e33dc27483c70f5e1bb43bd826b20f209bc0c48c52a16b0a9483f8cc2a09f1b8c37085c50b8e0eb40d2839d03221e8c3ef875c99cf0fb4657818b07020e3c159826709b242d4283840f19ce413c66a50878b4e1712827c5d70dc61b8436f86dd054a421c374877904da0b9c34b859d0c1a08540ca875d0dea1e8c827839ca10f1b8c37087570f3a064c1ce81a5075a1732673c2670bae1b8c3708ce119d630dc1528ce719861de437485a70b8e1d5c84b4ce78dbe1b7417382f30d2e323431281e519ce085484381950de21d6a85ac2670bae162c2c190b30a2142961ce879d0dd21eb41e34caf84ce175c8528caf216718a4856c5a70b41429665b826721664294227858b0b0613648568510a167175c858c6e30dba42be2d3860aa15b0fb42078cab2157123c854c3a108ae429e3ce88290f7d429613385d70dc61b7c36e838907021a6434a830d0b3a4284306509d90261eba133c6df0dba174413386990d2a18941c48381061a30ac84dccd119fb168c6234cc3854a09b223ec47d1611099e1338ca698571b8c36f909c8e4316442c5847a8c73209c3904267985613642e886df0dba330c2ce869705ce18e484d90a319fa099c1528d00a0ab045c07f42678b3a1b7c370864b04de099c3bc86e90eae1e7482a4aff8bfa17e457f505583160e3c1c082b320a9428e2ce86e10dbe428c22b845508ca1924685848f0b52339a851c59d0dc21b7c3e286f50efe09b413582a504de192c685509b8dc21b7c67d8d050c92192c232908d84de2b5a31cc2e709b2426c31c85a91a0e3394643c2a5091e423a5b5c6330c622b5e135908d08a91da63ef87c48c7318e43bd86ed0ed2168c643463987120e0418682e70dc61b8436f86dd04d618e431a8b6b16e217e456b90a183b617b284fc7fd0f85426e84d8cfaa13b07fc2f6509b83160e3c1c082b31a020a9413687790dd21d5c3ce90558dc61b8436e85a919c2064c0ca81a50b9a0eb41ce85fb0bfa2c62661cc2b2122189482a8cc2a1330f242f550938dc61b8436e8b1d162a17dc580505599a2424c0c58381071e0acc26c86e30dc2421c378875b20a9425e0d28192990f1b8c36f85ed03ce311c0ff8c87212b087c0ea50878dc21b7c3be87c304d2421c22a5093854a3352848c5d10b41423e22b826d211b1f143ef877ea117088c0ca506390521de2621cd0707ee33aa615c5d10dbe1b74314869720c61b8c61585ed03fe310c83b85a31965422608b8009018130ae2e886290a0e1b7c36e86971856418a843c6370c762c6a842c19321071d5c374877904d942062c8858b090530ae26c8c2aa0ff065483ed0470ef133ce13487790dd21d5c0c94c4b8546309a615c6e30dbe30ac2f681ff189641dc2d18cf298570b9c37186df185641ee1e985eaa0ef1b8436f838f071230ee144864a98570f143d787b10dda1bc43bd873f0dc61b8436f838f071217b40ff82030512192c83b8c2b0b4630ea83bc0ff20ee30045fb907984f209aa83bc117177e41d613d826a8e17209c38550738dc61b7c2f550718ffa1df2837c3c520db00043d7906b90261baa834c041015d2b6632c8ad8a0cf195c5ab5065a0be0f1a831c38907020c32830c76d20bf1f7c3d9505d878e416e1d090530f5941660f381d4a0af1d9c374875703212b3e37186dd159e2b442fb83c6a0ab064c0d285c6a0a720a43ce505190261da2252c59f094a118a827c3ad0b89413610f903f20970654824c767208f20a43ab504587ee0e82821cc21043e3032820c6e30dba08b4306503f843e076281ec21f0329) (ReplayFast.packedGroup 6 0x23ac47e88f511de23a433c807d11c6096c47b85f71d0a0eec74585ad2195442619c839706720704144412f82ca04bc47288fd11de23a436a807d04fe238c4738775833e0ae2097d10902ca04bc12b911f21fe09fc89f412f872e04bc6bf4519818601dc0b3815b0ad615942af85830afa150c2288153004e00a404f8165000a000c28c8775116623f447a88f30daa14841b6812711e21d0c3a287050df61f6c3f1857b091212d427788f90ce219e4339864511d223ec19786b28eeb030c03b816702b615ac228802b004e1dd4884c6d512ea170c4ab4775800e000c002809d004e00ac061815308a214643ba8077221a059c89c815aa0c7059489188bb224204941a7829922111dd603b816702b615ac2b485650b06150c0b2832f072e097412b9127224622ec2e18775065204943a187450e921c1437d86ff10821e443b981f120c644fe15a9120a0c70d3c73290c706ee0884162891c8eeb23fc03e89048a33030c03b816702b615ac2b2855f0a8611440a9802b004e00a404e809f02ca0014001800720c625d43ba88e5116623e447a88f3064a14624bac6d50db225d289ec2f504d914662908125096a14623f6c7030fd91dd60038003000a026403b80c3221a059c0ad85830eea44e62af8110a22b06dc11c5063818601dc0b3815b0ad615942af85830afa150c0b2906311ca22cc47e88f511e60c9409286d50a421d0c3a2836d0e0a1bec47887db0fc6122427786710cf219cc47488fb066a43ce32086b2a0c701dc0b3815b0ad615a42c1816501321dd42e1912712ae2eb4623c6d514952eb60cb82b0949724b4492827f12811dd60b3873b04ba0cc41cb473b80d62eb2228c167018601dc012845106f6056c2bf80e88e4f418c39346e98cce18ee37e881e8a83049c28cc57b0e8a20dc3f1447194c20d4c525445182ce039a1b6c51b08a10a76884812482a7030c01580270052027404f816500ee001400380f102760a740a9837b07060e34886836d1162230c16d82d505c6232446588dd0db209fc07d873b0dd21c9c06781330a3214d429d88d911aa11462a2845084ff0d1413f446d83b6066411c436d871a030c012911485571b6414187830df61e4440e8377055619920a9c29d027603c40138029013a027c0028003000e009487981531162230c0b48c4706f20db4099853b0a7e150446a88d111be394c0c088c506561dd21ecc5c10c1904d60b4853f00d204d21b6cc4706f204ec0138025000600140b2809f013a03c414e90f302a622c40b488c90266146429a853b0a7e150446c88d511a2237c1b686d70c7644e433b86a5107220ec37e86ff0f9a1ee423884e907b1114625884510af611b489dc7e30f9720dc3e551398686233407d835706ba1cec46588e10dd20afc36a872706ee033c3cb84b10a9e1fa638087e90af51bc61ac913911990db62918c470686054c012800302ca027c013802b02760a7487980c306da0c6c46680fb06ae0d741ac873b1196238450986e900fa1c9c06784b10a9e19642bd87e10fc61c1437d88410f6e1afc1ec84ed0de144e61a1835f06ce232c470912b8daa09fa623c13b004e00940038003013e027401480f1053a43cc0a988b102d2230c8958339026614fc2a08c4711a2237c46287bb86561eea3bac5230ee944de2bf841ea2630e940114c47867209740c08c46a25700940038003000a059404f809d0052009c078813b053a43cc0a988c3116223248959131226b0cf4899c1891ca544c60b48133072e14fc2a0825d11a2237c46283270f7714a43bac1f507ba1dd43f587baa25f1e3c896c843108144ae00280070da61b7436f86e111c2237c46e83270c660b2c14187830df61e441bb8349069e03ec066873b10521c9a894c32705964476319911c82a7009401380f1053a43cc061807702ce054c0aa836506f215f42b481331175449e487807d1291399632a865912d909fe18d82bf04ca0ddc732827ea24b20dc3c15123924201f44b25121921601f4498511f921201f449348bb916a01f445d511d85060ddc732c783106e1e4224bc6d908e61f2c37d87e3103a15ec24b8664988f311c622839692bb0bdc7ca429d853a04ec07880c30056009c0148077000a000c00380251cca25741bd910d223a230c6bd81b51af944761c680c322292576732829d0276030c0138029000a000c003802512ba443c4618d7b036e35f288dc5d10be1039e06180e6a233170c46e51178ba217ba5d6c1891af52eae12e833703022eb45d58396a1e7030c8874c57864a43ca62acc5518ae0e5a889c16b21d216441cb4e65a226399288ac2e12201444e08a8099040601aa883c5df0b412576078807702ce054c078910701ee2572145c181066e0a2a879c265068a1d1e3a3827e9ccb399487951118b621682732ce65022a0264035510f82d6039a4aec37f00ee05541b2857f0abe15a4874891900fa2572886c16702a5441e1bf807702aa0d6c1b2857f0ad243a487fc94300fa2432732c29d027603c4061802b004e00a403b8005004a082c87f837b071a0c340a989fb1cca06d4461910193fa135626a80e893f727ec17088cca1ff0814105813b01e2030c013802900ee0094883818121fe440407388c302aa0d6c2af88e901ee23d2883c187053a441a885c3f90739399673282f31cc544263a583770e021e5a883c1b7220b)) (q (ReplayFast.packedGroup 6 0xc6c33c8298853b05a41998357072d07c622083a30775039e0b480e682a70d7c5d64105820a1442092c10302a600ac0138029013a05940028003024a0af40f8829d11d627f44cc82dd05ca050c52a854114d90a7615e82db05c20b8c49288cf117217044a941f1824a0af408181530186009c014809d02ca001400180250cca1cec46188b3028601ec477881b053a0c9447282d303e1206e36c86db11f216f447b473b871a135606184d48ccb049415e810302a6009c04e80050006001c16d82d505c20b8c3328d7f013201dc87a838b06f608e40da8e528ccb0594097866500f20d2c45888c90a822372332c8c7116a242448e85c18286150619286d9053907ee03e807b118d04960818153018600ac0138029013e05940028003004a04940fd88eb13fa26648748145095e134426b8a6714da149c36c854083f7049408181530186009c0148099000a000c01290eb118601e403d88e303f635fa1d4c359072d07ee0038005004a030c87588c311de07ec220806d07520dfc1c0835906be043c473855b0a62032c2cc84c711e50ea603582550cca042a12dc6250b4107ee0618bf11c922fcc0c3818504aa0cdc1cb835f03e3239c06588f3032f131c093c561074612b2092c10302a6030c0158027013a059404c8077000a000c0038127024a233c45c80790286051403d890f1292096c5d38ba51af62e8c0cb83790751065e12b81f110360e5c48181fb066208e40cb8a4a84b70014003806b04b623a4244425b9172001400180070b821cec5d689251282096c496481b83e22eac481446d86b211b2092c099000a000c092881b11d235fa47ec79d073d23a61bc806b1177060414448418ab616621b0c36108a1170612e85c09037049404c80050006001c420825d103521062e0881b80d635fa2e0c181066e17023c4cbb517720e5a3a4c5830b0a0e5a3a3c53707d51d0e2ad844107020dfc29883c90b320edc20f473b84ba0014003833103b644542e04665800a1cea1b0c07d00f6284a092c12706c2040c0a98027013a00140018665024a0d640854125813201dc086810b06ba049422083a50ab6315c20f4125824a1b54891466586c2040c0028003000e199239dc33117f62fe41cb46658132042c39d833104ba17041078ba717460e5a2e0cbf717ea0e5a28cc447074a156c1e4841e89130d9c1ac835f188d114646980791225110e3c8837687530d9c1ac835f1afa311a1b0c15305f70014725429f819624c2092c34302ca22ec88f8325024a1d1437d879106ee0b2c88441f184ae0ca409287430e8a1d2438286fb0dfe21043c8877303e2073411c823f032e17d4304892d12ae1b54863829f06ed054610e8190825f232c03c890a824f030c012910e820b117422f86290a25040e0a980c30056009c014809d013e059403b80050006001c012816708a2041415e837b221a056c2a1855f0aca15a42b58127020604bc47e88f511e623a436a83490cf2054416c82d311f22394329831b05331afc0ced12f06ed054647e88f311ce1964744412f87160dec0b2807705b60b541718c4712ea04bc0cc8023048208e41d485db0b82182a097c165223e448413f90fe824f030c03b816706f6056c2b585650abe15f42a1838f0706059409788b311fa23d447986d50a420db409388f10e861d1438286fb0fb61f8c2bd8489096a13bc47c86710ce643cc47d412f818601dc0b3837b02b615ac2b4855f221a0af404c82db05aa0b8c4ba812f05b60e2c1bd81110e76076c0dd8238825f059489188bb223e4484192834f20c61d1a082c451018600ac013802900ee0094097836106ca041447588e300fa23bc2b48441074a10948768022820b0a64097836906ca0d841ad8381068611440b380c30056009c04e809f02ca01dc0028003000e00940a8856902aa04140ce89571282243c4968c47129e1b5433c854905f6110c2cc84af0a32254c32a82c50d7e2104382878f10360ddc332831d0c5a0a2c4814519899e13244a5836d1299110e2a486d5088625442fc86c107b3210438288030c31067622083a5083e10942ec9131033a0f620a8c299025e0de40b385190afa05440994519804e11440978365000e00140b2809d06b643fc1b0912106d2448c36a827f223e00ac89382990702059c06180770006055428c84c709a639947444519a246448404c85c30a32432c22386550e57397c6c1818100dd14662cc82fb826235fa14cc12f06d20d941b0835b07020d0c228816702a600ac0138029013a059400280030a3223ac45988fd11d2239c47186d5063e01f409288ef0e861d142b484410e0a1bec3c4879106ee0b1414c88f905f6134c33c86750b3223d429988fa8a3304bc1bc81390e5614626bec8b912ae250449686d5063e04943a187450e0a1bec3c4879106ee0b1414c895305f619c433c8675129e255432185330d651cae0138029013200140018289030206dc035872b1af944262e190cb92c201f448e4519825e0da41b2836106b611440158027013a059403b80050006001c28c8c470ad2432a623cc4712ad432e061816702aa110404c80050006044462b83a5083d315e1e4806d1afd14660b2912121fe22ec88f825b857e315a097c45102ce030c01580270052027403b80050006001c012910d02b615fc2c085830abe15a42b58519020604bc19c83972212) (ReplayFast.packedGroup 6 0x33c07388c311d601e403d88e311de206c07488f1033612bc26384d311e623e4065836d11ce23d416988e50c6e125c291851911d903a6220838f02d2030c29d84cd0b32158414f40e7819e030c0b2807705aa039c0978143028a01ec074892d02a62522074c2e305aa0b6c15e80c301d2049c0f881970b8224d4494896d097618dc1558323120e06d418d81db128906d6171896d05aa24d41c5837b047208fc0da860912de19547af41f185c60b5416d838b057a249c498896112b21b6425d863704fe0aac4a1832308da2412093c485019617044988923127612ec31b84970db2148c3328519125d03a617182d505b60e2c06184cd03e20a0c0938935125225b436c827f01d22512141c2e305aa0b6c1c589271262258436c827f01d2250a0f8c4cd0a760b8c16a82db071e0e2c0b480cb1262248c49d84410506166449b8567127e194c14c80e9125504be17182d505b6059446488cb11ba1b6413f89fb00ee0b6c1c580e988da44ca073c2d5019e030c0fd812f08a2039c03c80cb121e065c48b40e7819e07ec22882d5025e0b8c16d838f07060af40b288cf1192237436c827f13f6039c46a84bb0c6e0aac19188c501d2131c46b836d092e2364291810705b903a622081f10506235c1b688d881cf07ec22884cd0745033e0b480c305c20b5c07380cf14ae032c53484cb01d1039e170816901864402067c16909a9026609281030056009c014809d013e059403b80050006001c012809901ce230c4758079028601ec47188ef019e0a745d38bf70633083c0c2429d8186206c14e819b098e0a7e47980cb11ce067c898429d867211040b4853b099a16642b088f30196239c1af839704aa061472940cf8186239406786d30dbe1b84881912911f1033e47288eb088205a4061881b019e23c40cd84af0afe131c26988f311f2032c1b682cb0c6e239c47a849706be149429188fb11da0d041e48397084608ac15c419b91e2110414181f111ea0db447940cf91d61334475844102d214ec2cc856111e6032c473835f226a0e5c12a9132813304940b48103018600ac013809d02ca01dc0028007004a039c04c88cf00f2050c03d890f1292095c067833917f60e5c1af892d02a7032c4a683ab0332008a099c1690265033e12b8169124a122406783970da61b7c37089552252254a067c3330682255436b81531495026601280070006001404f809d004e00ac081812501ce05a40618165013201dc0678339053a050c0a2807b063212bc2c884c709a613340cd8257053e0e5c1b3835906be17041b0893512de2514732854112d21d0c395436186ce0d7c4ba80cb0cca24fc49d87430ca61caa0cdc079018601dc0cd8360863301ec0a2814302ca0c645fd83d88b8324cc065896687b3095c19c816901860e5c1b3835f0b860f640938965126217044b043d9867205a412b839706ce0d641af85c312ea0a7c220828307b2199449a896d12de25144b38969097639942a04665819624cc1b6893687b30ce40b4853b022604ca18cc079018601dc1b081270337245c065819b025d0afe2bd913b08e50a7618c815311960afc26384d305390afe0a983d9057e234a14ec29d11ad0f660a988cb0cca1b4c36e86e10dc6238446e88db0aa60d3c32a85f707b2431a332c1531196095c19c8169072e0d9c47085c311ba170632a8e888a831b5428d8679075315ec35f912d0fc10c660b2809900ee0d8418c84c709a6133446b88dd11aa1b641b688d90336237446b88cb0cae14643954319857e066e1d2819b00450afe465812711ae170c14ec8dd0cae3a22141c1690dd1033e0128007000a027c04e80270056040c09280e70186059403b80cf0286051403d829d0b8212bc2c884c709a613342a0829f02a6095c0b48283126a25b44b382bf0db218dc13f82ab128a0c641d4428384ae05a4065893b12661b6416582830c6e0db41cb8497126e148c3a1892e853f030c4ad8153053d150606185408b83095c06186650b8211042e1812702a605a4376893512da1b6413f894506660d641cb86dd12de195460146ed819624ec14186ed0dba24fc3298c028ddb05a41cb836706b224fc4958653053224dc374c53510810a0e16586d906320d041bb893d0f2218cc37d87830505170612b816902a624c415f86e90b86258436c827f12860ccc1cb86df0b82258a374c36706b2259489589428ccb030c49381270a8324a4065815312450a7603c80c302ca01dc1b08909053a12bc26384d3099a245c48e89150db20b2c31b836d092e2464291851912210a762208079028a050c06181650b86247436c82cb024e245c065812f0a820a7436f891f0b830c9c88e429d82d20a742cc45418a6a14ec48c836d12290a7625a82cb0db2156c2b389191242194c14c890d053a097447f832306ee1ba43c9429985961b6414c40cf804a001c002809f013a009c0158103024a039c06181651192150410a82570de22eb44659119024a05a40818027013a059400280070db20b2c13f85c1119a021c1998713072e1bb436f872911be033c1938633096a0aaa2e0c2cb0db205a413f88cd06660e5c36e86df0dc6238446f88db069e195419385f7033a43222a0c8c90186059403b8361074612bc26384d3099a235c46e88d50db20b2c31b836d092e2364291851911a10e8e22083a507750b7609a88d08533))) (q (q (ReplayFast.packedGroup 6 0x66411c8241074f176c30543a38dc61b743708583072a0e0400f801b02b6291c2d483a70b8a2d941d280c716aa01ec5e340a38dba1b8c45682ab12e6058c0268a8b0062093c39583a30e721bf438c80a9014610c403b8b55074a10ea39cc24f00621b7437086e316da0b4426181630e661d8407180c30e7206bc0c587068e731b8c36e8583072a0e041d2801b16aa2de40ad807b148d1cae36e86e3115a2a2c12782ab12e600c43708b6d05a2130c0b1804d001e004400a80130e5602a438c86fd0e661c1c071472b8dba1b8c37085950b0610c45aa84250e53169c2e3471b8e66208438c47078dc61b742c88583071e0e0425682b916ca032402447018e021f421d3c6e30dba16541ca8393075600541d38b55015e2cf4456803300f62de221dc6dd0dc616541c98395015e22b42c8843b07762cf237fc7030f0d1bc61108c728c6718b4319828d15cd1bb61ca838f0b2203aa374c7eb0e6d1996124861a8c2731a4646821f19c91846196812c8be71b8c36f85ec8b83166c2e2457789aa1f822b9c73310421f922a0c6ff0e35146640184d590861d3a265c5a70c190af615e87cc896b19843bc84af9052204224bc75b20e209a2244c0b1115911f637086df0dba2dc432b8b6688db15ec334863b0fc9116656d85fb16b110d61c9838f07120e04009801d22250f6665b8c4b18f10e8e37186e10b990db618881e4837b1b8c37085ab037a171a1b0c7030e3d0d7e37086df0b22162c32586510c4e11ea1a0d0c50ee10cae1bb87930dfa207c33442e1903a19a2149c5db208107c637186e10b5606dc2e341818566040e152804880cb07c403286df0dc617cc3708103030217ac2cd85c683e3019436f86e30be61b743708b4716922b941498633020607fc0f88187036e341464c86dd07260e0411d8c75043e2ae2081c6df0dc6040c2f942938dc61b8436f864b0b3e17aa095c745106e1cc2032c6e10dba2d1c36f8b4900ca18cc1498ae480cb1b7c37185f30406013436e8b450da616542c18393070217ac0f885d10ba604ac4ed806511360594129843d0c362034380871d014a01dc11f8423157201f45a0412b8dba1b7c5a486d30b16160c1c4838102c214b419686a9107a1c043a5812b01e20c4c2898b2501ee2d0a16ec6ff10110a4e36f86e30be6083c1c783890c5a0a4a081c3930712040c10942d790161e9a14fc7030ec90866334862d0905012636e86e1163a16442c58219009212ec23d8b08849b094c21e861a8093086437186df049a17ac2f686dd0b160e541c4829f00922714034813680931b743708b1d0dc62c6436f8b1f0da616441ca838f0a5a0cb43548299106a0dbc16782d10df6298449f880501de186c024843915ed0a7e36e86e1163a1b7c58f85910b1618b4318847c85330cb429686690d522074145c8371069086637186df049a17ac2f686dd0dc22c7458c8b1f0da6162c1ca838904322984167825105320a2c334881d103e1bec37e8835100e186c2b9843d0d52223c1968067053d0a2e145816f0dba1b8458e85910b1612d425d8b111612116483b848285170a6436e86e31632086453082510dc22c7416786d30b220e541c7828b0cd215dc261861b127e201c07786fd004a1d840d842998dbe1b743708b1d0c5e2c7a145c6dd0dc62c6412886e1163a0b3c36f824d0bd617b43698595072a0e4c40f88230dfa1bfc40387630c3606c421e8025111e019c05842198dc61b7c12685ed0dc20e3c1c482190c4e22ec32542198dba0a6437186df049a17b41c7821905162b7a10cc6dd0dc22c7457b84bf0dc62c6421c86df163e1b4c1c983810c660b2c33485c50b56169c40f8c751a0a1bf4403861b0432094c552888f0112090214cc6e30dbe09342f686dd0dc22c7458f838f07120e0416b85bb0b4218a41458adf0c660a6416e82e08533093437186df0bda0e4c1c78c2b04062efc02382990032072a16bc6270b76168215ec82110710a763818738849b0e24126838f0dc2167c36f8c3b0539093636e86e1163a1b7c58f862f057a05bc36e86e316321b7c58f86d3009a083c548824d065607d43b887730df61bfc402883b0d5215cc30d42bd857a174c2cf86dd0dc21b8c58c86df163e1b4c2ca858b072a0e2409b89c50a5a0cb435488350df6201416b86490e8e17cc57c8181086a2984191c2510c350b5e1c4838f05190af62cf86dd0dc22c7436f8b1f15be192c31982d705790b861878af485bb343464c82f519650b5e02686dd0dc22c743718b190dbe2c7c36985910b160a740b7820f1522093419581f50ee6120c37f8b09107618c429286a8853b1b743708b1d0dbe2c7c1c7838905262b7c3198c51053a300216ac6130b36184215ec6dd0712162c1ca8137138a30041c782ab127e02d41468ade855716441ca838f01d60044077429f826e271214ec27719650a665f486dd0b2a0e541c98b9b015e026c447428387120e04133831082a718a40a9427f99da0fdc68441f18dc61b7c2e785ea836b115c0cdc0010f861ff43774197904e1c1a0a9c6df0dba1a54285826682871d7c673839e825f0a8c629412787260e0400e801704710496273845482071b8c36f85d50bd503a636e85670b31039e0738321063a26aa073c9a706562742067c4470775026601580270052027404f816500ee001400380250206049404c82bd071e) (ReplayFast.packedGroup 6 0x2b6c2fd847c808b048c1d2843b024611642fa83a500ca1b7436f819f115e10f412981650dc22dc436983950b22160c1c080250022011c022815b151a25dc52482cf09861864404880b0e6a1bf407141238dba1b7c0cf88af0dc60e4c1c08b59024610c400e847d0482049c2d383a688fb1b7c36e8b590dc62b6c16a807d17cd10c636f86dd16b211f4091819f115e1b8c1ca85910b060e3c1c080ed02b625dc524807b16f22f9c01882d5151a16ec218447d8246019421786dd0dbe067c457825302ca1b4c1ca858307020094008815b149201ec30c80a7086b2034155c7eb0e39067e1ca8595072641a2091c6df0dba01942c8858307260e042fa85fb15b6090421a819f003a00844bb847d163d022636f86dd0dc22dc403286d30c5a0aac4bb816305a2130c334881f10421c644038123009a022402088af04a610f430c80a90bea00cc0188b3f151a16ec22c8b5908621c8222cc5950b060e9421240898246013436f86dd0dc22dc431682ab12ee0b4436984c30cd2207c41088070e32058c0328077028a22bc044808b15b62d64124842f0bf618620a2c253087a0292091c6df0dba1b845b8862d055625dc16886d3098619a440f88210e32058c03283950b22162c1c4813713ee1c0c4578253087a1c14091807700360294053805500662d240678b3e8247019436e86df0e0622bc12986d30dc22dc431682ab12ee0b442618669103e2084403843d0c3217d42ca858307260e040918145003e0074212824108b11c862fd8ada828b051404d8bc301be2f1a0a2cba701be2ea2091c6dd0dbe1c0c457870500ca10f41c4858b072a04dc4fb86e116e218b4155897705a21b4c2618669104a1fac39b881f10421f940b1858307022de45ba8b7b01c6048c061857b02b60514524470580ca094c36986df0dba1b845b8862d055625dc16884c30cd2207c4108807087a18642fa871902c60e542ca858307260e0401280150026004400780a702b610941208a4916b201fc56d4703872a16541c980b1001e02b237ec0c70df712b45b3447d895a11f2319c62720ed184629686110df61aa223ec6df0dba11f43198b66825314b419686a902521bee41e87eb0e951bb665b908f1a0118ce0648c2686bf0e3c1c4835e82af055c4f889d301f2264a0abc157145e03d459845478b52168225dc4bb0a8e0bdc17c8c7e8a8f327c1798cb889e31c0c3a944bb9862310417a8c3289131b8c36f85d50bd90b861678219a186186a0abc0f701e6290a051c2f903ad019637186dd0b160e541c480a300ca04dc4fa412b8ba21a62032c0a30dba1b8c2ca839507260e3c1c483810432030c09580b1222622b44b9815700ca01545ba80df174d055e2ca80a305c2162c1f5412b8dbe1b743718b6f0dc22db436986ed12e6130c168812b0c5a0a62095c6dd0dc600943b182e10432030c36f86dd0dc62dbc196852d0dc22db436985910b16160c1ca838f070218c425d812b01e2055c52380f516d2144c2888671089e1a9441c86fd0f9a11bc05b877082571b7437086e316da1b7c5b7821901860cb42968591072a0e3c09542e18432030c36f86dd0dc62dbc196852d0dc22db42c88395071e1ce407882e1004a12245ae812b8ee212ec0b082d1016e0394095812885c31b8c36e82e109122d72170c6dd0dc21b8c5b6839307020e241c782190186444c4b982d109861b7c5b786d30c620b8439d44898dba1b8c39c848916d2142439044898432030c36e86e30b22160c1ca83810912151c2a5854516aa291c5b2815b082212b2244c6df0dba1b8c5b78489166619dc27844898df61ce4078838907020c3c2f086330432030c05186e30dba16441ca838f01d62e9c24489728c67086406186e30dba16441ca838f071203ac4b980b515ce30ac14444f18e7203c41de86df0dba1b8c5b7832d0a5a1b845b686d3071e0e2427887db0e0a20cc31986a48df7136410c80c30dbe1b7437185910b060e541c783810bba1a5431482b5095601245b280c90ee1122636e86e10dc62db416884c30dbe2dbc196852d02c2028c3698595072a0e4c09487450df61cc43f180e50af6009405084888ddb086406186ec8ee303ac4b9476590721d3e37e87cd08e51ce636e86e30702160c10c80c3072a055c5238591071e03ac39c89728433086437d874f0c5a1b8c36e873b0ec742045ae474f8dc61b7410c86fb106a1b7c5b7832d0a5a1b4c354473b8dba1b8c41a86df16de0cb429686e116da1b4c31886a884331b7437181610dc22db436985910b161cc440e82ab12e6130c16880e1016e08645ae4739818a0ad4024473390421cca1afc28906bd0b8637d82e08e57175461547078b9e182a1d1c5cf0c19028e36e86e30146010400d8017003202240458ad516aa0b541d18c171812308482183f7183617840f0806707990e8e36e86e301460aac4b980410036006400b870680831b843718595072a0e4c0578041007e1732051c6dd0dc61b841c98381115a028c1d1800f0022005400980470e562b5484382408e571b74371858307020e540ad8a47055625cc03c8707178d0e8e36e86e3115a0aac4b983a30e562cf401987390e761d0e37186e1210d1cee5bc8b8d0dc61b742ca8583084a2e642008b548e73005c00c870716fd1cae36e86e3055625cc45683a3087716442ca83ba88631b8c36e83930702)) (q (ReplayFast.packedGroup 6 0x1c0e6848c731a0e32c461c86fb854a108e17b8c5285c30e041c782b30b3a166c2ca85910b060e4c1c481e103ca0c4400b84ad05aa12ac231841d0212041c04b8703001e07f40e582e108460d4c67244238b2a160c20e80490dc6424c57f865308450d4e683849918410b8602486e30dc21b7c3698b0f15f62a7c5868b0b144226fc52d842f06a609240af832d05c11ae62d886fb19d516c635c85b08e8b1b8c3a246578dc61b7432b8aba8e8b314c57f80488e872fbc2d38704830308546294045808a06045e885ab0b521b742ce859b0dbe0e4c1c0838f071243ec13386950a1a169c3a2473b83da075a0c0c5ab03011cc657d8655169d1c7637186e116c2195458546fb99c2124c60b46b9891e126460f46138002076482886ea87b312443d34181808a06042d4859b0dba167436f86970d2a13642d383d907260e0411d86e30b2a160c1c7838905660c34286841d002e0b540248aff0e86108e54d8c4319ed0f661738c731a0e054c67d8cb1054a423c247801b19c90b563a98c0907b20a9c62f41818dba16742cd86df008a1a5426c869705ce0e4c1c7838104722f345f6826702a614345f18be108460b541598bd517ce0a94847821f0df6194c84940458b4e01142d58c97193e327435b81808b6334042488c26895716742848462808b1ae42d3861307260e3c1c080450b6208ec15984ab00361c161c0838f05662f9c5e68bed17aa1a9e35b8102895716c42cd85910b062fbc39d8d0f082210c41e880170a1212aa022c5ab008901965b590a2808b184c2d386b907120e04187839304761c74353838f056601940228cb705ea1e1c3c140458b22160c35b8431008a1c12032c381071e0acc1c985a704760e2418786b90c260ef4398821f0d6e2f3462f879100920bd4153806518120f243b8c14d02251c765f7873b0b22160c1c783810566343c21884a70a121c72353cbe71a120e3c1c082b3002e341c2c88583095a1a9a3b7c4990f4d1ae62d586b88e971dbc340878d10611ae61c983810b4e08ec3b883890626184c1de838f056612ec3a580650f0e1cc435c8c7318be1adc02482a7002e30223d3c3a10f2700043ce88290dcd1e462cd90728f0f166c37186df0dba2acc558867321322aaa35cc381071e0acc2cd86e30dbe1cc410f8cb1054a426433b406587020e3c15986dd0f061cc435c8c730d6e019459347838dc61b8436e8aa715662abc5568a970caa17dc68346b987020e3c15986e30da61cc410f821719620a940248af115d61ae4217861920ae100a3a5cc7b0e761d2a3b8c38907020c4c2d386dd07262fbc5f3823f179216ac17c8bcd17da42f435b8ab28ec720a447e475387b20a941568c108e97343c85a8cb88c27184c5e885a70b5616a43a24181993a0e4c1c0838f071243ec0c090fc8e8b32741c98381071e0e2487d8c97192216542c88583191a10741fb8017181a12b415c82ad09322bea309c61317c216ac2d38cf118da087c1c98381047633dc2d487438b22160c1c78381002e12b415c84308e77342410f8c7a8c2716ac30947398d6e180239bc27f197233b42c88583095a30a4390c499054e2bea218c6e10dba10c2353cce5184232c424c82f5054e2bb232bcb510bf22d32309c5a70d4e1b8436e85950b22160c1c9838f070208ec39085a9083a005c25682b90c261cdc218c4310cae19543298a9e8caf1b7437084310092195c5664737871e0e0400b82b918860f6454d4613871e0e0400b82b90b06164425687310c261b741c48381061e1cdc10f80650d6e317c17a8b268e6f31cc6588c21054a0bd424c8aec8e6b20a43fc47319a0e087c63c47218dc21b742ca85831a1231ec687821f0b521074676827f157e2b0c32a86530e3f342c0ca46a787260e045f7842317ce2fb411f86b70d4e1bee36e86fb15851c762ce85910b06118c089814d09591c6624283a08cef1b7c0248aef0ce62bca021c6790cee010a382c6dd00862b4433b8ab2884716542c182d5084515d62ba81d680cb17f42fd80648dfb30e417c8d088df70fdc2d48bdc8d4f42f42d58bcc8b771b8436e80430c5e2d5a16ac59b0b2a160c16a85ad083d15de09d8573810e0004835871285ab1b8c36e839307020b5430585af04710c8e36d8322897f17fc1e1905f0ffd11f62ae86d088b3158c253443195422b6456443a7a092074a131c44d04c602ba1d2c6db0c3104de0b48136859f0cb4353419f8ad60da436841998b9e18520a1c15f085601fc093c57b0aee052a091c27904fa39e2044c57b0ae60382021c043001e02241c783890dba1b7c2c8858b09062d7c3708b71024e18dc09141278dba1b7c1ca838f0b2203bc4bb808900862e6c60080df002e308a091c28d15d103b60a18192808f1c7c3cd87aa808b142425340438dbe1b742c18381072a03b4008815b1492057c0098015004a01943708045167e10e437186d30b2a0e4c02085cd115e010c1298977024618642fa84250482011a091c6df0dba1b845b882d1097e019421c86d30b22160c404880d10161fac41187350f52199c07183b309321bea076c6df0dba011459f83950b2a16442c18393071e0e0405788af0246008400f80ed02b625dc524803316f201e43a1824115b5048e36e86df0b2a0e4c1ca80af115e011437186e10b060e042e68743084a011c0cc8240808f1b7c36e8b5900ca) (ReplayFast.packedGroup 6 0x1b7c6708cc3008619d422b8653163512ee36f86dd061610c434c43958082413a141c0410dba1b8c2ed860d0466182c10a83ed05261b841418bcd18d230bc2e283ad073a1e7c4098713010e04ec604801108750a0e02086dd0dc6176c30682150c160fb4827826705050c4e2758454850733ac6768cab0df630da0a9c78d0e2d01963ef8714808b12641d040418b5216ac02084bb06250106032804500ee166c2ca858307260e042d38425048207940208705106a207c14140418b36011403b83810726169c12081e50b06165421280650b3a0e54398881f06161a9c0a9804102b6042406c846282a7011403b8381072609040a981a50dbe1b744208c7919ee343c5618ac1032219cc3af83c70f1a1ed2020c381071e0acc37e83a10f461f7c3ae8381071e0acc0228077072609043198153034a1b8c37086dd008220b440a865515fe064c6394041808a01dc020473187020e3c159859b008a01dc1c985a7048207942c18595084a0a0c6348c790e621bf482d4847944201ec445484198f2088c683482d947201e44514815946e01e444f46fd8dc21b7437e906700911bf632986591601054e2d58153097616a418944bb80ca16742cd86df0dba0e241c086970d2a142c1864313808a169c37885830b2a01dc2128393070208e4032859b0dbe1b741c78389061e0c4c40f870515862b0455386751082343a189c38907020c3c02285a70de2160c2ca8077084a0e4c11c86e30dc21b7425d8aa7155a2abc55983130bee19544164313808a1bc441a81950eae20a43b3831319da10046844313908e0e241c08313102a1bf417c8401186d211e6468401192d20563788393070201dc11c86e30dba2ab455985f703b2325a0a9c5ab02a51bae375800082a7011403b83930702209c0a944ab902a1c7a0a9c5a9095631e442384ab0b360794032804500ee1b8c37086df0dba16542c181530506169c212881f0e0a2b0c56085cd19d6343c67b83ad0ce64292423c4ab18f212ac0228223105b169c68344ab8b5212ac02280770b2a160c1c78381105a169c212883510830acc319482d8956166c0f28065008a01dc2ca8583071e0e0415982830b4e10943198705103f14241e8463395361b8436e8ac30caa2afa255c59b03ca019402280770dc61b842ca85830b4e16a42e68425075a12ac6348c73106a0e743ce88290f5a1cc41858c7b0d6e16ec63a8c2b0c651cc62ce859b0dbe1b741c4838106221a5439884d9078e31b2255c381071e0acc37086e30b9a0eb42d485a705ce0194022859b02a6088c14186a719620a942558485073e1e744148779198512ae02480650b0616540228077084a1b84255870515f620563298b008e6301942ce859b0dbe1b7428386948ccf0e8432f87a109171ff440a44878ffa20b2032c5a900c910c6286826680cb16ac03242c58e622d42032c04500ee1b8436e86d30b2a16442c18393071e0e0425382b30b4e109412080650de210c46758c79196e3404683840115762a6c5618abf090e122c14b82a1058a199c338881f0d7e20844234065808a01dc1c083930b4e09042c18595084a0e3c1598591094e166c37086df0dba079417388410d4e195c381888f0f5e1004111843115862afc5608cb700ca3402420c59b008a01dc1c083930b4e09040f2830b10820a0c41a465780ee0e041c982410b0616542128591094e1a9c38184010cad1ebe67687af1a1d223e4478c78908316742cd86df0dba1a5418584d9050631a44208c78906b31a42008c728e0b20d43828ce4858b1b7c0228c9d043a2b043708abf0dba2b0c36983890702343c33a8673154e42e455e8313020e1d9c4d688290eae422c31782c505311bc6378821d0446325a378c6f118b5223e634848f18dd21068558c6e907b0e848298766906b0ff42008cdc904f169c12047af891e340a382c3f919e101162d585a9008919de3828bee85c319dc02186df009219dc33a8b12808b01142ce859b0dbe1b7417086970616099c5e686dd0b3a166c36f86970616099c62f8c690d2a13641738c790b4e1ebc2838c6f091e1eac84747af98e6317c6348c6d07ee0f1c3d788130ef61eac136481b8bf217dc38f47878f0e1e7a3fdc8130ff51fe63fc827f19f120462738807a0da0f1a3fccd0f1a06310467c87c389d242aa3a1c6b70d011cde27683c68b630bdc09742e18e86011437186df0b22160c1c783810566169c35382e1094e1c0c00b82d50b6201245878b0b0e6e1adc2fb85f90e3e31ea39bc381071e0acc02486a70b22160c25387031a1e31e465b8d010f8601242cd86e30dc21b7c10a85f903ca2c5c58a82e700cb19cc032470387020e3c15986df1a1231cc6838cb119f60a942478049161e19d4339908e85c31a9c1c0838f056616542c8858305c208543818017095a0b542558049083a1d143e886b70e6e33e23e8c381071e0acc16a80490dbe34246398cb106a62c3c3e1c67518a51d161c0838f05660b5402486df1a1e341c63c8cb719ee0fdc3a2867516051c0e170821507020e3c15987030f861eac2ce859b0dc21b7c1c9838f07120e0402486b718f632e40ca875710521de4134826f0c96343413c8c2b18a91f0e21187ab802e0b52353c381071e0acc6728ced19d631a43538caa8f231adc3c3c8130ff618023c1c1950ea71bcc3ae44239a1e31e465b84231879)))) (q (q (q (ReplayFast.packedGroup 6 0x18541d0478b8e3a1e2a3d9c21d03291ebe82581d48f570b9c3b847a9800e35123d1c27904d11e7600486f28f3708740ea47458cbe196c36a834f0e8a1b023ccc1a503091e5e1fc905b07851e561cf878fa14e114a3c6c0df000a034485f84aa8f031bcc3bf82688efb18643da83c28eef001430c476186061d823b9c2690172114a3b1c44b015d1d8618483968d8b1b14305475f800a1bca30ac3ed0cc21ad430a46b9842a0752030c09b00061bac35c80608eaf0bcc3a8c26b03ae1d3613781e70311050e1a881428e8b1fa442547418ec61332393c2690e4e034239fc6b50cb51cbe27484568cab0fe41d0461182c2184214cc6d7053111462fa8654833f1b740cf412982c204a20fdc1fb08a10b3e36b82ce8ccb1b6c33246698db219a2096c16102591afe36a86be8d831b5436046a38dae1a8a054c165015102960b280a48c371b6c30d40e582c60392070c16301c1038e0b180e28d4b1b5c35246a98dae1aa2350c6d70d411cb63cd874c8e4b1fac3eb47238fd61ea238ec7eb0ea118663c686188e2b1e343c0470f8f1a1cba386c78d0e491c263c6870e8e071f7c3a046f78fbe1cb234cc80b0d311b9e40587b88dcb202c3b9466f904219ba369c8210fa91b4641087cc8cef20dc33b46cf906e1eda366c8430fb51b2e3fe873e8d771ff439146b990261c32359c8290e1116963fb85a48d4f1fd42d246998fe6169233bc7ef0b4919be3f885a48af71f9c2bd46578fca15ea329c7e30af518ce3f0857a86ef1e5c1bb462f8f2a0dda000c6e50001186637b8000899b1b9c000414782be051a0a4c15f0291029e0b280a68297057c0a5443988720c8a23ec6dd08f905160b28144849b1b6c12640cf899a033a2f9c4470e8d02c60b680b0815f05b405740ad82da02b20adc16702b503be0b580ee81d705ac07545bb8dba1b4225dc6e10cdd05560b3815482b3059c0ac44278dba1b3a211c6dd0d99108636e86ca86fb1b7c359426382da098a09ac33d02690db6410876086a709b412181d685c30ddc2bd87ed0f310b563c78376858b0ddc3cd879884ff09b4133c1d9048743c43be423d88ca136422a4225891e139c8544093884e16042104049847a0df4121404384ce010438b81bd00861a9c13380430b2a160c1c98389070208942f08049084a090440f836c809308942f082670082024c1e885f304ce089413f80930bc2207c1c483810622079410a87ab07020e3c15980492126108c32982c50bee1c72049c381044a1784133838905aa1424188809285ab08942f083cf00821b8c37085910b8a003c067409381260792149c21503c909fe0218c730526010437186e10b8a171c1d681a501da005c1a942258baa16540218583083a099c02083930702089412086770e0a09fc16a85f3008616542c1841d07020e3c11282b30cee1c1417042d587020e3c15986df0dba0b5414982e1090a0e843ce88290f5a12ec67b884115862b3c3398ac08977010431986b7044616ec63a84318c4e1682170c041058a31e4420904e85270a4c63942d58dbe0124581867315f909fe1c0838f056609fa112c5950086160c20e81cd0b22005c25682d519e2341c6848381071e0acc639829300921aec03b86d3002e0b143e8835307de1c741248619044a200c421877685ab0e041c782b3002e1d1416a82c500920fdc35b8cf884cf06f42c88583094e195c2ef80430b2a0e3c1c082b305c233946558ceb18d20a9413380490976107416290930bee194c38e42e18cae177c1c0838f056616442c184a700861654170862f084a0f442188c7318f22f3420082c48c5f005c170865707020e3c15985910b06129c02186e30dc21b7c35c82d500922c345878b0b0c5e13642188c7318f231bc2fb90aa8c5f177c36f86dd0d321a54185862504ce18bc63a42e18cae177c1c086710086010437186e107261c54170830b03ca09042e285c7002e0eb40d286b905aa03b232bc1bd0086195c35346ed887a15ec3f3880b1012093232bc657037b010437186e10b2a16442e281bd0775195e2c180430dda164425387030cee195c200888f04460e52376c0190b22160c25380430dc60e3c1c0870305661bb463d8cb91a1e1ebc152804910362c2a376c0430b22160c2538703002e0e041c782b30b22160c25386df05aa1ae40248b0f0d6e19d433986ec8e631adc66a427f98f632e468782a504fd1c5e2ef86fc8e2b16540218583083a01042c8838f070231cc63c8c6d18f60fdc2ef82b3058a129c37ec6290b410b1637e86e10dba0b12389c68121be1eca377c5d50406078a32ac70507ee2f822f9c45b0b4112ae377800084ff012468486e30dc216542c1841d19f22bfc13f84aa85c3099c3fc429399620a946834283813602120edd0530ef1010e14185950dba010437185db0c16160c3068233083e0fb414986e105c22f3463480430a1217141d6839d0f3e204c38985f3042a076c328c1130272021a021c04105260b8463486dd0dc6176c141860b07da1b7c637888f07421e7441487790f7e115c22984d908ca010c18586988087317c02086e10dbe31ec021826b04de194431585a085c30a0c2ca86dd00821b8c2ed860b0b061834119841f042a0fb4149838f07020acc25d839519d633b465582a5032a1d743ab87df10521f143bc86550a120b8437dc2e718a5195615280490dc2) (ReplayFast.packedGroup 6 0x83c0c44535829a1dc409bc10b0a6a04da42cc873018a21624b9c3f90f4d1c6e38d80a692df01e41a8814a92db10dc291865692d343941ad81590946157c23145c18c8e19142e085ea841708341038314840b0814105831492cf10441e649618b5617224adc5d9082e0f324acc4450ab610924abc3e5041e01ba4a7c94f12a7254c1fe84011fad254e7ee83f91fb1253e7058e0507ee381a4a6c1b705be061a4a1c1fd128525260e3894583fe06124a1c1e103c623e449749418bc20d9c1ae81e486c7159c1b1493f8ace0d74211492f83fa07c4493892f031124ce0f181e1030a0624495832f126524be197892e927b176c0f0493b8b5a183a499c359125f095c18a492d8a7e04da495c18905b606120e1c1c30309249e0fe81f105b60622492c185066e061a490c1b703092476273845691b7159c46d49198d6a1a7248bc5070fcd24560f2833103c124461fe83c6867f177c185812b03c6043c19f86ef026d0c06100830103c501c610186ef00e20ccc08381328acb15940ad490d8bb62432487c5e103c5235e0db85ab0b951c3638687c6913b12448544881861e042a3bac16d113a059c439807f1102235c062884701860e341bf877491af05b40b3816b12b6216403d88d68a7b17b42f7833b0a7a0df2486c22d03c905562b281549217034c1d0870f0f49242626289078ac20c5a482c507079d240e151843a91ff17741e744d78bae169c12d436386c6108a077c4d705ca03ba075c4d701d523f6116838e91f307841ac81e291eb18742d3884106ce182a420c5a70c3a183a3b0c5310a6e11822ccc07300da097c05744ff8c3a17ba020c041108104c60208130872f010427f438380821d8218bc0410b310c56020839685230c541bc8316851f0a441c1828e91e707e40f048f18cb21802477c4d907da0f42476c3d307da0f32475c76908a923a626c86c2872b0e5452048e781ea27420e9c84303a523463fe826c909321241d248bd88220f421d4c55706aa0ea2066c7e5217e0332414c989018a22f23ebc28d03111d2e285810c8dc725ec50780f714151b7e2ef830b03c5196e17c81d881db126415680ec8b2b0a8c134458b875a0e72244c5df11cd0e5659780f313dd0e4e17a827e871313a422a43818a120f3a032c065010d0d7e1fc90ce83e307f40c241bd8d6e196a081c2a50e3d010e2f681e707a61642020c043020608541c9838103e206f411d804107da06f465e839518c907c6021838903e2426c021838903e20d7a021c5d500861b8c36f85950b1612242f586dd84060faa020c0410dc61b74383473186161bba395c1a5105118c62e785a08b231f5c1e143898206010437186dd07260e0411d82390b9e106c30540438712174c0818393070218c4021872b0b21010e67e80428e0b04ec043463180821b8c36e840f0c15010e0218cd08b071d2c0ec40438ba6040c1c983810b0642c43188043047e1b8600c823a8c63174c2c190b102060e4c1c0801b004209022c1c58302060e4c1c08389081e104411f459183e208ea2c1c72b06bd11e61118190874717542d0438f8baa080c0f0410382060e3c02085a10ba23362081c3a302063322228c28b0ca5040e0818cd4839741943b6410383961adc0108102871f072c010838f08a2072c2ca85910b16160c6328223003623421c7c1cb0042335423c810398ca0e3c1c082b30206329a23cc4510dc61b8436f85910b160e3c1c087310c4a18a41598c65194e335423c8cd1054a1c1455086311545239e18581e48e63336439884508e0b2c142fc8a9c88a30e8c664443b8ea6064a0e5c1cb07460e2467281bd18e611445f386e10dc601042e2800f08751146021870508a123961fb90ce8de3000c30c44518de20e520e5c6e10dc601042e385c50712010c21d81c7001e114485e81cb197911460de8c6483971b8437180410b8e0e4c1c7818b072a072c007845091c7000c379484985ba2122470c5d104b523762e983e507990e262e9804300821b8c37086df0b2a16441c983890b8a17b42f585c707760f940e382128747010437186dd0745236e30485ba91ab05942bd86570a821ccc053836f01c923465eb8bd90b31233e314850b08c11e4e3c9839c91970eb42e448c58cc6197a461c3f7078522ee10f87b89173076c13448b587ee1e9a459c185030e079c13782ba8f730bcc3dc48af89261e32384c0630e121ed20e7c1cf04d522b637a81d6914701f4053489f890a226e28587e6911f0a9c136484383ce1e6207ec4ab0d9603f2420c33704aa0e5a363c5d7046a1b1a41bc2a504d120d637a81d4905b09ec3c0482984de061a410c48b0eb518ee31d86689037123c1cf419d833a1b02142c493055a1e320e2c1c5050a061a405c493101520563b6877f0ead204e10f82211e4e00646f147d78fae1ed2405c2a70f1920261fb80448ffb41c425547f99a76001472947f78d361a5c1b1847c85b30b6425d42bb83ae090e121826a856f0aec1bd82b68feb0bcc66147f381f2021a3f8c4d9090a1f9a3f7c2d70af513fe27a84ff0b311fb60068e668fd73e1c10e8e148fcf18a423147e5800a12aa3f1d0e308a904c60868169026216623f0c46b08a51f7e87183c680cb01943b647db8336114a3ebd0b703a91f5611081d48fa3001c37947cd8036007c6e247c5855a06523dcc2a504fd1ede26c83c68c2b)) (q (ReplayFast.packedGroup 6 0x26a408f83950bce1a8c4ec828b086e14a432940f58db2057419540e782ce05a43c78a9113f602a452581571396262c1a380a113da05ac45f82d109861b64316815d05da19d419580b582d205b443289cb0f1e092c12989a90bca047a054ca9113f61e3c2c2816702d20dfc05480b50cf22a8205ac78f015203dc0b3816b02d203e445880a1131e0b4426186d902da216c54889fb0c5a16140ae837f016a260c21b851d0cd2208c41282dd0fd209342a4898d02ae187421340b582ce05ac0b488b1131e0b44261862d0cd205a40b6816710b62074411828b05ba03d44c885e3049a2632054c0a1152218b43c7816d02d222dc47384c305a202a442f80b501ce271c334881d10460a2c16e824d139a178c46680f58a3e1a82073c16702d226042a5816d10be22dc16884c30db2057421b851d08d902d60b38169015226042a5816d10be1e3c45b80a111ce0b4426186d9152218b40ae84e1016a271c21b846c816b1e3c270816702d202a44c0854b02da217c45b80a111ce130c36c8a910c5a057405a881d104a0a2c3f4843d139a178c2f388cd01ce1aa205ac78f116e028447382d109861b4c54840a98f1e22dc05088e705a2130c36c816d02ce057407a852110de02a446680b509da139408e8a230bc61bb4514411d886e015432986cf07b502d60b3816d10de2a444fd862d0f1e05a4334882305ba093451485e30bca01d451186e300ae2f02054c78f116e028447382d109862a44316829881432a444fd878f02ce05a4054811d116e0a0407a8a4b02ae028433980b5144a02dc60240b582ce191450c80b5180902860b381690f1e27ec08e828101ea292c0ab85490daa05b44378521116e18b40ae86410c86289450c84bd016e0b2405042818f1e047445b89fb0c5a05b40b3815d02d2217c4c08a4b0a96055c36a82810c82190c4e489b50a3612f416480b90143301427684eb17fe11bc2e988490fa61f2c5d1829d0ca60284072428182ce05a44c083550a9605b442f88b702d62334339851f0d4220cc41d912d05ba1b042fa824d139a16fc2de8aa5132d04764fd862d0f1e05b40b3816902d603dc07c885b1162292c0ab86790a920d2408e899106421a8c419883b225a0b7436085f5049a26342df85bd154a25e208ec16702d605a445886410c86261c4bf80b9180902a654889fb0f1e16140b6816702d20dfc05488d9023a047c36d842302ae0d242e1886504a60934140880f100a0a2c221832106360b644f745c38db61e3c46c862d02da059c0ae80f3063e21d4129824d101e2014162828b059228743218395145a1aa2221c62d02ba05a435182c513de0b2416cc643136d0a060b381690f1e27ec525815713160d1c46c862d02ba0bb433a82f70c82190c4f189b7059202e42219125050104760548a9113f6047208fc16702d227ac0798a3c823b059c0b4878f0b0a0dfc211815711b205b40b5861d0b7e16f4025811d154600c401b8894823b059c0b4899f01e62812054ca9113f61e3c0b381691496055c0548aa7165502a60b38a2702d21e3c54889fb1496055c2ab86d505b205b4448816b128e272c0ae8253087a0934406880f0556047453185c3164200cc26080a9023e1fa208ec031059a02a408e82c4954f05b4448816b128e18742df85bd14c62a96025803115472e7c5ce86b7172d27b63c789ed16590e563c7816702d20e52550c42302ad2a465488ccc953f123c27481b495230e342c984bb070e0a3454841df83fe077a54ed0890c720002548c78f02ce05a45488a9d01ee03e44bf8635131d2a760b3816913da18d450e80f3136d27b60b3816913d92a463c78a91165a18d45704a9182ce05a44738635143203d44da48db91b604aa533c5d114cd29b610a809694cf187485684cb14c31a0c2f54a5b8846132e2e7861d0995295620b878a949716141bf842294830e441bf82390b5e08fa51fc253074928e62e790ac94571adc33049cf8ba621261f283ce8f1f059c0b4810f18691ba60e3818486ef1e3c1d042e1891e040a0a2c21d0b2105061fe82210b2104f642486c0823716ac88340e1827a10f412982e106ee046c08f82ab0dd2051409d80e0827b094c0a0813f027a0ddc15586e9147d0b660b38a2702d20d541a6815715de164c2c2837f14720b62369c62d0cd1126e32b86d30935239e0b38169145603d44e748cd82ce05a447348b782ce05a40b588b701ea233251fc145022e03824f6c9ed01e628fa516c0f30a5a290246cc16702d205ac46c80f3117d19d60b381690cf219d41ca467382ce05a433988e791ce28b2524c2f709da1cdc35b8712948f3d742358e52948708842ff4a398846135c2dd4a378bc20f32034c069125902c612f80b0945f176c11981e494270cdc1444a0f8ba21a72032c06503b1282e1e7843f07a127ee2e886250d561a6a4f8c4ab0d7641c44edc0c101ee09aa499c3fd100d15ae2b58422845f207c284859f08c5089e1178227062924262ea89328ec310fc31487610c521f9c48484608f1717641e842fd868e0bf43c5814893a706dc2e449d185ce2b5a4d2c16d02d201b2480c16902d6240405b89a4938b0b9c135460f8b5e08b430746e182da059c1c8837f0dc2025a4d5c0db003e129a4d3c48f092230924ccc4910546423a4c9c3ad034a172a4c4c27704d525d60b6816b034a00c40258b7290e7) (ReplayFast.packedGroup 6 0x2afa550c5d515412b0e2ea820105fe078a130c4e9078d02be13080ae8843158c21044f98ba613e255fc2ad11b1160e35b8582957b079c4564ab991ce078a267c6ab099d2ac62329088951f1ff43fa48cb834a232a480c901151d2abe1f285f0955b080c37789cf07ca1a2c2f84aab90e60c64553c26f034a33ca552c2e719852a8e0cd83128c9f0bcc46844cf8c9e192c21384ce9543080c1f285ee953b1d4c84549818d5626044fd4a938d56193a548c13b04462842531c2a52115292e84b8186947f085416448d989ce28ac46c8456947b037c06849f18de61d743bf89f08f070a8c10f8782946b14cc2f547e389d21f8c21a48d185462342516c22103b113e6203840d062e0f8c27c83ce91870a8c4614a2985ea2342461c2f51185289e34f85f0944b13a440346f585ea1bd2511c2f50c251d5e3d887b520e242dc3ab4a1d89ce24ca50dc53d0311133e267847a94331c5441b4947854e251a50bc5d70df9281609d89ef93de12aa474c13b11d212aa4f8c1930e5620da4f7d0bf01a527b62458a2a93d7088432d49e3a0a2079c32049d98442184a4e6c5d704b5272e863814b09e313c442649b5843e1bcc3ae876d1369272613689c7842a0b9c0ab496d8f8225b43e349b7843e26d60ea8843032126a60fe8188933f177c0f249978eda1dfc3a84991862a089c0eec30503b9263e15681929317177c12d49438bb6250a4c0c69512ff0d742dd4979928607f42a4496da0a21c543ab49479d560a8c784492f8bba1bf2494c2f305464132491c2a30f05242e13d8f668deb1bd485c490984f6241e151878083030e3c0c086ee920b09ec13443e982760bcc03243e787ce0fa247ec50d139d1bb6376826c8d73079c35c48f58a1a0f3a339c6f30ce523be110883491d31b2c08048e783c20606173818091b31da440b48cd85e640fa464c2a321150cae3ae877f0655230e10f8c52917f0a9c51548b788d61152458c3f9100d22560058891801a35fa437c3f920b9219609d8de290bf1244397457787f215da424c2f503b121063da88c2904b365440ec00b0012394a13ec27d15390cf619e81e28f1f002473647639b560024745474f835e0a7c40747498e22020a3a0c00d1d051c36781800d1c951bb608086e58e061dfa28dc27b0a351b8e86e839c8da71264153890a8d9f3d14363c00d1ced1a8e743800d1eb919e620082230aed19d628683d08ce71db43cd46479f5e3c8c1798fd48c8702ac035464185e6075a31dc7a711de06d2317c7a50f8e0e9225ac2a70969184638680c08c1f09ec05f45e38c3227c43e384548b8712443a045bf89d20c022dec007001a348a2cac491074114fe10f88348267123c1d0406f80d601bc29f813289530c543a4859309510fa61f483168aff005428f456b80d61d8c039454b84c601ba21ec3e5087a23722a4c16902da01aa28fc339066e147c1c28339066e02bc0354529898a120a21ec55b11fa10f42c484248a430cdc197890e8a3f01cc225806a8a370bcc135451787a2282c48345158afa15fc24144e58b12163c24144e195ba285c0638922898737546eb83f71ba503162618a1b018a24a2261c0cb01922322250c36502b5120612c80ae88ff042c2894443845a2452108c21104120c5221ec55b11fa01c42228424886f0b9c377443589d20f12213c52f0a6e0f3a204c2790b290f8613c883687b710241f083cc8753128422f43a5874223bc22b4395842a06421b4c50705021d841e8435589d241ba1a4c4810b0e11fa195c32504d90ca617987fd20f10c960ca829385ce0a4a190c3ed11d10c7e28389ce863b12443ed430183361152176c6db0dd9039e0b280e685cb057c1d442d986b224ba124c32d0c21047e2d3811e814b094c05240a9849202a2094c6d70251077e2ea81de85a3176c30742cf83fe2422164c5cf10810a762e788f48533177c18042818bba2412125c5af0d8d086629682ce83e717841e74069867a01a20aec3690ad503ae17280ea82af17840f2412189b21214231411f8c3a171a08ec2870305029621e80a5086a28fa08cc5170afa145207bc499073d03d63fd875881c3095411c40b5866a1a241be40a98bf60e92050c52d0d5101d63c7816d02ce05740b4816b152218b44fd80a1015227b436c80b500ea289c4a388911496130c0ab855701c20ca4192812102320cb45498ae1165e191c2f48b2916461d3c4b640e18152059c03a8a2702d21e3c54889fb1496055c1aa80a113da05ac4a382d1098605b444886d90c5a05740708a9304960caa070c0a900ea05743c78167144e05b444880b502d6251c05089ed0db20b440b48a9113f6292c0ab83550986038459585570c5a17942f38395164614b4354843708a101d605a80a1015227b4548862d0f1e236426182d100ea0a641ca40758f1e02a40ae80a113da02d418f88d905a205b40b380f310ea05a454889fb1496055c1a480f5023e1b642f185e5146a1b8c03a805504962f0431782f90dca07ca07ac6d901cf094c21e8218816b028405489ed0db22a444fd862d0f1e05b40b3815d02d205ac4e58865117e262c26182d11496055c2ab80b5063a0c8418d89a913de26dc2f4864713b2278c31d896c816b039c0b381690152262c3c78a9113f6292c0ab855713960d1c05089ed02d622fc16884c302da219436c862d02ba03d41258253016a))) (q (q (ReplayFast.packedGroup 6 0x84c00981e7004e2e7464d8beb19fe075424887750eda02643794027802605b40b3816b054e1264390858b126a222c42384cd004e2dda2bcc5930b0a12b41bf838d056a05b40b38ca917b633a46448cdb182a337c1538493108e15e2345c37f071a0ad409882130c0b06dc2d581a28b17414c257865f0cc60e7c1d688d68af30d4c0ea82e70eda01d482f87b6805b0a8c1568cb4805305b40b5802d0052214a287c3f9080233ba20ec79b047741243d942138476005c0f3821318b2301c62e841d185a0bcc320876b20e2223c63b441d980e317462c816702d231dc153835305ce042a109c693197608ec20e821302ce05a42c5887f021615e40b3816902160b9c26c81e702da15d40eb83d30eda417c1e385cf07da025c34585eb0c0a143a345c38706fe1a2c187487f8b16084c2c2858d0ae214442c8c5d72165162e0b38169070e0dfc03a810d061915e6605888105ce1364649899918f9107611d869302da059c66d8017083a085404b83ed001e2e3c60c8bff0eee1e940228cf4883b08ec64790590eda2ffc3af800f171d08ee34985850b2e107c1bf80e10592084e349813103ce16141c6816d02d20e1c2cb839106fe107411d86e1041e15e46478c9521f62f3c5d88213044626b443f80550b2115e6098820f0b0a165c349841d0dc20e441bf823b03ce05b40b48a9b0af2162c6718c7117ca2ef41fc821d12e9162e2bc839106fe08ec0b681690426162c5e58ba1043e25d64d6805510fd162e1c8837f047605b40b4816b142a07544d6891310fe1d9c02a9053208e2ebc5dd81910b1625d254dc5850b2e107454d8cee8af315e45ed814119c516461c8837f047616142cb841d071a05b41c3816b191e325487d8c89179e084c2c8822306be0044489887f00662e1254dc16902d6336c6358bdf0802088c33989ad122602cc5ff487d953621f403d8a108d2716a45ac850f91022d642c2816702d21634086850f0d264242440c16702d20e1c1bf874b11012d661bf8585070e163418680750a2614445abc629212111fe2c2816702d20e1c2c6837f061e11fc03a4b47984a301c1528c0e942b0e341c3839106fe088411190fa84270fdc1fe8bda8397072c0ea413182620e441c389a5042515c62c2858d0a262d1a098c391070e084c1e981e7142a2e240098cbf1906003c00a813117ae32ec51c8570942b31140038a1496ab16140b381690b1a0434085830b0a1d28560f383d3197e320c30c86f30f6a1db450a4b518b560e8a5a7c49103691b762cb858d0db92d362c285970b52169c2124857806e215a5a4c5b90c952d1e03a838706fe0c3a50ac3c503ae1e5e26c82e700e904c62c2816702d20e1c2c6837f02621a4c314830f08fd1a4e2c2816702d21634288850f0d26042a098c5930b0a059c1c3859706fe01d4098830c8b2316446718bdb028232222c8c38d02ce0e1c1c8837f02d615e464a90fb179e302c1fe82230f2e244c0638a148af315c45f28bcb043e0fdc2c8457187f205042c8821d18e10ece6fb8df907ee37d21b9c4c50a720c5a1b5c39b076504f62bc837306d615c42fb813c8b9318742d385c8968b11241f541bf837e061223bc47716612d0e00484cc84870bcc12186409683087c0c8452f8d5617444fd86970aba14bc2884b3f85e61db43bf8641167b05e413544e1800619ca062c0c509c106e611581b903451a762ef869c960308c45804b2b965613a42759000965740242768ff8884f109c5954b338bc20782426c7350e710cf619e810a8dff3e1c7c5846b1ccd0b1e18d82c685ab1bfc42642c7858e0b52598c62708c12cbe134877920a603da362c5ad08321b1205fc0df000a02fa596c59d0b360f3c23084630a6e2cae26285169653282c07483d0964b1ff41354b239f52088c7be4b1d84aa2c72590c21d04463e72141d0d10505063e0c781e7034a060a395c9030e56241a473c1ff11cd27263ae877f139206520a1c55502850bb60b282ec81cf1b6c07342e58daa0b92556c5d3155915fe00d857e86d317741b444438bb6110a054c42f01510f6e2ec83da963f0b9c0894b1d82260d941204b1b8446248a58cc417162b08cc1644b13810e1364588c2e7161f04e40894b0d89b2044a585c21d12452a9e0c48aa703092c2610e812e960308a418a4aff8c4a1744888433186620c3257ec6ab0d29239e2f088e7121d2bee0db831895570a8c55549c78ea60a8c46889c703292be62d585dd04b52bde149888e95eb0fb41644af3838e061a578c6ab22352bb615287b295d718742e24ae98b463e7a573c5df12f1180e2f586030d29133e2ee84ce95cb07fc570c6ab0bd9133e31284ce9197037406d4265906e0994661468da0a6411c1ce88cb0321182e1e8868d0c152a4e3128a9291eb177447a46758bba19d256fc1ff0dbd1b6615687b288db1b6423645cb8cbe0eb433185ca949718fc2f643a7843e074a05ec161017909961378265149502f60b180bc83a70e9c137826b0ef21dec823905103a606421d3c187031206940f383a703212b762ea85d31f6119f636a86d70cf92b6e27383f71139115e20b82c886430c8422b42498cfe1b5c12480fe816b2abc37789cf0a6602d2557c5e104062aba21ec43d139d2b66153849314092b5624787da95a3071c18c4acf8b9e17c2566c75d08f12b2635585ea8cf71adc33d4abf8926) (ReplayFast.packedGroup 6 0x1560138053026200a45eb89a5176a0ae40b38169186a04ec02a898300bb045c5fc40558572009c029813100522f5c61a813b197e26945da858502da059c2c681ff188a002c2668711009e015404183bf07fa0fe443a8cc7197614442d68716809f0ae425586cb009d014e4d28bb500a6009c02e8af11999017665185930b1a18b418d8bf9090609ec480405380a601746418027071a0e1c0f68c4515e21f5a02ec027057200a436f8bd7027630d202cc0310101015e0b381690e962d52029c05300b1013e09d80fb0f2e013a029c16d02ce05a402b898300a621c202bc16d02ce05a402e805710b5016e51b86e080b305b40b38169141a25ec02a886c80a3173c86c404f827603f2013c12f0572009c1c6816d02d20dfc651805905623184151872105ce23440368bb500a2222402789b880a305b40b4805b00a2217202cc02102da00645eb8059197e04bc0b48cbb07f2209c26c83c70f6a1864036801308b5016665182b900b204bc013838d02da059c0b4838707220dfc0b581f3146e142426c83ed1982144c5eb830f042a055c173868b18c200842548cbb092206d4847882910b201b40278bb48d170ae44cc82231976103c663430f8572016465181f309b228dc1f6812f0a123304289839106fe0c3c207868b18c2090415186fb02ad1a2e02c8a37025e07cc28484d907da33042898bd70ebe1a2c0b6816920c2004c5da845b17120a0e14186ea8ebf0ae465182a719a51a2e6518c450d162fe40068780861f0ae466083ed061d144e15c801b061d04be02c82b90b0a0e1c2c6837f062201d426c8513146e055c1f68215194630d466b82f7195e2f5c00c812f18c11c860b3816902150c3e44e8cba80b30e1c1bf830f02ce05a408580588ae300245fc405980b226945da4059870e0dfc1878ca3190630d438c857100ea136466b872100b219fc2e98a2680b320bc4188703216e03fc0eb80590de51c860f380a30eda2fe438190548e330bcc17a8c3e8df308b449e46bd8c4e435a18dc62d0e41031e0b38169018d0bf61f6881e8573009c609426d84f61e22079c27b1649031e284810c805b009c61a8bd711d2304a014c00f0036031c0148019004e164c2c284ad0df21d743bf88170e3203cc0168c5d054e31da079c7190bbe19c40b38019071a0dfc01382b900ee07340b4826d05ce07945178215032a317463b8c71093219841348a21137e1af418d80f305f909b61c6837f004e0ae43af826d19691d7e0b6816b0932223c445893518ba00c40c947198032177c0138c25180e1c640ca821503ca2a94607471980321c6237cc6f9018d1c660138b468df31ecc3794029818e00a437c875c8053009c60a801918ce32a4151838d06fe0ac42ef8ce90e32064c3bf80290de51c6657b87c48df31d7c5fe40c7804e2df40b380c702da00645c18b8705461be426c8507171e006c5c58719012e0fb482e802716fa12645ce471980322e0c10a8233032a2e5c3ae83f720c91be60138b7d00322e0c5c382a3018e01d4173826d0ef2414c82386f900362e2a37cc16d02ce065410a809707da1c643f340c7804e2df400c8b830bbe0e341bf816b17261be403a82e706160ac45c38b81054609b438a80c7171e006c5c586ed892218ba063c26d0efe1da4274872f0dda031c49b46f989b22e4c00c8b83004e2df42ef801b17161be41738999170d1be60138b7d00362e2c2488019170613640f282150ffa1be40ca47fd804e2df41568b9c8f67000c003800502da05a45d1906117e91bf63a981908d270ff41304599801607b4456447f94a229dc03f8a0888b7211c5da423b847642e2013cca30022009a109c38706fe141c03a88810619009e00e80170dfa007c0138c6708fe059c0b4838706fe05ac10987b301b616642c5862908b601d408683108b332f6c633858502da059c2cb839106fe338c1208425044621f22c5c5d92159084e00f802718ce11fc5c58bfd000a1bcc3bf8781042609bc13b81310312312223fc027054a162a109c26d05ce1ff403a411b854a2412037c2770f01009e013801102361bf40b381690b2e0e441bf816b003a005c34980db090a116c037859b0b4e090443f847f0426078436e859890ff005c37e811b004e00741c3837f0a120c443fe8cd318c230d45eb8c830a1f08743dc406f8b42174c1d1847e804f009c5ab86fc804f1bf408d850b0a0e0e340b6816702d20e1c2cb837f02d616ac2d382b301b600442428017042601bc2cc86dd004d046e37e816d02d20e1c1c8837f00ea209c18683110c521f9c2ef8485002e004408d9107169a169c361824103c21b7403682138426211c3d3850f17ad211e0018b8882371bf4314811a904f059c0b4810c8ffb1bf42c2838d02ce05a42c6839106fe05ac15980db08b6042c3fe851321ae209c0ab47fd87220dfc8838827133d1ece1c6837f05651e261738b248eeb001c3fe4721871a0e1c14646fd8b2616140b3816b13561a4e1c6837f003a0aca345cbf904ee31122c5c01f19d1084e1c6838707220dfc3c4413184260064013c131004d15e631485ab212104c600e8212804f084c010837f071a0ad423f81e70b2616142cb8391083e12b43458215047e29042eb86fd0af2009c5e28c19181630741fc81d5134e20f2013c2130026009c6568b8717a632d41fc84990eea02643d340278262)) (q (ReplayFast.packedGroup 6 0x1a9431686710d2e0104083834b027a11c41df86fb0dae130c32c899514ae1c6c52c44c389862a0209eca73150e29a453d8a85150604f42a98749897214c238ec5c90d5617442f583570c4a2a4c32482df0d4a1c641f546fb951a196452f46af8b921aac2e885eb06ae1894549864905be1a9427689fb13020d742c086ae86af174431286fa844f1aac2e885eb0c4a067c22f822685671fdc1ab82b280830d6402046c9809a0faa186c6250d56192433585d10bd62a4c352833707be0f8c33a806b0a0213b44fd86c30d920c3235fc955016e2ce22fcc867016e2292202c219016e2d6a083c1070269094e1298404877f17e453d8a591402032c1df45f989861afc422884b05161c743838a8514be282423f8a770196038a261ca87151a29e454589a309621b5c2178450877f2a045008a4f071a29c20cec16112c62594489893112be0cb42fc824703390ece26183b3022e35e46bb8d75077e35c203cc98510c201e44d64721896214c238dc4b908a11c1e29286a08a631b5c29287068a2314c4288858107d51c6619b820f05111c1e329828b0d411bee2be853113011b8606580a88dbb0d9c02046af825e0faa202c2c1031a1012113c5d10d56189434b84ed0a62157c084851083f714c42ac806a81df13b44fd86c9044d01fe0fd8855109e01fc42840eb81de004407546a58ba21aac2f686250b6719242d988e0833b0b040ce468b89d224ca334c3fd0fe6244231bca2d044221343b3403f863200fc4ab40b18dde02c41c744c58fda3c9a203c50907020f2c2cf840d080e1184231815b098a14ec035456588f241243ea448d854a064a223c40108f2088c3ac87fb0bfd0eee22384d30775023e18584890226023c1b2856485ab38f431b8e44855f3b8476e846b1c75032632c834f0586032424682d5055d123632c848c8cb726f44f0865913cd18de2478e40871b0d441c6454f848e00c4451419d8daa0672238c54d0a9e29e21a5c471069e0d2c52946238c46215c4494623806a00c44a5418385fe060a246c34f091913b631285d115f90f9e2d383e681770bdc27683c70f621ed4365907101fe09ac05d86188b2f003469040958ad20254250444584f21e02046c4450119164e24784528b1f123c33383a106ee18dc45c458d85ea0aea2c3c44b0bdd098e2e788dd07ca083c4ab841704c617ba2c2c5851a46000c6bf45858012001468842b5856a0de414645719aae001474145498b1e44da28cc09b0e92133228bc58f0b0e0faa15ec6a5057a11ba187c5d511e5058e0b1830e8903156c21f806a8667134c25d41db808a076c447410d82260434199892c811b023424045138a2606420adc10d02b6044206cc0d90225144e03e803c8983439c70a4439808a12643d0848b117d02260b18527016e0222202c439006a1d3a1c6c55700fe17f44e540a9815201fc1a8838c829710bc2fd80a920ae1012071c34d0aaa052a019c0330586130407144f986220a441ac81e089e30d9c21144b783520a941bf44b584f20dd61528780862f173c357831686e30cd403140e591aa0dc41ba871b01c912a6171806289070a441888359071d028619680a088b7154c21687e888a30584296845104310b2e1658668884f3fdc17a8fa282930d1c0a441278aaa049a0adc35b02b50f9e30e8706879319d4244850d0616236a1dfc3f7043e42ba1cbc4b5111d066634081d90d6a08540cc439189a61104035438d8a32052a177ced3091e3b5a0a3c2ef0aae0bcc17a814709e21afa1c3c4911dc50e0e17b8b2486ff09dc6794373801a39d21b4c1a9000e1bf219ec1ed001620d218dca471eb10c5e30e85ea862b188c2f6430f896e194a17fc38507160a3216cc13b21a50b3e15181952182034a15cc2ff06790ac63bc87bf0ee50a066858190844f0cbc0314027804e2c02109c02706e5084601384268417009c5944205804e145a0f9c027165905b601383e682d7009c27c4169804e26420b3c027128504c60138368825f009c10840fd804e081207dc027041503a601382ce818f009c11340b3804e1d82058c02705b1010601380408107009c1cb4075804e0e0a036c02701d101ae013831680c7009c18a405d80ce02c202bc3f90f250156120815680a71bcc3bf888e809f0fe41e1402d87ee1cda014c4e70789009e01385970b1a00a402b83ea805300a40278571176900a601484d900ea0b9c15c86f30efe328c4478cd2805300a45da802707ca00b401383d320de32fa016c029176a014c660802702da05a402e8bd7005a30d4063805500d501765fc8005001e2e22016c029176a0ae409d8bf900ee05b40b3816907220dfc0b58005001a2e2462290610026320c11c8c61043a25f405988c6805315c40298cc10b1a165c013804d07d61bcc3b6805d00a633040638c35004e05b40b3838706fe328c0148c83061a084c38c807519ae00b41e48a6d0cb500a60298cc1018e0e1c1bf890f05ce0c44014802c80bb16342cb8027009a0fac0638c3500021c2c1e981e700ba018a029c0530ae2020c15c405b83da0182029c027176a014c02bc54900ab1b740984053976a013e1f2802782da05a4013806d1769009e02a8bd7004e014c47a804f1869015602980270572006c4ad805b11fe0a0465d83ed09b22274660404f8ae201740274053804e014c098805700a9020e0da849319a5) (ReplayFast.packedGroup 6 0x151c09e80eb012e012c06d802280831b5c1968219107620fc16e82c50646091c1278882806f155405440318c4a1aac549864905be1a94018835d01c900d62a082dd014e0c8c01a89508063029454986250d56192416f86a5008e1c642e885eb0cd60224036805d0b4216ac51c82b30b6e04f4019862d09da03ac0188429019201aa018c06905be010419b867100ce094419180d5101e201403b829f0516028403f82cd051205bc0d88623006e00c43838898819314041f5406780ce093c12385f910a102862af835b02120562033c0ef00ce035c4d840678582063403389e913be27d446085fd0191019e050883906da06bc31180b712d625c44af854d00cd03be49c8b05016e2702052ca930c4a1aac32482df0d4a011c38c85d10bd601a4335808900da01742d085ab14720acc2db8547027a00cc31680ad09da13640fd855908520f7c25384ad119e0294072c0fb1425035e56280b71235028620280a112e1035636d80ef0646058440688050516028403e81270d7e04a405b852708b625da052c0c300820b9c3388343060e0d6c06b807901aa01d60938219106620ec26a82dd064601d203cc079014a275c43489f31366094c4e140d5812e02dc03f83b311a606742ab8964815b158c4bf40478c4a28e42e88047015a13b42b18980815b011c31286ab0c922a4c16f86a5066e17442f5866b011201b4020805d0b4216ac51c82b30b6e151c09e80330c5a19c40fd85590d22041c21484a7095a113c46780c3015a039403e81270a4e041406a812908de1f4c3e7836105ba0c8c4558ad30a9e25c2094c4bd09722552082c0970209049e59c8b5b160e229c1298ac6820b05843168527020a09440a5880d0e0211bc25c8ab705da2262082ca45167622ac5698b6f06a201ec25c86d5024d0396061852d043220cc41c883b09aa1b4416e80e5064601d4237856f0972225c55a896f146101d65a58a3b160a01d445240e586b6018c0fc8330815b030c31680ad01aa0d6c4b4806300ee091407789df13e627d44ea886713ca23042a984b9006a149407240ef8c36200c4068805225a0aac14581050e0e03bc03e410590c6188c05340ef93ee270c1a785530bee1b02056c62d012e01e4052807d10d227cc17689b2814b1a84383856d13ca27744d780a9130d01e6419883b09aa0b7419189df13822634433807580f6038a023c6250d56192454982df0d4a17442f58089008201742d085ab14720acc3168671008e0294214858107be2604348810700f202b432d870710760b740828075048a186c4fa89c10cb227a2056c6ab0ba217ac31280890d4a017451c80a507be16044c080470c5a02b203cc6ab0ba217ac31286490cd602240368a9305be1a9402e8a39044e26042d085ab0566151c09e803307a618b47358079015b04a4078810480f3025c03c8e252036408c11183fd135901e604b80ad205e38bc1fc8078815b02b471483f711ca21844ef89bb04a626b2056c223080226b2052c6a50d5617442f580a501121894324866b00d61404282808315260b7c38c8510814b1aac2e885eb0c4a1924335808915260b7c352806b01de08241f584ed0d5617442f586250c9219ac044820a80cf058436b84510e4212cc59b405d8896097c02e8067001e02b2023ca930c4a1aac32482df0d4a01042e885a10b5628e415985b70bd619ac044806d027a00cc03e80a500d6150c02340a58d5617442f586250c9219ac044806d15261a9409e80330b4216dc16f85ab14720acc020807d0a8e10a42c083df1302089c3488097014a2d8c5698b17148a2dbc06586590719029612882c30c362034391824c80fb2cd45818ac11142094c5a940478c4a1aac32485d10b4216dc2f5866b011201b409e8033014a2cec4558b6316b62b4c25c842d006a093c03e836b008e029a052c6250d562a4c2e8864905be16842d58a39056616dc2a385eb0cd60224036813d00660294161424d849a0bb62fd807d1b790b0e44c88a9111a22141cd818d0bf63e42052c2510296203439188030f7a10bc052824d958e2b2c55b84b1006a0daa052c42f0bf601f420180a5077a1b220afc69b0aba1a5a0a5c42f0c3504f62dc88e08113189451c835680db10fc240806d09d900ce31286ab0c9219ac2e885eb15261a9419b82df0c5a19c409e85a10a8e28e42d585b705660d5c0af869709da010408381fb0ab210a422584ad0186052c06a835b00c60914019824d14fe2a345378a5f134223ec36a84b9058629dc2a98088849b1c1c050899c806720e441d873305ba186c53588f710f600cc52e415f8ce2067c36e856308b201ac25688cf0852112c06181350297052c2b6815f100a0a2c3508a770aaa28220afc15f0aaa21e41268a7482bf281c33289f88297052c4cd8a6510f229d45388a770a5a12e4176414b82be052c5448a51015228220afca01149e02a453e414b82be1c1c2988833097213544fe8a4d12de21da09ec6250d5619242e8813d0b6e168209ec30d0c4a1aac54985d10c920b7c4b085c9056617ac352862d0ce2089c38e8429089604f436e815f029629cc5018a6914f62a142aa87488297052c2a6855113fd052e1a5872114ee2a245378a5108fe0e6c0a5434b94b228045278a710dc229f20afc15f02ca21aa09ec71d08521abc2e482270c4a1aac54985d10c920b7c4b082b30bd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c1e381cb0a5a1eb2210c22d0592132c49f890c87d301142478ea8853f139c1f44237853e18742f6419b833622da08cc42102323c642518f2108a63c8c15e8481044a374411b8f1c88a7046421084a31e063c842478f190b463c7c011846508a61efc82982ed0032374211bc3ed046e0b22251cf170042046223bc7a70fe2201a210c4211e3510fe1f683ad085910862aa84a51e06046478c8f1708420e8c31384a6884310841f184a688433c84791829106ae3c3c78e86b707ee150c21c84d91d4e129c7908f231e3a1adc3138b3108ee118c23a8e4b0946108413b806b164e2b8c310843f088217022aacf1b1e42129478185550baa15662a984a68aaf001c69a4555803e3a9c7878357111e1dfc00a87d11a69154e31385468aa30a9c3c0454f854e28a22a1c713078d15060d48007120514c610f83f70a5e05dc140452f899a14fc296d04702e22d0228cc19b0249144630c884089ff123c0da44f5891e2472256c00d00dd12061fb822488fb1d4c5a0439f895e0e7a21dc4810919046678c847d1e063c1c256844f02323c8c2738f211e1e10ec78b8225057a321c1fb8dd105ce0d5c5178f1c88773c8478782a51e46139c27a84ff03023644005843b0a0305d43c044ff9e1e3c8c786829106a209fc577821506c513d67908f0f054a3c8c78e88d90926007c75344ad9e0e11f478c8f031e3613d478b8f071e363c847918f031e1e0a942d18f1f0c4e0e8c51c8f0d095a3c7227acf231e1e168c78f86270c620e8c00f8f1d1e1a230c75342058d6e081220dc41b1629135631383a2895b087c256428b83ce0a2a261c195032612f610a81a50996047c35a86630cb912b60ca83f709531e443ac439f918a0e7a253c5a31e3d12965ab8f1a89370f4c237447d91c211f2240c1a50b9111fe30e85d10d1e1a2485084ca88fb3c7c2d18f0286c7132c1b182c88697124c1a5447193da1e821a5c34b145511be0f3827c88b7124c1568a3d2182263a22cc2a513e11146002882c889b0a9c597439fa0a6411c1cf89930325112e0ff8ab8885f41141fb8786885b041c1f386630e7d10a627a8476882b0034205c27705ea2c92203c277164904de09b811285bb0b747c2440582f605f42c644039a16064a1f5c5a31e250fa61fb880687c716bc1b640e589da159c07243df870a09021e5c43309350efe17b826a849b102c126438d8a120e041e584a507190ece231845d0c4e14521c6c411080d0d2e40b86f71479081610f834a83f716a412d416b83f6174c0b583cc83f7174c1f183df03f608121b8c5a916ad0dbe38a888e86db189c31840838c5201ac04184a308c50dae248886e83e714240f943619b6e001468d419d89fa06721adc3e307be01aa1abc64706a30d4417c82f51e1d0d464ae8f0c869f0bd4584434b855a1f144108660868b0ab4502434384f6086219bc3370016000c69d43379b2a001c6884127881e0b241f3861d066e13c40758126866f103c2ae878a8663072408f432d843e412c84a4323850e018a12ec25d09510c360c2818703ce09bc2c642ef854a2722176c48f0ca90b767c784e71f0d0b662b3842285a70c3c03142cd890a245a163c401107a28b2161c0050583123c23587da857b0fe411242b5854a0bd411d42b38bc20ac6247862e8557088c16c88c8853f0d641b8428b859209f41f690ee84fb173c27f425f87ca256a12cc21d0df9094e1fe8221215d09462008044848b282c12283ce849f123c3ca424d882a01aa123c2f70e7909161f1806a81a30ac4068422785460a9c7994219800a178a105c22107d1082600484aa81a7124c15380d28363146c17981b10ef506ee0038d3083731f7c45b40d58546035205fc7e50d7602fa0d8d051145906be1738918811306bc0448df2835f2c8c10e82211f11067e27c81e2833b13cc03541618b5a27320acc61f0e5104a6297802280db04a4036408f8a16023a0a5c2d3056904f6001851881d7167407541358ba22b92072c5d101c904a60618946824f177486c41238b56274a084c5d70d89041e2d38aea820b16ac0dc40ef801209f2075c5d90c150396312898081c716ac0dd866d0b8d035e2d0863f0bd503561538f8c8193012412c80b791f20902054c5230fde0ec2018c6ab0061029e1798612814b003441240a1889a161a044c0891c2d025e742821f1cd9022610f8dfc80ff39dc2358fcc8097012c7ed81231e8d01f620b867480f70d141624079854a0ab41774075854a3b8a036cea5054a3aaa033c4650045017626a82c68097012c13b82791d21012e4858e54808f1bcc59f40418b4640c201bc00d1d1100d62d1900a806736346c38d6d0aca3612018c36706b21a5a011c0230c4a1aac2d9402395261a9431286ab0c920b7c2e8862d0ce217ac335808900da04f401985a10a8e28e42d585b7056600c434d869702be067c36e847d00d601741a1842900461164256844f119e030c09a807900ea058402380b701d601fc01b804104320dbc160883b006a214a01bc07d11be25c401b891e808f149c023807d009611bc3e487cf09aa0b741918a45162e038c03d88aa809715bc25c8a33167602a455b40478a4e0584020832d04320b0415e88330ade12e426a8887143e25bc54c40238c4a1aac54985d10c920b7c2d085ab14720acc2f580890cd600c434b86a500da1b7402e819f0b6e) (ReplayFast.packedGroup 6 0x124048814f0cea14347a283ed061e113c412828f148e0d241e4821d0dd62a54868804b010a026c00a8d3a879337b436d8db304f6087c54a4367843a184c5888572859f02440a7812b1e6d053e14c8f030123053c16786750a1a23d4048810c861f17742dc825a859f0a646c88299059e07b400586eb20a242542d18f1d09ae3c7a167c2cf05321774787830f1e190b3e0a781d18532006c78b414f859e19d41f681d1029e22443d3848f1b510b3e14c8d9103a3074433a812b029e0fb400587a7091e0b3c00586651c350b3e00583ed0f4e123c7d641d183a2053c14c82cf09421774187c2ef1e410b3e00581ed0cca1bcc3b690951bae135c2d18dd883a30b3c095814f05320744187412b8a1a23d418584890dbe17a41e48367025507460f6800b0cea0fb428681d11c050c3e005867507da1e9c248830f1d8d0ace30c82b31e29128614c8f0c829f062c0a7853f0bf219d447a850d0c7e049c20684a101121bec44a86471246371a323cb0b0de6362476f876d0c8d1bee2af8ec91f522c6c6fe44a18616122436f84a1040224b4087463f9b3e384476c800b0de62c2c31f8fa28bf314fc0a782991ba23c5c6c88ea7024e002c1518a9d1e3914fe0a782cf0bf23f246cd8127001607b429f8fce8bf3143433a8fc9081a17e2320c2ad153917e62fc8f9483a31bcc10e85730eda04e458f81d08bf30c2c24484a102250b3e14c8f0e829f0a641678641029e17e400f8d9e8bf323d4286867507da1bec2ee800b0e0217e4383c5a303f63862380ce110cb7196c2b946fb8316157c6fe8fa3024e1bac04490d1010e196e09c810c8c83374478b8d91024e002c3798f1d0eba298c7904573843a15ca203c00b1b350c3e7878f95029f143447a830b0dbe044c2f4814f07910b3e00f8fc88533101c03385dd061e1904203830f05e60b3c14c8067089e17741f289cf00fe259c26c865b15ad0c3e14c8067155a3cda14cc29900ce209214cc40700ce1bec79b8a8f1ebd031e14c8063018e0c3a37dc40700ce1bea37ecd41000a397a167c2cf080e019c2ee86fd0c8319047af46fd80ce177437e80671ebd1bf679b82ef874a0bba37dc5c11ebd0b3e20380671bc63d5400f82cf1d651bde00f8eb2859f049c7ad822302760b3c2498f5e8db737940938dea880f019c7a243a58ed242ec24783a480ff1194011831a80cf019c18f8067155a101c03f87410d5f3e9c5479006880f019c18f807f1f99100e1568499080503ae310842480ff019c55680eb00fe101c2ee8641006e011a320c2b10e2a1fd2267c00d1cd9101e075807f0bba39b47d6827714320ac2166c619056101fe07585dd1fa639dc20382b080cf019c36d864100cf002c16686af00fe170400585a309561aec033850716ae16e48084067a072019c74e407f8262002c25586bb1cfa01fc267802304de2ac2357c6af01d5036e09c80da8dc3136436ec3ed21551b5e13b8374859b0b3436b86db8262368a36bc2cd0c8303ac44885dd0c320ac46d442cd859a1b5c00586f30eda1b6c0f690950c823f347e7850714a91b6e0988fa68daf03ac2ee800b0c320ac4379876d0dae07b43208fd28daf177436ac6190d930ac47d6406784ee019c84442cd859a1b246cd88910b8236a2364c00b059a03ac35786c90b8204c480346d18b464012364c1311f991b163b78fd28d5f002c25586bb0c3217741588fd30d5e09dc2d1908900ce4042360c5a320211abe00586190bba0ac474442cd859a1abc6b98e0300162a3c70d46af9bf635c400586f31c021dfc152826904ee36d2166c2cd0d821abc6cd46c18bf20b32357c50f1b510b3616680ea8d23352c1f08d48859b157c34886af1f4e3ea420082cd0f4d1afe2c88e168d231a44357c4d70d4b168c7d546918c323eb43d2813308023ea21a2c499068919767008dfb07c237fa261c2a5098517ee379876d0bf62a3c2978e0a8bf7383c4668e2e81d7197455680eb003603ac32e85fb066e17742d4825b003e1a4470189c71b8d1a4600f81270d221bcc3bf86a1a0163f3c2048ede8d23007c0778d31138e353232ec0eb0cba001c2ee85a904b600542d18d5a8cbb197407581270b52177412d852f20160ca47e7468f8b46386232ec0eb0036049c2fd8d471f5203bc6fe45fb802a03aa2fcc00b0cc903ae30585f901d6177432e40eb8bf603aa2d9c68f1fb503ae2ee85f904b6424434885b30c3a105c07546919f4638447fa850f1f911a3e8138fb50a1e388a2fdc5fb0bba17e432ec25b0b4619747fa45fb8bba17e412d85a3204e3ed445d8fda8bf317e42fd800b1b3d188e2d390228bf7188c2fd466583da19ca32ec5c11fb5196e13784cf0095191e0f690948c47188c379863f9f920bbc7fa46238a5e3e8a30fc67302e209622fcc5f90c17003473f45fb8b4e3fc22fccaad0bf2169c8118fb3151e3f622fccaad0bf23e8c45d8ff48bf314bc7cb45f78b4e16da2f1c7530f89170637982ee8b7317741e885a701c916de7ec90231c42143c7d945b38b4640822c3c5a31fe516061528a9c8adf168c715456d8b463f92077c1a90fa22b3203fcd9d1fca01fc0778e7c8acb41f43d1455f801636622aac2331279150e0058806880f003430c4119801a101a037c11900de16ac783452d87fa1296111873880df3c0c7908f0f054a1c340378e4a89471e743bf445387ee)) (q (ReplayFast.packedGroup 6 0x18742eb80e104722b8412b838b02b20ccc2e444b5827e401a237c3fd078507466db8e030dae386a020c46f03a2010425a83e10d7e11de1fb8476896b07440258dbb1c0e09dc00683751c5111be0e8804106e23842194c2a50aca12320e8c1d1065216f20e8c3290082012c26181d108de164425a41d18082130c23780410652164402581d10096353a261c3290082149c1b885910a0213348238a63098512d629f8d6701de12d229fc4cd208e298c25a452780820dc47e445019aca03bc81144df8b463b8223fd0830e2a04fa216ca391dbd0d162669047054a14042464329868a0034194842d1d1210241fc8011079238ea204c0151cfd0aae1fe82aa868b0ca4216804108de0d142ef847f095641c431484df0a4e14fc20480150c46096c813453f94723be2293c6290a8e130a26fc4cd208e298c46485471dd911fe00f84cd208e11fc261862316ad130e152878104ee1644747447f94c63fd21a2c46f068910462c88e710dae3f0a1a2c345099a411c25590710822102446480150b6e135c2d9441188221644766850f1df110463759051099a411c4668a631d9d0d1600f83450bee285c2db43458dd641442669047119a298c7db4329885a01040258329064a11fc00884ab20e2104433c8345081212d426b9030896b40bc36b8e9488ff177c314801108fe151c773447f899a411c46480150b22405a208ce3f0dae3bca194c42d00961044194800d1cde143c74c4329899a411c255907108fe12d4287832909ae40ba25ace6f0dae3eea23fc1eb14c63eea208c04b082110b6020804b085a1b1c237847e89430a643d6447f9cf600340088ed50cf216447ee44798b223fea237c3f908ed10b62168371008110b63058041009611bc2168fc888df10441b886eb20a2133438886190f6a3e5c10e8b5703b219a42fb442d8b521c5a208c0151fd905ce24781730e5d01e60bd817d0485010603c804107c300346db43c982761b4a03cc0410e82010402583c900f10aa60bd817705510f26006832507f213a48558e88864b00347404079808201e4003800d002a348a171c0151a9901e603c82e3008105ce3e387150f7e411c2468173106d0b8e7e48ff500160b8c6cf407980f2010430585d703f6001c18a80151a8e143c6ae43158b463f4203cc07900810b8e152818080f3001c02582e300f20b966ac80151fe10b8e0038fed002a355203cc6930f5a411c0bb84788083010403c8e14814f0fe482982e3075a442a03cc0a7009601047fc807900ae0eb426683f914721894171c5a707321724083861d05c612ec3468549147d01e62669047095641c44b980f10ce20b9403c82231fc60a943d190350c4a0c52172c97300ae12cc26687110c3220043da83f9206e088c2888911010e180421984df05c90c5603c82231fc60a9466187a305ce04a481a407987320da40ca82a500f200446a8429984460fe482990470e6a1954478908a8083029c020804b053213a427f85bf08ca168c0118e32853338a424787db08ca008c71382c11b75010602580a7025a0a64379877f062a0f241928041102e1d7426143259fc23f7c1608e7a862b18643d284010cf203bc0998ef30022359a14cc0f10c4a04a401182e70c321f1c23285930de61dfc7f0826b04ee3a62096c4e91161029e053812d1c3e16a4470856e814f04b414c85d103163fbc0fd8547062a0c9410e80a70ad90c967cd8fc1096a3efa096c12d0532012c2e8818b064a0c542a38e10864b17447098e1103f613a40c586f30c321dfc3da865d078a0f1c2fd83d307da09f4533829d01c104fe1528325198504b614c804b025a062c2e88547062a07ec379877f0eba04fc00a841107c10c562e882030dde0e3c47c847f0d120c54120441189d218643da83c50ce60f4c0f3854b222d0f867ca8691035212347d6413f8de61dfc7e58329027e1bbc2d182e7198640c2194c7f5065240c209fcf991f760f847dc412d89561b2c379877f009a3fb427484111f461bbc17388e901fe040409f8fc9036a09ac66185bf096209cc293849d0fb21cb413b812c882318643da821d078a0f1c33980a707a611bc4a9440f8b463f7a1e4cfdd205e0f8481642cf8c4a04a214cc2991fde053c368429980960a646d086f30efe0d346d38d9b07c236a214cc2991c221744383429980961bcc30c877f0f6a0a641678693069a13a42e885a921220d542a183d3003e0fb435083e70c3a29821a6c02308ca16fa167c6f30efe03c47e582cf061f168c7fe42cf8c4a04a41738cc31ffd0a667f685bf08ca008c2c3425d8b92097408341d181de3f720a7c5a911c1012e098804a8167122c216406788021e9a025c04b1eb2019c286867511ea02cc025814e80cf04c4033804b1e35053e18786d0812316a4497404b809623f414c8f030532012c04888dd139e1b84790409183a20a6438680910532012c0a78dd1099a08740f58f1d0b4e237430e83ed0d1907ae20081a68123012c14c8090829f053c46e83ed012237440d3c21f0ce615cc30c8259099a2a740f5834d1002069c3888a4301cf039c042414f9e2e049c78e4091955a3c32025c091104a012c0a7867507da1e9c24780911ebd012e0258091029e19d42088f5480970b3c048814f0cea23d428683ed00960f246b7404b829e19d4048804b081e3d521e4c8250cb5012e0c582cf039a) (ReplayFast.packedGroup 6 0x12a600f8373068a3b8c58d900c86db0db420c444587fa088c2548a628833007c24d847908320dcc22382a3088a2a74379875d0db20d14250cf3d0baa0a4a20cc4190937137c7594419883211e618a8f4488df0ab43e284bd131d111e3478de288330dcc1dbc6f30eba0a8c4818195034a08542e4811f09960b241db84bb08320dec2114445953a1112149c8d10526248a222cfeb207611147bb444186d23d82208c2770aa10dce0108f7f00420dc41b98409803e3b021b9c3731f1e035451443c38b3e25e21b9c3730b5212ac8388f7d0baa07fc21881e305ce223c1358f9304f639aa054c43301510f062af8f36848b174c12243b58ba22b82131c03f04c501060b78040815312e40544373803e0dca1c3c2991e4d0dce0108f271efe3e3476082a70f0209dc73343698b46404a1b2c3a31d5d0d361d18dfc867f3d6c31b8f5e860f3afc75e8dc505ea0ff431b429d8516075a14cc5a31f150a0603584f708ba14ec0ad419987da0662068c7a120a642fc06841cf801e34920bfc46513a105ce03c8046818f3a0c13b8375200d010e018806e8083031c0218173008205fc24482150b460da46ad417f861628bc018417382e6031c140829903520a7413b837f054a3eb41b486f30eaa1dfc0e7817e853b0d1474442999a4609dc1ba8d5c8503031c6a681a91f2a1bcc3ae85a316823f4426b8fce84bb0a8c2668907208e05d40c9425787ee087c38f423d8a6e11ea0f5c257023d010e0218173818e16f2021c04b02e6010c0f58629047a11dc379875d0efe177c51c8fcf04ab04fc806423d9f9604260848e8083d7010c0b9804b00de012c020823d08ee18a451c81eb1f9e2a3c806423d9f4a1bcc3ae800f1aaa06a45a0847883d718a451c84111f39075609083c68087010c0ea85df1f9a1bcc3ae877f096905ce0b9837102e6010c0ea85df03f61b420eac04b00de010c3578fcc82e7031c6a98fc903521bcc3ae848d1fe904a634a80ad0d35031e00780408087012c037812903aa010c0f5804102e6031c2d186a2818f13a4063417380f205cc1b941eb8252001c00680410812006c6a941d58252012c1924129809601bc0ea84e9025216fc27f846500461b02094c1d50086012c0378041025207ac2748023167e1194475412983aa010c025806f008204a40f5c5a300363fca094c4e903d6031e312844f004604a4063846505ce42320f5c01b1f450756021804b089e1bcc2d1877f1ffa18940ea826b05ce04a20eac2771d01031e31286ab0252192c183866d018d010e021804103a3001c0e5c00f1a99010e02181cb09ae0c520e5c52f1f9d069e247838682b30b2435c827c80871b1c025806f02b213a47ca85df034e010c0d7c4ff1fa5069e0fd83148087168c1a68fda8083010c02083e082e3001c2cb404180860aa4021800d0016012c020806f1afe1cc473640a7843a0a9405340e18ea62bb2021c1d10c3e012c020806f01c21cc40218e6d04ee05161ba8fac81c3010c070827706ea05143328da882bf27ec11e8022828b010c070827706ea36a4025804100de03840218277028a1bcc26687110efe0dd413582e702be3fd41fc8fad09120854043854302c304e4586415f84ee0dd47d685df0b4607ec808414580860384025810984ee0dd47ff408f8616142c047889a81c335fc332804b1d02010c025804100de1bcc266875d0efe1c440708e7f07f239b42ef830b091208540438139057204da070ce6d0bbe07ec2d1813f1d41010e3638042814f05ec3d740938ba22bc457083d30c2e12fa021c159009601040378093014e010a06cc3f90c3a169c10e868d0ece1eb40a240a787321874084830b09121b7c3988ac3042a08c412e83ad02be03841f380d90c3a17441fc86e3014e04e43d6811309b21a1483d83c08213380c30e83f90212029c3b387ad1f2a08740a2c1d509360f0a084c3f90ba21aac57085eb03ce0f4c0a28f948087012c020806f02b2024c0218e0502c20362021c04b008201bc0ac80930c3a1744021830b09121b7c561823104ba3f2408483b5076e01ac27d86ad022201a42f5415f8ba2008c35585f30bd5038624486090882107c2be85050ad20cfa021c04b008201bc0ac80930c3a17440c58fc90a8e057c10e804312760a74070404387da010c070830906ca05c40f38b0d039505c630e85d10bda1a1c08940438c3a17442658a670d06010a0afc16115d1024e0c580931c16057c70281711c12142c44d8281090a14c46fd41719c16383c24785a30a6238340188dfa82bf17440fd80d98b463832049c0d90732024c0af81711fc6142c44d81a70a0105c62e8818b0446095414081eb02e23f9c314889b090a0b1c0d7842e82e30a643b387ad0faa11bc0f383d3222e05c430b844685030c2c2448b1d0dbd095626c850b122212847f341eb9f36142c44d81a715d1057e1fc815f043a07ac7f582ed091e1e7c140905102e207520afc15f1f3a00c4280415f8316088c18a83f9006201247d0848f10de2aec26c81a680631aac31285d1061612240af8697006216ea0d3c9fb015a13b206cc0d904aa069c280c5a31fd1069e1fe81a68987185c52142558ba218942a3894f034e3f6206cc18b01b20c2c24486df0e622b0c12a824106ca04da018c5d10c4a00c206cc5d11f2e07ec574408f81b2023a12bc645004505660258fca81c3))) (q (q (ReplayFast.packedGroup 6 0xb4e01382d2849b174c126835b07990d2e153834a868b0f4c02d4329803e0ca400a8345051e357477181a9120505960b28038868b001c1478d5c86530054010822f1a8a3e3400f8ec101aa22bc73342fd84420cf2172c5d502110a3e2258344845f01247ac822f051e001c02480c71f0d0ade48883fd04422c4c516422f831608ba148c13d02c2201a147c0150092355a117c04900423e1a0efc4e71fa905fe0848f7282d707ec223415d85ea056e15184ce82ab0b9c823839503bd030e011817f059d029e0208f588123002473b406d854a0952029c2c909e20f9a028c54704ee1522024c01b003e030c02480a7024e014c6eb80c30092014c6e78dc3004201b40538dcb00a202446ed88c311ce3732061c0491c0600840aa80510ce203c402480a7024e030c078852e82ab012405380911c3904fe35b8396809301240748050818707fc034c5e11666243c1ac83df09f101260618049003e01a2061c0210092007c7608ec91dc6143c768406980a63a9a024c16b004201247d68f8d1fa60d3c80a404981860084053812700a605ac024805080a7029c0288509071a014c1178463081a189c0ad80691256062419c828c80a7014c05340498112030c15b8049052204fc1ab815d02aa2acc54b8659155105ae04880a6827f012404485310a5a3c1c20e8f0c814f029c709816b06e2014405380e9027e3ffa0b5c021014e3e1209fcfcb20020ad47d241098de61d743bf813e818b00342084053893e05aa028c053024e029c7ab80a700a6049c028830e80a7014c062810884f3174c2d040c588f2174c2a94053804204241b880531eb603146ee8df10f9a230c13c8dde818b03147b042818dea3d02062cf270dee088c464834f05461d6479b8c530ff6178417b8f5f1e060bf439c4053804204241b880c51c2e403c7c480531e3a07cc00a900d1ab20ad40d48fa90652435c313900a80a7014c00f8ede80a70e64029800705c90316010810906e2031470e801f1be6371c4618dfd04f3111c2f08552818b15a401081090ab207cc00f80c51d823b8c2d182b50abe1af477040c58ad204242ac850906e6008400f82b703e60e342b2856f0bc21b0c86b8a0b07561034313828108ba056c268828f00d22ccc04a80c504f209dc743456f9efa273c37d4373802a001c1b9844b1ab915662b48021021215bc00f80150ab23b040778d308ab315942b985e10ab2014e17b88d100a63e322b9c08912463df22b7c56f003e00540dd456f802a0dcc2ab82230b6115a601083711f1e15a42b6c01f1dc915a61518a9d002a0eda2afc01f1d910e0e006832584ee0e0a0c0c2f313b104260538fcb0212029c2b44109814e04240108e13014e157c7fd8b1b1f0904260108371014e04247a48de71e563dbc0c0801f1d6d0606151834f03023ce2084c0a71f9600840538325014e04247c24569803e3b6a2b2c2f513b1157e6d0800b1ead152e75b80411d85029e1b880a68a9309ec79845479c9a09e4734454380123a1229fcda900123a2229dce670012365a01bc0371ebd14c67e98f0f1f9e3dfc1568a908a5f386c6e88dfd01121ee46f941d3843a074a20ec2a5083914b606a813b1421082e1fe820a897f3c9c0058d96883b12fc20e41bb83763aca293c00d1d150bee17d8d348a0b357c0028e8a8a0334c40028e3a89f743346a344f7a20a351226fc5bd0ff10ede1db8f60899f0d4c25fc1e7154d0f861f08de2897b087417a81d28977000c6cc44199a8a000c6cb40a5903a02946bf40a7803e029a1b0cf45000e35320c7c7a91e4d029e00a80a706c2063a149cd730006346a053c18f0832029c00a8d2f000a38e2053c0150832029c25d84bd1dc60a941498aa703ce107476444bd8832008476044bb8832063c6c480031a61106600a8419031e12e66a680051ced12d66a680031b35106600a8418892f357c0018daa883310640538aab0b0a063a246d0d51a2e00246944419802a10640108d448833063c00280211ccd029e0c780a70831112e152817702fa125c24644199d66003471d43b7800e00346954373804200543d440a7831e0dcc36783b7014e3d841a78f36814f133c1a780a720290ede151801503020cda1b9c021098a063a0c9c2a5154d063e0c78193003e371a183c75d0eda26da0c9c37106e6063c18381931c06062c49188d1042a0b9c0ef8088852707f455341938b5a18c43138373031e1bcc1db84191c1d063e1b8801f0326063c1b986f30ffe3b7c771852d1dc9064e0c9818f032b007c768419386e60c1c0c786f30eba007c2e78ee3054a2bb42258ec8831f0dcc149818f060e1bcc3ae8193055a3f4a0c9c193032a06944a28b2084ab1754225418f86e61bcc3bf875d120e09bc1518a9d060e09540c78fa884ab175412a44a98ce61286421825885270dcc183829309423f4c7ca87530db112861b9830705263f4c3a9898f034a2512149c2a30de61d74149890704de12840c78fac8527176c149418f843a063c33944a18de6106640b875d08dd0c1e1b8830686db3d4458d8f76869b42dc85c4307860e380c1b98307069a007c7e98ed10c823f3a1a6c41900a3189c02843078b520c1c20c836d003e189c1b98dc71c2e3874461834c86cb3d847af82b51e6d0c1e2d4841906da12a41b9801f0c4e0c1c15184a0860f3aec18383648943248c54e821d0941) (ReplayFast.packedGroup 6 0x30e0618fc901863e542ef83aa89a3001c6a940c38186133e0108f54894b1bac868893307fa1364328449f80a2396a061c0c306523e8a061c3290b46030c57c8ff28187127c2c38e7f018601bc018c489045a00c2061c2771fda3fbc07884e90185127e2c3848b8b561352238d0451f51118e0058daa885f09dc4ed442580923f2220ec0491f4510460478f6482170534085440d862a0f8631390f8879b16bc50b43c98016001c689434395f21a921a0caf90b0d0ba65c88b950c650a46274802308ca1f8c22a83d30f82278c578422f8b562382113c0470d490866470847883f70a9c45c880883eb01447ad40df85ea1cea069c0d31ec5033606f80cc837b08bc7e641b183021b9482a418184ee0efa07bc4990b9603da0b5c48f0379040e22a889d055d01462fa8050813f0ff4148409d8d3215ea028c37905de00547a2837305de089c04e80510bbe08bc0b583fd09be0ef4345806f09120854398810280a3027417782270042177c0fd8f57063608bc0258d371c9a014410c812b1dfd02761b982ef044e060404f8f3709be027469b8d1901c2350204ec6f3099a1db43ff871103620ff411089d90faa021414182e9013906c62e8816a813f0bbc0c08373044e3cdc26f81b11a7608841fe86f30506184c266876d0ffe0ba438887d5010a027604f809d07fa290c0fa83410c3506c657f84468303089c0c0840d1ead060626f8373044e3d5c57c83c906360d0c0c08d331a3a34e468c81b11a7d0d0e72c8f3b1e0a37a40d88f7083030d0c22381811e050d0e7278f0106863cfa1e4c67507da23f479b81030442378a1d5c1fb08f10de6047836c855701241554227811e089c1b6c0491ea90d2e82a90e10e85089e113801505dd089e26f82ef044e0d2c7a983ab1e9600847928f51002e2afc758434b844e0bbc1178f6109ce006c4998de2844f137c1778f570042089c792801b1bc2088c00d8de1003e3ac42f1836c844f008400d801f0696089c6f48f2d16363ae21a5cd371a322c6c696422786f2008400d801f044e3d82081cde3020634ea113c2271e6637bc1b68ebc844f0f241e6834b044e2a7472643cd8b823ab21e4cdb3069637121d9c21507da0a0a1d5cf4b1ea628746f04379811e0de426f80151ea90e1672a80051a790de61b983cd1e6d0dce00d82ef811e3d52016d06d0059023e0478f5a855717841b9408f8056034c17783851e8a04c47ab808f1e060de46f184df00263c9c00882ab1d650e16177838506f3003c26f42ef81a60bbc09884771ead0bbe1bc83f71e8a3d847af8411002e378c07a82ee875325cc090880686f30de47ab43859e8a3d847af8de3080203d4177841086f300ac2ea80d31e8a3d847af837908223acc1f6813f103e0bdc78143798b820bba1b9c509103e282c2128561076503262f089cf04060f941c780c900e10cfe152847f10320dca069cf5b01a63d12022c499055a11c4022424189220cfa0b0c003100d040e1418d9481f317841bc838504822452069c02b0206034c1d481611ebe3d5c1fb80f882c33dcc7b482a709320fdc404866703b61e7c3d082e7213a41c424582690cc218d435a8f710c4a1edc34e40f9913a1b4c0ed80f905ce01bc44e81610da50ea61d5849107520a9c7b088d91ead0eae7ba8f731ed20fdc21c43a99ef62b6c7b640d3820600ac2f083a9009604ac1d584910c5e1c3c7af8f271e06034c00c886487573dcc7968f05003237a420083c8875300ac2f081031eb20eac7af8f61067f22fc1d28816820700ac19f8f5907563d7c75983a91eae0fdc3e18f030912085408182ee8753012c177437187ee289219fc02b1eb23d7c7598f6109023d5c12b82ef803a3c9a12bc5e105dd094e00984de827f126409f402b9eb600ac79b40f594c603d41b840658c4e11d41d4402b867e095c032802b07c208843148f4504a61f9c24282c7085e0b9c35a8a0e87c30f8423b4253877a1364285825305e601ba19fc06507ee095c7a28f611bc60bd419f425780ca00ac00b800f077a006420e84771d660d840c782a31252095c44f806e883b3acc7a28f6111863c9a208ceb31e8a3d8421c8f5e8253174431487e70252118213fc499082109e6379877f111e0a9c24c82e7161e27ba108c1f304f104a609485390d5614a2068c21108c502662d5892e80cb00ac7ab80991d663d140988f6111860bd479380191bc6204c20082c700ca032c13f40998022137c7a2801d013100ae7ad8f591e6e03440158eb31e8a3c9c24882a31186095c7b083df80963d5a015c013005501fe03f837681a3004401540999e4e012c10f8a231ec100ae7ad8f3700560fdc1d584df0f4d00ae068802b1e063acc7ac80991e8a24a400c8f268057034400b8d3b1bc63c0c7a28221080206041798a2d0ece414c388802a81a33d5c1ef80d0813334ec6f18eb308020262208c2f5027d03467ac8f451d661244208867507da16547af82a701a2394a208cf591d6612447a28f6105ea04fc7af43df802e00741ef88fd09be0f321efc3df081b012c79343df866e0f367a28f610aca378a1d5cf59091e3d7a1b5c4e906d50e761fc8397843a0a0a04cc3d90802088404c859521b60212015c02b07390e567b782b51ed90a0e0018282805700ac042438d88020f621b9c48f1455081624c820486e310042524359880204ca160c0090581)) (q (ReplayFast.packedGroup 6 0x117417384650147030408a811080b7027c0a3805b0b4615e481980a305223ee2051c579206200742108ef101461dba0a3c68f013e18643d281470b461b441769010828f016c18740e387f22042051c40107f240b202dc079013e016c2d18509202209e400e8ee080b7111c2d180a300b61bcc0a390128147027c3688fab0bc2186400e86ed1dc1016e2d1807911ea0f4c04f80a311fa1864071805b1b4d038e2ee8d69056235aa051c12b068501e603c836100f23c3c03c8e030146038c0b8807903620f8c7e740a3813e01e40518fcb025a3f32051c17100f20884379876d1faa0be405189eb0b32079c7e78d9b07ca09f2110caf901c503ae2f7827d01d506c60e689d90af20d5a0b8c07902e23c2c03785e1036208841f08f10844301e40b88f0b013e0acc03741b180f20fac0b8c0791c0601e404f817103623f2c30c87b5049615e47ea41b18c321e947e58fcd02f30bb47e9417180f23e5403c85e1081a027c03c81639fa63f34081c5e10599038e18a807980f2155c08140798206038c03c81708207040c6e8810301c6011c6fe410381c6027c081806f02c605e402386190f6a08840d8824b1f5d08867d2847709ae3ea20bcc09f01c6040c037804702f201ba0d8cfbd064a39ba0bcc6190f6a3e941fc82611f4d058e081806f01c6089a081c10302f206c437980cb05ea058a0d8c103094d05e608180e31e19040e023810301c605e457c8e6d064a3eba0d0c5af0bb216820bcc5a30b5639cc49783251f89040e0818f1b0206027c0718f0d003a18640a08f1d1d4e1764376416395f23c8a081c09f0de6038c0bc8103167e3e9a081c6f3167e18643e387a50d4a18b40d0810304ee32040b141a186b23eb20b1cc8502c63eb20bcc6f301c62cfc6a3416389fe04cc40d859309b6138c1f983af057d051e17a80ca82831334388861910021e94200822113b20d641ec8601028e021a081cc810c5a1bcc3bf8781077e040c57c8fc68207186440c87a50266123c27f881b05360ffc1f984db075e11b43a240e38b7a038c0818db704ee385c255907102f1040e071809f028201bc08185a302c5040e2ea810282f3176c11689c503c90506071801d013e05041e48e4b0bc209dc78e822d02ae0b9c13587151e361bb475341418bc2168c0a081791d0e189c74285af0b4105e609885e1064a0f841b441418282058e7438e850b5e262c21041418de61dfc30c8277064a05042f08af904a10506805822d138a055a081c01d0b46040c19282770de61dfc00e826b05ce079448682150342058c4c58efa820709dc379877f04d60b9c0f2890d042a058c77b40e3813e038c081806f028217542fa83e10361050670a83711c25040e071809f020617841a041038bc20bf2071c09f028201bc2ea80e307c2168c16b817881c7168c25586bb0de61dfc30c87c700ce10042fa801d0732040c15782d501c63a0a157c6f30efe0c94157900106e24022157c277138a0b3a0a0c09f0bc205041d8801d0802019c266905307d23c6c1ec8eaa8283178400e85a3028204c41f081798b463a1c1929012828312ac35d86f30efe18643e387a50bc20ef420085f502062be412882f7064a05040bc8e88820740141ec8103055e10bc72141b18956168c0d890711c6a06046df43c98bc20ec62d183e11e3d0d062d183e11c310bf630c82b685af11dc7fe42b79c2a0ac470d4251a0120ac480a424b87f21cda0d8ce2708ee38b20bcce9b04a239020b1c4cd0e2215dc0628705080240ba0a0c44f07321864379877f04d609dc0718e3f05aa18ba071c49115b2019c74f409f813e133a06fc115021d027e0108fc90042027c70840c389d60bdc0d8409f80260084061809f0495032e3b6877f04d605e40eb409f8196038c01080c30b46050415b85a302c6001c379877f013e10dc4c4409f82c6073406f83c90de61dfc192898900de0b9c486848b2042027c6d742b789163a420b1c48b1ac50506245902881bf406456e83e08197004c01080e30186032c0a082b705fa3a342d18d25000e139c3798619099a201c0da876d0f8e1ed435983f107f604941e284b10a4611cc3e787cb05ae1b9c1d883dd0136037c01d8c8b02c50bf606180210196050474942b7a03a35847d8800705230bd4097c6f3115a1dfc59e40cb804239fc006827701961e2437740cb802604bc07180210196007477480c5203d032e2ea8277001a354c379877f131209a4173890d03ca085414884e7143a13340da8dad0e22026c00e808101963baa148c01d1dce202c80d40d18c4e034459840e38026038c01080c3049739fc0a0c277084e354c3ba826a81c7008421e8013025e008407182f50b320f2400e8d8b0a9e36c2071c3bd0042038c56e858707c23fba071c0211f4604bc01080c31aa610843e88ff51fe2205c071801d1db104be01080c31fed038e24988be8187030c7e48aff018611e2049c5d107fa088404981e70faa05043b383d30e6a130c56440c380423d540108e11004214bc009853105fa0d0401080c31fda0a4403782b70c3a092c071812f07690ade2688d530fa21bac3b690d1213a0adc7f845318042161a297c5791fdd0bf606180211b3e161c17e80131aa50bf62e881ed00c20bf41e98ff10c3a2b221a0c0211eaa00841a0452d939e0f9434385ea837b01240de450f80923d621d5c12703e9) (ReplayFast.packedGroup 6 0x7ce0f9843084f3174c13c83d084fb105c02942798a06014a131c1c704310556266815516490156188805484a70a8c84242519dc6057480a41a183420a4c70e81d389561bac17a907120a21d420d0c1d305ea36ac24b81a11abd092e27382f503ae0aec2ba876d0ed61da42438455123a19fc29184b1045f0c9c3b286a8844f089c7e7422d89ce0bd413582bb0efe1dec82f9051105600a41e388490cfe10ac10b87ba8457083c43982278b9e187429e41b18006356a045c1b111ba022c4ab42219f4a0fdc7d442198b920ccc08f41f79f96049c7e74075841e2aac03a8aa683b703f40c241b184c623744ab8959139d068625084e081030a8c040417183ee07040c141698592159c265408193921244040415783e207f40e0816882a3118c7b041118ba22b22082c16f0651036e00c803080ff189c856403d8c4e28e201dcde300fe3d640188f2700763d540fa803d002a137c2ed80da807b00f426b83651e8900f601d803d1ea9035e152907f106d00f601e80d701cb005426f85df01b73d140848f5e81af005426f8f5f1e6e03847a2406b8eee1f1c45b403d80763d5401e8f6100fe0c6c09287c70c32005426f403d9eae00ec1d58f54807701fc7ac80311e4e00f403580d707f2036c011846506ee123c01d40db87f2036c8558f5e81b70ef426c84e902e201ba06bc11107f23d7c15e82e101ae08747a140d7811e176c17682a521760caa035c3df007a036c0358f57011e169c2ec85a11e6a3d4430e81a1210642dc0a8879b034a079c525811e80d7041404785d90b4e187407283db07ca273c46e831701ae13642ad83ed00d6171485583b91ef63d0437e86f481cb023c072861903420a047bd40e59ec23d7c15a83c081b7036c7a240dd83b606c206dcf5704ae3d7a040c76921760c841d0403d80fe3d64072808101b600f47af40db81020fe47ae82211ebd02061ef8218807b123c17687a1213e3d3c3f08e508077055c0474039890a0a5400081970dd6434404d8039073600f401d818d01ba036c0404039852a000c000819701360a0c09e818d0272232c01c405787f2015c4b98619100e151425987b509ba0f2c0274221854a163a10cc08f00fe18ac51c41db882618742ec811f0b92134c1c8835b146a09120d8c6c300a615741f3415781b23d02088cf53057a3d4202fc2c900be132a082c3951e7101fe0248f5500fe037e3148104816b0b2426584131282108a03fcf5f1e8a044431380df01ca3cdc03f8f57016a20942e0407f9ebe03947a281110c4e023c06f8f3700920ef42ed861d02ae0f4c13e85eb040201fa0abc04f06be1eb41d690470875044604780df1e6e176c85641059472023a072c0311e4d037e1bc80310b22173c2d3843108f23c9c7b082b51ebd027e75c80491d6901fe1be857d0b12107c029407983ce23ba018c0311e8a01e40188de280f3094c03f807900623d8479b8f5f0a9e037a03fc09f0062023c11685db00fe3d5c1fc81e501be0b9c0ed8f5e80ff027c018808f045a01fc03c8157088603941888941099503962ed85af020a0e0203fc0311eb2027c018807904a601fa06fc01d1d6501fe7b080e31eae0074759807f1e6e153c7af407f811e1764116815705ce3d7c1b782b080f3027c018808f079a00c47ac809f006201e47ab83f91ebe123c03f40799eb2023c2eb8079002628e430e852d066d01e604786f30c32205c3d281111ebd00c600985bd0062380c01880df0b9e103406f809f00f20fe40188fcd01ca20447ea40e58b5e086206fc09f00f200c40d880df08f101e603c80311f96174c2064079813e00c403c81b1044e35342e78fcb1f9a03942108f9504420074768422780620c52110cb4f09b2273c1e783451b3506c6018809f1f9e3f3400e838d1da106863d288190221041637c822d0bce079430682d100bf0c1416c405b84560d8c0824031813e016c018805f0b5608bc70e81a11c2a13541488dfc834308bc70e84e7053e385c30e82911bfa386c36e82d082bf12bc21f405f8062016c03c805f1c26051e313821080bf00c402d809f00be384c57c85d31c3a0adc17a8715131236da02fc03100f2027c7098e151bfa17840958e1d003a386c6e384210482385a018c05b013e00c406f805e82670fe41d440df87f2189c1d4405f80b600c4313807900be08441f185791ff61594800405f80b600c4313807904222d447d2403180b601e404f80310266051c1fc80f100021df4403812f00ae25cc38584d90a3a0b9c17a84b30866151427787dd0d9a1b9c17483dd03da026c09e805f0272037a0a3c3f90c32201c3d284e705da40541fc880709b21df41e989fb15e20b9c55e41338062027c02d80790266051c09782f52011051e7fc80e58c4a143433a81a101c904ce30c87c7025e0b9c17a815f2002174c1284031813e00c40a383f9099a414c7d381331f59051e0188fa70062027c7d285d30da9019e24780668063051c03c805b013e00c4803801d08423b74801849900cd051e04f805b00f2051c1fc83d9100e13642738171003a3b920b8c30b13f5051e03c805b0062108404f807900b600c40a390011ff600742008edb08723ffa0a3c5e1003a069c31d4111891e04cc21f881a80b71a3c03c8147013e016c2d1811107f20074750876f1c8504461fc82770de612ac40389730efe1aec26c848504d6)))) (q (q (q (ReplayFast.packedGroup 6 0x69411580af021e3a1410f8b410eb24144424850508f9043e08780050249043e08783a705ea357a057c4b910e60c640d2820f08fa089a045c07b012e3e5203dc097012226d404b803900f63f3a01fc03f0115028687b8d5480d701ac08a8d268117022c4ab8319041e174c00d80a1015d046e2548e1c822b01ac0048d14821f08ac6ac40e187a600a206bc06301f606fa060c0bd012e00e4379830701823f3a05ec097017a02460488d9a817b025c05e8fc9012e035c37983070c32025c7e78fd30bb20ac206bc6f3060e3f8c25481651c1102f604b8fc90c321f1c7e68fd51f9613d47e94097812e02f43c78d98817b025c083409d8e563b2204bc039038e1ba4579892503ce09bc04e80971b4a087c06b8da8812f090c15d82e7012e0a8c395832d0a85025e05e8009012e035c29f40bd89521bcc1838f1d1c2e14d476f409d8072071c57980bd013903661798b24819f08f457840c195e6071c05ec1eb00f5027601c80850ec6026e0e3830c810b1bcc0e9875d0efe099480a407d964a1d34456407b838e2bcc492828d05be047a01cc0391a9a00e42c28d111a462d0c37990470efe09946ae406b800a000c6c0403980d600e40248e771f9a3f4c142819480d700e403d806b0976033a035c5850de61dfc00d806b095236dc08d8e1a80d73864070901080b3392c0c68f1e807300e425a80bd00f63e547e48fd10de601647e68591060e3f3a02cce7705863f4a01cc07b017a161401c807d0de61dfc06c80590332026c13d8db701c23a2202cc1310cea143403583ed00b235fc1cb8db680b309ec59282e700b20d9c70a407d8b0a033c0428e7f00fa392c5478e8880fb04c403e86750a1a3a0c04b83ed07b2184c3d58e3a810b02140c6819881372c941ba82f31e41021603e850d00d609ec3798907164a0b9c3b883071dbd01ae09885dd1b4e3fcc80286f10562404201cc585013a1bcc3bf806b1f4a39b47d58fa31b3237f413d890512e6241c01c8ec880d7133438886f30efe021404d827b0a362414483806b1e3236447538f171ba200e44b9409b9d0235fc73f839d1b6d01ae2e884cd0e2202140c5827b164a0b9c02c809b0c52233c285889b0d361ab4294405984f60dd42668711000218e4035846b09b2183c0608115021e04e470d821d00b2096204dc7eb1c2a368c14184c11ff102166d38e191ffa3fcc04d821d07f202120cccf1f151e40420c6c6f30efe09ec28d83751e4102762c2872b0b0a1bcc3bf809c817b02f47ca80bd096a1bcc18384a90de61d7430c88191f9e380c00b8fd308de3b4206ccfab1cda24141528fac817b02f425d807b019f3eac736827b028902f62c2807b01b2033c379875d017a0632067c165035a033a0b2c41714aa115c1f3855d09e103662c2807b01b20496379877f017a404c7458165120902f6379876d02de0bd405e8849164a169413d809681b30494379877f01b2033c395809d802e02720a7c6f30eda186441882f509ce066440840cf9c3a36dc0678e1881b31bd406c8ff6824b3ff48008e81019f0bd4079409d9dc63b8408d8e3a80f701ec0a7807b024a3e54316807b024a12d40b78fd51cee32946508d9b013a033c0fb409d8c321ed43e38ca1194a01247e6851910222474014846708d2153404e4125834212ec0b78e6d00923e9c31681250ea6049c7d4801b1bfa298c7d64125990a3ebc6cc8c811f4a139c4088619036a15343e387b5024a0f142338469013b0f5404e41a18b0a11640d0801704a106b637a80e1202902e62ec807e80f702e40f486251f2a366c6508ca5096a18b40b786f30eba1db451c8fcf043e2d0481e90950c2616940d581ad03de01ea0f4c0b91faa02e47ca8d9b1942329425a862d02de033c7e781e9007a3f320f4c16f0c5a32946508f95019e3f3c30c88190f4a3f247e9848f103610fc3d341618cde0a02067c6f30eda1d7410f90951682184c0f781e90b4a06b417882c4817302e40678585020f11647d640cf8b0a1bcc0118459060e058429b8217019e11ec33581072019085e2c8900c82c3044430e900c817302e46cc816f0b0a36ac6bf8bb3176e0bd43098b25115a085c10d827104ea1e1205cc62d02de19dc05c80030536189c51c80030de61dfc7d1816104223eb41ab8cc282c33ea464280030c321e946408fa5044211c4288879302c215141ea83d7075e194a14dc16f0c5a19bc30c8c811cda3e8c7d78c851f4e0a047d285d30d910a0630c87c7024a2044233846907ea0fbc32b40b9800602e40b7862d0b4a189c51c86f30eba02f40c6d00f207a05961529014817b1bcc3bf861910620bd489e86130cfa2c941508297042e087c04b8275198a0b1205cc003053605bc31686991046169400186f30efe02e474582811d1102e630c8831017a02e430c881920124054233848f054a0dd4165865e817b000431c861910621f1c05e81652012164c80a41658de61dfc17a913d0c2619f415740b98de61dfc000819705ea44f4309867d164a0a8414b818d042e09d405c816505890abe59282a1052e085c13a82c4853705bc31686a70e4a3fbc14d8fed055e39fc23386f30efe18643e384271fee2344661891d1022153424e429b85363fda157cfef1fda14647fb423d8a2e08f214dc6f30efe0bd437a86131986389410a821f08ae408a148c50b0b2204a2140c2a52279) (ReplayFast.packedGroup 6 0x57c70e8dfd1c06371c13f8e1a823b004c0188afb01f60e6402d829302f2385c70e8d1b1c2a35cc08e88e300620eb446b8663102e05ac70d411d9c2a03ec2e1801d1b8d03ee0108e1080c707fc2ea8a1a80b700c40db818902fe00c402d811f0b92253419980fb023a018a0c4c17f0b5e08d41b181a282ff173c08d803082f3384470a8e1b0b56004c4708e191a360b0c6db41698c4a43e20b2c2a70e4d05860db894482bf15e46f9815d8072010401d40dd88ca008c37f4027804e05540f24073816a01cc0e480dc80e708c4169820100e6243a075c12711ba0f94101841301d5056e290828882ab132c1ae8106828b010c797404b8072012a09ac0511e5d04ae31484610fce145410940df808200e402580df1e71049652a84fd04f904560db8114823743e40db8625022b047c4a68218821f04c47c340df822a043c052c0410072023c06f803b077a08cc244806f145e0b9c2eb81250236010401c808f0076155410180a4823700e40848b25023618f47bc41258072010401d855504060ef4119848900de175c0118465014a046e01c85bf02fd037e020803901bd045608780e58ce2019c01c804101c9043e020810b80723cda083c16914b50326175827304d503162ce859b0c0502ae20985030f15019e01c8f5500823fda021c04302de036c7bf4043820a05bc06d8f8d02de036c7c1816f01b63e24033816f01b6168c0b78f8b1f0a399c13b80431f0e02ac0fd8ec080873e141fb84810f86010c7c740ab898a3e143138133010b005c6f9406782de036c7bf816f01b63e240b780db1f1a05bc06d807100ce17847c38d971cce168c7c5862704223c1c09880d11f1e1364042408d81aa1e02033c06702de036c7c68e67018a1022033c16f01b602347c4807100cd02360b780db00e205bc25f8f89011a04ac2d18f8b1f06365c7338f8d1e0e008c13b811708ca18442c9408d8bc23e0c7c78f8d0482005c760406782de12fc7c18f8d00ce37ca038c38f155e0f944e788dd0a6601c406480ab011903f606780fd0182380a07ec01b012103b601c81f481c3073c6dc40d9891e164c127837702be1efa048c0911c0600e401d80c18552187a048c091019e3f347e480c11fa6174c02083a50eba05947e78b410352072a060cfcd00823f547e584e70182114c7e740c19f9a3f547e581d10181033e01c8f448183204430c86f307da1ed43b680e102b102f601c806e816712644c780ed08061d6c1d683ed0165024604886271f9200e47a280411faa3f4c51c8fcf040a028600b8ed0812f09342798244812300e423c404d94720bba01cc04d007e00e2045cd5f1a6235644618d46807303a401c4073845208da02cc1ff121e174c31384d5026207cc27c85210d622d2408e40398072025c02c80731f2a02f4011846501223f247e98ad51f9901ce02680590c4e02447ca89b50b163f3a036c08b1b4501360398e8100b201b443980a100e603f413780490b522384026816f01b23a2c1168e8281430164036820f0632030405083b48183033c07e807300da02c402680c0819f01b4107831900b2033c5ab85b50769033e03980fd00da02c40678e7e818339b474580c11d05033e0678e6c80db01cc08380fd00da3a22083c09701fb01cc73b40d99cda07f40c98e88819f01643138e8b05ea056c71d80171b6e0d3403a40c180b218b40b7822d0e9a092a039c07301b201b4060407380e63f2c06c80cf041e064a06cc0731ffd03067e5807381d2033c439826f00e601642d488e1002a030406c8aab02de157c026822d0ad9036602c85a911c201242b88fa703a64022060c073002a12e406040cf807201ca060cf950952006c701408585ee0d2a039c073041e03040c980851ffd03067e5808580b201cc04285d10d560c6410785ed014316d4470409d838a03f40ed818903820c8a042c073016201cc56880a1010a005c067800501b2041a042c0c1000a021404e40d983a6046a067cd1b1abe12f46a340c19abe34c40ae8d4681433f2403980b100e63e545688fd5194a328402c862d02de12e405081611f99028602c862709721bcc1838a391f9d01d61fc87a50f6a075432a407380e63f2404b806d1fe901ce0508075018201cc04b40c19f960286050809700e6002404b8255054a36a2057c1ff0046030406740a1812202bc7e680d91f9e0dc414f8f0f01422b7c7ea40d9812218643d28fcd014207fc2aa81791c05028604880a0815f02bc7e780e9012226d47ca40c183fe04d42148b4515e102be01e8058814303047ca408b84ae36a202cc0e900b101ce0ff807304de062203dc2e31f9101d60048da080e707fc3cc815480b30164039803f012d01ce7ca8059007e01ea01cc015007101660458873063209bc0398059038e13ec0a240739f2a0166045805910e60c6410782ff05b60a3419c8073038e15aa039c87306320b6c146832f067209bc107864301423f2c5558edb0216036478c4059815e022c0878319038e21cc18c82db051a147c439826f06320b6c146832f041e0ce403983d3022a01d40858058822b205406c905f086a15c202cc2fb00b1043e0458319038e12e4439831905b60a3419c81a5041e01cc1e984cd0de61df4823830707da064410a82c91f9d02be0578ad1011502be04580af10e60c6410785d116ae0b6c14685b5067617b2057c08b0632)) (q (ReplayFast.packedGroup 6 0xd404e80090086062c03885e1009600e405682ab01a213f403484d903f201541bd815b023a06741ad86210bd61a7c7e9800900963f3c7ea8d9b0cf6121c10440ad801a058a04ec043001a002402580ad013a02be147900c815b00241478e1a813b02742c09014813b100411186f3153a1dfc3ff84cd05420a5c06485ff0e22039a01ac009009600e42c385a3088e00d418a844101ea404202ac009031603e4025805480b300243e28015003e34ba021ce771d12002401c849f08960b92004c00902c2036c004c0e90292010c7c2800907da0fe41fb8df3162a0512004c0e90012131402c80431f0a2044095400980860024056809d1f1e2b9c05740ad801202740568f8e814f003c0c7409d813a010c7c2814900b2029c7c68f7f018a3c1a053c04300de063c02c814900863e1400780111be60dac760409d80b2010c7c2814909ce029a004c00900b301647c340099f16002404e8f0700863e14274814900863e147c483f70372399a04ec0090532027401d8eff145e155417380431f0a13a41018d930e7a393204ec09d1292351204ec025001201640218f8502ce106478386ff0b7d00267338043013a3e2c02c800900460b740cd409d9b2e0a640588f2680b30164046c0491f05018e2d38b5702a9016602c803d00b23e2c2d18591011a3c9a02ccf89009206b403180591f16189c0218f85013a14ec05d409d80863e144d481fd124e07c4143809d02ae071c18281dd1be613dc10a84a480c7018c7c480b71e0d02ee1fb880702421e9a05bc0431f0a0fdc0e68e67005a02fc7c780bb1efd00b601684771f1d018e02481ac80b301240bc8f89129201643148f8f0786167c0218f8507ee018c7bf8f8d083210e45248ec11e0e053415c813704da399a031c0590b3e18b40ff8171016e078202ccf890c5a2524058841900863e1423b83a3128a16d40314043826a06c47c3804900b217840c884310b4e010a08ec62708ea1934264845e80b301640d8803b163204720c8c1b11f16064402cc1b10bc207fc01f81e305ce06cc02c8f8b1efe399c6cb84a320e906ce09a81b11f0d04d609a81b182c2036a09ac0e9026a13142f086190086049c7c182b11f1904d601d8b19026906b6021811c829305247c1414581b60512039c5d900e506ae1c980fc81d71764075411b8bae046a072c15d1b81029605280e4834f13441c241a382d2152a0d0c78301f906663058f54830b193c07e41838dea03f20c0c34f01f905b646180fc82d300e47c2407780ee00ea0acc7090789052620480151a8a3dfc0248f870332399a0a0cf070257008c7c740bf9efa2b9c29d404f809e02fa066c17b06a5017600282a30f1a03344688903092a05241a381ab00b9048e0c09014823f0e3c55088dd0c0e01c2087c26704d5041e6438f5e81bb00e47c140d9820a0a3c77640d3855a126451540c5891e1cbc4b680e91ef9029e27f8f8c814700e40d0408d8c3a018a042c37b071608e4083404f8c7a00140468f7e8047008c05180c5009e021405388fd1f1a123c6cb844f01ba06b43ed40c5810a028c05383990ba216ac06d8afb01a6004c56f811b04b60314808900b1ffa05a424788b4818b004c2c280c51ffe3eb4806814107ee00c43d38017034d031624780c501b20b0474040d9891e25cc06bc019006103166d288b51b41028e05380850ba2028c2d580db15f6096c7e88fd31b360b0473b40ad89ae047a053c023018a3dfc01180c500423f22042c2911f9a029c56f85d1015a43e408d8625010a06dc0a5892502d9034e0db801311ea048c2f38184815b008c05640a78046036c05380ad821e013a053c0db01473dfc011c0230072028c2c880a6814700e402080230a1e0a4406940918072024479a4023808200e47af8039008219c47a280a300ce023c2d382a5091e03641cf84650ef2008c41b863d1eb9028e00d815c810b081c0d98182809f04ac3988f85018a3df402784d90a1603740ac404f8256013c4fd80a3098a2b4427b404f82560c0c184804f0146131427b820f0386035a027cf8502560b9c0278ec1061203140118465010a3e1c18e809d09890216011889b08ea02b2027c7311efa031400884f70c32028c45687b503ce2bc41e9804f010904ae0d18adf1b2e06b40d88f7d037e028e7338f8b04f617442558b250d760b9c09588cf01ba028a095c34909ca18a4095869a837f008c4fd82e7115a079c1da8af108921d1a0d8c1a31f0a142c06e84d915be03147be81599f0e11543e09051213a0f1c1e283ed07ee0f4c0ac8f88835b002473341a39f0a3c9c14c84bf018a008c23282911f0e0c747608f8d091e25cc04240c5818a00840d188e11f1606846cb8e671f1a002413d85510811068e2d480c4834303142d480c5004204144708f27041e21cc495857f051906664058f8c82d306c46d340c5818a3e0a091c5ab036e048c1dd85c6818b17440b480c501b607fc10682070ba206dc08d814b02db00640c3823f06f60a320a5c1b70c0a00740a58186818b248406d40ad8ba21aac21889fb09da158c056816d0189064e08c8e6a8323168c793418d9e4e16646cb418981fa3e020bfced11f9e3f347e58adb1fa905e62d1811c80f301e4374416b838e22ca08fc043026904760478f2881f703f47ca40c781c6405202dc741018d00c600e80fb0062058408e805b1c2e) (ReplayFast.packedGroup 6 0x1d401d80a1098a0c7c7c782f50a9e064a03ac03f0009011e002803f000a0c7c7c78043008e00ec26f8f7d0816399a023c005011a010c023806384be00aa023c063000a001c2d180a11f16011c0a38f0680c7001401f831f1f1e010c6a182f51a6e046468f400580c60014046406380c6001401982a300ea01dc0248a2900cd01de0208049000e003407081811d2501560218049084e015203ac039000a012401d800f034e012401c800500c600cc15186f3034228a43bf8075120a395203ac039009201d40208f67007a104203ac049205200f48124063800a011602480431f45001600280a100660014031803d0086037c7d482211f5e01147d6406380861a940854005800a00cc03180770072010c03a802b0b223d8401c804300ea00ac2d382a305ea44f462982530ef21dfc3bd8215034a414c257905f20a203dc14e8f6c80eb0a8c03a8041095a025a03bc039007a023c02080330546010c0458075001e00f401980770082149a03bc0410c3e0684718407585ea0334514406380c600141c38d4501362bcc3748f8f04de079c01182431e0d01c602185a300ee00aa031c005006600f43138f8500863e246a283f7001e37cc04480750416054c85b8f07010e28b44248f8f05ce04e42858112800b00cc0318005007a013c882862701763e22027c0390a82023a002c0630066010c00280391f1601c4731827b009d01e624c816480e300cc031800500723e2c038910500ef00e402e8f8f08ee3e22038c0391f1600942c88f8f00ba00e4115841880bb0bd401c80f31ccd00161c382a300861504085800508a2010c2a0810b00560a8c2c88097035644f417a82150efe0d4c82f828a800b150403b8c4f189a397415180050f02061402e4063806605a47c282a300c601c40d485a306fe3a5a038cf6b1cae001448440638066010c01e8fa500c605b47fd4033813e3b6c0588071006601e47608dc7007200ec0dd861e80f301e404c8ee480f3036c05980b080e300647608039093602b4019804301723b247608039011e06ec02380ae8067027c0198edf1db601c400780430172004c1318591010901c605c849a8067010c76480ad0bea027c03880bf01b6023c0bd817d02ee163401981a31de900ce0058043001e00cc03c831f05523b1205fc03900263b0205bc1311f1d01e60af8dc880e3003c03880790072004c6f940718bea023c038861f1b8d02be0a38ea6813f02bc01c8ec10162027c057801301663b941e68edf0a0211da059c1b7061902c60218ec8815f010c76480af00e23acc04f8041001a168c0588627017610b2058c4151df902be06d8ec11c6e010472382f5080a04ba04fc04900863b2c04f8ec101b606dc18685791ddd027e227803901b2027a056c0491db102860218f7c812f00e475185a31cc101fe07e8f7e80e3036c76040639eae01048004057808601240c48f9680ab3e0c11d8e10808701fc050805500e2018c05680090086025c020844f015e404c6678ccb051e015a057c0ad001200e435140a180aa02b403880971fa2189c73b800d014202ec7e7406380c602b403f8e1880c717540318034815b168c04b4071815a109402a80490c4e28e47f885d500e102b604b809d8092161a021c04300120154024809d120e02b430c87a51fa63f244048fce815b0024021809d120e02860048039007a11e204ec0430012025c2668175208e240c4c78fd28087025c0bb800d001200e40248043033202cc7444097801200e401d809700c6023a04bc00900d300e41b64055801200e402a8069012e00ec58c808e812f027404b80690bc2169c2188314813b007c034409780d2025c313858b003d025e04b80090b46356c74384b72021025e034801f0012012c039406980d201fe31385d5147200d2034c069081e002403485a3051e40c2034c055001200e4047803b00c728bc119806280ab01247f6801f001200e458c803b0bc2012403f8586806b01540048035015e3f3a02ac055001200d4020801f00d2025c7e48fed1fee3fd455f84451db2005c7084097801200d40208069003e025c04e90011ffe0cfc004409d801200d40348043012e0fdc13b8041001a2c9417381e5042a0b8414f9014812f0024020844f0086003400f8fcb1faa05fc50e80171c0501a60348fcd003e01547e480350086003418a862701763f2a034c009006a007c034805b00e300d40218009001a015403881091fe901c601a8043001a168c00481090176189c808406980120a3c7ff4055801200e40de801b003e010c01a8055020a3f3a02ac105001200340208e031f9628747ea403581da002200fc009007207d4004804b003e006c01a80550bc23f4c7e48fcf1faa3f341d2881701a6028202ac009003e1784025803900aa189c068814709fa025c3358475023a192422f852102b60b6c263819f0bca173202ac315006b010c00485a3031601c42f0804b00aa00d48088da9202a03440a384d9048e3c8201ac043001a00d202cc28f00110156021801f0036003400480351fea401c04080171dc500d62e08008803f010c01a801f1fa6003400483bd03ee380c11186f301de1d7402c401f8086002401a818b00e209dc00f87790efe411c02a84b700d2005468d406994c61e746d240558f3a36a200fc269106e0a8c00f8ee2806b010c01a8fc9001a00242e08ff4806b))) (q (q (ReplayFast.packedGroup 6 0xbdc18983bf0cfe1494117400b808e00240208001003e048c7444007808e002402080390016001c1db400b8016005401e400b801a011c00480410002009c00f8007001e00440728ee5009e020480040078002007c01382f70b4613ac005800d02fa0efc3bf877b0e0620ac1244001804e007c02380090072062c000802d000e0d8420382e3001e004401e8e031da20dac08f8fca805b011c06780088003009c00f8047001200e4000803b005a01447a48f4d083600f454f8f508003011c0048041003e009c7ea84eb00023f2c7e984ff0067012401e4001804e011c0048041003e00cc7018fd50002065c379875d15463284652812d06aa289403d83fb035202a42894033804e007c023800900823f54275801b035e00f2013c005008e002401c8f5900b63f3200fc033003e0014023800900723d6478d90071d063f3402084b70da2355c2ea8ac3004e00d2019c047001200e426f8037001e00ec22586c6803f011c0048039003e00b4026805300aa3d147e580411faa015c01a841b046600cc01e40578baa011a02ac0470baa011c00482a5006a11fc2d3841b04661e9440c803d091e1852029c0470baa011c00480391ebe010401a8a2f0466017a00fc0470012057400f8055202a139c0298ffe80ab011c004815d007200ec02a803d0092005402e810503bd01560238009007200ec02a805700b2011a02bc047001205747018fd501c63f2a02ac103008d007e023800902ba015400f8049007a014c12b90ab1e1e0fb413c4053800a011c024803d003e00240ae8fd31c363c8405580eb00e6014c05a806d0766357202ac0470012057402a803d09fe3ffc0638e1a80ab011c00480390076015c02a405d808e00247e58e81096e355202bc399008e002401c803b020a01ec73b81a908b6065202ac1051fa5013e0238009007213a4458836b076e0044772404d808e02f40044049824e007a023c0051f4e011c024810b1ef901267d68f95003a3b240098d47101639b2023cf9502de036c0278043808600247be404380fe05bc0b98f07098a1bcc02180ca808b05ec0be82ba80870bd4095403d808e3d54024803d0082010c07e8427008a003c268812e8093011c06d8f82808f011c6cf804d01ba004c024404d800a3fba024c04900463f246a980031e2e010c179807c80933f246a980030086074c749902b10160074777404780722bec7c14045807200ec033804d1c21010e7d1803d9f92002401c8f551cfe168c7f9803d1e2e01042ea8ac3006a009c6a984b71fe9009e2ea80270cda0cc201ece7f0012019c01c8f5507063f22019caf5044900b658c801e8057036c00188e30f021db414a8046800b001401c802d009200ac7c140058056010c0248fa3005600b402b800500923d547c18ff5054a01540078d53096e39fa016c04900663f24015c02b005a036c0378068805f01d44cb402d80560014021802d00723e3c7be8045007a3e2c115809b08320172016c02b005a00bc00b803a805700b4015806501b63f3c037c3e302290196024804301223dfa015c02d0092010c0488f7f005a010c2fa802b00ca001403785d3007e004c25a83e10086052c10a80710a12207c1c0810d003a0252038c3570c2501be7e5801300de12d41fb801d0d8a3b42037c02d008617d457d802a80cb010c7ca402d808600b407d8069005a168c51c8627051e4042026c2a9030500b60b780db1efe168c7c58627147201a2002c5d10c5243e400280390b2201247c180691efd001602686291472001401680430af201047be81ed00463c1c00585a31f1610a40328e670252020c08b84d90a0e18847c2811107a60562002c579008200147bf402d809a01042bc8d97063e3e140218f7d004601bc314802d02be28e47c48093053100b60248f83014e00b451c8f88809b18a4024804c80df01bc18f8d8e80d300bc00b8045011e00cc0218071008201a403b80891c3a0bd485a8e1a80ef010c6fe4069808a023c03480710182010c6a38e6d096e3eb2038c069008a023c01980711be6010c7be8f890f52022419e85651b2e0c7c7c74071806637cc0348045011e010c7c28f7d0f5204cc03886271f1501a6008802e809f0a3c7d64045805e004401c803300863df4019802f008a005c01c8f8f1f1237cc27b8564808b00e46a28f89008618a40228df3011210041418d97063e3e1427b8132808b005c0174033803a00be00280db15f6013c00280450066010c0098579091a036c0db818704de004c03c844d005e357c0598d46809f00142bc804501b606dc2d58033099a414c37988170086013c15380f6809f3eb40599014808f181435c8920808b01142bc8004808b010c20e80491fee001405980da800b013c0228033000a011c027806900ee02740c28049028e3c5a031c03b14aa00aa027c047000a00cc02780430072021403185d307ca0e0402582a3010e3ebc1ab823b1c39021e12e835102ee094a027c043000a011c01980850096003c12f804f0115018e031803a810b021c01c8043010a09740be817b0b1a0f02042c04b0072010c04240878072012c0a8804304ba021601d81250055011e0028047010a028405b82f5031902160218f7d006602340028085016e3e2417a813f1f1902160238033010a16447c7408585ea035489e877f00eb1bcc0b58418808f011c00780050066) (ReplayFast.packedGroup 4 0x3e14439826f18c63e1c005826b021e1dfc3bd870320be1da400780231e0e0044051400f800a3e147c782dd001d004627483890e5e040407f8261086a217c258852b0285003e00280011f0e414484e882b03ae076401483c70d0219fc0f383d30bfa1a7c5678f88801b000401c8f7f005e002e00082f505e60502004c00107f21d5c1304007800e036c7934007800a3d6400080fd007600247ab804b1ec20bd42e98007024e22f47ad8f5f09b2087c2c14007800e000407e80091eae012c7b082f5007600f403184d9001900260048d3b001e00ea004c001077a03f401d8009017a0bcc274801b020e00f2004c001004a07d42d380fd09be008c0a78f60800f0734000c047001200e4003803b06e6000400f8007008e002401c800b1eae02947b082f7004e13a401d841b007a00364cc80171d65002e02380090072001c01d8b1906e5001e0028007008e00240208001004e007c078800b1656175400686ef0906080c17383350be20f4c008803d190e0d547ff4011820a0002006c001008e002414780050016007c023800900822cac2d18007004e00046d480110186009c30c86f3060206d43e388310efe12c400640118022011a005c047001600ca008c00900824052005c047000e0024013800104ae1bcc3bf800a801b009c000801f09d6)) (q (ReplayFast.packedGroup 3 0x8400180d7000200f40068d5f0046357469a848f05e60b1c08d8d58800b36440118daa800700140018ff8801b02cc0004003800a00fc6d180131aae00140008fcd00061bcc0e990090046205478d4009800a002c003800d00123c6c009801d1242355c01080191dba083c2608031027604f46d14009800e002c0068013003a24840db80210032083c0c3803d006209bc1fc800f0002008401e8013001234d40158d90801b004c010800515f600640188023007a0fe400e800f001a402424b83d91dc9003e0028fcd096a0f64768400d8002001401e81d300d60fe4112848c80170004003807f000a000401c800d007e) (q (ReplayFast.packedGroup 2 0x2400380010006011409740098002001c00482f52029002600280410005001e00280fd0001001600280430005001606d816f0007000400580070012008401e8003003200c400e8921036e079c107818704de0034059824300560012006c0251f96366c00785d311da0182001c00b0026353400380090016) (ReplayFast.packedGroup 0 0x140018007051e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29495 : (runProg 6 (evenMask 217) (s29495,get4 s29495 0) p29495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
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
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s29495 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3825,(R (R Z7747 u34 34) u98 98),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u118 Z1130 118),Z5201,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1996,(R Z6224 u74 74),Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7116 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4820,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1330,Z5402,Z1330,Z1330⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6453 u34 34) u98 98),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7249 u34 34) u74 74) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4953,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1501,Z5684,Z1501,Z1501⟩,⟨Z2335,(R Z6648 u123 123),Z2335,Z2335⟩,⟨Z3337,Z7399,Z3337,Z3337⟩⟩,⟨⟨Z920,Z5062,Z920,Z920⟩,⟨(R u96 Z1647 96),Z5970,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R Z6910 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3561,(R Z7579 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3861,Z7791,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1164,Z5252,Z1164,Z1164⟩,⟨Z2026,Z6280,Z2026,Z2026⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7141,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z366,Z4881,Z366,Z366⟩,⟨Z1371,Z5529,Z1371,Z1371⟩,⟨Z2219,(R (R (R Z6493 u34 34) u89 89) u98 98),Z2219,Z2219⟩,⟨(R Z3179 u54 54),(R (R Z7290 u74 74) u123 123),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z681,Z4978,Z681,Z681⟩,⟨(R u32 Z1523 32),Z5712,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R Z6752 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R (R (R Z7451 u34 34) u98 98) u123 123),Z3412,Z3412⟩⟩,⟨⟨(R u67 Z981 67),Z5086,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6030,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z6993 u34 34) u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3647,(R (R Z7641 u89 89) u123 123),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3880,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨(R u112 Z2061 112),Z6348,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R Z7181 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R Z484 u9 9),Z4917,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1418 32),Z5564,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2260 48),(R (R Z6542 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3235,(R (R Z7322 u34 34) u98 98),Z3235,Z3235⟩⟩,⟨⟨Z740,Z5002,Z740,Z740⟩,⟨(R u96 Z1561 96),Z5795,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R Z6804 u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3447,(R Z7510 u123 123),Z3447,Z3447⟩⟩,⟨⟨(R u116 Z1028 116),Z5134,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6098,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2673 116),(R Z7052 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3701,(R Z7671 u123 123),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4760,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1244 96),Z5362,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6410 u34 34) u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7214 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z4936,Z588,Z588⟩,⟨(R u96 Z1456 96),Z5603,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,Z6576,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7359 u34 34) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5033,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5857,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),Z6848,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3510,(R (R Z7530 u34 34) u98 98),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5172,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1954,Z6140,Z1954,Z1954⟩,⟨(R u113 Z2726 113),(R Z7084 u89 89),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3758,(R (R Z7710 u89 89) u123 123),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3829,(R (R Z7753 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R u118 Z1137 118),Z5206,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2006,Z6244,Z2006,Z2006⟩,⟨Z2833,(R Z7121 u89 89),Z2833,Z2833⟩⟩,⟨⟨(R u67 Z332 67),Z4840,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5413,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2193,Z6458,Z2193,Z2193⟩,⟨Z3138,(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),Z3138,Z3138⟩⟩,⟨⟨Z660,Z4966,Z660,Z660⟩,⟨Z1508,Z5692,Z1508,Z1508⟩,⟨Z2339,Z6700,Z2339,Z2339⟩,⟨Z3352,(R Z7421 u123 123),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5067,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1651 96),(R (R Z5990 u34 34) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R (R Z6922 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3589,(R (R Z7593 u34 34) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z153,Z3868,Z7795,Z153⟩,⟨Z1178,Z5264,Z1178,Z1178⟩,⟨Z2030,Z6292,Z2030,Z2030⟩,⟨(R u113 Z2936 113),(R Z7150 u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,Z4892,Z379,Z379⟩,⟨Z1377,Z5536,Z1377,Z1377⟩,⟨Z2237,(R Z6498 u89 89),Z2237,Z2237⟩,⟨(R Z3184 u54 54),Z7300,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z694,Z4985,Z694,Z694⟩,⟨(R u32 Z1533 32),Z5733,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R (R Z6762 u74 74) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3425,Z7492,Z3425,Z3425⟩⟩,⟨⟨Z992,Z5097,Z992,Z992⟩,⟨(R u67 Z1801 67),Z6040,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R (R Z6999 u34 34) u98 98) u123 123),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3658,(R (R Z7648 u34 34) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z187,Z3884,Z187,Z187⟩,⟨(R u32 Z1210 32),Z5312,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z6366,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),(R Z7188 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z522,Z4924,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5574,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3253,(R (R Z7333 u34 34) u98 98),Z3253,Z3253⟩⟩,⟨⟨Z748,Z5013,Z748,Z748⟩,⟨(R u32 Z1576 32),Z5816,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),Z6826,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3455,(R Z7514 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R u116 Z1035 116),Z5141,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1899,Z6112,Z1899,Z1899⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7067,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3707,(R (R (R Z7688 u34 34) u89 89) u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z293,Z4766,Z293,Z293⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5376,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2143,Z6416,Z2143,Z2143⟩,⟨(R Z3078 u52 52),(R Z7224 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z613 u74 74),Z4941,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1471,Z5652,Z1471,Z1471⟩,⟨Z2313,(R Z6594 u123 123),Z2313,Z2313⟩,⟨Z3320,Z7363,Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5042,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5865,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),Z6866,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,Z7539,Z3521,Z3521⟩⟩,⟨⟨Z1098,Z5179,Z1098,Z1098⟩,⟨(R u118 Z1970 118),Z6160,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2780 118),Z7088,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3762,(R Z7727 u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3852,(R (R (R Z7766 u34 34) u98 98) u123 123),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u118 Z1141 118),Z5223,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2016,(R Z6252 u89 89),Z2016,Z2016⟩,⟨Z2837,(R (R Z7128 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u67 Z344 67),Z4854,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5453,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2204,Z6464,Z2204,Z2204⟩,⟨Z3147,(R Z7262 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4970,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1515 u89 89),Z5697,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2343,(R (R Z6721 u34 34) u98 98),Z2343,Z2343⟩,⟨Z3384,(R Z7437 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5071,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z6001,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R (R Z6936 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3615,Z7601,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z158,Z3872,(R Z7815 u123 123),Z158⟩,⟨Z1189,Z5273,Z1189,Z1189⟩,⟨(R u48 Z2039 48),Z6304,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,Z7169,Z2958,Z2958⟩⟩,⟨⟨Z405,Z4904,Z405,Z405⟩,⟨(R Z1407 u89 89),Z5540,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2243 48),(R Z6520 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3202 118),(R Z7309 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z706,Z4994,Z706,Z706⟩,⟨(R u96 Z1547 96),Z5746,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R (R Z6769 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,Z7498,Z3433,Z3433⟩⟩,⟨⟨(R Z1015 u52 52),Z5111,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6054,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2617 113),(R Z7007 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3666,Z7652,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z260,Z4737,Z260,Z260⟩,⟨(R u32 Z1219 32),Z5338,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z6392,Z2084,Z2084⟩,⟨(R Z2998 u114 114),(R (R Z7204 u74 74) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4928,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5580,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3262 u123 123),(R (R (R Z7343 u34 34) u89 89) u98 98),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z766,Z5017,Z766,Z766⟩,⟨(R u32 Z1580 32),Z5827,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R Z6832 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3465,(R (R Z7520 u89 89) u123 123),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5146,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6124,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7072 u34 34) u98 98),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3713,(R (R (R Z7694 u34 34) u89 89) u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4775,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1310,Z5390,Z1310,Z1310⟩,⟨(R Z2161 u34 34),Z6434,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3105,(R Z7234 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z618,Z4945,Z618,Z618⟩,⟨Z1481,Z5659,Z1481,Z1481⟩,⟨Z2319,Z6616,Z2319,Z2319⟩,⟨Z3324,Z7374,Z3324,Z3324⟩⟩,⟨⟨(R u50 Z896 50),Z5052,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1638 32),Z5872,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2460 48),Z6889,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3528,Z7549,Z3528,Z3528⟩⟩,⟨⟨Z1116,Z5186,Z1116,Z1116⟩,⟨Z1981,(R Z6174 u74 74),Z1981,Z1981⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7094,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3778,(R (R Z7737 u34 34) u98 98),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3857,Z7773,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1155,Z5236,Z1155,Z1155⟩,⟨Z2020,Z6262,Z2020,Z2020⟩,⟨(R Z2865 u52 52),(R (R Z7134 u34 34) u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z353,Z4866,Z353,Z353⟩,⟨Z1363,Z5522,Z1363,Z1363⟩,⟨Z2209,Z6484,Z2209,Z2209⟩,⟨Z3155,(R (R Z7270 u74 74) u123 123),Z3155,Z3155⟩⟩,⟨⟨Z677,Z4974,Z677,Z677⟩,⟨Z1519,Z5704,Z1519,Z1519⟩,⟨Z2348,Z6734,Z2348,Z2348⟩,⟨Z3394,(R (R Z7445 u34 34) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u67 Z968 67),Z5078,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R (R Z6972 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3619,(R Z7635 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3876,(R Z7830 u123 123),(R Z162 u3 3)⟩,⟨Z1195,Z5291,Z1195,Z1195⟩,⟨(R u48 Z2047 48),Z6336,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2964 50),(R (R Z7177 u74 74) u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z475,Z4911,Z475,Z475⟩,⟨(R Z1411 u123 123),Z5558,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2253 48),(R Z6532 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3223,Z7313,Z3223,Z3223⟩⟩,⟨⟨Z724,Z4998,Z724,Z724⟩,⟨(R u96 Z1557 96),Z5772,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z6794,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,Z7504,Z3439,Z3439⟩⟩,⟨⟨(R u116 Z1022 116),Z5129,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1864 116),(R (R Z6064 u34 34) u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2663 116),(R Z7044 u74 74),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3675,Z7664,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z264,Z4745,Z264,Z264⟩,⟨(R u96 Z1235 96),Z5356,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2112,Z6402,Z2112,Z2112⟩,⟨Z3018,(R Z7208 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u67 Z556 67),Z4932,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1446 96),Z5585,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R (R Z6568 u34 34) u98 98),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7353 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z5029,Z774,Z774⟩,⟨(R u96 Z1600 96),Z5837,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R (R Z6844 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,(R (R Z7524 u34 34) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5160,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1946 u34 34),(R (R Z6132 u34 34) u98 98),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2719 113),Z7079,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3724,(R Z7701 u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z308,Z4791,Z308,Z308⟩,⟨Z1316,Z5396,Z1316,Z1316⟩,⟨(R Z2183 u98 98),(R Z6444 u123 123),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3121,(R (R Z7239 u74 74) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z634,Z4949,Z634,Z634⟩,⟨Z1486,Z5679,Z1486,Z1486⟩,⟨Z2330,Z6628,Z2330,Z2330⟩,⟨Z3328,(R Z7393 u123 123),Z3328,Z3328⟩⟩,⟨⟨(R u50 Z901 50),Z5057,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1643 96),Z5960,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),Z6897,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3555,(R Z7564 u123 123),Z3555,Z3555⟩⟩,⟨⟨(R u118 Z1125 118),Z5194,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1990,(R (R (R Z6194 u34 34) u74 74) u98 98),Z1990,Z1990⟩,⟨Z2796,Z7103,Z2796,Z2796⟩,⟨Z3820,(R (R Z7741 u34 34) u98 98),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3826,(R (R Z7750 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u118 Z1131 118),Z5202,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2001,(R (R Z6228 u74 74) u123 123),Z2001,Z2001⟩,⟨Z2818,(R (R (R Z7118 u34 34) u89 89) u98 98),Z2818,Z2818⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4822,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1333,Z5404,Z1333,Z1333⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6454 u34 34) u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3132,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3132,Z3132⟩⟩,⟨⟨Z647,Z4956,Z647,Z647⟩,⟨Z1502,Z5685,Z1502,Z1502⟩,⟨Z2336,Z6652,Z2336,Z2336⟩,⟨Z3339,(R (R Z7401 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5064,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5978,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R (R Z6915 u74 74) u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,(R (R Z7588 u34 34) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3862,(R Z7792 u123 123),(R u67 Z139 67)⟩,⟨Z1167,Z5259,Z1167,Z1167⟩,⟨Z2027,Z6284,Z2027,Z2027⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7142,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z374,Z4882,Z374,Z374⟩,⟨Z1374,Z5530,Z1374,Z1374⟩,⟨Z2228,(R (R (R Z6494 u34 34) u89 89) u98 98),Z2228,Z2228⟩,⟨(R Z3180 u54 54),(R Z7291 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z689,Z4979,Z689,Z689⟩,⟨(R u32 Z1530 32),Z5720,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R (R Z7452 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R Z984 u81 81),Z5087,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1796,(R Z6034 u74 74),Z1796,Z1796⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6994 u34 34) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3649,(R (R Z7643 u34 34) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3881,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1200,Z5306,Z1200,Z1200⟩,⟨(R u112 Z2064 112),(R Z6360 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R Z7185 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z512,Z4921,Z512,Z512⟩,⟨(R u32 Z1419 32),Z5565,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),(R (R Z6544 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3236,Z7324,Z3236,Z3236⟩⟩,⟨⟨Z741,Z5004,Z741,Z741⟩,⟨Z1572,Z5810,Z1572,Z1572⟩,⟨Z2401,Z6806,Z2401,Z2401⟩,⟨Z3451,Z7511,Z3451,Z3451⟩⟩,⟨⟨Z1029,Z5136,Z1029,Z1029⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6104 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z7053,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3703,(R Z7683 u123 123),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4761,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1247 96),Z5368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6411 u34 34) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3052,(R Z7215 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z590,Z4938,Z590,Z590⟩,⟨(R u96 Z1457 96),Z5607,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,Z6586,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7360 u34 34) u98 98) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5034,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5858,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z6853,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3512,Z7532,Z3512,Z3512⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5173,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u118 Z1958 118),Z6144,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2774 118),(R (R Z7085 u34 34) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3759,(R Z7714 u89 89),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3830,(R (R Z7763 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1138,Z5211,Z1138,Z1138⟩,⟨Z2007,Z6246,Z2007,Z2007⟩,⟨Z2834,(R Z7124 u89 89),Z2834,Z2834⟩⟩,⟨⟨(R u67 Z333 67),Z4843,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1355 u89 89),Z5414,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2200,Z6459,Z2200,Z2200⟩,⟨Z3141,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3141,Z3141⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4967,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1512,Z5694,Z1512,Z1512⟩,⟨Z2340,(R Z6704 u123 123),Z2340,Z2340⟩,⟨Z3372,(R Z7423 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨(R u96 Z1652 96),Z5994,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z6923,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3595,(R (R Z7594 u34 34) u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z154,Z3869,(R Z7796 u123 123),Z154⟩,⟨Z1181,Z5265,Z1181,Z1181⟩,⟨(R u48 Z2032 48),Z6296,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2942 u89 89) u123 123),Z7155,(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨Z380,Z4899,Z380,Z380⟩,⟨Z1379,Z5537,Z1379,Z1379⟩,⟨(R Z2238 u123 123),(R Z6500 u89 89),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u118 Z3189 118),(R Z7305 u123 123),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z695,Z4991,Z695,Z695⟩,⟨(R u32 Z1534 32),Z5743,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R Z6763 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,Z7493,Z3427,Z3427⟩⟩,⟨⟨Z995,Z5100,Z995,Z995⟩,⟨(R u67 Z1809 67),Z6046,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7000 u34 34) u98 98),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3660,(R (R Z7649 u34 34) u98 98),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3885,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1215 32),Z5328,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6372,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),(R (R (R Z7192 u34 34) u74 74) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z531,Z4925,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5575,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R (R Z6557 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3258 u123 123),Z7334,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z749,Z5014,Z749,Z749⟩,⟨(R u32 Z1577 32),Z5819,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R Z6827 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3456,(R Z7515 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1036,Z5143,Z1036,Z1036⟩,⟨(R (R Z1919 u69 69) u97 97),Z6118,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7069,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3708,(R (R (R Z7689 u34 34) u89 89) u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4768,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5378,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2146,Z6418,Z2146,Z2146⟩,⟨(R u116 Z3092 116),(R (R Z7225 u74 74) u123 123),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z614 u74 74),Z4942,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1473,Z5655,Z1473,Z1473⟩,⟨Z2314,(R Z6596 u123 123),Z2314,Z2314⟩,⟨Z3321,Z7366,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5043,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1630 32),Z5869,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2437 112),(R Z6881 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3522,Z7543,Z3522,Z3522⟩⟩,⟨⟨Z1100,Z5183,Z1100,Z1100⟩,⟨(R Z1972 u98 98),(R Z6162 u123 123),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7091,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3763,(R (R Z7728 u89 89) u123 123),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3854,(R (R Z7767 u34 34) u98 98),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1142,Z5225,Z1142,Z1142⟩,⟨Z2017,(R (R Z6254 u34 34) u98 98),Z2017,Z2017⟩,⟨Z2838,(R (R Z7129 u34 34) u98 98),Z2838,Z2838⟩⟩,⟨⟨(R u67 Z345 67),Z4861,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R Z1359 u74 74),Z5459,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2205,Z6466,Z2205,Z2205⟩,⟨Z3150,(R Z7264 u74 74),Z3150,Z3150⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4971,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1516,Z5700,Z1516,Z1516⟩,⟨Z2345,Z6722,Z2345,Z2345⟩,⟨Z3385,(R Z7441 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5072,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z6002,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),Z6946,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3616,(R Z7630 u123 123),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3873,Z7816,Z159⟩,⟨Z1190,Z5275,Z1190,Z1190⟩,⟨(R u48 Z2041 48),(R Z6308 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,(R Z7170 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z470,Z4905,Z470,Z470⟩,⟨(R (R Z1408 u89 89) u123 123),Z5541,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2247 48),(R Z6524 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3207,(R (R Z7310 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R Z720 u74 74),Z4995,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1548 96),Z5749,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),Z6779,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,(R Z7499 u123 123),Z3434,Z3434⟩⟩,⟨⟨Z1016,Z5113,Z1016,Z1016⟩,⟨(R Z1843 u52 52),(R (R Z6061 u34 34) u98 98),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2659 116),(R Z7039 u74 74),(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3668,Z7656,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z261,Z4739,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5339,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6396 u123 123),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R (R (R Z7205 u34 34) u74 74) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4929,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5582,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z6562 u34 34) u98 98) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R Z7344 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z771,Z5018,Z771,Z771⟩,⟨(R u32 Z1581 32),Z5833,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R (R Z6839 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3467,(R Z7521 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5147,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,(R Z6126 u89 89),Z1924,Z1924⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7073,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3715,(R (R (R (R Z7695 u34 34) u89 89) u98 98) u123 123),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4778,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1312,Z5391,Z1312,Z1312⟩,⟨(R Z2162 u34 34),Z6436,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3108,(R Z7235 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z621,Z4946,Z621,Z621⟩,⟨Z1483,Z5661,Z1483,Z1483⟩,⟨Z2326,Z6620,Z2326,Z2326⟩,⟨Z3325,(R Z7375 u123 123),Z3325,Z3325⟩⟩,⟨⟨Z897,Z5053,Z897,Z897⟩,⟨(R u32 Z1639 32),Z5954,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2462 48),(R (R Z6891 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3531,(R Z7550 u123 123),Z3531,Z3531⟩⟩,⟨⟨(R Z1119 u54 54),Z5188,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1984,(R Z6176 u74 74),Z1984,Z1984⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7097 u34 34) u98 98),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3780,(R (R Z7738 u34 34) u98 98),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3858,(R Z7774 u123 123),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1159,Z5241,Z1159,Z1159⟩,⟨Z2022,Z6264,Z2022,Z2022⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z7135 u34 34) u98 98) u123 123),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z354,Z4875,Z354,Z354⟩,⟨Z1364,Z5524,Z1364,Z1364⟩,⟨Z2212,(R Z6486 u123 123),Z2212,Z2212⟩,⟨Z3156,(R Z7274 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z678,Z4975,Z678,Z678⟩,⟨(R u32 Z1520 32),Z5705,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R (R Z6738 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,(R (R Z7446 u34 34) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u67 Z970 67),Z5080,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1770,Z6020,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R (R Z6982 u34 34) u89 89) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R Z7636 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3877,(R Z7849 u123 123),(R Z163 u3 3)⟩,⟨Z1196,Z5294,Z1196,Z1196⟩,⟨(R u48 Z2048 48),Z6340,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R (R (R Z7178 u34 34) u74 74) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z476,Z4913,Z476,Z476⟩,⟨(R (R Z1412 u89 89) u123 123),Z5560,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2254 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3224,Z7316,Z3224,Z3224⟩⟩,⟨⟨Z735,Z4999,Z735,Z735⟩,⟨(R u96 Z1558 96),Z5784,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R (R Z6796 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3443,Z7505,Z3443,Z3443⟩⟩,⟨⟨(R u116 Z1024 116),Z5130,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1866 u98 98),Z6066,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 Z2664 116),(R Z7045 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3677,(R Z7665 u123 123),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z265,Z4751,Z265,Z265⟩,⟨(R u96 Z1236 96),Z5357,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2121,Z6404,Z2121,Z2121⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7211 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z561 u73 73),Z4933,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),Z5586,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2302,Z6570,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7354 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z775,Z5030,Z775,Z775⟩,⟨(R u96 Z1601 96),Z5848,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R (R Z6845 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3503,(R (R Z7527 u34 34) u98 98),Z3503,Z3503⟩⟩,⟨⟨Z1070,Z5164,Z1070,Z1070⟩,⟨(R Z1948 u54 54),Z6134,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2720 113),Z7081,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3733,(R Z7702 u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z309,Z4795,Z309,Z309⟩,⟨Z1317,Z5397,Z1317,Z1317⟩,⟨(R (R Z2184 u74 74) u98 98),Z6448,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7240 u74 74) u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4950,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1489,Z5681,Z1489,Z1489⟩,⟨Z2331,Z6640,Z2331,Z2331⟩,⟨Z3331,Z7394,Z3331,Z3331⟩⟩,⟨⟨(R u50 Z902 50),Z5058,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1644 96),(R Z5964 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R Z6903 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3557,(R Z7566 u123 123),Z3557,Z3557⟩⟩,⟨⟨Z1126,Z5197,Z1126,Z1126⟩,⟨Z1992,(R (R (R Z6196 u34 34) u74 74) u98 98),Z1992,Z1992⟩,⟨Z2797,(R Z7107 u89 89),Z2797,Z2797⟩,⟨Z3821,(R (R Z7744 u34 34) u98 98),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3827,(R (R Z7751 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z1133,Z5203,Z1133,Z1133⟩,⟨Z2002,(R Z6230 u74 74),Z2002,Z2002⟩,⟨Z2820,(R Z7119 u89 89),Z2820,Z2820⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4824,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1348,Z5406,Z1348,Z1348⟩,⟨Z2189,(R (R Z6455 u34 34) u98 98),Z2189,Z2189⟩,⟨Z3134,(R (R (R Z7253 u34 34) u74 74) u98 98),Z3134,Z3134⟩⟩,⟨⟨Z648,Z4958,Z648,Z648⟩,⟨Z1506,Z5689,Z1506,Z1506⟩,⟨Z2337,Z6692,Z2337,Z2337⟩,⟨Z3341,Z7404,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5065,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5982,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z6919,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3566,(R (R Z7589 u34 34) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7793,Z141⟩,⟨Z1172,Z5261,Z1172,Z1172⟩,⟨Z2028,(R Z6286 u123 123),Z2028,Z2028⟩,⟨(R u113 Z2924 113),(R Z7143 u123 123),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z377,Z4885,Z377,Z377⟩,⟨Z1375,Z5531,Z1375,Z1375⟩,⟨Z2230,(R (R (R Z6495 u34 34) u89 89) u98 98),Z2230,Z2230⟩,⟨Z3181,Z7294,Z3181,Z3181⟩⟩,⟨⟨Z692,Z4981,Z692,Z692⟩,⟨(R u32 Z1531 32),Z5724,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R Z6755 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3420,(R Z7490 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z989,Z5089,Z989,Z989⟩,⟨(R u67 Z1798 67),(R Z6035 u74 74),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R Z6997 u34 34) u98 98),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,⟨Z3651,(R (R Z7644 u34 34) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3882,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1201,Z5308,Z1201,Z1201⟩,⟨(R u112 Z2065 112),(R (R Z6362 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,(R (R Z7186 u74 74) u123 123),Z2988,Z2988⟩⟩,⟨⟨Z518,Z4922,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5568,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),(R (R Z6553 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3251,Z7331,Z3251,Z3251⟩⟩,⟨⟨Z742,Z5006,Z742,Z742⟩,⟨(R u32 Z1573 32),Z5813,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R (R Z6808 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,(R (R (R Z7512 u34 34) u89 89) u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u116 Z1030 116),Z5137,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6106,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7054,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3704,Z7686,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z287,Z4763,Z287,Z287⟩,⟨Z1255,Z5374,Z1255,Z1255⟩,⟨Z2136,(R (R Z6412 u34 34) u98 98),Z2136,Z2136⟩,⟨Z3075,(R (R Z7216 u74 74) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z591,Z4939,Z591,Z591⟩,⟨(R u96 Z1458 96),Z5624,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,Z6588,Z2311,Z2311⟩,⟨Z3317,(R (R Z7361 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5035,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5859,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z6854 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3515,Z7535,Z3515,Z3515⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5174,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u118 Z1960 118),Z6154,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2775 118),Z7086,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3760,(R Z7715 u89 89),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3831,(R (R (R Z7764 u34 34) u98 98) u123 123),(R u1 Z43 1)⟩,⟨(R u118 Z1139 118),Z5213,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2014,Z6248,Z2014,Z2014⟩,⟨Z2835,(R Z7125 u89 89),Z2835,Z2835⟩⟩,⟨⟨Z336,Z4847,Z336,Z336⟩,⟨(R (R Z1356 u74 74) u89 89),Z5417,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2202,Z6460,Z2202,Z2202⟩,⟨Z3143,(R Z7258 u74 74),Z3143,Z3143⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4968,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1513 u89 89),Z5695,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2341,Z6708,Z2341,Z2341⟩,⟨Z3375,(R (R Z7424 u34 34) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z941,Z5069,Z941,Z941⟩,⟨(R u96 Z1653 96),Z5996,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),Z6928,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3613,(R (R (R Z7595 u34 34) u98 98) u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z155,Z3870,Z7812,Z155⟩,⟨Z1187,Z5266,Z1187,Z1187⟩,⟨(R u48 Z2035 48),Z6298,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7167,Z2946,Z2946⟩⟩,⟨⟨Z403,Z4900,Z403,Z403⟩,⟨Z1380,Z5538,Z1380,Z1380⟩,⟨(R Z2240 u123 123),(R Z6502 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u118 Z3192 118),Z7307,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z697,Z4992,Z697,Z697⟩,⟨(R u32 Z1535 32),Z5744,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),Z6765,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,Z7494,Z3428,Z3428⟩⟩,⟨⟨Z997,Z5107,Z997,Z997⟩,⟨Z1818,Z6048,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z7005,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3663,(R (R (R Z7650 u34 34) u98 98) u123 123),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z6389,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2996 u114 114),(R Z7202 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4926,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5576,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3260 u123 123),Z7339,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z761,Z5015,Z761,Z761⟩,⟨(R u32 Z1578 32),Z5824,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z6829 u34 34) u89 89) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3458,(R Z7518 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1042,Z5144,Z1042,Z1042⟩,⟨(R (R Z1920 u69 69) u97 97),Z6120,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7070,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3710,(R (R (R Z7690 u34 34) u89 89) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4769,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5379,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u34 34),Z6420,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u116 Z3093 116),(R (R (R Z7228 u34 34) u74 74) u98 98),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z616,Z4943,Z616,Z616⟩,⟨Z1476,Z5657,Z1476,Z1476⟩,⟨Z2315,Z6600,Z2315,Z2315⟩,⟨Z3322,(R Z7368 u123 123),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5044,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1635 32),Z5870,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2456 48),Z6885,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3524,(R Z7544 u123 123),Z3524,Z3524⟩⟩,⟨⟨Z1101,Z5184,Z1101,Z1101⟩,⟨Z1977,(R Z6164 u123 123),Z1977,Z1977⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7092,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3764,(R (R Z7733 u34 34) u98 98),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3855,(R (R (R Z7768 u34 34) u98 98) u123 123),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1148,Z5227,Z1148,Z1148⟩,⟨Z2018,Z6258,Z2018,Z2018⟩,⟨Z2839,(R (R Z7130 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨Z346,Z4863,Z346,Z346⟩,⟨Z1360,Z5514,Z1360,Z1360⟩,⟨Z2207,Z6478,Z2207,Z2207⟩,⟨Z3152,(R Z7268 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z671,Z4972,Z671,Z671⟩,⟨(R Z1517 u89 89),Z5702,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2346,Z6724,Z2346,Z2346⟩,⟨Z3388,(R (R Z7442 u89 89) u123 123),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5076,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z6003,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3617,(R (R (R Z7633 u34 34) u89 89) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3874,Z7827,Z160⟩,⟨Z1192,Z5280,Z1192,Z1192⟩,⟨(R u48 Z2044 48),(R (R Z6310 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u50 Z2961 50),Z7171,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z471,Z4907,Z471,Z471⟩,⟨(R (R Z1409 u89 89) u123 123),Z5547,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2248 48),(R (R Z6526 u89 89) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,Z7311,Z3211,Z3211⟩⟩,⟨⟨Z721,Z4996,Z721,Z721⟩,⟨(R u96 Z1549 96),Z5766,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R (R Z6783 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R Z7501 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z1017,Z5116,Z1017,Z1017⟩,⟨(R u116 Z1850 116),(R (R Z6062 u34 34) u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2661 116),(R Z7041 u74 74),(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3670,Z7657,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z262,Z4743,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5342,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6398,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R Z7206 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z545,Z4930,Z545,Z545⟩,⟨(R u96 Z1444 96),Z5583,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z6564 u34 34) u98 98) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7345 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z772,Z5019,Z772,Z772⟩,⟨(R u32 Z1582 32),Z5834,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R (R Z6840 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3495,(R (R Z7522 u34 34) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5153,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1928,(R Z6128 u89 89),Z1928,Z1928⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7074,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3719,(R (R (R Z7696 u34 34) u89 89) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4779,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1313,Z5393,Z1313,Z1313⟩,⟨Z2165,Z6440,Z2165,Z2165⟩,⟨Z3109,(R (R Z7236 u74 74) u123 123),Z3109,Z3109⟩⟩,⟨⟨Z622,Z4947,Z622,Z622⟩,⟨Z1484,Z5662,Z1484,Z1484⟩,⟨Z2327,(R Z6622 u123 123),Z2327,Z2327⟩,⟨Z3326,Z7376,Z3326,Z3326⟩⟩,⟨⟨(R u50 Z898 50),Z5055,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u32 Z1640 32),Z5956,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2463 48),Z6892,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3533,Z7551,Z3533,Z3533⟩⟩,⟨⟨(R Z1121 u54 54),Z5189,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1988,(R Z6178 u74 74),Z1988,Z1988⟩,⟨Z2787,Z7098,Z2787,Z2787⟩,⟨Z3782,(R (R (R Z7739 u34 34) u98 98) u123 123),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3859,Z7775,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1160,Z5242,Z1160,Z1160⟩,⟨Z2024,Z6266,Z2024,Z2024⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7136 u34 34) u98 98),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z359,Z4877,Z359,Z359⟩,⟨Z1368,Z5525,Z1368,Z1368⟩,⟨Z2214,(R Z6488 u123 123),Z2214,Z2214⟩,⟨Z3157,(R (R Z7276 u74 74) u123 123),Z3157,Z3157⟩⟩,⟨⟨Z679,Z4976,Z679,Z679⟩,⟨(R u32 Z1521 32),Z5706,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R Z6750 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,(R (R Z7449 u34 34) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u67 Z972 67),Z5081,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6022 u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),(R Z6985 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R Z7639 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3878,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1197,Z5303,Z1197,Z1197⟩,⟨(R u48 Z2050 48),(R Z6344 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2966 50),(R Z7179 u74 74),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R Z481 u9 9),Z4915,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1413,Z5561,Z1413,Z1413⟩,⟨(R u48 Z2255 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3228,(R Z7318 u123 123),Z3228,Z3228⟩⟩,⟨⟨Z737,Z5000,Z737,Z737⟩,⟨(R u96 Z1559 96),Z5785,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z6797,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3445,Z7508,Z3445,Z3445⟩⟩,⟨⟨(R u116 Z1025 116),Z5131,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R u116 Z2671 116),(R Z7049 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3680,Z7666,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z267,Z4756,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5359,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6406 u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7212 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4934,Z565,Z565⟩,⟨(R u96 Z1451 96),Z5592,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2303,Z6572,Z2303,Z2303⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7355 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z777,Z5031,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5849,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z6846 u34 34) u98 98) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3505,(R (R Z7528 u34 34) u98 98),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5165,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6136,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2724 113),Z7082,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3738,(R Z7708 u89 89),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z310,Z4814,Z310,Z310⟩,⟨Z1327,Z5399,Z1327,Z1327⟩,⟨(R Z2185 u74 74),(R Z6450 u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7241 u74 74) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4951,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1490,Z5682,Z1490,Z1490⟩,⟨Z2332,Z6644,Z2332,Z2332⟩,⟨Z3333,Z7396,Z3333,Z3333⟩⟩,⟨⟨(R u50 Z903 50),Z5059,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1645 96),Z5966,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R Z6904 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3559,(R (R Z7568 u34 34) u98 98),Z3559,Z3559⟩⟩,⟨⟨Z1127,Z5198,Z1127,Z1127⟩,⟨Z1993,(R Z6198 u74 74),Z1993,Z1993⟩,⟨Z2807,(R (R Z7108 u34 34) u98 98),Z2807,Z2807⟩,⟨Z3823,(R (R Z7745 u34 34) u98 98),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3828,(R (R (R Z7752 u34 34) u98 98) u123 123),(R u1 Z38 1)⟩,⟨(R u118 Z1134 118),Z5204,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2004,Z6242,Z2004,Z2004⟩,⟨Z2823,(R Z7120 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4839,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1351,Z5407,Z1351,Z1351⟩,⟨Z2191,(R (R Z6456 u34 34) u98 98),Z2191,Z2191⟩,⟨Z3137,(R (R (R Z7254 u34 34) u74 74) u98 98),Z3137,Z3137⟩⟩,⟨⟨Z654,Z4960,Z654,Z654⟩,⟨Z1507,Z5691,Z1507,Z1507⟩,⟨Z2338,(R Z6696 u123 123),Z2338,Z2338⟩,⟨Z3351,(R (R Z7413 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5066,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1650 96),(R Z5986 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z6920,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3579,(R (R Z7590 u34 34) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z152,Z3866,(R Z7794 u123 123),Z152⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨Z2029,(R Z6288 u123 123),Z2029,Z2029⟩,⟨(R u113 Z2927 113),Z7149,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z378,Z4887,Z378,Z378⟩,⟨Z1376,Z5534,Z1376,Z1376⟩,⟨(R Z2236 u123 123),(R (R (R Z6496 u34 34) u89 89) u98 98),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3182 u54 54),(R (R Z7297 u34 34) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z693,Z4983,Z693,Z693⟩,⟨(R u32 Z1532 32),Z5731,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R Z6757 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,(R (R Z7491 u34 34) u98 98),Z3424,Z3424⟩⟩,⟨⟨Z991,Z5091,Z991,Z991⟩,⟨(R u67 Z1800 67),(R Z6036 u74 74),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z6998 u34 34) u98 98),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3656,(R (R Z7645 u34 34) u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3883,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u32 Z1206 32),Z5309,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),(R (R Z6364 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R Z7187 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z519,Z4923,Z519,Z519⟩,⟨(R u32 Z1424 32),Z5570,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3252,(R Z7332 u89 89),Z3252,Z3252⟩⟩,⟨⟨Z747,Z5007,Z747,Z747⟩,⟨(R u32 Z1575 32),Z5815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R (R Z6819 u34 34) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3454,(R Z7513 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R u116 Z1031 116),Z5139,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6108,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z7058 u34 34) u98 98),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3706,(R Z7687 u123 123),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z289,Z4764,Z289,Z289⟩,⟨(R (R Z1275 u9 9) u17 17),Z5375,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2140,Z6414,Z2140,Z2140⟩,⟨(R Z3077 u52 52),(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z612 u74 74),Z4940,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1466,Z5649,Z1466,Z1466⟩,⟨Z2312,Z6592,Z2312,Z2312⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5036,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5862,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R Z6861 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,Z7536,Z3519,Z3519⟩⟩,⟨⟨Z1095,Z5177,Z1095,Z1095⟩,⟨(R u118 Z1966 118),Z6156,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2776 118),Z7087,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3761,(R (R Z7716 u89 89) u123 123),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3832,(R (R Z7765 u34 34) u98 98),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u118 Z1140 118),Z5217,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2015,(R Z6250 u89 89),Z2015,Z2015⟩,⟨Z2836,(R (R Z7126 u89 89) u123 123),Z2836,Z2836⟩⟩,⟨⟨(R u67 Z343 67),Z4848,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5436,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2203,Z6462,Z2203,Z2203⟩,⟨Z3144,(R Z7261 u74 74),Z3144,Z3144⟩⟩,⟨⟨(R Z668 u69 69),Z4969,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1514 u89 89),Z5696,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2342,(R Z6712 u123 123),Z2342,Z2342⟩,⟨Z3380,(R (R (R Z7434 u34 34) u89 89) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5070,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1654 96),Z5998,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),Z6933,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3614,(R (R Z7596 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z156,Z3871,(R Z7813 u123 123),Z156⟩,⟨Z1188,Z5267,Z1188,Z1188⟩,⟨(R u48 Z2038 48),Z6300,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u50 Z2957 50),(R Z7168 u123 123),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z404,Z4903,Z404,Z404⟩,⟨Z1385,Z5539,Z1385,Z1385⟩,⟨Z2242,(R Z6508 u89 89),Z2242,Z2242⟩,⟨(R u118 Z3201 118),Z7308,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z705,Z4993,Z705,Z705⟩,⟨(R u96 Z1546 96),Z5745,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z6768 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩,⟨⟨(R Z1014 u52 52),Z5108,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1827,Z6050,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z7006,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3665,(R (R Z7651 u34 34) u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z258,Z4734,Z258,Z258⟩,⟨(R u32 Z1218 32),Z5333,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z6391,Z2083,Z2083⟩,⟨(R Z2997 u114 114),(R Z7203 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4927,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5577,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R (R Z6559 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3261,(R Z7341 u123 123),Z3261,Z3261⟩⟩,⟨⟨Z762,Z5016,Z762,Z762⟩,⟨(R u32 Z1579 32),Z5825,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R Z6831 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,(R Z7519 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1044,Z5145,Z1044,Z1044⟩,⟨(R (R Z1922 u69 69) u97 97),Z6122,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7071 u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3712,(R (R (R Z7693 u34 34) u89 89) u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4773,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1307,Z5380,Z1307,Z1307⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,⟨(R Z3101 u123 123),(R Z7230 u74 74),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z617 u74 74),Z4944,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1477,Z5658,Z1477,Z1477⟩,⟨Z2318,Z6614,Z2318,Z2318⟩,⟨Z3323,Z7369,Z3323,Z3323⟩⟩,⟨⟨Z883,Z5046,Z883,Z883⟩,⟨(R u32 Z1636 32),Z5871,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2457 48),Z6887,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3525,Z7545,Z3525,Z3525⟩⟩,⟨⟨Z1103,Z5185,Z1103,Z1103⟩,⟨Z1978,Z6168,Z1978,Z1978⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7093 u123 123),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3776,(R (R Z7734 u34 34) u98 98),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3856,Z7772,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1149,Z5235,Z1149,Z1149⟩,⟨Z2019,Z6260,Z2019,Z2019⟩,⟨Z2840,(R (R Z7133 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨(R Z350 u69 69),Z4864,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1362,Z5521,Z1362,Z1362⟩,⟨Z2208,Z6480,Z2208,Z2208⟩,⟨Z3153,(R Z7269 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z676,Z4973,Z676,Z676⟩,⟨(R Z1518 u89 89),Z5703,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2347,(R Z6729 u123 123),Z2347,Z2347⟩,⟨Z3390,(R (R Z7444 u34 34) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z967,Z5077,Z967,Z967⟩,⟨(R u96 Z1658 96),Z6014,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3618,(R Z7634 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3875,(R Z7828 u123 123),Z161⟩,⟨Z1193,Z5289,Z1193,Z1193⟩,⟨(R u48 Z2045 48),Z6316,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R Z7174 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z472,Z4910,Z472,Z472⟩,⟨(R (R Z1410 u89 89) u123 123),Z5549,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2249 48),(R (R Z6528 u89 89) u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,Z7312,Z3222,Z3222⟩⟩,⟨⟨(R Z723 u74 74),Z4997,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1556 96),Z5770,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z6793,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R (R Z7502 u34 34) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u116 Z1019 116),Z5122,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1852 116),(R (R Z6063 u34 34) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2662 116),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3672,(R Z7658 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z263,Z4744,Z263,Z263⟩,⟨(R u96 Z1232 96),Z5353,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6400,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z7207 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u67 Z547 67),Z4931,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1445 96),Z5584,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R (R Z6566 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7346 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z773,Z5020,Z773,Z773⟩,⟨(R u96 Z1599 96),Z5836,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R (R Z6841 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R (R Z7523 u34 34) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5155,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1933,(R (R Z6130 u34 34) u98 98),Z1933,Z1933⟩,⟨(R u113 Z2718 113),Z7078,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3722,(R Z7697 u89 89),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z300,Z4789,Z300,Z300⟩,⟨Z1315,Z5395,Z1315,Z1315⟩,⟨Z2168,(R Z6442 u123 123),Z2168,Z2168⟩,⟨Z3115,(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z628,Z4948,Z628,Z628⟩,⟨Z1485,Z5671,Z1485,Z1485⟩,⟨Z2328,(R Z6624 u123 123),Z2328,Z2328⟩,⟨Z3327,Z7392,Z3327,Z3327⟩⟩,⟨⟨(R u50 Z899 50),Z5056,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1642 32),Z5958,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z6893,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3536,(R Z7562 u123 123),Z3536,Z3536⟩⟩,⟨⟨Z1122,Z5192,Z1122,Z1122⟩,⟨Z1989,(R Z6180 u74 74),Z1989,Z1989⟩,⟨Z2795,Z7099,Z2795,Z2795⟩,⟨Z3783,(R (R Z7740 u34 34) u98 98),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3860,(R Z7780 u123 123),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1161,Z5248,Z1161,Z1161⟩,⟨Z2025,Z6268,Z2025,Z2025⟩,⟨(R u116 Z2873 116),Z7138,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z360,Z4880,Z360,Z360⟩,⟨Z1370,Z5526,Z1370,Z1370⟩,⟨Z2217,Z6492,Z2217,Z2217⟩,⟨Z3158,(R (R Z7288 u74 74) u123 123),Z3158,Z3158⟩⟩,⟨⟨Z680,Z4977,Z680,Z680⟩,⟨(R u32 Z1522 32),Z5707,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R Z6751 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R (R Z7450 u34 34) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u67 Z979 67),Z5083,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6026,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2515 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R Z7640 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3879,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1198,Z5304,Z1198,Z1198⟩,⟨(R u112 Z2058 112),Z6346,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,(R Z7180 u74 74),Z2973,Z2973⟩⟩,⟨⟨(R Z483 u9 9),Z4916,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1414 32),Z5563,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),(R (R Z6538 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,Z7319,Z3234,Z3234⟩⟩,⟨⟨Z739,Z5001,Z739,Z739⟩,⟨(R u96 Z1560 96),Z5788,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z6803,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3446,Z7509,Z3446,Z3446⟩⟩,⟨⟨Z1027,Z5132,Z1027,Z1027⟩,⟨Z1873,Z6092,Z1873,Z1873⟩,⟨(R u116 Z2672 116),(R Z7050 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3699,Z7670,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4757,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1241 96),Z5361,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6408 u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7213 u74 74) u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4935,Z567,Z567⟩,⟨(R u96 Z1452 96),Z5597,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2304,Z6574,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7358 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5032,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5852,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),(R (R Z6847 u34 34) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3506,(R (R (R Z7529 u34 34) u98 98) u123 123),Z3506,Z3506⟩⟩,⟨⟨(R Z1090 u81 81),Z5168,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u118 Z1953 118),Z6138,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2725 113),Z7083,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3756,(R Z7709 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z320,Z4818,Z320,Z320⟩,⟨Z1328,Z5401,Z1328,Z1328⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6452 u89 89),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7248 u34 34) u74 74) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4952,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1500,Z5683,Z1500,Z1500⟩,⟨Z2333,(R Z6646 u123 123),Z2333,Z2333⟩,⟨Z3335,Z7398,Z3335,Z3335⟩⟩,⟨⟨(R Z904 u17 17),Z5060,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1646 96),Z5968,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3560,(R (R (R Z7578 u34 34) u89 89) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u118 Z1128 118),Z5200,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1995,(R Z6202 u74 74),Z1995,Z1995⟩,⟨(R (R Z2810 u51 51) u53 53),Z7115,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3824,(R (R (R Z7746 u34 34) u98 98) u123 123),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29495 ok29495)
