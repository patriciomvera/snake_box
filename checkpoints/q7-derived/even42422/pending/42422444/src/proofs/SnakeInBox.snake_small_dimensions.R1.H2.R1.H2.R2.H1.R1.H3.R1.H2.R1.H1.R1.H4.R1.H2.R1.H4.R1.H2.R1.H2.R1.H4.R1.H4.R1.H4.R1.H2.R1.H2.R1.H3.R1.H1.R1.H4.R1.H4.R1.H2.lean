import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s32537 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 8855148809891132719132) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1157559254183215118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445732885817342951584) (lf 1098956382188765198) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1663115) (lf 3309943) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 9150368779262130241576) (lf 12819226795) (lf 12819226795)) (node (lf 44535523139655) (lf 1125991174495322145) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896979) (lf 1125991174495322132) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724190736521) (lf 1144052856904466556) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 9371846809433940754486) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 7305541231908302716936) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243696219) (lf 7231889380094826070054) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 10478164998020239958028) (lf 9371873810140984098832) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819292319) (lf 1157503178686709768) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 6051171644292049518604) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 7748542346939895201862) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 7527055294175667142684) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211819716) (lf 141300398063636) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16577781959) (lf 7748380186566983991310) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702697) (lf 7822320299542938452008) (lf 11879702697) (lf 11879702697)) (node (lf 14966972615) (lf 1098971775351734305) (lf 14966972615) (lf 14966972615)) (node (lf 1135043461982748884) (lf 1098987168514752532) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5704687637) (lf 6420169578360718196752) (lf 5704687637) (lf 5704687637)) (node (lf 1414197357364871227) (lf 9371864833728054919240) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1761367) (lf 747672307484491784) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 9076689888258703278118) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 8855139800492854706200) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 1157536164036034568) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1098955282677137420) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 9076897078030818508882) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188989886728962057) (lf 3408225) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 24741897609229) (lf 6862963501421172195358) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221707) (lf 1157518573728776228) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980517037) (lf 9224254820455253835790) (lf 16980517037) (lf 16980517037))) (node (node (lf 43432789811215) (lf 878304192119652376) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864341) (lf 9298122875837170237480) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027448521) (lf 1098986069003108385) (lf 14027448521) (lf 14027448521)) (node (lf 13798705064518622036022) (lf 7453232293481722200100) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 117659959279768) (lf 8043492064049366286352) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124085) (lf 9371900864724097204300) (lf 4094124085) (lf 4094124085)) (node (lf 14967038151) (lf 7305658325498614562824) (lf 14967038151) (lf 14967038151)) (node (lf 17114816759) (lf 9076680883258471776298) (lf 17114816759) (lf 17114816759))) (node (node (lf 99517413531813) (lf 9297870665461944008728) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 882794047046451212) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 7748380185467472363532) (lf 6376054815) (lf 6376054815)) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 3342697) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992653) (lf 7600959365160463040542) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082885) (lf 765703198936973345) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503843503) (lf 747687700647411732) (lf 15503843503) (lf 15503843503))) (node (node (lf 6420178585566483398790) (lf 954870334661230632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437512784544570728486) (lf 7600959373956556062766) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 7718232147) (lf 1157560357721391178) (lf 7718232147) (lf 7718232147)) (node (lf 113643749955258445950812216) (lf 9076680879959936892964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698143901) (lf 7600842263873569800208) (lf 14698143901) (lf 14698143901)) (node (lf 16980091053) (lf 9372026971011221946454) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 9224254817156718952456) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 9224480015829785559082) (lf 3318163) (lf 3318163))) (node (node (lf 161631833489447) (lf 8855364980474223640600) (lf 161631833489447) (lf 161631833489447)) (node (lf 8412634141899923931268) (lf 747675606019481614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 663585) (lf 9224263826554996965388) (lf 663585) (lf 663585)) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 6346436651858344083484) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 1157562552718147598) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 6272631653468280750094) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226767) (lf 7379517376979811090472) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 882798996258062378) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727597867061) (lf 945849385739436052) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059465) (lf 6346364587667236257808) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 9372062982216054931510) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 639585915219591176) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243499579) (lf 9002776811174164250662) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14832607389) (lf 9372026932528314974224) (lf 14832607389) (lf 14832607389)) (node (lf 17114325151) (lf 1157515273314795528) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 7453124193896525578252) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293455) (lf 9002956972751445442630) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965370923) (lf 7896044218846057807900) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 972891882211819656) (lf 115454224113684) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098281) (lf 7231889366900686536718) (lf 8121098281) (lf 8121098281))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 9150485872852442087464) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 1107978977626996778) (lf 1712209) (lf 1712209)) (node (lf 1135041811574325428) (lf 1098989367538040852) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46732801187861) (lf 7895909104260166680592) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845873339) (lf 8855392028460266979400) (lf 16845873339) (lf 16845873339)) (node (lf 12618104422856315822162) (lf 909801896485748744) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 114852675792889672658288700) (lf 9076707902657212792870) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 6198817661073102192664) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 1125988426656464904) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 6272631652368769122316) (lf 14832853149) (lf 14832853149)) (lf 3490077))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292621) (lf 7895981169550786134046) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 891802890870751265) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 138554573095116) (lf 9076689875064563744782) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1216014782356914191) (lf 900827138327379996) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622757) (lf 9298239969427482083368) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 1157562556342026308) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 9224119724561060380708) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 31337759285257) (lf 7379454313390888255504) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 9150666037728258162766) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 9076545756577952743432) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 9002902914162754109482) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229502117) (lf 7379454317788934766616) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1157533965281181708) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 7231889365801174908940) (lf 14967070935) (lf 14967070935)) (lf 3326247))) (node (node (node (lf 7379454313395251101828) (lf 3457393) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189316623) (lf 7600977379558972555294) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980293) (lf 1157532867514368038) (lf 13758980293) (lf 13758980293)) (node (lf 131956832059566) (lf 909817289648668692) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 7600842271574581174406) (lf 1144021519950659638) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639143) (lf 8855364992568851546158) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739748034) (lf 1157559258746617938) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153058410315055288) (lf 9076689887159191650340) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550660235) (lf 7379517363785671557136) (lf 12550660235) (lf 12550660235)) (node (lf 4228341791) (lf 9298276025712291807322) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 9076689871766028861448) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 9076689904751377694788) (lf 3482023) (lf 3482023))) (node (node (lf 127005875314855) (lf 9372026936926361485336) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834058006599) (lf 765700456868823054) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 9076743917160580661260) (lf 1827025) (lf 1827025)) (lf 3359035)))) (node (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 7822176177757792567324) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899512329) (lf 91270269943828) (lf 4899512329) (lf 4899512329)) (node (lf 1876165) (lf 7748371179367729233934) (lf 1876165) (lf 1876165))) (node (node (lf 1207006483456327693) (lf 3244411) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3288719401) (lf 7379535391378320605224) (lf 3288719401) (lf 3288719401)) (node (lf 14027448519) (lf 1157533967294447658) (lf 14027448519) (lf 14027448519)) (node (lf 13724936103172250681396) (lf 891820483057057812) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7674638256168252850316) (lf 7379382255796850196496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9371846811632964010042) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 7231763262812585050120) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204713140411) (lf 7453367402570055188518) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1288081172622204942) (lf 6346382606463792283672) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 516145) (lf 1157518571849728008) (lf 516145) (lf 516145)) (node (lf 9224371956933029675210) (lf 9224011624975863758860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490065) (lf 9224471024023693590598) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3293523) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 8855364982673246896156) (lf 102816082649227) (lf 102816082649227)) (node (lf 58829174317131) (lf 141303619682324) (lf 58829174317131) (lf 58829174317131)) (node (lf 197920146980904) (lf 9002776797980024717326) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 6346382602072256233604) (lf 878288798419763216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 8855364989270316662824) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1157562554597195818) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 1108000964973576212) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429659271) (lf 6346391609265000529936) (lf 14429659271) (lf 14429659271)) (node (lf 1564859) (lf 9150548940839411433544) (lf 1564859) (lf 1564859)) (node (lf 14564384979) (lf 1125974681820758024) (lf 14564384979) (lf 14564384979)) (node (lf 139105067245789) (lf 9224317884044176670758) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 6862900447727854010392) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 141296639574028) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 7748371178268217606156) (lf 16980353229) (lf 16980353229)) (lf 3490079))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992683) (lf 7527055295275178770462) (lf 12684992683) (lf 12684992683)) (node (lf 44535388921925) (lf 1157536165915082788) (lf 44535388921925) (lf 44535388921925)) (node (lf 138553767592108) (lf 9076707889463073259534) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 113809185431691) (lf 1135014318951071772) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443154597) (lf 9372080988917983051816) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 1157540566243360838) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371723958) (lf 7748398213060121411620) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10330573028833030774792) (lf 9297915697060171284496) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107381) (lf 9150566961834990714964) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 7453250292487068925960) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 9002920928561263624234) (lf 1056889) (lf 1056889))) (node (node (lf 1026915284316102788) (lf 7600842268271616311320) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521434181) (lf 1098966829160628236) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038159) (lf 7305793435686459179020) (lf 14967038159) (lf 14967038159)) (lf 3195179))) (node (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 9371873817837565493278) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980237) (lf 1157536166049300518) (lf 13758980237) (lf 13758980237)) (node (lf 1657395039200477232) (lf 1125990074983677972) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 26939175854093) (lf 1080973874818842696) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499303) (lf 7822320306140008218676) (lf 1499303) (lf 1499303)) (node (lf 1744981) (lf 1157562557281550418) (lf 1744981) (lf 1744981)) (node (lf 69827377979499) (lf 9076707901557701165092) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 102265185861770) (lf 9371846788543219826704) (lf 102265185861770) (lf 102265185861770)) (node (lf 4228243487) (lf 9372081028500401651824) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195851) (lf 9224281838754483224584) (lf 67626341195851) (lf 67626341195851)) (node (lf 3211529) (lf 9076707919149887209540) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981128999046) (lf 6420178592157042720796) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211393167559) (lf 891801246435426318) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 9224479999337111142412) (lf 1810641) (lf 1810641)) (lf 3375425)))) (node (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 9371702679952213475356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 141298653020180) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 6272640660667535507470) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288670225) (lf 9150422822457658785832) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 945849385739436065) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205973) (lf 1107993268392067092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1946361877) (lf 8043465042451602014224) (lf 1946361877) (lf 1946361877)) (node (lf 12416524441) (lf 9298239979323086733370) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 9002650693891923230728) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139654890217658) (lf 9224254833649393369126) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1564831) (lf 7526974227183351070744) (lf 1564831) (lf 1564831)) (node (lf 499745) (lf 1157532865501102088) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 882782497342128140) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 9224317903835385970762) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266259726474) (lf 9372080982320913285148) (lf 102266259726474) (lf 102266259726474)) (node (lf 1486246157188956235) (lf 747687700647411745) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255266859) (lf 7453367389375915655182) (lf 8255266859) (lf 8255266859))) (node (node (lf 7527046286980775231620) (lf 878287699444989976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1491124) (lf 9298113868637915480104) (lf 1491124) (lf 1491124)) (node (lf 7583965257) (lf 1157536168062566468) (lf 7583965257) (lf 7583965257)) (node (lf 65428660084791) (lf 1126035154961088532) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14429905055) (lf 7526983229984559317008) (lf 14429905055) (lf 14429905055)) (node (lf 16845856939) (lf 9372026963314640552008) (lf 16845856939) (lf 16845856939)) (node (lf 14967038163) (lf 7453223270889304653832) (lf 14967038163) (lf 14967038163)) (node (lf 2089087) (lf 7305793452179133595690) (lf 2089087) (lf 2089087))) (node (node (lf 1315079681447624741) (lf 7822131139562495524888) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1450145) (lf 747686058225090572) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 6272640659568023879692) (lf 6376087631) (lf 6376087631)) (lf 3260709))) (node (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686285) (lf 7379517371482252951582) (lf 11879686285) (lf 11879686285)) (node (lf 44535388872717) (lf 1157560355171254308) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734767) (lf 9224317870850037137422) (lf 17114734767) (lf 17114734767))) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 9372026947921477763116) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1157562556476244038) (lf 5839167571) (lf 5839167571)) (node (lf 8121147509) (lf 7305793448880598712356) (lf 8121147509) (lf 8121147509))) (node (node (lf 119309428007049) (lf 7822194185559232315408) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 9298276022413756923988) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 7453367386077380771848) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 9076743933653255077930) (lf 2105593) (lf 2105593))) (node (node (lf 30239724216359) (lf 7822320290746845429784) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 141296773791758) (lf 112713432342661) (lf 112713432342661)) (node (lf 778273) (lf 9224254819355742208012) (lf 778273) (lf 778273)) (lf 3506477))) (node (node (node (lf 1171595) (lf 3162487) (lf 1171595) (lf 1171595)) (node (lf 11879702695) (lf 8043555127638289121320) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 1157540564095877158) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 909818389160312852) (lf 7986913395) (lf 7986913395))) (node (node (lf 82208726765350394861289480) (lf 1117009268907638868) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16577454263) (lf 9372080995515052818484) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158293) (lf 5239505895649074839560) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732068411) (lf 9224317882944665042980) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 119859250970762) (lf 7822347307946563190800) (lf 119859250970762) (lf 119859250970762)) (node (lf 12819325103) (lf 725156514947497992) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 9076897037348888281096) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326217) (lf 9224317900536851087428) (lf 3326217) (lf 3326217))) (node (node (lf 2751782949) (lf 7526983236581629083676) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093634) (lf 945844441963970574) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105561) (lf 882783596853755918) (lf 2105561) (lf 2105561)) (lf 3506497))))) (node (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 9150296715071022415900) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1107974028549603342) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 1107963581577723918) (lf 942187) (lf 942187))) (node (node (lf 13624500363) (lf 3342711) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 7379508369780556333096) (lf 11745452175) (lf 11745452175)) (node (lf 52232104534087) (lf 1125991174965772326) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255332435) (lf 882798990016725012) (lf 8255332435) (lf 8255332435))) (node (node (lf 97316511015053) (lf 5756068777307456864272) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 9150539923744552026166) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 7748263089678137262088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827243696187) (lf 7305676356389798494246) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 85837127663781805736230924) (lf 7896161305839299887120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 88519813005320) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 6124958620587021942796) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162383) (lf 9002920943954426413126) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577880981547) (lf 7600842270470639566876) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7969930299079227113608) (lf 141300532297748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 9002758783581515202574) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293082253) (lf 3506557) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 7896107275837910876200) (lf 11879702673) (lf 11879702673)) (node (lf 13893165199) (lf 1098971778372239402) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982748852) (lf 1107994367903711252) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29139004497941) (lf 7379400270195359711248) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091626) (lf 8855365006862502707272) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 65426915254343) (lf 765686706262409224) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732084829) (lf 9224263840848648126502) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270367) (lf 9150287705672744402968) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 1098966828892192776) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1107962482066096140) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 9224471030620763357266) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152083657228297) (lf 3440993) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 33538124898317) (lf 7379472335485979164702) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410416439435) (lf 882795691481792545) (lf 120410416439435) (lf 120410416439435)) (node (lf 16174915757) (lf 7453376396575170412558) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863553039) (lf 954870333587488792) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 9150566937645734903848) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948559) (lf 1098986069875916868) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672231) (lf 7748380198661611896868) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117659959230598) (lf 9297870661063897497616) (lf 117659959230598) (lf 117659959230598)) (node (lf 4094124077) (lf 9372026965513663807564) (lf 4094124077) (lf 4094124077)) (node (lf 16577716439) (lf 7453232278088559411208) (lf 16577716439) (lf 16577716439)) (node (lf 17114816735) (lf 9224254835848416624682) (lf 17114816735) (lf 17114816735))) (node (node (lf 99517145063557) (lf 9371657641756916432920) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 882782501436162060) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 9002758782482003574796) (lf 8523604047) (lf 8523604047)) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936768500368374268044) (lf 7822320294045380313118) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432139) (lf 765703206922960934) (lf 14027432139) (lf 14027432139)) (node (lf 17114456239) (lf 765702099425329172) (lf 17114456239) (lf 17114456239))) (node (node (lf 7600770206283894702214) (lf 981891932425502760) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639143) (lf 8855337970971087274030) (lf 12416639143) (lf 12416639143)) (node (lf 7718264915) (lf 1126010968322555978) (lf 7718264915) (lf 7718264915)) (node (lf 1153058410315284696) (lf 7453376408669798318116) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550643851) (lf 7822203192758487072784) (lf 12550643851) (lf 12550643851)) (node (lf 16980091037) (lf 9372081014206750490710) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 7453376393276635529224) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 7453376426261984362564) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 8855392002071987912728) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412670170696942895236) (lf 747686058359308302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194915959185433296928) (lf 7748542315054057996300) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424567)))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 6641584557038233780252) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528713) (lf 90162369667092) (lf 4899528713) (lf 4899528713)) (node (lf 1892547) (lf 7231862345302922264590) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3506553) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 8855256902879259574312) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 1157532867782803498) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528305913909) (lf 1098971775351734292) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316510998665) (lf 6420151563962208682000) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 8855337977568157040698) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 6051171642093026263048) (lf 121510330785989) (lf 121510330785989)) (node (lf 67627683373115) (lf 9076563787469136674854) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 990895282853224588) (lf 9372080975723843518480) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9371806279240076607646) (lf 747686057956655112) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14698569931) (lf 7748272099076415275020) (lf 14698569931) (lf 14698569931)) (node (lf 3408145) (lf 9076743949046417866822) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1368199) (lf 3539279) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 7822320292945868685340) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211803272) (lf 115459526115348) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7583899689) (lf 7305676343195658960910) (lf 7583899689) (lf 7583899689))) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 9298059825442386935848) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 1157560355573907498) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 1107996566926999572) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553180693) (lf 8855139796094808195088) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12685107371) (lf 9150539933640156676168) (lf 12685107371) (lf 12685107371)) (node (lf 12618104422856315822150) (lf 945830694041583624) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 14020102025499227422780) (lf 9224281855247157641254) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319071) (lf 6346391613663047041048) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 1157562552315494408) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 7231862344203410636812) (lf 14832804045) (lf 14832804045)) (lf 3359007))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686315) (lf 8043555122140730982430) (lf 11879686315) (lf 11879686315)) (node (lf 981896882577490058) (lf 891802896977936420) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 138554573095084) (lf 9224263827654508593166) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1216014783430656015) (lf 927848736091652124) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443187381) (lf 9372026945722454507560) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 909835981346619425) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 7231889378995314442276) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945329673) (lf 7527028265980833103888) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 9372026966613175435342) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 9224119709167897591816) (lf 5973401685) (lf 5973401685)) (node (lf 2105473) (lf 9076689890457726533674) (lf 2105473) (lf 2105473))) (node (node (lf 125906229436549) (lf 8855193843688383250456) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 909815644810723340) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 7305676342096147333132) (lf 14967070927) (lf 14967070927)) (lf 3408169))) (node (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770743847) (lf 8855364983772758523934) (lf 34637770743847) (lf 34637770743847)) (node (lf 112713566560397) (lf 891803996489564198) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654084542638) (lf 945846087204503572) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7600842271574514024582) (lf 954870335869190202) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 9298086850338686091310) (lf 12819292327) (lf 12819292327)) (node (lf 117661972979906) (lf 1157560358258262098) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153058410180837560) (lf 9224263839749136498724) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14698143883) (lf 7896044212248988041232) (lf 14698143883) (lf 14698143883)) (node (lf 4228309039) (lf 9372063002007264231514) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 9224263824355973709832) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 9224263857341322543172) (lf 3514795) (lf 3514795))) (node (node (lf 127004935774343) (lf 9372080980121890029592) (lf 127004935774343) (lf 127004935774343)) (node (lf 179225630408775) (lf 1157518572252381198) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105567) (lf 9224317869750525509644) (lf 2105567) (lf 2105567)) (lf 3473723)))) (node (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 7895963154052764991516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 141298384551956) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876133) (lf 9002749776382260445198) (lf 1876133) (lf 1876133))) (node (node (lf 1207006484530069517) (lf 3277179) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288719377) (lf 7822257249148155150376) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 909820588183601185) (lf 14027448463) (lf 14027448463)) (node (lf 13724918087124272185396) (lf 909834881834975252) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7674638256168252850312) (lf 7600743184681767469072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 8855419042361449857082) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 7305550239107557474312) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067032763) (lf 7748515307749944885286) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1288081174635479071) (lf 6420169582758764707864) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 516129) (lf 882780298318979080) (lf 516129) (lf 516129)) (node (lf 1810525) (lf 738667307118788620) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 9224480031222948347974) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266259734699) (lf 9298113862040845713436) (lf 102266259734699) (lf 102266259734699)) (node (lf 58829979623499) (lf 135250735710228) (lf 58829979623499) (lf 58829979623499)) (node (lf 197919609782312) (lf 9076563774274997141518) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 7526974222789667537028) (lf 878297594512916496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8855234388183685070992) (lf 9150512894450206359592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448841) (lf 891820489163980868) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 1126015363751493652) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905049) (lf 6420178585559972954128) (lf 14429905049) (lf 14429905049)) (node (lf 16845889723) (lf 9150566955237920948296) (lf 16845889723) (lf 16845889723)) (node (lf 14564384967) (lf 6272631650169745866760) (lf 14564384967) (lf 14564384967)) (node (lf 16980599005) (lf 9076897053841562697766) (lf 16980599005) (lf 16980599005))) (node (node (lf 1351717) (lf 7379409281792660979736) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 738667307118895116) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 9002749775282748817420) (lf 14832738461) (lf 14832738461)) (lf 3178789))) (node (node (node (lf 92918464454789) (lf 3260771) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234445) (lf 7822203200455068467230) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921869) (lf 945846087204503585) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734823) (lf 9224281842053018107918) (lf 17114734823) (lf 17114734823))) (node (node (lf 96217938927759) (lf 878296495940796446) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 7527055302971760164908) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1157559257941311558) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 9002776810074652622884) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84628054252200188107194376) (lf 9371702673355143708688) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 9150666041026793046100) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 7748398197666958622728) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 9076707904856236048426) (lf 1056881) (lf 1056881))) (node (node (lf 1026919682362613892) (lf 7379508360984463310872) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178126521466949) (lf 1157559254048997388) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587351) (lf 7748515293456293724172) (lf 17114587351) (lf 17114587351)) (lf 3244331))) (node (node (node (lf 1155211) (lf 3277173) (lf 1155211) (lf 1155211)) (node (lf 11142112670088899641358) (lf 9372026940224896368670) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432133) (lf 945847186716147745) (lf 14027432133) (lf 14027432133)) (node (lf 1974481) (lf 765703198936973332) (lf 1974481) (lf 1974481))) (node (node (lf 44531361898509) (lf 1135017070347386952) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 9371864822732938641460) (lf 16577388711) (lf 16577388711)) (node (lf 48933972369477) (lf 1157560360539963508) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979483) (lf 9224281854147646013476) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119857371906186) (lf 7600977371862391160848) (lf 119857371906186) (lf 119857371906186)) (node (lf 8523341871) (lf 9372081032898448162936) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 9002956938666584981512) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227913) (lf 9224281871739832057924) (lf 3227913) (lf 3227913))) (node (node (lf 1035927981531652230) (lf 6641539521041959993372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 1157533965415399438) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 738668406630416398) (lf 2105565) (lf 2105565)) (lf 3408193)))) (node (node (node (node (lf 882795696314450053) (lf 3244363) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 828759099802173576) (lf 6420241642551826022428) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119310502125705) (lf 107756703195156) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023655) (lf 7231871352502177021966) (lf 2023655) (lf 2023655))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703081) (lf 9297996775047603634216) (lf 7583703081) (lf 7583703081)) (node (lf 14966972619) (lf 945849391041364010) (lf 14966972619) (lf 14966972619)) (node (lf 136905641205941) (lf 1126007667169984532) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3556974613) (lf 9297843639466133225488) (lf 3556974613) (lf 3556974613)) (node (lf 16711622825) (lf 9372026955618059157562) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 9076437670186895654920) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144052860663316666) (lf 7453376409769309945894) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1826975) (lf 7600761203478323494936) (lf 1826975) (lf 1826975)) (node (lf 466977) (lf 891801246032773128) (lf 466977) (lf 466977)) (node (lf 6241820701) (lf 891789696731086860) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 9076897073632771997770) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188972293469110281) (lf 3359067) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1417261) (lf 6346436652957855711262) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972619) (lf 747687708901818404) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7181262891) (lf 7748515294555805351950) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046286980976582788) (lf 878288798956634136) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1523892) (lf 9371900844932887904296) (lf 1523892) (lf 1523892)) (node (lf 5436416017) (lf 945863679390810145) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 6272640672762163413028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429905031) (lf 7600770206279531741200) (lf 14429905031) (lf 14429905031)) (node (lf 2056379) (lf 9298276015816687157320) (lf 2056379) (lf 2056379)) (node (lf 135804116164807) (lf 7748371176069194350600) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093889002893577470046) (lf 7453367404769078444074) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 160531650773029) (lf 7895918115857467949080) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105521) (lf 765688905285771276) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 7231871351402665394188) (lf 6376087583) (lf 6376087583)) (lf 3309861))) (node (node (node (lf 110512261111941) (lf 3211625) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460010125) (lf 7379535385880762466334) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 1125990074983677985) (lf 51132458639373) (lf 51132458639373)) (node (lf 16174932143) (lf 9076897040647423164430) (lf 16174932143) (lf 16174932143))) (node (node (lf 113811198697611) (lf 918841536971112478) (lf 113811198697611) (lf 113811198697611)) (node (lf 65424767508519) (lf 9372080991117006307372) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107603027) (lf 945866983227408458) (lf 6107603027) (lf 6107603027)) (node (lf 8121147481) (lf 7453367401470543560740) (lf 8121147481) (lf 8121147481))) (node (node (lf 972878685320454280) (lf 7895981161854204739600) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 9372062998708729348180) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 7748515291257270468616) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 9224317886243199926314) (lf 2105585) (lf 2105585))) (node (node (lf 1324087980348211239) (lf 8855337958876459368472) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111478853765) (lf 738668406630522894) (lf 117111478853765) (lf 117111478853765)) (node (lf 761945) (lf 7748524300655548481548) (lf 761945) (lf 761945)) (lf 3457327))) (node (node (node (lf 11476787339) (lf 3211639) (lf 11476787339) (lf 11476787339)) (node (lf 11879702671) (lf 7379481348182792060968) (lf 11879702671) (lf 11879702671)) (node (lf 13758931085) (lf 1157559255793827878) (lf 13758931085) (lf 13758931085)) (node (lf 8255348851) (lf 945847186716147732) (lf 8255348851) (lf 8255348851))) (node (node (lf 82209907356971112272592904) (lf 1135023667417153620) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16577388711) (lf 7822320307239519846454) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610181) (lf 6051162634893771505672) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727732002907) (lf 9076897052742051069988) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10478020867438799912972) (lf 7896134284241535614992) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325087) (lf 630578723279699976) (lf 12819325087) (lf 12819325087)) (node (lf 14832853203) (lf 9224470989938833129480) (lf 14832853203) (lf 14832853203)) (node (lf 3178765) (lf 9076897070334237114436) (lf 3178765) (lf 3178765))) (node (node (lf 3288670247) (lf 7600770212876601507868) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 945833995731091470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777825) (lf 891790796242714638) (lf 1777825) (lf 1777825)) (lf 3522881))))) (node (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 9297870667660967264284) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 1157560353694859278) (lf 48933166964805) (lf 48933166964805)) (node (lf 23757471850) (lf 1125977980355641358) (lf 23757471850) (lf 23757471850))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 7822230227550390878248) (lf 12819226791) (lf 12819226791)) (node (lf 43435743043599) (lf 1157562554328760358) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 891806189405683732) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 5829855753602429288464) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825541145) (lf 9150666024534118629430) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 9002641686692668473352) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243630683) (lf 7453250308979743342630) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 12684861581) (lf 8855391997673941401616) (lf 12684861581) (lf 12684861581)) (node (lf 12819226783) (lf 141296371138568) (lf 12819226783) (lf 12819226783)) (node (lf 14967070931) (lf 7231763265011608305676) (lf 14967070931) (lf 14967070931)) (node (lf 3211535) (lf 9076707920249398837318) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3457357) (lf 1171591) (lf 1171591)) (node (lf 1342130966160048171) (lf 7895990175650529263644) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 936859236700815496) (lf 111061479538708) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 9076545759876487626766) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 8043681228427855724584) (lf 16174686383) (lf 16174686383)) (node (lf 14966972559) (lf 1157559256062263338) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982617780) (lf 1126008766681628692) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46731190542357) (lf 7600761199080276983824) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107371) (lf 9150512912042392404040) (lf 12685107371) (lf 12685107371)) (node (lf 65426781003847) (lf 882780298318872584) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727732084797) (lf 7748542329347709157414) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270365) (lf 9297861658262689251352) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 1157559253780561928) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 1125976880844013580) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 9224480037820018114642) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083657228297) (lf 3473761) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 11068316686594672459788) (lf 7527046288075924013086) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 981897982156300482) (lf 882795697723179044) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15369609389) (lf 7748524301755060109326) (lf 15369609389) (lf 15369609389))) (node (node (lf 43433863667727) (lf 1135014318682636312) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 9298140890235679752232) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 1157559257807093828) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 9002758795676143108132) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117659959279750) (lf 6346436645261274316816) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094124061) (lf 9372062994310682837068) (lf 4094124061) (lf 4094124061)) (node (lf 16577650887) (lf 7748380183268449107976) (lf 16577650887) (lf 16577650887)) (node (lf 17114816703) (lf 7453376411968333201450) (lf 17114816703) (lf 17114816703))) (node (node (lf 125906229469349) (lf 6346436649659320827928) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 1157532865769537548) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 9076545758776975998988) (lf 6375989279) (lf 6375989279)) (lf 3260711))) (node (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1433647) (lf 9150485867354883948574) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1157518573862993958) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654084739278) (lf 882795691481792532) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 7600842263877932630150) (lf 954870334929666092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515703) (lf 9150485876150976970798) (lf 1515703) (lf 1515703)) (node (lf 12470512453668972429395) (lf 1157562556744679498) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153058410315284664) (lf 7748524313849688014884) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698127499) (lf 7895990169053459496976) (lf 14698127499) (lf 14698127499)) (node (lf 4228341815) (lf 9298239996915272777818) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 7748524298456525225992) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 7748524331441874059332) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 8855401009271242670104) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 1157516373229092878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827037) (lf 9224281840953506480140) (lf 1827037) (lf 1827037)) (lf 3506487)))) (node (node (node (node (lf 106661890015364) (lf 3227975) (lf 106661890015364) (lf 106661890015364)) (node (lf 92919941079177) (lf 7379454319987958022172) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416069) (lf 90170758299668) (lf 5436416069) (lf 5436416069)) (node (lf 15436906690) (lf 7305649321597894688782) (lf 15436906690) (lf 15436906690))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 9150404808059149271080) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 891806189405683745) (lf 14027448523) (lf 14027448523)) (node (lf 68727329169461) (lf 1107978974740693012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 6641512492847125954576) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 9150485882748046737466) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 6124958618387998687240) (lf 134705007206611) (lf 134705007206611)) (node (lf 114248065300118170422165562) (lf 9224137740059081523238) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1302559) (lf 5829873772398985314328) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 765686706262515720) (lf 516157) (lf 516157)) (node (lf 16846119123) (lf 9002650696090946486284) (lf 16846119123) (lf 16846119123)) (node (lf 3440913) (lf 9224317901636362715206) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1630343) (lf 3162451) (lf 1630343) (lf 1630343)) (node (lf 96218878664843) (lf 8855337961075482624028) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 141301337702420) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 7453250295785603809294) (lf 8120770601) (lf 8120770601))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653521) (lf 9371846801737359360040) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 1125993373518610465) (lf 5436465225) (lf 5436465225)) (node (lf 66528440377431) (lf 1126010965704917012) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12282224793) (lf 9297861653864642740240) (lf 12282224793) (lf 12282224793)) (node (lf 16845873339) (lf 9371900862525073948744) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 1098953083653881864) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025498824769596) (lf 9002956955159259398182) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319069) (lf 6420178589958019465240) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 725157614727577612) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 7305649320498383061004) (lf 16980353237) (lf 16980353237)) (lf 3408159))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 9297933719155262193694) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 1157533966891794468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131956697825452) (lf 7748542316153569624078) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 9961593105864873607183) (lf 954870333855924252) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 12685058213) (lf 9298275998224501112872) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 909835987185123398) (lf 16174948553) (lf 16174948553)) (node (lf 135805189939383) (lf 7305676355290286866468) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48932092846089) (lf 7822176171160722800656) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094009373) (lf 9150548947436481200212) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 7231889363602151653384) (lf 5973401673) (lf 5973401673)) (node (lf 1056895) (lf 9224263843047671382058) (lf 1056895) (lf 1056895))) (node (node (lf 810742502202318980) (lf 7895981166252251250712) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459212463857270853) (lf 945844441829752844) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 7748398199865981878284) (lf 17114587355) (lf 17114587355)) (lf 3457321))) (node (node (node (lf 7379454317793767399558) (lf 3506545) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 9150512888952648220702) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738507) (lf 1157533967026012198) (lf 14832738507) (lf 14832738507)) (node (lf 139653413453998) (lf 1098968476816801812) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 1187857) (lf 927851487487967304) (lf 1187857) (lf 1187857)) (node (lf 1564855) (lf 9150666020136072118318) (lf 1564855) (lf 1564855)) (node (lf 119860996235458) (lf 1126015363751493665) (lf 119860996235458) (lf 119860996235458)) (node (lf 2056315) (lf 7748542328248197529636) (lf 2056315) (lf 2056315))) (node (node (lf 14698373279) (lf 7600959357463881646096) (lf 14698373279) (lf 14698373279)) (node (lf 4228309023) (lf 9298276037806919712880) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 7748542312855034740744) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7748542345840383574084) (lf 3547567) (lf 3547567))) (node (node (lf 819750800968704134) (lf 6198817663272125448220) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 179226167279687) (lf 882794047180668942) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 9076897039547911536652) (lf 1826977) (lf 1826977)) (lf 3506491)))) (node (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802173604) (lf 9150341751067296202780) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614661) (lf 93461307203604) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 9076536752677232869390) (lf 16443547845) (lf 16443547845))) (node (node (lf 1207006484530167821) (lf 3309947) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703087) (lf 8043618178033072422952) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 909820594022334506) (lf 122609439695047) (lf 122609439695047)) (node (lf 13724936101522781667380) (lf 945863679390810132) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7674638256168252833928) (lf 7822104113566684741648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 9150566947541339553850) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 7453124191697502322696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204578660539) (lf 9002893904764476096550) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960982613844549646) (lf 6862891440528599253016) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 499769) (lf 882794046778015752) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 747674506507747340) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 9002956974950468698186) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 40133852274697) (lf 40133852274697)) (node (lf 95669055742090) (lf 8855401011470265925660) (lf 95669055742090) (lf 95669055742090)) (node (lf 1486237360290627659) (lf 141303753916436) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 197920146653224) (lf 9224137726864941989902) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 7527046280383705464964) (lf 900827137522073616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856885) (lf 9298086847040151207976) (lf 12550856885) (lf 12550856885)) (node (lf 7583965261) (lf 1157533969039278148) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 1108019656671526932) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282224775) (lf 6862900443329807499280) (lf 12282224775) (lf 12282224775)) (node (lf 16845889723) (lf 9150666034429723279432) (lf 16845889723) (lf 16845889723)) (node (lf 16577667287) (lf 7231862342004387381256) (lf 16577667287) (lf 16577667287)) (node (lf 16980598973) (lf 9224471006431507546150) (lf 16980598973) (lf 16980598973))) (node (node (lf 29140078370853) (lf 7526983234382605828120) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 738678858970333196) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 9076536751577721241612) (lf 16980353181) (lf 16980353181)) (lf 3195173))) (node (node (node (lf 110510650499205) (lf 3309923) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 7895990176750040891422) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 1157540563961659428) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175128783) (lf 9002956941965119864846) (lf 16175128783) (lf 16175128783))) (node (node (lf 113811198713999) (lf 878297595452440606) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460773) (lf 7895990184446622285868) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 1157560357452955718) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050110474928310) (lf 9076563786369625047076) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12416393353) (lf 6420241635954756255760) (lf 12416393353) (lf 12416393353)) (node (lf 12685107357) (lf 9298239993616737894484) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 9224137723566407106568) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 9224281857446180896810) (lf 2105599) (lf 2105599))) (node (node (lf 1026919682631049348) (lf 7379535382582227583000) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 1157560353560641548) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 9002893890470824935436) (lf 17114587295) (lf 17114587295)) (lf 3309867))) (node (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 6420241649148895789096) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432077) (lf 945847192018108454) (lf 14027432077) (lf 14027432077)) (node (lf 1974449) (lf 882796790993436692) (lf 1974449) (lf 1974449))) (node (node (lf 26939175854089) (lf 954875284275494988) (lf 26939175854089) (lf 26939175854089)) (node (lf 2023607) (lf 9150539922645040398388) (lf 2023607) (lf 2023607)) (node (lf 64327135158341) (lf 1157562559563251828) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979451) (lf 9002956954059747770404) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119859250970780) (lf 7822338300747308433424) (lf 119859250970780) (lf 119859250970780)) (node (lf 8523341855) (lf 10805583892) (lf 8523341855) (lf 8523341855)) (node (lf 12765696389844770185298) (lf 9076743914961557405704) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3260681) (lf 9002956971651933814852) (lf 3260681) (lf 3260681))) (node (node (lf 1384489) (lf 6862900449926877265948) (lf 1384489) (lf 1384489)) (node (lf 113812943986823) (lf 909815644944941070) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 747675606019375118) (lf 1810593) (lf 1810593)) (lf 3440961)))) (node (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 828759099802157192) (lf 7822194192156302082076) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912455598217) (lf 107762944606228) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892551) (lf 7305658328797149446158) (lf 1892551) (lf 1892551))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703057) (lf 9371783751342576058408) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 945849388893880362) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641074869) (lf 909835981346619412) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5704458261) (lf 5829873768000938803216) (lf 5704458261) (lf 5704458261)) (node (lf 16711622809) (lf 9298276008120105762874) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 9224011622776840503304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 138555311210682) (lf 7748524314949199642662) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 14966579343) (lf 7895909108658213191704) (lf 14966579343) (lf 14966579343)) (node (lf 1056825) (lf 1157533965012746248) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 909804095509004300) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 9224471026222716846154) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1188989885655154697) (lf 3318163) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 26941055131661) (lf 7379454321087469649950) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 765702099425329185) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175112397) (lf 9002893891570336563214) (lf 16175112397) (lf 16175112397))) (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 1523894) (lf 8855401018067335692328) (lf 1523894) (lf 1523894)) (node (lf 7583965201) (lf 945863684692525124) (lf 7583965201) (lf 7583965201)) (node (lf 13798732086666477846614) (lf 7231871364596804927524) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 100066162573446) (lf 7822131135164449013776) (lf 100066162573446) (lf 100066162573446)) (node (lf 16845856939) (lf 9372062992111659581512) (lf 16845856939) (lf 16845856939)) (node (lf 14430134471) (lf 6272640657369000624136) (lf 14430134471) (lf 14430134471)) (node (lf 14093889002893577273406) (lf 7748515309948968140842) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 160532187643941) (lf 8855148807692109463576) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105505) (lf 765700456734605324) (lf 2105505) (lf 2105505)) (node (lf 6376054863) (lf 7305658327697637818380) (lf 6376054863) (lf 6376054863)) (lf 3326245))) (node (node (node (lf 92919001391241) (lf 3260777) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992677) (lf 7527109338470707314718) (lf 12684992677) (lf 12684992677)) (node (lf 12249052440094493458444) (lf 1125990077601628196) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114652879) (lf 9224470993237368012814) (lf 17114652879) (lf 17114652879))) (node (node (lf 113811198697607) (lf 954870333990141982) (lf 113811198697607) (lf 113811198697607)) (node (lf 65425170161703) (lf 7379508373079091216430) (lf 65425170161703) (lf 65425170161703)) (node (lf 7718215763) (lf 1157540566511796298) (lf 7718215763) (lf 7718215763)) (node (lf 8121147449) (lf 7748515306650433257508) (lf 8121147449) (lf 8121147449))) (node (node (lf 10671595659) (lf 7379481334988652527632) (lf 10671595659) (lf 10671595659)) (node (lf 16980091061) (lf 9372081013107238862932) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 9002893888271801679880) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 9076897056040585953322) (lf 3219847) (lf 3219847))) (node (node (lf 1324087980348211239) (lf 9298059816646293913624) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8412670172896167502018) (lf 738678859104550926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761889) (lf 9002902897670079692812) (lf 761889) (lf 761889)) (lf 3391797))) (node (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 7822203205952626606120) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 1107976778603741222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679251) (lf 1098969576328445972) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072140) (lf 1135024766928781398) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 8855337975369133785142) (lf 3825655861) (lf 3825655861)) (node (lf 48933972254741) (lf 6124949611188743929864) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732002875) (lf 9224471005331995918372) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10478164982626875768844) (lf 9150512881256066826256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17114325179) (lf 1157502079175065608) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 9224479997138087886856) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244301) (lf 9224471022924181962820) (lf 3244301) (lf 3244301))) (node (node (lf 3825541159) (lf 7822131141761518780444) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 1157540562485264398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105553) (lf 909805195020632078) (lf 2105553) (lf 2105553)) (lf 3178821))))) (node (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 89462576903014139050622984) (lf 9371657643955939688476) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4899528773) (lf 1125988427059118094) (lf 4899528773) (lf 4899528773)) (node (lf 1892581) (lf 6125057700878335901710) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 9371756729744811786280) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623630) (lf 882798990016725025) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 68727597867093) (lf 909820588183601172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015049) (lf 6198790635077291409424) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 9372026953419035902006) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 9076428662987640897544) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827243630651) (lf 7748398214159633039398) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14832345229) (lf 9298113855443775946768) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 738678858701897736) (lf 17114325167) (lf 17114325167)) (node (lf 16846151899) (lf 7305550241306580729868) (lf 16846151899) (lf 16846151899)) (node (lf 3244303) (lf 9224281872839343685702) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 11208351879) (lf 11208351879)) (node (lf 1342130966965354539) (lf 7379508363183486566428) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 972888033719779464) (lf 141300800765972) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121098313) (lf 9224119712466432475150) (lf 8121098313) (lf 8121098313))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 8855337967672552390696) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 1107978974740693025) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117027413064843444) (lf 945866977925742612) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 46732801155093) (lf 7822122127965194256400) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548475) (lf 7896161336625625464904) (lf 1548475) (lf 1548475)) (node (lf 65427317907527) (lf 891787497707831304) (lf 65427317907527) (lf 65427317907527)) (node (lf 14020102025499227619420) (lf 9002920926362240368678) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270361) (lf 9371648634557661675544) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 1157560353292206088) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 6125057699778824273932) (lf 16980353243) (lf 16980353243)) (node (lf 3473693) (lf 9224480056511715786868) (lf 3473693) (lf 3473693)))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 7822194193255813709854) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 1157532867380150308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980222125) (lf 9002902898769591320590) (lf 16980222125) (lf 16980222125))) (node (node (lf 1215997190170869775) (lf 878288799225069596) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11363716799950966136852) (lf 9371927866530652176424) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027432137) (lf 1157560357318737988) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 9076545771971115532324) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 6420223621556246741008) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 9372081008709192351820) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 9002758780282980319240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783935) (lf 7748524317148222898218) (lf 17114783935) (lf 17114783935))) (node (node (lf 99517413499013) (lf 6641584554839210524696) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 891801246301208588) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 9224119711366920847372) (lf 8523603999) (lf 8523603999)) (lf 3309863))) (node (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189349415) (lf 9298059819944828796958) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849541) (lf 882796797234806822) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084739246) (lf 891802890870751252) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 7600842271574581174410) (lf 954870335063883822) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577405111) (lf 7600977388355065577518) (lf 16577405111) (lf 16577405111)) (node (lf 120410953392339) (lf 1098993765584617505) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812229816) (lf 9002902910864219226148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373277) (lf 7379508356586416799760) (lf 14698373277) (lf 14698373277)) (node (lf 4228341807) (lf 9372026973210245202010) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 9002902895471056437256) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 9002902928456405270596) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 9298239960631389061144) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 765690004797399054) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 9002956940865608237068) (lf 1827033) (lf 1827033)) (lf 3522871)))) (node (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 7600815248872875294748) (lf 97318121808009) (lf 97318121808009)) (node (lf 5973286981) (lf 141298250317844) (lf 5973286981) (lf 5973286981)) (node (lf 2007269) (lf 7453223274187839537166) (lf 2007269) (lf 2007269))) (node (node (lf 1206988891270283277) (lf 3219847) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288719405) (lf 9371765736944066543656) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 891806195512819754) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936103172250681428) (lf 1125993373518610452) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7674566190327676371080) (lf 6862873421732043227152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639129) (lf 9298059835337991585850) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 6272532570977943535624) (lf 134704470319301) (lf 134704470319301)) (node (lf 114248139087094465260372026) (lf 7305793449980110340134) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1288063580436160526) (lf 6198808653873847435288) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 516153) (lf 765700456466169864) (lf 516153) (lf 516153)) (node (lf 16846119115) (lf 9076437672385918910476) (lf 16846119115) (lf 16846119115)) (node (lf 3457297) (lf 9076897071433748742214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 7822338307344378200092) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033081294923) (lf 134148203487252) (lf 50033081294923) (lf 50033081294923)) (node (lf 197920146980936) (lf 7748398200965493506062) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 112711552966797) (lf 878285499884830736) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 9150503887250951602216) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 1125993376136511530) (lf 7583965263) (lf 7583965263)) (node (lf 66528440377399) (lf 1098993765584617492) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 14429708441) (lf 6198817656675055681552) (lf 14429708441) (lf 14429708441)) (node (lf 12819325099) (lf 8855401035659521736776) (lf 12819325099) (lf 12819325099)) (node (lf 135804250415315) (lf 1107960283042840584) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599029) (lf 9076743931454231822374) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319065) (lf 6641539518842936737816) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 88520081440780) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 7453223273088327909388) (lf 14832803997) (lf 14832803997)) (lf 3440927))) (node (node (node (lf 110512261111943) (lf 3195235) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234469) (lf 7379481342685233922078) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 909817295487451172) (lf 1679437) (lf 1679437)) (node (lf 138554572898476) (lf 9002920913168100835342) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1216014783430770703) (lf 963877533110681628) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443220149) (lf 9372062974519473537064) (lf 16443220149) (lf 16443220149)) (node (lf 14027399313) (lf 1157536168196784198) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371723990) (lf 7453250307880231714852) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10330573028833030774804) (lf 8043537100045640073232) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107741) (lf 8855419056655101018196) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 7305676339897124077576) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 7748542331546732412970) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682631073957) (lf 7379481339386699038744) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178125984563269) (lf 1098955282677243916) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070879) (lf 9002776796880513089548) (lf 14967070879) (lf 14967070879)) (lf 3162411))) (node (node (node (lf 7379454317793767399556) (lf 3178869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770743823) (lf 9298086841542593069086) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849485) (lf 909818394999078950) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 1107975676205760532) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 954873085252239432) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 9372026949020989390894) (lf 16577454263) (lf 16577454263)) (node (lf 119861130453186) (lf 1126015366369067090) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827377979507) (lf 9002920925262728740900) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 14698373259) (lf 7822320286348798918672) (lf 14698373259) (lf 14698373259)) (node (lf 8523341879) (lf 9372063014101892137072) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 9076707886164538376200) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 9002920942854914785348) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583082487942) (lf 6346391615862070296604) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179226167328839) (lf 1157532865903755278) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 9224470992137856385036) (lf 1810649) (lf 1810649)) (lf 3350935)))) (node (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 9297915703657241051164) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119310502125765) (lf 93469293232148) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 9224110705267177717774) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 3342715) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288702993) (lf 8855274917277769089064) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 1157536166317735978) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028053) (lf 1098986069003108372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 679957) (lf 7895891089861657165840) (lf 679957) (lf 679957)) (node (lf 16711622837) (lf 9150666026733141884986) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 7748272096877392019464) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139654890217690) (lf 9076680881059448520742) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1302671) (lf 7379400274593406222360) (lf 1302671) (lf 1302671)) (node (lf 499761) (lf 882780302412906504) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 765688905285664780) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 9076743951245441122378) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266125508746) (lf 9372026939125384740892) (lf 102266125508746) (lf 102266125508746)) (node (lf 1486246156383649867) (lf 137449758998548) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8255266891) (lf 7305793436785970806798) (lf 8255266891) (lf 8255266891))) (node (node (lf 7527046286980976582794) (lf 927848735286345744) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12483739828) (lf 9150539916047970631720) (lf 12483739828) (lf 12483739828)) (node (lf 5436448785) (lf 909834887673495620) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260759) (lf 1126034055449444372) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429708423) (lf 7379409277394614468624) (lf 14429708423) (lf 14429708423)) (node (lf 1532075) (lf 9298239987019668127816) (lf 1532075) (lf 1532075)) (node (lf 135804653068499) (lf 7305649318299359805448) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445872513900345000124) (lf 9224480013630762303526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 7600770210677578252312) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105529) (lf 1157515273583230988) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 9224110704167666089996) (lf 6376087639) (lf 6376087639)) (lf 3227941))) (node (node (node (lf 92919001325701) (lf 3342691) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686309) (lf 7379508364282998194206) (lf 11879686309) (lf 11879686309)) (node (lf 42336231399437) (lf 1157559255659610148) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734799) (lf 9076743918260092289038) (lf 17114734799) (lf 17114734799))) (node (node (lf 96217938911371) (lf 878304192522305566) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675520925860) (lf 7822338316140471222316) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 63227757764691) (lf 1126008769299300422) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 9224137738959569895460) (lf 2039929) (lf 2039929))) (node (node (lf 14563877001) (lf 7600833256674315042832) (lf 14563877001) (lf 14563877001)) (node (lf 16980091067) (lf 9372026969911710318676) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 7305793433487435923464) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 9002956957358282653738) (lf 2105597) (lf 2105597))) (node (node (lf 1368103) (lf 7600959361861928157208) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 88520215658510) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 9076680866765797359628) (lf 778329) (lf 778329)) (lf 3326251))) (node (node (node (lf 13624254603) (lf 3342709) (lf 13624254603) (lf 13624254603)) (node (lf 11879702699) (lf 7527046293573482151976) (lf 11879702699) (lf 11879702699)) (node (lf 14832738501) (lf 945847189870624806) (lf 14832738501) (lf 14832738501)) (node (lf 16174948529) (lf 891803990382395412) (lf 16174948529) (lf 16174948529))) (node (node (lf 44531361898505) (lf 1135020368882270286) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292327) (lf 9372026952319524274228) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 1157562559697469558) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732068443) (lf 9076743930354720194596) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 119859250954378) (lf 7896125277042280857616) (lf 119859250954378) (lf 119859250954378)) (node (lf 12819325111) (lf 93469293944874) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 9224317867551502254088) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 9076743947946906239044) (lf 3293449) (lf 3293449))) (node (node (lf 22542605918217) (lf 7379409283991684235292) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 945833992576573454) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777873) (lf 765690004797292558) (lf 1777873) (lf 1777873)) (lf 3473729)))) (node (node (node (node (lf 1122439) (lf 3293515) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 7379481341585722294300) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 107760797122580) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892519) (lf 7453232281387094294542) (lf 1892519) (lf 1892519))) (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702701) (lf 7600959370658021179432) (lf 11879702701) (lf 11879702701)) (node (lf 13893197967) (lf 1157540564364312618) (lf 13893197967) (lf 13893197967)) (node (lf 139104664330421) (lf 945864778902454292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5704491029) (lf 6198808649475800924176) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 9372062984415078187066) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 738665108095533064) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139654822838458) (lf 9002902911963730853926) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 12819095695) (lf 8043483061248158040088) (lf 12819095695) (lf 12819095695)) (node (lf 401441) (lf 909815644542287880) (lf 401441) (lf 401441)) (node (lf 6241755165) (lf 945832893064839180) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 9224480033421971603530) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188989886728896521) (lf 3375457) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 33538124898341) (lf 6420241643651337650206) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813212455051) (lf 765702107411333156) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980517069) (lf 9076680867865308987406) (lf 16980517069) (lf 16980517069))) (node (node (lf 25840603766799) (lf 878297595049787416) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 9150548923247225389096) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 1157540566109143108) (lf 14027448525) (lf 14027448525)) (node (lf 13798732086666477846582) (lf 7305658340891777351716) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 117658348617862) (lf 7895918111459421437968) (lf 117658348617862) (lf 117658348617862)) (node (lf 1548349) (lf 9372081006510169096264) (lf 1548349) (lf 1548349)) (node (lf 16577650899) (lf 7231871349203642138632) (lf 16577650899) (lf 16577650899)) (node (lf 14093889002893308837950) (lf 9002893906963499352106) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 160532187676709) (lf 9150296712871999160344) (lf 160532187676709) (lf 160532187676709)) (node (lf 9445588753034933305504) (lf 882782497342234636) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 7453232280287582666764) (lf 8523604055) (lf 8523604055)) (lf 3162407))) (node (node (node (lf 110511187435657) (lf 3309929) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611185293) (lf 7822257243650597011486) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493409292) (lf 1157562554194542628) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 17114652847) (lf 9224480000436622770190) (lf 17114652847) (lf 17114652847))) (node (node (lf 113811198828687) (lf 900827139132686376) (lf 113811198828687) (lf 113811198828687)) (node (lf 1396180759832100919) (lf 7379517380278345973806) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 6107619411) (lf 1157559258209747018) (lf 6107619411) (lf 6107619411)) (node (lf 8121131065) (lf 9002893903664964468772) (lf 8121131065) (lf 8121131065))) (node (node (lf 12550660253) (lf 7527055287578597376016) (lf 12550660253) (lf 12550660253)) (node (lf 12684992669) (lf 9150666042126304673878) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 9076680864566774104072) (lf 14564384921) (lf 14564384921)) (node (lf 3252619) (lf 9224471008630530801706) (lf 3252619) (lf 3252619))) (node (node (lf 161631296618535) (lf 7896134288639582126104) (lf 161631296618535) (lf 161631296618535)) (node (lf 7822338331541218279556) (lf 1157515273717448718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729169) (lf 9076689873965052117004) (lf 729169) (lf 729169)) (lf 3473717))) (node (node (node (lf 1400971) (lf 3277175) (lf 1400971) (lf 1400971)) (node (lf 105015105904783) (lf 8855220874082240544808) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1157560355305472038) (lf 1695823) (lf 1695823)) (node (lf 8255365235) (lf 1107976775717404692) (lf 8255365235) (lf 8255365235))) (node (node (lf 82209907429036952849055752) (lf 1144046259834699888) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9150485880549023481910) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 7231754255613330292744) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727731871803) (lf 9224480012531250675748) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958036) (lf 9298086833846011674640) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819292335) (lf 725157614459142152) (lf 12819292335) (lf 12819292335)) (node (lf 14832853195) (lf 639588114242846732) (lf 14832853195) (lf 14832853195)) (node (lf 3293453) (lf 9224480030123436720196) (lf 3293453) (lf 3293453))) (node (node (lf 2751782921) (lf 7895918118056491204636) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 1098966829294845966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1712289) (lf 945833992576466958) (lf 1712289) (lf 1712289)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p32537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32874c0830019439e0a9889d030521ee447887aa1cb083486d50e38c2e1a8a870c4111731437e03b800ca1bb18b456550db8c2e074a556c629155943663ab87550eb22dcc3ad8b710bfa17e421590d78c4e2cfa86ac75b0eb21d545b78acb0c5a2ce2867c02b0019417654783ce9f970f4c547ca8f03793ebe03d8fca968b003c0064b439f861812027c5fd0bf20eec1db804f20b92d063ab875520e52c863028faf086d2bce5798b098c1e41c2579caf3057e1d5c3ad864f04761d543ac8b45168e2d0c2fe85f90be6433c3438b4121aa41c430386110a2a1b643138b2108423f5c6638b0918b143563ab8af30eb6435432750cf95e61d5c3ad864f0eaa1d645a28b43219e43560e4864895e71d5c3ad87550eb22d145a38b4315e6432434490cf21a7184c32450d180f2009c00650cf8eae1d6c327823b18ae41c43088cc50c4e18a4866c3cf21972a3c0dd50c98eb21d5c30786a2913b1e8c44e879890d31da44344b9d8d0a0b5a5cccb9d080e2e6240ac86b1029431e024800ca18b00447e550c3a1420032860c081001942fe07f878d0ece42f63cd8150a1770fb485cc3d1216f3f6440450b386961cb2857c89d113540be7d98226960f2c1c1e94b09879a2c1e4039019037d2c0681a81e0951f1eec402c83d10091ef63de902f07a523a63aa875916121d6c58388e90eae17f42fc86290c4e2a3c58090b30c1e192c32486a1215e0f5421050b58c4a1832859c7550eb62c1c3ac8b090c4e2c043148a8f11d20edc1d882bd057242cc30982d6a1671d6c3ab83bb076e192c32481c1043a013c02d800d045e027482c489f9112227a858c4f7186142be3ac875707760edc30686a30c4a070410a50ad809e016c00650ab80f23f3a61ac6d9186942a61e790a78c0a1ff4852c88d1099428e19b82bca14317e41de83b7003e056a84fc337056d427603f800ca1370cec15e50998cfe181284bc6171fe5425603c8178a127186c33250918eae1d5438c508f867605c2846c61d0801422e0cb8172a11301cc0064fef88ae3fba843c5fd0bf2005c007842aa10b00fc841c7bf0edf22343b75081813e062a83fc7570eaa163438b50238f92408c1f6507d87760ea40178029051541ee29e8400a0f300b4200507780f2003283ac2c3037d41ce19c8718a0e31d6c3ab8648a0df1d442a785b70bc510061e18400906720cc0c1506d8eaa199a6e4cdc904da36ea835c163001941a603980b4a0cf06b41aa8377077d419606180c11359418e2b0851895c30f0426085cb181e2b84300843d0ac20f92830cbc1178a0efa607c5a30b4a0f92606cc0f181a0efa4e8c9b7017e2742829c7f307413ec63028fb104492b8626090530c01298653080c30182293a530ca61017e2b8282fc3c107c51fc63f883a0a0a7105c25348a587860fd4006484b80e602c2423c76d109520ce2f187a3113a2102413d05302f51f6644e88328ed71dac42385e2848b1674122845f0fb2212441347f18fe2229c452505d843600bc214505b988e31141df4bb7854e0d640e08bb5976e2ed41df5059854e0d640e0826298bb317462f83bea0af0d6415383bea0ab0f5421550538f520e843b587f898cb304460983be98c7318c63283bea0a300bc0064fb59f6a3f1a60ccc1718320efa827c4371fdb3fb4113504d890a3d92802c605200a077a825c7871019412630e860ca08f186c3065045819e1f0c3c3c87d0f0d410e30c860ca0830f14226503f8e82186c36a47e9914e1fa281ec33904710fe61e183f88e7f1d3439f503b913a1e8a3fbc3a110d221ac3fb501f904622744334a9790fa2242548c75b0eb22a645488627152d3efe80f83ea903f20f4408475f8ebe3efa3b0c26d04511d763ad87550fa21f543ae87610f82207c0ef843b04ca11fc335503983be40de0de90359ff21efa819c7590bf217cc342851f0a022caa7fec0711ff940c6227864896bf1d6c3ac8b5e8ec71d8c3eb502f8ec6201a816c63b205710ec7f68228a0533f7c1f550278ec61f22812c7c907de408e3b188128f0b223c3c250218022074280fc811107a1f1a582c75b0eb218ac3168b0496bf18ac3168b5ea03b004c7e54ff19fe2181280dc87d103540663b187bca02f0f1430650158c221832809c75b0eae400a808c3c5002e11ac1f2500f837e40367fc87ce905b3f6441650098eb61d5c804500b803e0032418c83d106120be431882ea013093c32550078c0a40163e0888f109d400e2348648a00307e40de4fff880e0faa7fec01700193fee28786a09ff322343d9477b911a1dea7fbcfe708713ebe7d7881a9feb040400e80e580e203927f9c7590eae0b443514ff190aa3fac21d4fef88723f6e7ed83ce9fdb1f547f5c83d103d31460fc8c509fd307e46234fe7903e18143b088549fcb07e462b41dd8eba1f040ee4fd59faa0af27f1c071005200327f0c43b07de3f7e7e088189fbb10e41e98fdb902e3f6644687fc9faf1d643aa853b0d9d3f5616c81e29fa71f443ae87c103bd3f460388fcf804a00327e6c0711f9700740064fc980e200327e3c6790c093f1630283ef1f87213c7e0c88f10153efe3e982269f7b18147d882289f7721f43e94fb990a218127dbc53d09dd3ed63b188569f6718147d8c7d31f5f21f44284fad8fa23eae44787c084fb1d6c3aa827d0ccd31060fc8c409f530eec1db81e50429) (ReplayFast.packedGroup 6 0x155c3148ad100c2262c14e84bd01fe1b843c68b4707aa2d740928c2d0f46308a3c6c1a5011242fa07fc0f1097a0a743ab87550eb22dcc2ab81a5110e222c44488490f1a1e7c07f8153011204945a383d516b91f763ab87550eb22dcc07880630f5318a456847a38eae1d542fc85eb0d5614942a38b628f172b443158b3e8ecb14f409f46898786004c20c83e08d0f18547fd45c18b420d3c396817f0aab228c2a7c8490f510d961e190488607183c30642c58786183c824429987863eda149c75b0eae0916307864a838b03c43ac8755163e18a454e41918eb61d5407cc61d0cc903c63ad87550be60ef41d880f901e2062c51b41318ffa0f4a07dc4e70a2d03ce3ad87570c9d03c63ab87550eb62dc41a785a10eb22dbc3a583b7076203c43b2889b01e632d43968b9d15ed03ce3ab875b0c2619243ad87550eae2dc43ac8b6f069e03c43b2889b0b421d2c396868716ae03ec079801101f223fc1ea90ef201504be30c83e281f706cc07887650fba1d5c3aa875b16e20d3c3ac8b6f21aa03ec57b868906060b1207dc1c503821d5c3ad864a81eb01f400640f381e21d943aa875b025e1a1407980fb01f21d543ad85fd07760ef408a89890eae2dc42d081a501e21d943d1812f0d0a03cc859808915e603d45ab85f920a903ce3ad875501ea2d5c2fe83bb077a03e408a898910461d5c5b885a10bf217cc079851f07920f545798089096e117a097c75b0eaa03c43b2889b0eae2dc41a785a10e961cb2079c7550eb60ef41db85f902b627a40918af70bfa0eec07c811513122ce486a80f30382021c56c40fb96721d543ad85fd07760ef407c8115131217e41db815b170a00d44f440f58eaa1d6c44d875716e20d3c2d0875916de1d2c343872c81e71d543ad85fd07760ef407c8115131217e41db8b7d006a056c4f440f18eae1d543ad8b71069e069407c875916de17f42fc83bd07761e640788af701e627a42ab830902a2053c0188125022a2d5c4c48033006a2b2c59c80f50366070456c808708560a5c1e483d515e612dc12240f587760edc10e40f381f21d543ac875b16de17f41de83bb01e626240c8811481e71d543ac875b16de03cc5b080f5060e03ec56540f58eaa1d6c0788af701e62d843f981a50eae1d543ad8b71069e1d2c3ac8b6f01ea0e8442085f9077a0edc0ad80fb21e642841de83b70bf2056c07687550eb623fc034800d0eaa1d643ad8b6f0a9e1d5c5b885a1034a03e43a585fd0bd604bc53985c106e2178c57784b709622bcc5a590ef01b610fc20c84a6825f1d6c3aa812d11d20d940b48b1a81f70ef41db85f902b642843aa87590eb62dbc2a788410eae2dc42d081a511fe1d2c0318057167212ec2f1906f0b822d9c539816b001903d607c875b0eaa23fc2fc83bd076e0a6414b829315962b645779059045a056c02b90c281e71d543ad87f30eae2dc41a781a50eb22dbc3a5812f026604c453988e905fe0db41d087550eb603c457b875916de17e41de83b702b603cc0c8898881e703e43ad875511fe0a6414b829315962b64577805720b208b400640f18fe61eb43cc87570eaa1d6c5b8834f034a03e43ac8b6f0e9617f41de83bb06061f9c4f480f30bae153c5b0812f026629cc474836d0742065405e8111131203d43ad8755072203c40ca812f14e503d63aa875b0eb22dbc07985551672153c5b085d70f321f9c4f483030fe61eb43ab8b71069e069407c874b025e04cc53988e906da0e840ca829901ea2b2c0318b7c81e71d543ad875916de1e643f389e90eae2dc434482bf0f16069407c88ff0bf20ef41db90c90252056c8508b57006243cc00680f3032226244428bd301f603fa442c0f90eb61d5425b84bb15e62ce41ea90ee81f700c407c875b0eaa0eec1d883a905320a5c1498acb15b22bbc031822d1672098c25d90e501f602f4145419180ba017c3c740f3877a1d543ad875916de1e643f389e906061d5c5b886890e96221437087f30f5a0d3c0d280f90bfa0eec0798b61025e04cc53988e906da063c1d080bd01e243d2079c8410f5a1d5c3aa875b16e216840d280f90eb22dbc3a585fd077a0eec35a88e9025a29cc2e085e3032202f407990f582222622864c7550eb21d6c5b7875716e21a2415f90c9186143ce02c80570f1d1f9e18181a50aae048c0a740f98fce1d543ad80f921e530d661a8c30a1cf1d643aa862321b91f36103879d10d61f3285ec1a721cd3fee3ac87571ff51fd61d081510fea1e6e444879a8fcf00541dd83b7001e421c10e90d483cf145c35240f981f200942fe83bd0776007c08940f9803e03e43ad83bb076e086c0f381eb20d91d9e3aa866481f31d543ad8989000e00043f389e9034e021456580330532007c86a90bd0ece1e3407f80f9096202f45a588a521e942f601987550eb21d6c5b783090aae069c85e50f58eaa1d6c2fe83bb077a044c4c485f90bd612c425d84b716962ce457984a708d6108a3f3d0a121e91db63b687e6a1eb43c43ad875521e723fc84450f18bf20ef41db800f02b543be2fe85f3010211f2876c8490f3d43ae2038cc70a4a32fa870c75b0eaa187c1438666a1bb0bec36850b3869e060a65ac68921652e668708b99081632d2556c7590eae183c350478f8eb61d543c7862721b91e3e3ad8755155a2ce23b4c7690f1d1eae45387aa913f227c41a40d181a2)) (q (ReplayFast.packedGroup 6 0x1d6c3aa866b08fe1c0c6728ce1199e18e433f8adb15f23f1258dc84f0c092be630585210a4a13bc66e4adb99ca338433f863918e215b456d8af71123181433f884f10a2223c43e880b0f8222441f781e10d761c3a57bc9010c1631440ff90c517412b6e480860b077a17cc1d8831f004a065c07f800d146f42040b847038eb61d54335847f0c3a186c31d8a370e062b6a579c52107dd2bbe5b68ac90c5a2cda56dc6070eb61d5c324864b089e08ec4f547038c761c0c384c7090dfe013a40dc901032e05e2381c43b103621f4428863b0c0e1d6c3ab86490c96113c11d870313d52b6600a81d08e07181437cc7030df2013a51bc6070eb61d5c51b9031086d28de66c88191036223c43e880b10a20fac51b8ad1880e3322565c00f201529ce3e887d3111e21f43e0885103be3f1c0fc8a7319e92a76227843894e7425c62e4a398c16181c00b83e0946f33dc66c8fc707de33d4292868719e127ae31d904e93d3101c1e7498b841a0742480c98b120125ce4af8973018a24e24c5c07b0bfa020c303875b0eae1d542f5861d094e19ac116864a92031d6c30387570c922404234807912d926263028fc307d525b62fe85eb12d924062fe85eb120201dc038896d91d2187425349018c0e1d6c3ab85fd0be6240423e8648920301f447486070eb61d5c21f864891ff29844b648e98eb61d541dd83a90cd61994037c61f051501b6037800100d9226e1af879e91170aa408848878ba6151a213c4d10562044a212c4250bee109a442c4c70b4a1802436c4cf02210a5614a86708f531a7c2d687368f3f06b40c54791877e0b24131474b869e1caa223c61107c10f5630883e4860f156c2e884c10c0106461e584b308bd03fe01280e081e706941a680870305035e03b8446809f0ec41db85f30bf20ef43aa8757120203fc1ea80d701e601ec3a5819113d6147c027830716ba062c51c812915f20b5c00890c283230644183c3d50e960074079807b01ae03fc3ab8755120230c400680110f21064606b80ff0eae1d541de85f90be60ec428f804f03161ea2079c3d5004a03cc0c88306809f0644027474b81ae43620c8c0d7001e00543a540f381ae03fc3ab875507760ec407981910022098c3c88adb18ae2f4c1208ca4832317cc2fe80d7032211f41ea807d01e600743ab8755120200320c8c7570eb60eec1d8879f0c9d03ce3ab875b07760ec40c880f30f3f434c13141918bfa035c1ea85f308fa1e7c24c81908f3f1d543ab85fd0f3d208e81181e081af1d5c3aa875916e6240407885fd0bf2035c41186270c522cfc56890ad0851208e03c83d487c718441f140d78eae1d543ac8b7301e2035c86b47a996ba049451c40d787aa00a420c87a900321d5c3aa83bb076e208c568821b0c4a0f543ab875512020ef42fc83b702b60bc4006813d01ae07ca411c7570eaa1d645b9862901e11ea63ab87550eb22dcc07883bb076e08743d447fda1960f423f9c26308fa193a3a5c0ff0eae1d541de85f90be60edc1d882d702b61e4428f8af913d6208c61843d58ffa0f543a580ff0eae1d543ac8b7301e217e42f983bb076e0ec416b8af90c522b4410e82150832018c3f9851f13d6208e0938b5c8f1b300436c8c048f17184c80443d58eae1d543ac8b7301e20ef42fe83bb07aa262c08990d70eae1d543ac8b7301e201843d443d58e9603fc3ab87550eb22dcc07883bd0bf217cc1d883d50022013c0c58a390ffa106428f878b16ba30c45e981290c52021c57c8ad103822b6a3c5c7570eaa1d645b980ff0bf217cc28f8b5d0f1613e43c68cbf0db2331c3f3c6211fad1e2e6188c21186a13d43108fd718590f561ea8015009f013c18343d58eaa1d5c1de83b70bf2056c4f581b301fe03c42f983b103161f9c51c812502462d7457c851f1046021c0448adb168e07041ea878a90471d5c3aa875916e603c41db83a916fa189c0198b3f15a20f545db80f28ffb1d543ab875916e6435c07847e797622e140778bd88f4711ac03b80b28e971d5c3aa85fd0e961e7e3ac8b7301e217e43138429167d1d2e3ab87550eb22dcc07880310c4e18a459f8ad10f46018c03089eb1316069c1848557097a42fc3aa875701e21d645b98627167e18a456880611316018c4f587a300620ef42f983b1010a1f9c3a5818b1472021c0918adb03822be23a5c0f1097a1d5c3aa875916e627ac2ab8309034e1d2c0a9879f109221b433847e7810a03c43aa87570eb22dcc3138b3f0c522b4403189eb07760edc10a87e70fe703fc3ab87550eb22dcc8738c348fcf03fc3ab8755077a17cc1db83b103160b5c51c812315f11f76092859b21791e8e07887570eaa0a6c14e8ad100c2262a3c6c0ff0eae1d542fc85f3079214043c6479181fe1d5c3aa875916e617e42f983b707620b5c28f8af90d162d723c6c51f16b91b8643688490f2105460d38150860f1d543ab8901211103fe3ab87550eb22dcc07890d70eae1d541de804f076217cc07f818b00e62404843800c809f1d543ab875916e603c41838b3f009e1ea2183c7550eae1d645b9862701e103fe07f87550eae1d645b980f10bfa17e43138b3f058a108207fc7550eae1d645b980f121ae1d543ab8a390bfa17e407f82c5085103fe3ab87550eb22dcc07f830706122b4403189ea81ff106401886870d0a1d5c3aa875916e603c43a587dd13d6) (ReplayFast.packedGroup 6 0x2a8a35bc61f0d0e2c1435b861d18da198437e89010c162cfc5408485089a31c235bc6fd0d0e2c1430d86b70c3a335433089010c162cfc5408485089a338235bc6fd160a187433082651202182c2f983b1066e113411b82bd05b2078c59c87c915021fbc42b86b7103604e409d8abd02e11ade3c786fd20fe1a1c35886b7164a336466786370c092c963ac8757090a0fa46728b0d0dea2cea591c6d90d8120e6414886b10712a063ad8a81164a18b43148b22964b1d6c3ac8b490c562c925a3c1ff03c111362c5844c96631bf4597c7570eaa162438b4af787de1b04407887f90c621fa449c86311252afe0ff88228dfb187437e4ab380222ac6011800c8dfb187c37e4aa596722042546c0c3018a24fa408c75910212a063ad8759156129fe0fa90048dfb186c37e47c18c721d8237ec7c10dfa1a1c63f8cab04da0eec1d480bd05161d6459f880b102320445468a810c4e29ea37ec7c119d62d0467b868318fe1d643ab8b3f10161e3c582826521460b640f187c90fde215c19b8aed0c0a1bf43788a910c522c72474cac30c4e2a923e0ca7f07760ea434380bd051617e42f585470c0e1d5c3aa85f312da23a423f8b3f15660b64405881b157e2bdc13681e30f8e1f0441e888f0f121f44067818d165e3fcc59882bb0a322d2c38c8b4703a12d2e1de85f9076e0004008815b027d2d1e343826d1202182c11d81c7044a402c097863917562e640ff8a7a9663181c18f82b5044608ec0e74b2f8c0e1d6c3ab8aa30c952bde636852518f12afe64f85251921202e480860b07760edc10a880b0435206e3ac881b168d2ace59f82b915ee2a2455f8b309547181c3ad875707760ec413184710c9129fe3c5890114fe0cdc11b4a7f87760edc58282150cc217e42f585470eb21d5c1159091167e29fc5518ab318da3364626878f03f21ac454886f515992ace1dd83b7042a1d641f4852519e231e462a8aed03f2189c5594aa387760edc10a881a94ff0eec1db82150eb22a8c597852518da29fc6264b2f87760edc10a875918f2315453fc78f03f229fa551c75b0eb22a8c5974abd801a02a43cf481b8eb22af45af881a957f1d643c786b30d762afa598c7590f1e1acc35d8b308d0f187c3434b47957a2a8e598862915452c4e0df87b38c0a42943d946878c3a1a1a563c7590eaa03c45b58629158d1c0e3ad875701e22d9437a8b128d0f1c0c3ab875520e61a1a441c3370fad1a1e38188830d0d2c5e7df81e2960b24044284aff9f561ffa448d0a707a5220e480828310a30cdc11c484f88ae0f4a343c61b17e61a1c5fe8c050a4a22445f246879812301433f8bf30e060cdc6028be50eb20aec3438af7167e213c441885114ff1ac455448918eb22cfc427888310460b6415c8af70f1e1acc55448839202182c203840b17de2cdc5c046878e06240411c82bd04ca0b6434381e290231d6c3ac8a7e8f1b009444846878f921fbc44187c7107a204460283ed0d82101c343878c957f2d7c55f4abd8eb62af257ec2f102892be63aa875715dd1c0e3aa87570e062bbe19d871895db1e3c3ad875915ca1bd45488b170c5a2c2a572c75b0eb21d5c5774abd957a2d7c597478f8eb21d54078878f10a218ac59e4a8d8c5218ac5724a7f95da29fc3168ae29517182c44bc58b09dd22460cb81448faf0bd415e47078fae1c3c3f788968e071c0c480860b0bf217ac30d861d11222a2c5f546fd8dfa1c1c02748918c3a186c38189010c1617e42f588911517127c226858b15f2151c0b68a8a90a7214c3024a8b9202182c1de85fd0776009409f800d01c643c4028811495131d6c3ac8a89160a2bf43148afe9123187c30e861b181230145f28bf311d218e423f889105b2213c0f087c70f9220f43f7881110ae0fbc1f58fc70a4a101c6008bfd0d0f1a1c5f748918c3a2fcc30d8c050cfe187c5f287590eae0ae415e831f109e2bdc59f885115121acc56686f311212a263ad875915162a343138a88967f187459cc9010c1617f42fc842108522cde009900a95ef187c480860b07760edc10a821b0386402a51bd00703c1213e480860b03f207fc5ef8b811017004480547038e062fac6588c970c6e240430387590eae0eec1db83b10752187c30d8c631956202c132866115f200940cb80e315ee0b6415a81e30d461f247da8ca490170eec1d483b70762187c631861d1922186c65589010c16181c3ad87590eae1d54335847f004a065c07f800d15ee0b6451b82b50d4632947e3884f111e202c3e083eb03c2101c6208019191528de48083bd0be60ec451b4af78c16240400683bd0bf20edc09e805102b52b3e18f82bc95632ac45598627153d21463ac87550f1e2b3a3e9c025032e03aa3aed02503c51c0e30f861b12da1c0c132875d19ca31c467086390cfe1f4a40dc627157d1f4e57b90048ebb1c0c330826512da186c30f86070eb61d5c31d875d103608a43e887d3111e21f43e088510c964264480860b18fe078c0ef82d903f207fc15c8c59174e071c8054a7399e633ac3438cc690370c7c57c475d8c76186c30f83bb076e0ec41d48c8519ee1d7440d831f14e608a23aec61f190a186c67b863b0c0e0eec1db83b1075215b457c831f04521f4c3ae887d03f2214462e8fc71fe633d257cc9010c160ef42f983b1004a065c0068a3701c52b6e42b86048e0718744b6861b0c3e))) (q (q (ReplayFast.packedGroup 6 0x14841ff4fdb9fb6208285cc2c31b2942ce48086c0817713c427640b78176000c05b441589221052856c3110dcd429629e84eaa14315b42765099880607d48664b65890a2d923afc75f0f6d2d965b283ea880b101429183eca12f14e42774fbf84da3efc3b050919f72181480d8805087241fe2b6907ea10314841f6507f89da13c41e9507b8b1a13b2839c53d07fd2dbe2018b6ea0df14842754a898a422a22832c3c70c1941661c182bc8b0715e42c18600a0af156c2755055802e0f82827c50b09d941167fc8fc4a0873c4c1368e3aa063143c2754c5d9f72181480d880518b9409626d83d2a01306140b84ffd822e39927fdc81f07d93fce0b981ad030e1802602cfbb18093f8608b8e749fb71d8c1124fd78026106482f4fd586121fea20ac41507f93f1e3f483209f8b07dc0dd4fc38db218ba7dfc31f1fa93ede3d883a09f6b15b421d4ceb88fe3f823f6c32103261ec43f642dd84da078a16dc2dd05b61fea65fcb4307d932d618f8170992307fc8024c7f9f7209b47dd822498f309b4638c1f7200931b620383ec98bb0f4c26d843898b309b41124c558d821af43a6836f0ed71dac39e4c5188160fb2620c3c1208530c636c8692984706bc0d5813e9843065c07f4c1386520aea196c32d18252d9e30c8b6698270cd41df4c0f8b6a0d8c3cf47438e861992602c31f044d300630f8279041207ba5fec47907c92fce077809297df0afc3534beb88120fb25b7cb6f07f92f9610281ba97bf40340dd47318e621c725ecc66f0cd12ede7ed843697630bc484d4bab80e6005c5d3c3c100192e7600b8888915b1b6458d887b0d811dae3b588ac970b18641f24b8185a22db25bec2d921352dce30c801907c9223601683c311192dc608b8e6096df11fc21b4b6d86760aea5b3c01903a92d9621b89d18806113c1f048a7905a0f4a444c3c31111223e20c802300cd223600a908890e7089c18f887290fb0c7c43e4889805a422243ec2bf057521ce15d886f857e06fa435c48507dd218e33888690bc51e461ac8790906706944194827834a209a1f1c3c107c51f762a987dc8b8306942e0485ba0ca274235bc1b90d6d1136040844c852b1d4c14a41918b2e06423a5c74f0e9521263a88cb4907b069485947ef8626415a0c0c1a5030105fe0d2817e82f706940bd417d834a05f20c1c1a503051cf63a6873c8e771d3439d40fd835203f20a9c1a702a5053e0d3814e8e531d3c394472d8e9e1cb2393c74f0e4d1cae3a7872a8ce31d4c33847b190921ec23c0c7ef0f011de63f787788f2b20f43ca477f907a1dfa3bbc83d0eed20a64358828904b21ac41247db90d61f6a41bc889106d20d644488348fc722243f1483b914e20ea42cc86310e51e4e43187928efb21f43be4855911e216a3b8c88f0ee12116446886e9087223442c460590aa18122f1c8450bc5210642185e2907f21042f147f9907e178a1d0c7f907411d9e3ad818b0ecd226e1e08ffc8327068c0c9418f8346063a0cac1a3032902a6054889a8f531d5c3d4488b8362222a436c1b110d91e8e00b87a2825f006409744478782111a06bc3c501ad0f561e083d496c700b483d4b618782303a08ac1b10229043e0d8810e822706c408943e187820f82088c1b1022111261e2844887bf0f041ef43e587820f92275c3c709d513a61e384e896bf18ec21c43dd87820f721ffc3c307fd0fee1e183fa87fb0f0c1fe44ed878e13b2222c3c50889056e0d7815a88970f1422546eb8eb21baa374c7590dd11b9e3ac86e68dcb1d6437246e38eb21b8a3a4c7550e911cde3ab8736954701d455144278362109a5aec0832081211e0dc8c9084fb187c13e47fb8742178c42387fa96af065c0714b4b8c3a128c0148400969301c408080b4967f07e40f047d380f21f4a59cc6370a4a15cc7f04b33876e0ec416b8b31866e0aea592c81908752c5e1f58b059f821ed257ec7570eaa1c5a55ec7b303752136426860490a301fc4284a919fce10ec2b68a9109dd2a960158afc9547094c11b4a918a423f12545c43b151315b4277c3c709dd2a0685b83ec94e33f7c21d4131911a04c2536c407130342e41f5497da16e0f3a4b6c62b1521240616c82b8912f0f1444146fd83161d643aa86fc9107062c3064857832e425240dc00f211106e644181b8902313d41e841c9880e0f320dcc18b0eaa1d6c333828304fa06e42fe86650bd6129c04183c5066e07242c582bd09de04e40bc41c998f2045c60941b98bfa1d540c5875b0cca17ac3338283094e020c19b823704ca11fc11d83c50316183415e82bb05b20afc0e48811189a07e40f190350371204615e82d9078a1d7458b8521112e1844875480b83161d643aa86d10d9e0b64290875c8f9341140f14789907a1e2237ec2f50da11ade648840719151ace53880bf13011a1e53680bf12f9062e0c5861f1015062e30f818a877b0b64567418b8c3a062c1dd83a90d6e1a1c05e828b0c3632ac63f826d1549062e35b8687017a25b430e8b310dfa0eec1d486b70d0e02f414589010c1617cc1d88a8b0b16112c59c88111036062c09c813b02e60034055879e83171bf459c878f0b161adc303875b0eae0ae454486b310ae062c3e4864a8317240430586fd0b16112c54583bd0be60ec4805800d173204dc235818b02e5215e3ac875716761bcc599481b996209b464247c9838e) (ReplayFast.packedGroup 6 0x1cee02787018c220f0c44146df809e0a6c4058cdf19e618dc33f86df0e7a329456d8fb9109a406480d8fd90e021cec6628611153a41c239dc75b0eae0f3c2278ba522b6193a380c29b19be2f4c3ad87570ada1cec2b9822b19d2193c325844f0c2213b43808cc49017062c02783c306051cee38487570eaa1cea3f1c60f11051cf662b878b19491cee58886f3161d013e667804e8df319fc3418a728dbf18e43028adb1fd61d8c37c404f853606e436f804f0cfe1cec64b8c8b194a18dc30787590eae4534350473b8c720a6c5e98265109a181456d8fd91fd61d8c37c8cb919be44f43ad87570c9e2ab4227870189e20f3237cc63917a609943ad8757044a08a411d8709153a193a027c1b905362f4c1328ce1195618dc37b90ef0df2013c81546f783161d6c3aa86f68dbf06e414d818b0eb61d5433d86df19c232ac31b90ef0def11fc33246df8cf62f4c13287590eae1d5436c8b3b167a1bc437a8adb0ec608a40dc83bb076e0ec41d48c8b05c340cc60c429b8eb21d5c3aa85fd0bf2404c380880b03721084873829b0dda2f24896863919561b6459d86f116790a6e80987011016225c87386f716061d9c23f85f90bfa10845e982650eb61d643aa82e1165e33dc36c849f166a2cf460483eb1012203442187870c6a033c065829b06ea171c25e873d226e19c2170c6f721ce2f4c40581b919a6075c2fc85fd2026108438086850eb61d643aa85f30bd614542a38b4d164e2cb45958b290b7e1b6436f86290e762a8445481e50fc62bec1b782e0969b1c043428c2d112d2c0e2fc85fd08421a143ac85f319b2335459786d90a2a313466846f7a1ce2f4c40581b919a6225c380868520261d6c3ac87550bf217cc2f58b990dee2cbc28a85472282334466a84f50db22d4c5ad8b4d0c561aec55b8b03041a3ea28a0c407112d439e5e9880b0372439c669512d8d6e18e437b4cd383161d6c3aa83bb07520a2c24f8664989b13d45954bc98e0219ec809880b17a609943ad87571792184c324864b089e08ec8964bc98e0219ec44b901310162f4c132875b0eae334c327844f08e245044268fd9079e2f2462682412259450635b90a899a71c0433d86ed2026202c0dc868517a60eec1d88263226211fc66988470d6e4502669c23b188f09947d84bc5880e262244bd013101606e43808bd304ca1d6c3ab83bb0762322c44b8bc50c9e08ec13180770896311c6698cc90cf63ec2623c1b9191618e42c78cc8978b225c8098c47101606e4645870117a609942278471178a09048b18cd31991458e0dc8c8b0cf618e489646bd8db21af2669c58f15f931ee2fc85f30a3e13aa44bc3c503163f92405c18b0eb61d5424b86648e031d9c24b876708fe404c3808897198a06e46698ca5080e18e45e98265131219fc86e8cf3101631ea8b0c81f07d5456e11d81ba8e0f1c1c11450dd83161d643aa867f21ba33ca380c701112f183c44b470199ea404c6628bd304ca062c3ad87570eaa456c652866508fe125c669840707d620244068fd91f764584327823b0e02088a8b0d013198a457e22783cea2b72bf48ae843d22b545765e9875b0eae1d54327822b0e31456e2c78b5c964719e4591515989e242928abc67d09ea13928aac02307fd454e129807504691f9e67a86790cfa33dc3f38cf097bf2f7c1135139844a08ec89c51478bfa17e48a387f2a2a3015408a514fa15e20fa04fc07902e2027c070514d89e2452e85383d0a17f42fc31a50ef8c0a3fac56d87630eb61d5c590843b089e1c24877864ea2931afc43f8852a16301fc81e4c2d985a42c46744c2d89ea14046165147802210aa8a2cb010375450e58d88550c6940a68148436a28332c4652867b131144fe3bc8812a27b08ec112513b856a075289cc44f0c9d44de43488aaa25f083489751358dde1bcc7f84ccf8c220f044414ad1999e101c65c4701863e1c6237bcad119b1013e37b8701009d1fce3ad87570bfa17cc1dd83b10fe531361dd83b707620ea482d840718992f261dd83b707620ea45e4840720c144ce20390cca26301dc2388448a25f00840f7512d83723ee43028fbb100a089464586b7079d2af61208abca0271844809497d880e25f2836d0b707d525f64be83ea9fcb184c3064bd383161d6c8364ba5836607d47f2820518f62e943b3818b005e07bc1328bd3092e337a5e9c47f0eb61d5c227864f04761d548968bd304fa003c652863b044a1f547f5843b0ada1c5c67a8573221233a2896c44f08ae33143089070a2570c4437451298546044440d8112a24f001c0018111021e0ab4035512580320f82891c02f03e5448636c8630a23f03ac071911d8546045288dc2f103d94466304800c8f031e044105117828a04f42af815aa0a742bc829511589e24282889c52305b529fe1368a7ea2231484887c4f109d5443627884e8a21716342775109878e4222883c3c720ed44161ac829f077d440e30e83fca2031b6431a50ff8d3e1c7287ed0f303a11a5627a86948d231b643484a7f94fe074487dc23b1f6143e62a3813ea1ef13d473e50f586fe0af2609c2cd182543ce002860ca1e33ee4302901b103e2d92877c23b044d43ae2428436a1cb045c6fc50d98a4a0fb286bc1171bf51fc63f8873ca1ab0c4c10d50cb88fe14841fd50c985a20ae2862c1171ced430e16990da9f9300547e450bf8806)) (q (ReplayFast.packedGroup 6 0x1c0603a80b48dfb003c5a446f39fd61eea377cff903791b7e03d82348d6f00bc0f84627908621322fec80507a117e600e91068be702042c5844a8bd7020c11b43bb810608e21dbc07708d611221d8c6190753185416b42e1890a40a214dc02f07fd0a4e1268ad884fb00444c542318f421eac0c941b980260f820c5c02d07f903c6422884c809f1d6c3ab8bd30536013c201823104fa2be467280f10c9608ac39e878f112e2bb437a896c81e308c414d8af919ca013c3ac87570eaa17e42f986110c1e32e466f818b19ba145427a81b901e2189c5ac86f316b503c63ad875701e21bcc5aa41b984620a6c3088cb90c1e337c0c58cdd09ea17cc2fc851515f217ac2c8804f0eb61d645a88627169d062e13e81b90316013c201829b0462184465c84111742008c839427d853608c43ab875504fa339438c8231053609f419d8ce484fb09f414d82310cfe1bf4670427d853608c464b863917a609943ad87571f723eec13e913d0c9d09f614d8231192e18e43ad87570bfa17cc13e829308fa18443254293853608c40278bd308f601cc5688cb9078641f42088b45174109f611d829b0462325c6238bd284631adc0278bd304fa41f411883c305261fcc40d88a485271c0435b427d8d6e0f0c0c5901504fa1e2c1dd83b70d6e0f0c027829b0bfa17cc1d883a908fa01d4149905b08221c0c5c4429384fa113c149427d809e1e2c1dd83b704fa085444b84030f1e2f4c3ad87590eae193c8ae822b0e762bb437a862b0c4e2a62149c2930dbe1d9c23f8b210c6e1f9c50c86ef05c2332250cc29305c233d23f3c27d0ece11fc5e982650f7e205c21a856d15fa2a1c64246ef809e1e2c1dd83b704fa085444b83b107523fe47ec83d30a021a340de81f918c91b7e027878b07760edc13e8215112e100c3c786ef0d6d08c63b3847f0dbe1adc10f82310c762f4c3b3847f078609940c587570eaa18343078a9514321f9a54ac67b21b91bbe3778b410fcd2a1e0fc81de94e70bc409e4a198e2e1c642b6831f2055229664584111721225e20187590eae2b94315862715991ade02781b90d6e184c3088b990fe6003c3b3804f08060a6c5e985fd0bd60eec1db84a701aa225c06e821500d11ade35b8767112f0a6c2fe85eb21c2129a35bc1b9009e2f4c132875b0eae0eec1d883a905161d9c83880dd0c9611fc06d844f0476071435b83c108f6098c441c0190019211e16181bc9017090483a47e38cf21812149c29b0eb61d5c2fe85f30c1e0a4c324825308f91cf63c583bb076e09f410a404f8dfa013a1fac47f0eb9013e3ab875515de013a1ecc4f52295013e1ec804f17a609943ad87570ece11fc1fa8cf50c1e0a4c324823b089e1cec65881c58c76071239dc23b17a609943c5827d18be3214384c1f903761be681a81de87eb1d9c23f83f5009e33dc34083d917a6099436c86df19621e2c13e8c5f190a07e431a81df0def409c43046df97a609943ad87570c762b6c590876322710fd60278af919e21b7c1fa8cf48dbf013c57c8cf707b22f4c132875b0eae19e436f8cb10c763ee47dd82250476193c22786f716411b7e342878b16650fd61e387e287b30a6c0278af919c90f5e16c82bf05710b8614d85fd0be6457423e805b867a2a8a027c05b009e18e430883c907ea2f4c132875b0eae43ec32541c59fb610da027c05b009e17e42fe84210786087c5e9907d038a003403987f284632f4c0c5875b0eaa0eec1d4828b094619920e2c29b210e451a02dc04f0dda0a6c5e985fd0bf217cc2f582e103721e2c1188aa307ae08b436f83d9085611f402d81c516121be42c8853d18f50716376829b0bf217cc2f581c50b220b1428f90a487b318441ec90708dbf22943b341c581e20eec1db86df0c521cec20c821d038a1c24563473b87860a6c3aa85fd0bf217cc1db83b1085611f40118b09001a016c16b851f0f3e30d450c8a8702522aea1ebc29b0eb61d5c2fe85f30c9e192c1eb847c846306e41e1829b17a61d6c3ab85fd0bf217cc118822b0c9e192c1eb842b08fa1c0e0118b448df31d6c3ac87570df21c243798b19163a18a454d46f98eae1c0c37c8629158a1bd454a46f98eb21d5c5b486f516290fd633d86f885c3013c65582e107ea329236fc7590eaa2dac3848b1e87eb19fc3079071089e1d540c5875b0cca11fc14d8c970c6e2c82170c67f0536325c31b8bd303161d6c3aa85fd0bd61b64170866508fe0fd414384a707e20a6c64b86371f72214c80d8859087615b437985730d1e443464f43f588fe0eec1d4828b094618148b0884685c31b645e9818b0eb61d541dd83a910a6181458d887f103e215435f863505b207d4332847f05c20a2c25183eb108d0b863aa818b0eb6199414d8bd30bfa17ac14381f107ea129a027c73b0dbe19ec14d8bd30eb61d643ab8755009e0b8465c8ce1192e1b6459d8b3d0dea1bc45868605045620148af864e85c3013c39d86df0cf618dc1708c8b198e1e2c36c8b1b10aa18d413e8fe918d10b86027873b0dbe0eec1db83b107521cf465586d905c11cf631b86df0cf61d643ab87550e7a1b6459d8b3d0dea0cdc586473d8eb61d5c3028805079e113c22b864f04a62f52027c6df0cf6013c5e9818b043e18e483e83fd08fe43bc39e47f385361d6c3ab85fd0be611f486987f28e7b1cec36f829b1972338436c9033184d) (ReplayFast.packedGroup 6 0x6ac0d7813c8247048c1da81ad07722f447f48a0c82470ed40d881ab035a0ee40d78b87006604f409189f7141a084c0f280e1176a287a091c1af03562e1c09e8033076a06c41dc812315e22a0c52b821303ca038456e8bb5817e2f72578c1af035604f40d682b502e1259e59983b5036206ac0d683af07720e9c5e0903312ce24dc4fb9035147a2ebc0918bd114ae070c5da4967975e40cc0d881ad12ce04644914967975e40cc5998bc1076a0ebc1dc83a715e240d47f98bb912ce404c81482d916f2076c00887bf208a2ed27f9d033206a2ebc5998bc1076a06c41d783b9074e06bc82a8b79165601b45da8bd11fe607948095055975e4154819489d913a060a82ac119205141167ec8ff907a2049c0de5035836206bc0fa803300da2de2819c1af035a265c4b3800114e52f4609281231149259e4b38bae95e3000400181b1035640ca4b3c967206a2bc40d881af00da2ccc00d8bc1000206ac09f80fb13b214040948bd105a2274a07dc5fb0bea03ea81ac1ab000640ae0d6817292cf2bc40d881af00da2de45dc8b33003640ac00085fb035617d40928123027e14844b380331542208c28b853d178d259e2fd81b10bea25bc4b382d10a3d40ae00081ab035e40aa578cbb9000206ac0d78baf15e240ae16c813c95e307d40008003036206ac0d78af1122226cc815903384ca02fc0708baca0572ccc5e083b5075e0ee41d3902b16f200445da81db0f8e1efc4028ff907a204a40de502b8082420c0ed4af183ea2ccc5e080010bf60ed40d583af0bea0ee41d381af024a048c4528bb503862bc428b813f0a4214f44118bc6a05300c45998bc1076a06c40d683b9035e248c4cb8033141a3fcc132901305b207941098bb90386076c5d78a270f8e049c2fe5013835e06ac000813c9fe706b40d589f70362248c000800301c23fca599c00100060ed40d881ab035a0ee40d780190026005c5bc8b33124627dc4cb8033141a04f410981e501fe3fce8098a1e9667004c00b8b79074e0ee41da83af00322ed47f981f716662ee27f9c017175e04647f95013817e2eb27f9c013003200041da83b9035e27247f4ca7304252cce00b81d700022cca7edc411080e2e6a194c3290e31035626280d49f530c4c18581f099ef140467ac4110db20f44664863481d3005412f81d481cf039c00380e899e701e40cb885719e305c4674c5a90f3d339615c8351057933861858cdf8c26074a66ec3c707860f142e884a70bee151a66cc0bf06e2065266ac45108aa2102669c30d0542079410d4cd1803e05122e7c5390b9e13ba51cc46b1471333e2b0855907fd096e12e8257077d095612a825b077d20b641683d08f530d743d44cc9900a217a663c07d0932112263dc3c307e231ec89285ab025d3316312802f163210042ad842a8f9742bc3e54cb98c461832658c49f089132ae2ae86e2994b1dbc01f4c9f80560bdc0f94c97802a11c412f80b4991718640e94ac588560ffa149c4c5022909361268235046e2b1414940d58546035408847158b9a1c543a44c8586fe0ddc1dd4c7b860e174409785590c012e1600c8619170a112c89285610b96168c2608600910b17244424c4d88ae0f3a5e4c24f0c261942149c015049a0a4c5e48c4d03a931a603f823698bf099411a4c57800e000411b823503a20754613835118ad31361a88c4c98af0de4626c2a1077d311e2d9879e986b1dc43ff83d0985b16bc3cf4c2783aa0c4c0e84c09802208440e847838ef61e0a5eac0110422074a5e9c411079d2f26126801505260c4c0ea4b19805e2c625d2c011041a2e625d0c5ab0c012e660e8835903a52e462a28142971300bc2004b6b810611225b4c35103a92d6e13e820d0c0e07c25acc6d10daa15743754b5788120f3a5a9c62522452d4658e8634969f172c2e884ee969b16242774b498aee1802442c55b11092d1618883030dd52d062d2847c967b0ddc59dc30d06a52c963c28b2486a70a9c1a983be966b14041e84b2b836206bc0108b2a966729cc5dc4b2b80222caa539c1ab035e29ca597c1ab035a0cdc0b84b2b841a0192594d0450f7d277e0d881ab035e277c48b80c113752c9e00c835d0c7e1ea45c24b218c9619341ae85b10e6d2c7e203863307d62c7640f885e963318941fe4b15803e4222588c559161f17443004b0d8c361d043674b0980023f043b88fab07da01040f08521028e0b640a14b038b12112a57ecfab1f820fb435a81e08dbf045408782a30dbd2bee36490ac95f315743744aed8a7e13aa572c46908912b862b5831d02b52b6615881148def07fc31a86f703c12b462ad856902852a16007879e82f70e3c1c6817b113b22740a74a0b8ad61baa4e3c9c7150a04945054ac788f64152562c075046a0de411b4abb8b4a16ac2764aad817202cc1548112809f013c8824a9d809e3fca2c1c04f0b050cb6027832c910b013c4424307809e0c1a3c8c04f0f212a6e0278ae08fdf013c3f74a99809e419a300c04f0c010efe02783be952b092c11a4a8fa03206f250cc44f0fcb11fc22447b18f621f923afc75f037d262e11d902e92db201443a48a5951e0f4244bc47f07d5220e2c681728fe7030405f81c4867b0cf411b47e78ae63fda3c7c1ff03bd1e2e00c81d08ecf19fc56d475b8782220a3acc40307d51d5e03c8b568eab19fc302473d80fe05e239dc1e50279)))) (q (q (q (ReplayFast.packedGroup 6 0x1702279c5a109e5086630b86ca842f08641d982168bb7093c2ed4c9780ee325a5adc02116b511361e3844c8e9716843a5483d8b4220f27f4c6131fd125c61af897082f700b40bd418f80fa063a5c4c625171103a630980e88537189414d4b2f80fe2cba505c31d14152bee2ae8afa95b3134456c4ac78c222b1a38ac37d0e29421e30c9124815316bc054507d880e41c657e8634a0cf10441e84431880e07843e38fab103e201458d83eb08620f3282dc1d1000608da82ac4c5022140ee041844aa0670f0c85a502b85e240ac7d482b8a0570bc415c82bd06a20b5a814c5f10bee13041f083df17fb185428c46e18b2e117207ec4bd01fa1b845fe427984f207ca809c2f505713fce2d387369fdb0a7c1454fe9802a097c0e841e585420dfc0f2828a9fab181c23083e1098211223fac55706121fd27e6c4bd17f91cb62d0872c99b3093c1194cbf835606bc000813e98cb01dc2254c578e821c7a61bc1ab035a05d2615c7491847186c1814c0d893e4102037c3b9074e01ba5fec29d0ce1218e14e84bd10c52f462ab8fd4978301dc238844a86930d2407d4bb58d062c4a34fc69f05752dd628784ec967706ac0d880fe966716ec07d4b2d83f244ca593c48504da0712588d0af0e552bc6876814e958b210441b85289543333c3004a6782520f4a398c5a50e6129965328e6d09ee3b7a532c4f509f23992531c3270575295e12081ba943f209c56249f78c16277600e907693b306940d481a3123a017c4fb49d7880e32fa047c1a50352023a4e9c3150aca056a4b8c0af188d259e1548114914714442898600913b11a4225482da11a2214881482787fe1304200475f8c061d7a3fec88b098a134433547af889612fc82047ad8e5e1c723d5c2cd05751e9600983de8f4310441028be50c661e6e42a87b48ed3097c30980e908f6193459386508ecb0f1c7f2473b88324552383c00321151be627a8c308d970b44354427f8b1613ba13ac27f04ea0efa34bc01717f91a3615d85df86160af22edc61318ad175e1bb81d51676436a2e3c41720bd154e25f8abb09de2c44276454f879e10c41f5412f878204ba24cc33305de0af21d0c00f1f990e5657285cb08950e460d881ad002a02ca1c7c74121250e3616890da86eb0b640a0430180da019c0088214852f06c40d7800f01ee019a118c4f5105a455a115c13d028200b42a34195804a038a0c7c1b1035600a424c80e281ef008c2fd81b10bfe06bc21080f700d9060e0fb86f91f8905fe0fb90cc82fb1024079417b835606bc3b2414d991e10245c7412396be18ec7f640fb846205fa07bc3b507720874010821481e706c40d581ad035e000c0008b3301e6248c48880f7024a25bc61180fb02e503de0d881ab01e624dc0d78911035a248c599800100060e9c611812701f625bc2cd8553027a03dc0a681930b8e05c40918970829b1eb43d7903b0f36060c1ca814e82471b2c38a40f7871a0e3c44e40f392ce003c00a8b330002000c1da83af07720e9c0918b8316ea307460680f70066065407985db0b3622943fe830106920a5c0bd882681e7000c0008967002a003c09180f7032a2e0c01983af076a0ee41d38c0d166605340c781ab183a17ec2fa85530aae22943fe8a6314ca0d24079851f0d2e153c3428a6711461cb20a6c0030002259c00a800f024603dc0ca8b8300662ccc60e83af076a0ee41d38c0d16ea06ac0d081ad035e05f42eb8553029a0f4445287fd0ffe0d2414b80f3027e04f47d587a10a9e0b643d583a119b20dd40ed8c6502e605c417d80fb0e2a2cb20bec0030002259c00a800f024603dc0ca8b83006605f20cacb8300660ed40d581ad077206bc50682130e7606b40d589f7036203840ca8a1e831f259c0078123170603dc01983b5002a0ee400081ab02fa3fa451e417d875e0ed41dc83a7181a0ed40d583af07720e9c0d7817d02f61e843d2813d0f561e6c16c818f029e02fc18081bd0f6a3eac0ed8a7318c9065605f8bd681ef06bc0d689971666000400181ab02e606542cd80f6832b06bc0d589d901f604fa07bc1ab035a000c4b3817301ee163400a83b5075e17d40d781950d0a0b5c39b89d30d1a27720cac4f1024606bc0d6899702fa1e9c3b487a5106a1e843d580f709a606ac4d980030a06175c2ef84eb045606541c880fc845706ac0d681730b1606bc4d985ed0bfe02f406089d70a7a129a07bc003035a06ac4b3812302e205cc0d789b3132e2ccc60e85fb0bda06c42fa8c2b0a2e27642cd84f502fa153c45187070b22295c07b80bf0182305c4e789d7045610f405b47078dda1c4c4ee84f3869e1ca207bc123035e06b44cb8b3312ce17ec2fa851713b2166c0be903b185630742798003035605c418f81730ada26cc5ba800f170606842c78c370c721a0c52b80bf01ee1c1c2e3883e94af06ac0018123000206c45eb8a27893e038a091cb33024600040018a2694570ad409e4a27824e2b740d781ad132e06ac09f813d01f6276409482b513a5049e0d5902a8247259c0078015166600040d581af02462e54019813f027a0b6453985210bf60ed40d685f50772319c1098823141a32cc092853d0a2e2a82091c119000600044b38015001e048c0198b3314ae17ec0d581ad0bea06bc09f852115ba0ad4513812714560f4428b87ff0a7a3f041f68b9a95bb06ac0d6817094af) (ReplayFast.packedGroup 6 0x1b6425484750cc618ec70c867304a62a8c389864e8cc7214c7f8887f090631522efce1f1c4e162631b89d688cb13c427682bf0b122c0c2328e1d1c9607e40de87b51ff23eac4268a870c7209948a98e2a88cb13c4275852116060afc898847f162e14046fa83ef10123fe480043cd846229b415f83cd1c1a387472384651c8607e44528fcb037a104422787b91ff2344c42c884d001e30c434986370c76392436b8e4b1c563ffc03a8253154640ac1858a99017111965f88e1d057e01dc2a98e4b03f206f43dc8ff910b2213461886930c72392436b8e2b04a611921e6c231057e458c86b83cc8a5f0b5c19c85de879b381c7098e0f079a101c870863b1c12454c132912507a1119603b8607046a17ac15a86d30da2174c297866308ca1122536c71514d92c5e71181f9080e2c5c0de4fff8c0e44ca536c231057e29b47ff8e0d1c3a45040fc9153037a09948a34fff94da3ffc15f90d7a1a6443402d90e69fff384c7ff8e1094db0afc898847f22ee29b471090d31c8929b653690d6a2ef44c423f8a6d1c1945d617a909aa2e70dfc027410d88ea043405a517189ea38c28b7c0b9099602c2237c377077d1196232846ea2db45a454e452d8c0e14b2587c713161d14b62968ccf09d52c3e1ab87368f5f41043d78b0ea2d717942f3851ea2d317c42fb851ea2cf13ac27785a30a3d459629f86d2969f2d3c253426184c209641df51379ff23f6442281bd07a218b43494231846233863038ce0a2671d04368482d892e41044168448a1db0bc415c50a59c2613d47084b039606384a844d0ed22a541f618f82baa0df10241e84b63822e3802550c1171be510c62d185ab089508c611884311692456438ad06f21123952118c23108621c54809860720fa42945b18bff15412d8e8098715046210c483e90a516c644dc1e486070a7a44cc016915b09d6333c50f51378c0e2f8c5504b638c0e300c550cb63005a14f414c8491094213ac2d18aa0a267181c00383ff08060f443ff885503f24402877c63b08754296852912d21de3954727913700e644ca89bc6370c76397402d8e30a1df01cc89b81f91bfe0b0c42390ef186144de8998117166245b2899c6090c0a045c4029067226544b689b8e20a14b395c08b8e02a0fb38747218e471c9207e436c8cf51a26456c03a8e2b0c76214c56d8b1b1122216480c8855089e1a3c0dd91210e4208ec337864e846310c41189093169141be27a90a49693391c2808dfa846310c438a9013046214845a4827f114d2d26303849720f1229e86b8e4484632d2411888a720de424c723506f8c0e41bc24b8b62a0df01dc8ad907c914f424c724423180ee41bc1188e4517f2407a118c0770462229c723423180ee456c118907d9a2607dc67a42318c0e125c016904107fa15b42018230a0df392472b88a7892e4104224856d089e229c2724b4980ee2f8c80f8e1c88631c54809843109e241f48448b4922ca3954727912d20de275a896c63b1c62454c13281f9080e44b28b2c4f10a0245942808dff22d6459c8b4807522db37f431d8df6a2cf10240fb9166a2d714042788605103e3fac1f683cb09da15b421c8dfca2d3456c6844b49a11213c45a48e5520de07e420391679202208a5a4c4f1211214045eb91671bfe13ac27685c90a622d228b3c077091a119422451658a4213ac6ff4147828e0102859c53109d541f671185011be910c68599163086207e420383d10ffe215483e50b7880e39461e890b721b110c62188e50a2c744c423f8a6ca2bf09940ef515d881242ea8adc609159544ce5658d08a2470ce415d4c5f8476317a859ce251c46101c1e8880310b230c41618df48e2b404c70a8e130e2a383485984f522b23842859ce0d1c261b6484990b31c1d437602d8e08a16742cc31d915aa167214c302887f100a44cc29090b2a03f125c2249041005a20b238acb03079b385436c84071c0e0f347078fff1c220f4430387ff100a3f0442a860507da0fac317863b0a4211fc3378e090cca2a8c38a84ee9fff448c02d90dc879b101c2168fff10123f644218845079a18d4317868f03f612d4338859d203e1172581c5011be5154e2c48b030aa641028adcb311c112d165a291558ac613aa8a6c5a30c01451e3da8fab150d45067218e471c5618ec89cc1f915b640644238dfaa26f045c6fa43f980ea40ac30383d307a2113c20183ff07f20004011849102261c02899c60720ce0f44685840322a9147601683fe8a3714742f7851aa25b40140ef87c7103e20142a751258ffe20147e08fab0c0a0fb40f186370a420b6481f8e16886307e44808430a21b38648868e1ea247383c704910d8c76438226cc4d907a1441631b863b1c6943ee08b8dfca1df21643dc50ed84ca2a1a873ce1f1c4e18dc870c4072295437627a8e0f1c2e15cc31b88530c0a20bc4028feb22ae0f441f4843aa1a707e420388a49fff44c423f8ffea16b1b5c36950ad89e22bb2237c46f0c0142962808dfea127125c898508989ea13dc70042e785ce0ae2815c24904ee08d2814c63b14fd2f460d38bd099c300ac81547f5834e1fd2431c1a910c5027e000809e953b01cc54e45d78c2e175a63dc61918f52e165c284488d2b19f434a46918cf21a42618c67918612c5625f902881fb0a7407e4967861a33821cac46907291b7e0078b148d97259c36f45c18e9e)) (q (ReplayFast.packedGroup 6 0xaa40e844b5896a27d664c89a7822e30524d2c2a900c91e0621c8781012105d609c8174896b0f1c25a82b50dbe269427791fd09d9269617682f5056a069c0d285850af61634656874923fe27d409c812d09d626544d387a90dea26924fac2b5034e06940d1898d140e27d409986f509d61ea450251ff86b61e7a8fec13902ea47ee1ad8c2ca07b011c00644b58576298c1e386df096a40f43ef879f19d216bc276450d8a1a13b281ec139163f05b427747df834e06940d481a3131a014448e44b5803e0f1c0d381a50346402c835816902de263409984ee85ff07e4203897d163e0fac4c084b51012204c7fc8843204e06f431a81e103be0d1c17f868b02420b1c81e87dea2e7137458d503d90d20a52237c30b08dd327e33a8b20867b0c2c19e917320790a161428c9ea0730ae415d830d15312cf615c82bb03a62cf40ea428183ee40e213bc28104ed47e6015813c9917006464542eb85d607b23d7c4310f5d47de0418234a3eb184c32551f385a2185c0e751f185ea1b528f7caed0a7e0bd48098cd113a605028f6c1cf0c2e18648b3510580fe44140b851eba1ee3c4c78a84f91ce943de8f590f71cf547ae28084f71e5947a617283150279479e0b891e587020af288dc02b2235478e1588110a3c3000416882b90baf175c15d50458ede07dc8228040a3bf13ac0008615110947761bf82a5077d1b8e2b386e2a3b71aa43508567062e1ba23a1c61d09421d0a8ecc15b02791cde326864906c216b439b47af8ab21eba100c2010379475e2d185590b921802442c88520bd475622b8438910b0f9444284eca3a7172c30051d1a3a23c225d0d05f07c215645d051d18a0239ca8e7c1171e0d45fe27a917ea39b07dc83651ad8c1e46b28e5c0ab188d08c60428230a26b18dc89a444b8102112a431c75310c51be633c86f896570084595410d801e043235ec6790d790f3603a83cc911f004c447517b810245ea195c07f065529ce0158a72a393003c080801d00d143a61e290e89fc70f0c7f1427784ee0efa8e3c72f0e2d471657f9066a38707e48a2424d80ea0932769ceef0c763b4a8e0c72f0ca146fe62f8a19903e201450c43238fd20c8a8dec40703f2208a8ddc4070bfa317e3dd87c718bd46e68dc8f870c763d328dcc6390c6e3d128dbd02718bd46d63978648865709441958236a3670ab408951b185a203a28d7c4cf085546b63979198a357140461851a98c763c928ccc6a90d4610c48cc51a784a611c432651a58e5e1aa28d1ceed0c6e3be28d0c4951e9e18dc7ad44958c7218ec7cc444b89161254300846d0afe112a849c2bf21261a9a8cfc25f0df94676236857f2075466e59081d4a333158c28b518ba3161a0c3408f6097df1f1c0f04ba58dae2fba595cb2b1749465e0c38aaca25f3e6433f8f96974b2e94897820d04fa07c40e9829f06fe3ea41df51959f52013a8c9c2d503a9464635486a1231f0c5c57c518d9dee19fc77c518b9eb219fc7ad51898dae13c435347f58a8a2d2a3a8c7510fe9461e30385450da546162809066a307183c6f351818c1e3cb28bfc5011d112dbe4028feb16de0f3a8bec40f09fa0f428bdc58f0895317e0fc8c5ea2f30404059517786fe0a2a8b8c3110dd529c62428a7110d545be3088edca2c720942f146318ea61d4431851599c46185470d51478b7a2b128a0c28322a544de41a8502912f225c7fa4dab8c2618446d551338c1e184c77a51258a0244da579c47f15e54296852884ca21b0d54882c35f046d439e032886d00d5437627b84f51d15435e10d81cca14b3f644f44b5788122d5a3f2c44f0fca0faa84cc4071026201c50cc3eb143227a2849c6d70c69317e0dd8c5f150d422608080b0a0e7412c064506d857e06f25abd06d16ad3ffe0fa80649f9707e44234e5388120faa68dc0672132019268ac40b1a2133862048b3496c74064423470383f208146a2453b85460efa1fcc4f509ee3a821e6c249046d08c667083cd0e06456411883cd0e06424c15f860721ae2d8c1fc802303f22294201907287f307e445281bd1a2a1eec3dc8ff9100a2164426863b082234646878c3104a60fe429d8d1a96c70afc711909321b91c0e11883cd057e424c7e590a516c6394c0fc81bd0f6a3fe43b88855109a18ec381807522e238ba381c7031ffe10448444fcb84620f3484982bf21ae439c03982bf0e0607e44528fcb037a1eec7fc88051062213468a863b0866104468b8d0f09ca094c29083f89a2b104468a50e79c46437670f9137109a18dc31d8e2700b6386286bc3cd1c0e435c68580730e05435e0ff841120ce1ffc3b88855211300fc815c0fd0c653ffe68b84f51a311c0e30487029ca7393c27a8e4c9c8725b43494c55827205c25f0c32f057a0dfc11c4b639c4613d471043cd99c20f3258bc3170dd52c0e32784270169198e208866294db429c8334713a20a394c31c8e2c8cc7081445245df835a06c405844ff86b60d648b783ad06b60d6408980b089f7156428f44a98eee1eea232cb631ca90f3611882bf14da0f3423284a91c1a387472181f9037a1ed47fc8fab109a18ec8448e2a895312a423284f109d6148415f84fb03f2101c0de8b0507d913ee27884eb0a42383c27d89d70c76437227dce0f0b12385a254c46509e213ac276856d0a422f845f18e231c3e13ec27f85df0dda2bb42988e250b06) (ReplayFast.packedGroup 6 0x11c0d181a7043e12d429d89ab01aa06a448288bb0e022a64835830d009616cc4d94701809a011c0d181a7043e12d429d89ab01aa06a448288bb034226c411089ad00be0c342d989b3009621b40b2c165212916ce0d181a7135206a448284030c5601ac4de801d13e514ee1af826281ab068c0d381a9120a014c4d480551366004c00080030342212429d818906aa0d6c4d88179135e08840da89ad181618ac06a89bd136e13442d989b923ae26ec1fd83e9189116ce0d481a3034e24141e584f7136a314c2c580588a77069c0d181a9120a01544d98a85188e14ea25ac1a90346069c0238905009a0eb415482a3135626b411089b1096a004c02a8a851092311c4d9853b8b5e26d41e589b8896b068c0d380471176058e00f906a80bf0dfc29d4059899611f2023c8d5181e016402e8051008e23540b18701096a337c02f44b5834616bc3cf83ad06be12d403c822f822227cc265864e80bf1c040b1805900be014402388d5009a087c11787a514c6311a117c133034616cc3cf835f06aa234c5248a4d148e29040b284e9149608bc1e684d50dfe132c23e8ced010246b22d9c1330b6616a40c484e9045e1cf61548262845f068c5248a43148a292c1178a468e03016446a830f03420d6c62382ed077e0aa41efc2b10c9d058e02c805f00ba014402388d502660c3c02681a30476058c1ad91ff188e33a42f885af0f4a13a41ef81d10c12185c855906b079a44a439e43df8342068c42482ed056a0efc151870082c7298c02c805d00a208ec0e6805f008e235402681a30f3e311c2f885af0f4a21241ef800b02c601e4894870191161c041e5873c84933f1c44c405991aa0c3c0d481a300b224cc12486a586aa1a92103c2070f961caa0b2c165001922c62ee85d90dfe13542ba424986fe06843cf8c4723ba0efc2da829f0c9d016600f88d5026601340d481a311ae092449b8059116109263cf85af188e100c3d2824891af0d7c1aa8931044224d2124c1a3035224fc3cf8ce90b5e24f427482489163068c0d48133127e22c42ee83990bb241ac49a822111b624c40b2835f12821e7c2d785b5127a250c26a86ff0aea20ec44c872a91ab007c039800f11b60c3c46e89bf030a01340d081a302162a641df837f0dbe235c11088d4937f01cc00781a9034624c4469903c91bb06a40d180a311621b7a46dc1a9034622c400643df8476068c028805d00be07341ef8849137e23741e588db0019237646e800c937f2364006488b94b608845274849977e0904621473d94be0884529470194a2088452e46a586b60aea314c61903a112d6469800c864706d45ed826d1871094611089ac809b12d403f804c849716d432740d380ca0c344d2404d809a069c0d48323070212d41258aa3047208dc128829f03420efc18683110c52034c0b0830b003e04e4032879f002602a42da86418d4a13a41e6891481a7034c44585f10f3d18a614f81a7034a06a448180d310da1902125c323009a069c0d281a902be240c0d281a706460e0425a86290496068412883bf061a013418888b920160154320c1a5034e268c4c7862d132d18a625a8323070201340d381a5034208d4320862902be22e419583bf06220c344d1898f0c5a265c02a804b001918a602681a7034a06a43144641834e06940d482a30c53057c4814323809a12d40d381a903462414191873d034e01340d281a3131a2a64188830d1352069c0d189bf035224140d2898d117618b44d98055009641aa191c323035201340d181a7120a068425a81a5131a27e411c870106220c344d481a3034e26fc314865913790c8e0d4804d0346069c48281a1096a06944c689f91362270c11b8701049e0c44185830d137e26bc4d483230c82068c0d3830d1352270437a8c5b03f20ba46404323834e068c4d885dd07320e4c37689fd13822124191889893fb069c0d186418c8218a44de49f986fe0ddc11c404d809a12d239ec2a9054608d2380c239046e0a8c1af83be809b04b418781a50346013400f87012402017439e88c713b227b47d7800d00ea24e44f9c4d123c524e63158a008e7b16bc39e80750216028c54c82368e7b1e7c1aa91048e031f7c2d78700809b04cc0d481a3009a0164028893f126e06a40d1893d0fbe004c38085a909da0922380c003221a2a12124c1a9034616cc2d48939128208be1e584d5197501360d481a3009a24f446e909c809b0924117807f0e020f3482f805f009a4802380c3c72015092603f8248879b0f3465d8c290a02339a1e6c3cd183613e466043cd89ea13dc61742498c12402a117c60f23fa06940d481a321d209241e6891d118e011c00681a5034606a448e83ad00ea01ec117811106b20d74268864e879b09241ad83630d51092687491fd079a0924117879f0b6a1aa2117c1a50352068c48e88c713b227f44fc89f3008e01741e5800d21b627b462181b513de08bc15d4249834a06a40d1807504922474463903c84930c3c874824915322a8a124c24902161c021e6c1a1061e0ad4901873d05da0f341df5203834a06a40d1891d118e4276023909c8e7b33a439e50e9a3fa007c0d281a9034643a403a800d118e029445850e9a1d206940d19201099611f42d985b1118e3ebc44591e30c9548060d481a3116242728fec3c10c2a417c026909c8baf0b442eb49a586be0efc15389a4940b))) (q (q (ReplayFast.packedGroup 6 0x3f6c55389c9147a28345558aa9129207ac2ab85a101ba2a7c2e28862853b3fb40f58297805a3f6a143c6210c1907ae0d881ab035a06bc55389c9147a28345558aa9129229ec3a9829d0b420d3c25e837117a216ec2e288e9087a2a7a0f3c001078a0ee41d7826307920e342fd83b50bea0ee410d81c103d632e43b286e903cd092e01385f50bfe0f2423e83b9075e098c322801f002217ec0d881ab0bfe06bc0338421202e07161fb813e81eb0f1407a417f84da077a013c25f004d0536530814d12ba031449b414d836206ac47f4027813a02b4013844f08e2092a013c3c90476113c2f685ff0bea10b423e825f04a6190c056809d029a0ac40bf8c3f1896009c5ee84a7090a0714132861f0cd1009e0d881ab004e0a1a0bfc2b1010a06c40d590cf00120a9c0bf8287850e03820bfc5ff079217ec211842d0bda06c40d584a71fb6236445a88f111da030407e414d8bea17fc1e4842d08fa190c322825304be08ec22785ed074e05fc7f6814d06ca129a0a6c3c90bf617fc334861d08420a5c191814d0c760d8c113831f186e15b45af88171fb20d7a1b1c7d5100a0d7e7ed83ce864730ec61f8bdd164e312a0bfc5f50bfe0f24216847d013a06c40d58195089e17fc2fa83c9085a11f412f8253015a027411d847f09462cec13281c5187e0c8c0a6c3b5075e0ee41d38b8f18c605340bf432384760942125c23b189e094412542a7836206bc68d424b989e092c15382b187864142153cb9f199a102410290cc84a306c40d7801f1a35092e5cf8c4f18de10440bf4249805a2e42117d06712da30c2103c2a7043503d600e80f483cb16ac28c41cd85920ae20b2c2d10c2e1a9a0b1c6190032083c502806c82bb101c85d412d88ae3f7208ac37b23c904462c584ec81ab1ba457c915481a7216442e40d18abe159427540bd8aba2c5a052c2ad022902662ac85ad0c01025e1bc82bc80bf1c443a44055803e04f2029c4bf08fa16c43254049878a4302023c049025a011a026c3e90911011e0d181a5008e0124026801d0fbe27640d4891d00ba27b402f89fb00aa014c50386c70c5a280a02fc1a50346231c0d480d11239015602381a5034601240d4891d00ba27b402689d9017a0c3c2f083930bb2014c355873f115620a424483e900aa27fa029c62d140615ac895404d8092011c0d281a90346014c026891d13b201744f9893913d901563168a030d922be2029c04d008e068c0d288c70dbd013609680488097184c0e84049808e01240d281a70346263409c899d009606a448188b9003e0034026899105520264088905510da132c4cd83fb132e26641f4808102d6332c217899e809b007c0d381a5008e22e40d1898d009a0124025800d0352240c02a84cf00be0444151805280bf06940d3804711721b7a02ac01f034e069402388b90346263402680490096003410f806b03ca014e4c9822102d22652025c1a5034e06a4481800f00a601544f9898f132e18ac4d04049834a069c02381a3032e2632023c04b008e0e0402681a70342025c185835b077e0ad405282a902ba012400f805e8093011c1c0809706b6068418583bf014a0ac41548049150a311c12540a581a6012c023835b034e06a402682b50702068418583bf014a0a84054c01f00c9029605480a481a7012c023835b02c2069c0d48919061617741cc839300222a1415a82d70b6a243c342891b0dfe0924394409782ca034c1b18355075a025c0b181d7003e012c023804d043e069c0d481cd03ca0294029815d01a90736023804b009217741cf839b0732069c0d4803102c208bc4868909121e2464483891b036a1bfc103416382c605960cb804682c7025c0258049009a087c0d381a901a60eb41aa836322ee08bc05240d3808e04e40b1801f012e012c0248381009a069c0d0816102be0efc0ae805f00262a1462385af0b6a13a41ef81a7035224644878917122a246c26a83cd0dfe1eb4676405f80be034c15182a100c9058e00f804b0092011c0d381a907660eac188830d02c2065c09c90e700262a142f885af0b6a044432040d580be034e069800c814b242c4848221121d025e0258049008e0e04026821f03420d7c04b80a50153007c4d240a58342013410f804707020124025835f012e05840d381a9077e0aa448c85dd073202a454289150b6a057c48d890f0dfe1cac09c8899122e20ec45840978766098c0088966809704b40234049808e04b400f800f034e06a4024810100e222bc0064049808e0e040d080490146025c08580a500960efc1b1915b0ca1012e026821f008e0124085804b012e028c00f800f0702069c02f800d01a60ba414540d3917a088445f405f91820032025c2e51531012600f800f008e0e04026821f034e06840d480d300ca24240f2890b0442057c4874047809a087c0d381a10352068c02389050096003c0c280a30202042c4d5805f004245dc4d68221136211bc02481a3034e26bc4d589a9039a0c8a02fc1a7008e068c0258073001e22ec006404b834e068c023804b0022259c0d4890501aa26ac15481a106be0efc1c1805f117642ac3fe40d5809600440d481a3034e011c48288bb009a087c0b1804920d626c406a825082c708ec0258011009a259c0d481a3034e011c48288bb034207341ad805f135a08840b189b080971a9402540d5809205940f2404b809a) (ReplayFast.packedGroup 6 0x6ac06280ef12e503160d881ab05620e4c1cc808d126203144aa4399836206ac0d68921018a24721c9c1ab035a022c060808913dd0ac61c9808905610e4e0d881ad12ae02344924391876a0ebc1dc83a716f22f1c2049060813b2e7c04e8ccc86eb01e40b9406f94e601ba191c63b14e109a61918fdb196502b631d8224813b17ec2f685ff07ce102c2538429029901be056809d04d2001c2fd85ed035606bc037861b21f10dc617a813c84d30874134436388160d7e36c86f686473f6c2058b9484d309a4037861b0c0e02740038003015a17b40d585ff074e06bc3a491071fda129c5f88c030e26301c335813d027e19fc32182d90a42275c5f683e50a1e22b45ff426980de186c04e8007015a08ec0d581af027a04fc16c8521043a09a46578c95191e32a431b867f14e212144eb856d15ee322427686d90a1e328a134c2690c7607ac6358a7110d615b44068c05186d09a66378ce30c7207aa10ec33b0b1a30da0f5cc5901533eb416e406f80de02740058fe4813b02b42fd85ed036206ac0d780a9004a03fc0ca8661027a04fc17a8547078e02720eec26507e9048e0d581af1f823eac1f781e30a420dd2054c12317ea07ac637826d047606ac0d680a9196a088a054c12317ea07ac637826d015a33341d38fed00de06c40d581af0fa23f047d582dd03be0b640fa80a9173e050429083ed007200dc48540a9836206bc00880a8824707ac05685ed0bfe129c1d38fed00de17ec0ee8123089e0e445d6861308ae2fb41e08322824707ac11d81270ada048c18f8adc83bb18ec11d81b103ba12146358c5904da1f547f5826911660d7c10e8b5e86bf17ec2ff844f07222f1c3098457064632ca134c63b18b21f547f5826d090a06ac0d680c113e2087421c844f01120e445e3421d8ada049a0eec63b047606ac0d68269043a0ac40d781ab10b608ec227839101122ee45e38c5904da1f447e08fab03b90ac60d581ad144602fc4fd42698c7608ec0d881ab035a06bc4b0893b12262494136826f18d609a4227859f07222ee4309845718ce00641f0840307d620347dd901b044e10ec08c8345166509a60d581ad043b32d44f541eb815a17b42ff84a7074e3fb403783b5075e0ee464a8c63191e2fa410e81eb04be323c24281b1035622dc13482710bf617fc5de8613056225cc22b8c89064700641f0900b08510ac60d681b1124a2ddc2fd85ed076a06ac0d083a70c8e190c4bf866b0cd20d3c2d0861b0e921ba465486ed0d0e1cac36e905283d7087424285ed035606b41d380bf13f6097c5de808914d2191c3218a6f0cd619a40f58a6a843b121412f821c854f007c033421d836225840d68a230bda0e9c5de808915ce191c3218aeb0cd619a457481eb869e168430d8fcd0e92219c3768b1083bb077c3ac9034838b07743e840ad80de0f0c30e8fe4813b3f94037c1b1035606b41d783b9035e098c04e806f0782184400b8ac70166001c30680ad038a17ec2ff8428815b06c40d6801701660f04308860d000e0ed40d583b9035e019410a81e900a901be056809d07720ebc1318085047617ec1da81b1035a17fc0d781eb054e02cc003800b00e21834037806700ca1084312821480df01bc2fd85ed076a06c42ff83b9043a10ac30e8fdb094e05345ee8b7f0f42081407e8948854f0ee41d78263001e00140f580ad010a08ec2fd85ff0bea10ac0798fdb056210445c38b9f17060c8c15f82c317460a9c0bd8516864718ec00181ab035a06fc3db8fbb196a089a153c5fb076a1a9c14386e883d702b404e83b9075e098c04285fb076a06c40d685ff0bea183c37582a70166003c10e842b0a3e03cc1da83af05ae06b40d78411170e2e8c5c181eb05862bd431689c6856310445c742a787720ebc0398262853b41f411341eb8a022e0c102841115061a2c55440f784da1c22056c09d07720ebc131823b00e606c40d680b3000206ac0d68173196e322431d85ed036206ac0d685f50ada05c418f8227015a1f542c88feb087611fc0bd80e3196612145f640ad835606b4847409d87720ebc131823b089e037432280ad013a11ec62280f7172a29cc63381f706ca322465b81eb063e30dc15d856d057e2d7c37981b683d732cc6448cb713d611fc242819517d903de2fd81b10bfe06bc07b80212066108403340f781ee0ed40d883b9035e085403241e7a0ea14043de40dd965e03720cac1b1035606520c7c3c5208d03761e481ab035a17fc2fa802708fa037421e843f02e5037606e83af0772009c32386450bea17fc1e4847d04c6063c0248003038e0f242269198831f0ee41d7802704c617d42ff83c908fa079c30f818e83cf03740d881ab03d6000c07181e6852f2f5c125c11717f1079e1d38fed01ba092c01386430c8e17d42ff83c908fa17ec1da842b0dd6079a0f5c0dd049617d42ff83c9004e11f41e286430c8e19142fd83b5001a01f480b806f08561bac30f81e783ce440c7ed41e7876a0ee410d81e703d5037601580dc831f0f147f240dd804e17d42ff83c908fa092c00381ab035a03740c78297087a05ca14bc3c90bf617fc215802503cf0e9c7f6814d17c607fc5bf414d836206ac0a6418f84960a5a06ec3b9004e19141da824b043617d42ff83c908fa191c32181e70bf61bac21583a7053a0ed41dc821b079217ec2ff842b036206ac0d681af031e)) (q (ReplayFast.packedGroup 6 0x3bc01c842912b900e60d883b9074e0a2c0d7890b076a00e410d8946813b29cc01b81af0bf617b40d5803505b208ac09e83b9074e0a2c0038297013a02ce1f7847f0165027616c81af0bf617b40d5822b006e0ee41d38a73051605042a28055027a001c01386ab017e102c04e40bf979a045c5d7409d901a1e1c404876f01de00f401f830503b2031c06585c506da064c3d882de806b29cc01b81ab035e00d417a90130492015404e829681670f1430d860d089218f4334409d8bf617fc21483b9074e0a2c04e8269031e0ed41d783b0813b06c40d5896915be02fc52c40278bf606c40d685ff0f462ab40138423087a2fb4134814c806b0ee41d38a73051600dc1e285fb0bda06c40d581ad0bfe06bc115809d00ee1e8c059800d2016009c21e802d027632246338bed172a108c4ef826d029a00d44b2409d87720e9c539828b013a0a5c01b83af0772098c30985fb0bda06ac0d780c101ba04fc1b2854681bb001c2248ae501ba32f408b8c1c818306bc2fd85ed035608ac01b83c514e611fc221800d201600b409d80f302de1d7413680c1193505be0d88391191d03063ae826d022e305a04ec1af0bf617b40d5822b07720e9c539828b006e0f140d881ad013a2f8c5dc80c1087a110c006900b02762e2c077892912b602344bb40c1878a29cc0d881ab018a1104006900b02762e2c06080ef151a25ea04ec1af0bf617b40d5822b006e027402440c5836206ac0d680c512e605bc5698087144105be05f80c314d102761dc83a714e60a2c01b81b1035606b4016801f027602745f48bbd171e03040778a8d1252256c4bd808d087a25da04ec1b1013a2fc45d68b7f018205bc4ad8221048225ac06d8bdc82df06bc0b789cd006a00cc411416f835a0884120808717ba28a406dc613227503060d881ad144a25940438ad4813b06c40d581ad04da289452a896515aa0304043875d178d00de53985ed035606b42fa806f006e1644847909b00f201cc16c809d01b603ce63a81171821036e1dc83a70516036c12580f3022e326a079c56d0c760b743e38feb16be10ec23f80c501cf045c5e640db8ada0ed41d783b9074e2f5c60c8baf05ba18ec3e38feb16be10ec23f80c4813b336c08b8c24806f29cc0d581af02f600dc6668c6f01ce06ac539817b006e33346378c9503620ee41d381af05162fd406d852101e604f416c82dd0f8e1efc40f8ff907da100c04e82a7002201b40078c4f03ea295c5e5409d813a2fd2079c06f02f600dc1dc83a714e60a2c6378c9517ea09b406d84e70a4233342b681b1035a06bc0038001003e177c5cf8bcb064603bc4858921024a258a06dcbf5035606bc09f801f013900de0bd806f14e615b41da81b103560ebc2ff83b9074e06bc06d8c8f18c603cc5a7828b17d212140b78435073e20642908fc11f56050409f83eb05b2007c0f08b8f006e00e4489416f836206b422780c5016e2ef2079c3a7076a0ebc53983b918c605ec64781ab035e039e012813f027a148416c807902f9036e0bd83c700de17ec2ff816f004a036c0738bc700e20e8444d85df084609a407940e781b605bc012863b02f60f1c2b681b10356039c07f80e3001a099423f8661087640b43068821063e1d8c15d80ad0396090462540e780f205ba06dc0db035606bc0b78025027a0b6409f84e70a4218ec0bd856d036205f40018399032a33ac073419584ca078c3e3881f07da100c1f1826882fb00940d881ab01fe077407140db82de00940bd83c700de29cc63580db177201c41d0889b0bbe2e2c0be8c6681b729cc0b78025078e15b410e80db00f2065206dc2650c7611fc06d8661087640b4006860d10420c7c3b182bb015a072c1208c3a843b06ac01281b100f203820edc7631f7d05be10e806f07720e9c539828b02de301c0d591ef180619fc1588fc107520b6403781ab23de300c5398be31f820ea47d5821d180e19fc0d681e103ea0fdc0b882b503b50fde0d881af0006001c0328b4716fd0ea60bd8bf1035606bc0a0813d00aa1484273800116fe0fb45f5840307c62fb2158c63b1635076e0bd8bf114e62f8c0d591ef18063f047d5887b03c2076c29083ed0c5a1b020edc1f514e62f8c1e385fb197e47b48058bdd03ee2dfa0b7c5ed074e06ac8f7821d0e9217fc0bd8b4f0c760f1c539856d0bf60ed40d881ad0bea06bc0b78171063e076c65f81411096402c16c83a907ea1214816826d0d6631f45c58bb90d620ac4343847d20621b9a1facc6b015302a43b043a98c7606c45388c6b07232f1c5cd826d01de25920edc63b02f606ac0d685ff035e14845388c6b0ec209b43e887d51f56078c7f582d916be04f402a844f018a00045568bc682df06ac2ff817b169e18ec539856d0bea06bc001800700e605bc09f813d0576148427382d903b611f41d482a7029a0e441588a7117350ea62fd85ff0841076e1da83af07c6076c5b983a907c9076e201856d0bf606c42ff81af089e2d7c40c84291ffe3eac7e083f504da076a1fac3ed18d50f7e308865082fb17ec2ff83e702f9009e0d881ad0bbe009c059417d884605f21e6c48513010a9e0d881af054d0c8e1da83af07720e9c60c832318490e7e242886b1fbe10d21cdc469088d0c061da81b1077206bc00f8300873306c40d7806500ce07d420188228727143c5764371835606bc1b842b18362) (q (ReplayFast.packedGroup 6 0x413471d41dd83ba13ba2fdcbfd0a2d17d61ba84ec8bdb0aec346804e8bc301fc19ed09b067a2cc22efc2af061a084a2eec01f009116863a086668af315e4827404d895a013224bc33320b21c7a0c0c5a1069e0602236c3870e91100624b9041088a001c200846d08c618f484691030e86156c10e43a7874e43222edc37d185517661a7872c8baf06942d0914f0e95171638390aa809b16f4026405f86fa017a2dacaf10fc109e60f982791f520af42d9c35106f2084a2d8c45712f90ee634187e6872b1a0c1dc41ef803200bc31281ef0d6e322c314837f0729160e5728611113a092c1cd45538a0e08722a0c6811686436229dc1e31f5a02b21b8c50f06e1029626280a48a5b1c3c114873904ca19b2279c197027913a60ff8e6088bf209422f44d58a82087225acd1f022e34ea248c1f91a4112262b0905688df124410e444b88f60f9207ec26d01f9110e5328edd1dea14047354441a2fe3cf427c8e82887f437479f443d8aaa13ca219c19702e1108e89b88408803002c8244193827e05142b2819287ef00940cb813e87eb47bc29f8b1f0fad068601281a087e709040df43f189e214840ae43918ba20f8425f8390877f143c1cc43b98ae63fc21dac67d10d620244078fc11fb220bc58d83d30866455a1ccc39909d50ec626084cd071d0ebe0ff8cf48753045c7314027804e2cf21d3c0270bad0e7e01391e08733009c4424395804e465213bc02704ed0e460138ba08133009c04c4375804e1eba1b8c02723bd0cf6013833c86db009c8eb4353804e11ba1a6c027203d0d26013844a849b009c126432d804e154a191c0271059098601382608637009c4514255804e095212dc02704b50c1e01385da84eb009c13a4301804e31ea158c02706a50a9e0138b84809f009c0274297804e160a138c027065909a6013830684a3009c3c8424b804e2a6a115c0270fdd087601386008427009c1df41dd805a009c30384010b96209c275852d2299072e303802b05f607c4369831b0d32158c37541b780fa30320d8c257055e18a20d7c07d072906b603c819d223d06ae17a8cd08343065c3c68195827e064e187815a82f7009c00984190a7a0fec1ff860702f6417c14c8abb097e141c8e9417d8a721614277417b8c0e0fcc1f041738c321e2a0b7c61108d22b9400183e0829b004c07a41498c6e10e2093c2410449048e30791c081f7406483640f380fa32c2073c24110dd0376242916081b7115c5af40cb848203168078c5881830c7c3af404b849e012a05fc339057902267fc884680df07dc84281e0804f2cbc013403983ee06f201bd02303c5009e01385fb0bda06ac2ff8a9d14e600e45dc8baf006e2f1c0bd80e6806f00e401b8bcb177a009c61b831f017e01bc5d64039804e00e4037c1ab035a0dd201cc037018201bc0138c37063e0ed40d581ad07720e9c0d780c5007202245bf8bdd17d229cc120863b0516084c5f1822703ee1f3c53c8a3b1412271453a8ff90b7616541358119069206da044c039018200dc0378027076a06c40d581a1035a0ebc1dc83a7035e29cc145821301122ddc6318b8f187e07dc077894f123e241c4978947128a16541a685bb051e09c407d819302923eda044c3b901820ed401c8a7304260e9c14580c5006e01bc0138c37063e06c40448c3b170e09b407781ff128d022631d81b1035606b412082270f9e3fe40658b8b04da255451f8a1b01121fca065c24117c900e601c80c1076a06c41dc81af003e004c0328a73042903160608037192a2fd46278a73048203dc6374039810a030401b806f004e30dc18f81b10bfe17d41dc83a708fa29cc14580cb01b6031423f80f301ba32546378b9f0072313a06ec45701b903ce0d88c8918ce2e54622803984da00e206ec3b9076a084c0d880dd18762e1c61f826d01de257a06ec3b503620ebc1dc83a701ba318c5c781f701de252a06ec24113d5036e1dc83b5042617d42ff808508fa01bc5bf8bdd17c62fa45fa8bed048207dc22b8a76819700dc0608027035606b40658bdd17d22fd45f6824108ae09440018172819706bc0d58037003e04fc1dc83a714e60a2c2fa85ff010a11f403785ed018a129c1f88300818329cc01b806f004e30dc0d581af0182015400880da8183009c0d581ad02e600dc0378027186e0ed40d583b9035e000c003813d056a435a05fc63b090a09b43b081230fa102ce407887f164500de0408127004f06c40d58037004e009403e8a26804f00dc2c58a73035606bc0138521028204fc17a802d016631d463e852518d502ce0d781ab004e148409f802d000e050417a82d9006e02cc06080bf1952149464740c1980614945f840bf835e06ac290813f005a001c0a082f505b229cc0d6858f02e20c7c05f8525022e30ca05fccd70c720fd2059cc9b17f20b743e18fbb035606b42c7817119de0c7c3e0409d943a02244ac402794e600dc013800106e217ec2f68cbf0a8e0ee41d3828b0bda0e9c2c787490c3a125c336403981de09044aa402794e6009c079403584821d7a013ca73006e06bc2fd85ed035600d416c822b00aa05042a2813d07720e9c1458007052e0af418f8027171e2e6c05981ab035a20347dd87610c72423c5d4402794e600dc0d785fb0bda06ac01a82d9045601540a08545027a0ee41d3828b000e009c14b81b10bfe02746478bc704da) (ReplayFast.packedGroup 6 0x3fec3aa412f883e04bc2b28066906f01fc19b88510bda08da143c3c3050d20b616582cf042520a60078fe2904f163483d8b6d067643fa3fec4690c220e6c2b083e4864701f401483228fe3101c343479580ee00547f490c7192d0b9e16582e68f270cdc1dd47878052440a3c2c80720321ffc7d5878383c21e061eb81bc8eeb09b47e98c58848b1cbc122477387d626047e091728eb30f1c823474d80060efe30a83be8e7f12ec41f459d8b2e16742cf8a328dcf045c7ba46259a6a07fc75e44918922347a2f1c4b3032114f63a687f0863b15ac18e86e88a531d341b985bf0ff506462cb85510bc620940c844c19d8a08146a34441800e050a21fc441087e3d5a21ec36f0e7e1d6429443db86b6472a1c7c43d03010c6e01582f102c90a6e1618c3103f22d8c43b4297843a0a5c84b429988c2087213cc407166906be30791a4834707e438040f1878e2c34611904701e240fa0bdc6831099059613c82b8829306bc03e831b091e2b92095d0c922560592078c6090c0e2bec5a240df832613aa066c67901e230c2064c2f32135024630386a680c7130426780e280af181c369869b0571010e20386e68077269c64c803b190e00f45c68091034e06a427584f108220e3a01ec091007a32344d38c99034a06a4023802319a2050c0218c6100c60a64008805700a230f40fc8161123d018e01e8c8d0122011c4d38c99004633441e3800d008b05a415e40438046189414d806303e100ee01e8c8d134e326401d802302f500ee048803d191a06a40d18b8d005a00ec630829b1712011423f87730f0e010c0a28b5301be09940668be6808700ec1788c608077024401e8c8d171a04ac06482d90076100c021412b934e326404884ea8193024401e8c8d005a050c4e982b8812300f464689a70a7a326201ec1491926269c64c81a9034604ac01e8be701921ff43c28521221620646568637151500f601e8b8d01222eec4d38c99078e0e82095c03d171a052464980911776269c64c83c7090a0e845f3403d934e32640958c87034e06a401e41a1a2220fb20a4c12b190e269c64c81a7035205245c6803d881200f43b8876f0ffe20243734149934e32640488bbb00ee0f1c5654091934e32640d0814909ce02445f38085078e0dd62e285af0fe505264d38c990256321c83d8cad09da269c64c81a5035215b42c58149192506860958c87134e32640d281a909de15b42c5910b192632b40a4c4570c6e1e02048c1490256321c0488c93134e32642c5808106ea13ba0a4c12b190e024464989a702223262048c1a50352068c22b848501221e0c064412b829204ac00989a7193218441cc412b934e32642878ca109e2052460a8047034e06940d0887505721e5415f812a8343011c4d38c9905720fd415f8c31194d05260d381a9171a052430a8619194230f42058205007a1dc43da8847182905264d38c99078e05245dd801707b6141c4168c93034213bc8558521104e2f9a1edc017134e0e6464c4149971a269c64c81a703520524201803d0eea1e4c1ed84eb0a4220a21edc9a71932069c0d284f10a1e0f6c60a8ca102560afc16180271879052604289a719320f1c0d481a3105a324c0a4850b0a0e068427785210fe62f9c242907310d51fce2e2885706aa1e7a0d0c9a7193206a40d1856d09ce16340d08cad17ce18dc24287f28293269c64c81a503520f7422780910ef6205c276907b0ada0524656482d934e3264040858b113920a60d381a907da44fc01e4827890a1ff60d481a30192412c1f743958c6e0e523f9cb2501911fbe012889a8943050c57086d288df12842374045834e06a4201804503ea07fc1028c6103de30f2021c1a7035207fc5a39083008500ee0d381a9053631840ff8b470f8e1ddc01d47e78c6e12141ca438f986a00f2152c38f0cda0a948bb41c584da07143b047e585720aec18f82d901511f8620390d88227109c08987df899619323e7c613226211c412f8c97093e109c32647cb8f1a04f429a815a8f831f4c579878c8f7b1edc7d1867f1f411ede34186811f4d0b8e1718f7d0d063dd2171c67b0cfa3de20e6c2e303991ec6164804e820701c40cb8103042609c4804410380e209ec08180fe8f5f15a42b283e38bee17bc1f1847c86a70d441a947a58b9612fc10e42b186ee07540e9830d05611e8e378868e87470e8c1d6828a8b43186c2d047a1890a0faa1ddc2bb07760af23c8d153234e196c898478b978244c42e58471002e0e6c3088b1507aa15845b0821c8d6f19e436c914289ab090405643bb86160eec2f58c85009d105e31286b681a71b6434880d30c69062e30e818b20f2105c26a44a988162f9407784a9007d1d7623480f28eb320dc4544749840a2a3a3a1cb19053612fc180472da27e0102052c0ff014a03aa196c083065901ae0358065099e1082395c4070dd51ca637586048e231214548470f8c0e4592380cb0103791bce2b68fdc8dd7207c40286e787da148488783d08d6718dc7af46b1890a25f2352c40903ee417220dc5330836147234cc411040a4172322c4070c891a1e58d90a51f821f922fecb470dee1f1c34585fc8c8f27a41e7864588223592321c8690f3917d62c585f509dd072e29f81cb15d9077629e81dc8c8303c4349462d880e2a044f446298c0a18062058ffa8beb162c04085f48187077c061803e8bff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36f46dd8dc31b2a140413c82c3100621648d586931b8a1b5c17a870e89af045c6ca40438b2e07e4021860f1bba135c0f0454b952a084a26bc1f90f7e3fe44238d9a8087165c59f87c7103e201426b80430b2e2cfc3df8ff903f21dac42386111b31135e2cb84d70a961a2e3088dd28a97165c0d182bf0d1614942a5468b967e068c15f876b0f8a21fc591854b8c22404c6eb44d7967e1efc4218ff90f8e201481381f90c1e101c8de81bd07a218cc31a87530d162f3c6f3854b09ae2b6a2cbc2d90b2e36f430786111b8636ec3638db92136371c33d863913ae438429084f109ea13ac6e045978b2e183c36382d9057207e415f81bd0f6a3fe43708ddd1b961e6484d8de08f3319ec31c884c8dc33eac0ef826510aa3f04303840707d618cc23f8bd88b2f0b6430486070ed6165c33c867b0c22375c6ec85670571165e16c861103f2374415c82bf037a1ed47fc8fc11f5621340ef82651b32045c6e986c70bea426c3e08dc90e25152e4038813080e0fac1f689e90a9e0f442de84ab0dc2165c2a591628b1319ec2c447978492282c8c3479589e242ea3c3c4070f0a0f42378c1f90de21e143b9c81300851dae30786111ba91d3e2cc87b51f82198c27884f7230613ac2908c510c1e07746ee43db80060cec5b6917b0b1e0f6c0bb473f8676163438e8c0f02ed1cf62428b388e6340c45ba85210ada29c2396c24110e51c9e007869a8de3409c80c87828d8b00ac17886c48d8f01fc5f088368d8b181c0b246c3804a03aa2d9c3130b651aee18a815a8bfb0afc48085fc8d5311c4079430f861e0c5415c46a1a00e0b7234dc3c521bd19c636c86792291159e3a0903f208e159c3684657857a1c7415d835d0616084a218c4310ac2127624e821c8937126c10e462b8c7218ec7b945d9a03246da2ebc5770439174e35186a90ac644aa2e1c6d9217e2c8a2e0c40b03fe16fe42a90708b4f362c1208e10834b06942cd87f88393087428b84730ce619220d0c407034207222ccc2050379159e34d80bc814b009405243b589ea0ed22a4c679115914162038772887b16fc21e43b98c6e0ee20d6c5e903590df61be8b66825f004c09744e98662479a268c3c50f29133e33e87b68973184480141b1803206c220ac61d082912b619287aa89230044595447589461e1a209c5a50f490f562d38b0e850b187c142403d807a2e321b7c679164630c436c91210d221af431a84b90b320dbc2a883ef109a170c378876a80c3133c03091b2873b0c1c006437d803218641ea87a90ca10d1620581ff0e5a314219ac4cf021d0c7631d8f2a851b187428e422b8ba2174c33641c18e822d620d7c475016906a626887de815f038c25280ae834f1fdc338416189ea05720a8c5650285049608b8e6e8227045c6d140af89260872023d007167d00ce39781af0c1e1a8418b804706b2044c019406d8e3a173438c404f86f2013a019c33b0e5e183c3248047035e02bc30682190d420cd48c78491062e0e7437485490bee17bc8ed831d0d0a1c742c7897106fa0d64376909b21620e0c11582610426187c23e873d051a0f24036803302a206a40928a0f141a2844509886d142d04960b085c1069e176444c88a10fd221a40d38fcd024a272a0d3ca9314fa0d9c190416195722b0455a8ac90b3613a20a8c91f120e25344a881250a0900ce1c78161034e00cc0a88753068a2494491892d124e24a42de81c0868b04944c18979130e25bc2de85d682a324ac092898480670c1401981510f2e1e643ce87e9215e20544348fcd068a12ec20984ad14620fa451a44ad8e9604945aa434596162b8c1a28a2c82c3058425644e98b7a218a256c9171206244c488885d1235058625689e513ce26844f189e113b61d3c2cc874b0b7a42bc0b044ad897a19c443287e90c5627544e78997068b0d9c1a2832089230e74057865d0605070625681c0873b1cbc577438f8922081427443358c1e1cbc35080af06761c6436183028383152c3a785990381098e2f785f708f9070641f90af0e4d05860d4854d0e7d02be0d7804706b2183c39786a1062e044c3248161066a0df4858826306b208ac0e080ae86fb0e1c02742638c1e1cbc35081af062e011c1ac81130c92058419a826307820f1485880af04c211f419d873084c7002c12d8fe9188e0df41c48170815f002c1d2837d0712098c0578170866b0f041e2872f0e32471c19a85a504c211f20b0c72f0c1e1a840d78aef0bee0c5c37486c72135044e39782ab04e2084c3a28718808f183c39786a1035e0c5c34286ed0246192c264885b078a002c00283c3078200241e386c51092219c32b85d507121aec38e873108fa087404285490ad6159c1fb8161028602c433a8113042600c4023833f10de0e3c47988fb11ee23f446287dd0b3616f42568125073a20ca437c8cd11a2233c46488cb10db1d3c2cc87270b7a12b48a746bb9092219c1c4860f0e5e192c35081af062e0d4435d48678e5e1c640b691c69093183c39786a10246192c264885b07860f1c3628009035e1cbc0a2813f0ad62124363912a8d8b157443391c70d8a221a433c5a50b920872282c5990a0a227c393485b8e5e2bbc307885b0c191aee33a8212887b1aec21e45d7895a175a42ec5bd095a1d3c2eb485b8c1e1cbc329864a90930ad438c457d8c4a07e469f448b8b9615f4245821c9083) (ReplayFast.packedGroup 6 0xd847f94335802e01dc2c1410f821e0cd4262816e880315dc82742b18a16100410e82b109dd06560ca8144832700940c94447804a1d5a222c4ef09d616142a94435802617e2210c02307f5039601480e4883b141c200439d80262e9a1b4c4c708410d0e00a869a865b142c34b4329883a087214cc4670531026604c871c856317242e884448547096c104865106ba075207dc473083a004c22340d3a15601e43e980e305464542025cdc30096135c6e0404b81a6186400c83991b2a13c407d80cd0c6e012c6e340d38cf2369c0258dc70c6e1eac429901910fe034c27884eb0a422c8c16c82b9057e1664021832919f9034e85c80cc8097163402540bf8a1e00ca025c5790c2236545ba84ed09de370c278850701f6012c6dc80d308d211cc6df821d0c7614dc0668dc4809713bc5ba83c10c221834891832d017e012c3668dc481a718446ca8b751b86034c07dc2bf05860ae415d8da700320ac2069c4ed09e22dd46e184ef0af2184439f800307c209a42228dbf0c76033429f8dc4809736fc6e182bf01f600641a183690c76113c6dc908700962f2420181f50e42034a07dc3c70c1a370c33c82bf1b4e03ec56d884d203221142cc8c3119fa13c4194c013073103ee31d8db90a5e0d7407d865f06510da61e38019068618ec6dc9049073a36f403d83991b0613c42428c3110e221d47e08feb10d62a2421a4343803219e4426884518620b762788398815318ec136853b05ba02a43e483430f8e0da47f590ef0b761fb20edd02703b5106e2be82050c49103e3418eb8869b02041a6440d95fe2f4a200c5810bad0ffe33e8eb487b33cf41b9c1171d0503e643d88550db21af431787390cde03e21a7c70303790d2e0ff8632853b09b43c742098412082c10941e5880e28620a4c07d08d21ff444e83e516c2052428c418187a62c1c40082bf1f760a72046c74b0aaa0602045d05f03ca0f82043c087124e022c5174087810e02344ba4349865e084a163c49f0fa507760ee9064852b149443542338cf21a047ba41fd8cf21ef20fdcf65029f045c74840fb864a0d6411940b38cf619fc6f640438086183c30486071fca02cc6d881fd03f603ec6d685251b6a0bd43eb90130da60d4418b82d681f707f40218dab01f618243038fe5016636c427a860f0d8a1e5c83c8da71b6a0ebc67d841b052a1b1c6d4863b0c72053c6d7848b1b6d0a5602186090c0e3f946d581fd052a03ec0598db10cfa0f6214ac40308220ffc0118cfa83f7010c30486071fca0a540fd8dac852b010c6d580fb0c12181c7f280b302c236c20fec0431b5603ec30486071fca02cc6d884f50a4207f40ae8dac83fb14840fd40bd817a1b420fdc0431b5603ec30486071fca02cc6d884f50cfa183c3cb8db503f621c443a885910f620c44298b230d7a139416c8705213636da0fdc04301f61b646d586090c0e3f940598db109ea19f437c868f057e0ae415d82d916461524440883109ca1bec19d8db68167010c30486071fca02cc3628da6829f18ec31c8daf080236da059c0430c12181c7f280b307ea36d2059c0431b5618243038fe501f602cc16c814f0a02364a0a7c04305720afc0ee8dad01f636ac6188875100a09e46c940b38c12181c7f2804303ba36b407d8dab0166148488780431b5603ec30486071fca07746d680b30a421b6433c814f1b5e07ec33886bf0c7618dc43c8da91b6e211489182bf0d2507ee30486071fca010c6d581dd1b5a03ec0598521029e36bc2938bb30e5619e436c87c710ea1f8c0f081e30d1e1a4c31b81fd03f60dcc1a5853c829f03ec33c80430db207746d68dab169a36dc6c982790ffe200c402887b10b21f8c3d186be816702cc63640fb8086183c30486071fca36ca021c0fb0c1e1e5c0214113a032409c0fc878281f703ec0fc868b022e1b146ca40fb8d16010c07d814f022619f4011860708360b1c27a8295100a20c44088117080614741fe852109ca1b1c1a48d971b3a18ec2b9854916fa3692163c6c50c2236ec6cc84f905350a5630387bb10be22040de83d70b85053e345860f022e368207dc60f069e1dac6f68d0508221b146e180fb0dba1b6c16382d905720afc0de86990e9e1ed43b88fab10aa00fc0208a870c6612dc0a7864305290b1e2088b47228a1c043e387bf068e1ddc82282c70b6a01021a7c611069e375c345879d0c1e010c0d986070d8a085c6dd840f081903ee37b863505b2218407d82b8881f184427c8d98881b00b436c86e3053632ac2998ab70a2a164c2f885ab0b5e16b42158aaf142a2b34554883d0966117c3d3434f8d161e74308860f008606cc30384f50d8a00b410b85fd0db233d43d48b7b05361b8c6558533156e14542c985f10b56168c2d785ad08562abc5618a15159a2aa441e834f081a103c3d38833104a15bc22e46e387fe287c3718ccf156d17f62fe8dc48d171e7434591831bd21b146e08d9f0a020a6a3dbc84d15b63fe48138782897f12fc23e47ab8cfe18dc56d47a99b7633f41028cf48bfb375c6f68d07082217f4331479785ea1e5a3d2c1f904da40123cec1dd00851d4e39a83288e1f16645828c508dc318d436b90810da5165e27a8e5080871b1402140f1840a102c5a88c508087010c6de860f0c22370c6dd840709ae37042cb86790cf637146e380f10a4242b485d45978086184430784d71b82)) (q (ReplayFast.packedGroup 6 0x5263088148866b126c15d410f866a043a125c01704950f7e23483de83fb1aac0fe4567878e0032268c4d10f9d14b615085b28a1b18e429643cf85ae0d6411b434b8cf23bf2152c57b0a1904e608b8e6681fb19f477d40f983fe10443c780fd069502a62da80a9113d037633c8ef4815302a41b2863b0c3a0f0c2da80dd1c2203e477b909b05b21a8433c913281f318ec3f2821f03ae1d042b382a5056a11fc62b856d0e9d037605487f5015211d42018b4b0a42128c06e83650b6a3bdc09c8db108ae0f3c3ff80f9226504e62da8ef7169611d42ad802909460f2441480711cd634ec21591af03fe33dc03180e51dea0e1409c827b0b6320b415c40dd81520d942da916e815316d40548edd1dca03747688519067a384403a84850b6236c206ec5b51dca02a476e84070c761ae470880dd0f2d1ae631d85b522ea3bdc41085b501523b747728db108ae42944f4897d0c5a1ffc23f86b91f56078c450c2650fa502a62da80a9113f178476840a98b6a3b9437688711c222df405447838f06366244dc58d06ea41ea44cd15f0fa5222e03180d2910b102c46f488180f22172321c2410c862af243ccfb9109a3eec7fc872c89f313c427c80331edd21de0fc8abc90eb2dbc30248738fde0dd2438c7ef10c521be16c87c081a7065c069486d822e348a26fcb1b1fe23f0426f83ee8b5716ac28b486989ba138c7ee4867822e3a4a432d09b16da0c2c176810310c70cec5b68079032e33cc1ad908e9043426c5b6830b05da040a375c4fd228d14de37581f70a6d08ce1198f768d2f0b6415e82b9063e0afc34b8fbc8303060488a882090bb0f0480e48218c76475440b88211ff21d8c39647eb9a46008c74247db8fb61faa42dce970cfa3a523fbc72f0fed16d65b685b5213521261e08b36907b33c40bc43b58a4a0ed241cc2950d022d0a054c485015120de08b8e84906716344138b6d21360cec38e830b0fed1a7634e8032904b045c74340f18db203c214bc0130c220a5a375c4090dd5205603a85d8845318ec11447f99ede19e47b847c98782184482344c38986129a3a7c74f0f911fde39a82d68fdb0bb410947e98c220f723eec26d03f21f723efc6791eb11f763f28a87057e40da3e4c63b0f2d1f161208c7e8f7313dc27a8ea88f6f100c23f91028b8b03cc2278592815742ac05585c48f6719f437c47a983ee45123d3c24103ee2ca40bf458f994a20221edc0810b1e0f141ed909b0676003409a81788183090406047a388160d2a3cec40914311e6e416867504891e5e3e387d51f7d1e0e1d08d2481fb03f401f45378f761f1c29b45678c36159a3b5c2bf050107ae12081ea844707dc7298409018507ae1368222818307ac0608c7e8447404c3eb82bf063e06fc806822288d719f47ae4431880644021dbc0130b05092e21886071472005c23583b704963192218c0770c0e28e480883b71faa10c2393c01f0e4d03de12080f687af07e4205870f07ae208a3abc07b050608d23a7cfeb21dd1b3e20386ce8e970b0c06647438f66211a14bc29707311cfe290852a8af318ec302881f109a210c3b78205081600fc55e87a12055060631d824108ae060214bc57901f6141c14b473b88ae0682395c2cb0e0b0b9415c46fb83b619e456d46f983b62b6a37bc4090d9d1b8e40f8feb16c91b7623d86fc8db73f0472946cf87d6260440684f120363ed427646cda3d20b5a362c3c10b9b1854823439d86e21d341ce449d8b9a127235fca8910d51ac600b8fe28d5f01ec7e7469b8ae61a663028805106220447f883e922ad1a5e0ec81bc8d271024822468b88fe0bfa2a2c48315890a1e3c284dd07a104be097854505ea015c143465f857e404a05ec74120260bd405e91f08b6b0b642da4643a386030616c80c087fb13c406643918026008c39d841907220ff2320c1f7157918be1e090148c4b07e43d58a3720321e021e5c63710a620bc2b985250a8213941e583b88c43115c5b745fd88fe1b0a2f5c4571121175e03a8aca898f003c26345c388ae27a22ddc4570d6116d615f81a28b5f115c848459783f21eda2c9c1f90f0a27a2060c2b9057a0afc060457d959e3ef22bbc4f519e914ce205854088431d0c843416395b621348a59019108613c484981bc827f14945f5412f8f2e0a1a06cc01f0c32004c20c8fd70d12022c299812f0aca108404d8163027e036482a436f837a1ed43dc8ff91f82215443d885906dd15be292840b18a22c74880456b80320e9a0b0c52502c115864088cc92201155600883a6849318842a2802d0492287c2b586d28aa70b44809453d8812165a29dc1f7163621347d58ff90a6f07841eb80388043073417890ed00420af2297d0a719c114ae0788ba50e1d1476880879b03790086106802116b6013c0f6451980f60cf20eec61d03b914568e28b4689af419c57f878e899b0bc486444c787862ac220fc5250a910fc627783f109d90ca620f83288973204c8138809108607fc5a386af0c69019e2b2856100cd0bce2f5816d16b9012e6df804b1b8901362a6804c833b0674071404d8b7a0fa402688390a5506461f4819109c9059617986230056059225bc4f50c81127636791710da9126e87a87b0891f196c327448b891a126a233c4c3099a05ba134c6150a1e40c413483dc86c3184425c889d06c2193222fc48f09391176326864906c3) (ReplayFast.packedGroup 6 0x7744a7831b12ae3afa4a7c94f085a07744adc31b0249253e363831b129a0fd44a7895d10661acc35f895b0e2125760ee8124929f3aec760863b0e62253a4a6c1dd12ba25343638ecc92bb20cc1fa895c92c310b4092495f989a36da4aec31b12ba1b1c0ee88b70249257618d894d03ba049438886c712b73b5c33f8ed492b318dc388494d86360fd44a649578c72255633d86f8929b07744a68ee912aa20cc775495583ba3afc31c81db0f5604924a8c66f1f85253e31d86bf0e223b1c33c8ec4929b077409284850c761afc3678ebc8ecf076c3b346bf8c76121435f434b86963bfc33d8efa929719ec72349499c5614ac68749479c9219fc72549459f3619ec7cf49438cf21c424a0c31f006924fe0978f968e931d2484c493d84ca15f243cc68310f124ee31d8de4927337a433c8de6926f43c47a749359aee19ec6b948c78c7218ec756482d905a3a1a45ac8c7116924ce34186811cbd22d645a8f5292631a0c33e8f5e8d7324c431b86b8926335c431c8d50925f439471d492d822e3a6a495c1171b490ede04083b6918b045c74c4773900e1dca36dcecb0c7620e477046b3916e231431c8ef289b3201c409840709b20fb20bec3990a16141c0be821c8b0710b431d86b2889b02042c140bb81761b6c2264929890a137a3c8cc9d15891b6e23f86da8177162c05d906e8db71b6c3ff446f8c3e18ba030c06120d10f563c8860f07a9062e237818a8897005c308844a924f005c1df443183ea10c2277c1171d390dd6277837509d924961208d9c90e70f1c885907b0b1a065c22f85390a6221cc8b6492388122486885837520f5247e8538bd2923b1a0433e8f8e88d71a0423547538cce1d4c2ef46998e1e354218dc61f063503f634080fc885f1f8c34c880509be10bc81244f989e200cc3dc84f91d2521e63408f7e8b9718e443c41ad8b9606b248dc1171d5916962d28590923304040078064922f0f141814915822e3a92489c1171d451ef60fe87bd0cf63e92207c681081d24466f4867f1bd5243e30a851107b92436309825b0c9917962f285ef0a8e06522b2c3f51dd1026e04d8565011523de27b8a6c8e9f172c2c8427591ee1f4a04fc07b078e3f3c19b8b31032e1a3442b81710af647fc1ad8275013d0f3e03f833716621a341e7468788121a1a35fc1db0e9e204c35f489b88121ca213fc457214902ae1e38909015609fa3cac50921651c1e00d90aa81af0f1c06b445f878e226a1bac5210f2902ae1e3858b01561c1a13fc3c70b16035e1ba84ec815702ac0c3827f01ae14c422f490b874236c2474c52513ad195634186811dfd132e33c88e88943132c209844685f7188c01582fb0a7e1282230c67d1ddd100633e86831df909a6234874d080209a2092c1250caa123c36384611d9d23f603f884891db07fc2b744618c72118232ac4b902490f561ea8aa2897317d425c83db1ce20f6c08b8ef8897317d431c86c70971152e85b8e6e89730ea4768441d84ee152a1b0c46901062dac32a8360856311a4308801301f60ac41f24125824a3b8c2fa8e67022e3b9202bc53f05ea015a092c125083a123e4828eec883b107476d84070e5223b433f846190663bca20ec8ed1d82107456d88e91a72118421a8e0e88c3076c3638ece883b23b433c8eef073a40c469c8521081612e46284125824a2dc420e4125883a049423086051ffa101c0408a1887ab44c423891531782094c1ea848e824b23f4092490980fa3f3a092c46112121f24092490991d2045c6f9814d1a3d23f623088fc920f102c0ff80c307d523f656d87930b03076c1d4446187b623f220ec9070bea3b0a134c26915c90a6620387288343181440f8805034106de0db80f30b02118414c841d21651d863b08fad02fd241e04085f5120e3b74203868707b617d477c83c50cf619fc77a8c231ded241e1ed85f51df2241c3c98ed1121234ec0a686f91c2124262fa87931da20f6c77c89071922099413682c71c21241e33d867f1dea1b1477b4905822e39a2481c40b13111f2e80982f5004a065c8f487ca91ff207c43748fd8d0623ee08b8e7091ef447422348f38a420bd43c648f181022122476c3f51de123a62e08b1a91bb2dc47614479802e01cc23c919681db03b422340a5832e029246dc45718b9236608b8e7891af115c1dc48d58482089a469cf510c723e722d4c0710b4a16a48bc48b391663ad2468c67f1ef9233e55e88cb8a7633fa1a5c67f06950c7631c831c919319fc6b8440d881a2d1a463c63b0c723e7a462c8b71d9d1ace3598f509183083c81046498c9a192412e8ff2915f19fc45748bf966a39e245ec61d0c5d22be33c8f9c82eb05d415e488f83ea28da344c8af1cbe19ec72d420783a6081c0ea409b8786008c20c8689111e0034265809b224d22ee7bd867b1efd22b633c88ac917318ec31b8f42915f19e445748b78c7618dc76b48b58c6e3d82459c67b1d7122c64588f5f0cf23d82458c67f0cf63d72457c67f1cb922b633f8eb687fb0e6415f83fc91570c7c11448a991463ccc33f8f34914719ec33c8f36913f46ac15f802690eb08142088162905b18dc74747f588ae21d23e7cb2103ea19bc890478f8c7618dc786450d88fe143235cc63b1aa9195e1578b2087971a041e542b18a0e0ac2069c02501a512de33e84b686c311a41b045b3892e195a24dc2c32249))) (q (q (ReplayFast.packedGroup 6 0x25c403c802501ae065c67985850af6037c18f8531044e0874057823b035125c64b885c11c7d25be342896e931b19ec33c8df093130b34531498784ae327a4c2c0cd1b1d260e22b863712ff140433d889092f719ec4ac497989e208624bbcc130022252c309802705922306109825b118125d630d8fe492e7115c206496999c21ffc0ff8b089117222c6804099a0f61634885916922d602624b2cfe912ca03a2425c37912a104ee1e386df0275059e19381670426042c42542ef85de24ea09dc01512d2426c884813b22151fe635f87f90df125c66ac86bf1a2125be33c88ba92db01c400a83c71f9d25ae4b58b491c6d25a6309896892d738dc3448a6d1a2525a600a83a703ae009c7f4896584be327c86a494b8666252a0d8c0150361258e6bd867f1af1256e33c867b1af9255e34486bf0ac9254610982551181253e30d82ef0e8e2d624a6c6790cf63e4a4a5c2ed05792516176893b86620af2498c0110bb907660fa81d9227a408248cd0ab1a1123fe8558e00904b29fc6ff47fda05237ea329d0471d55119e29f80de88933aa42c18e008853127c224439b88d21ff41cd83e50852119c39b45a3904a3d3a2b1c0030d95145e13282c6824743cc39780330b56048c8da81c721c6158c28b85a30ca6471a153c469054d0efe00c83be917342ac72c488b9b3646146ee46cb832e00a41e184750946222a2d5c2630b5518ae1a68e8482631e64280813088c718e449d44498102118c22445c79d6e3aa422b85c688c7118c13a4353842600040018199107a0d4c88b45e79296392a2e4cf4d0cf63d22262c8b90c563cea24ec26511fd08e603f82770471091e2f385c9093901ee03d86c301fe131436542398472091c11a46b5869a3d1a2fec79d0f8d12de13285fc809b03a47f482bf03ea15cc31c817b072a40a430284b71fb220c44089157146e1ad4026490f88ae101c3168a891fdd24264028feb01b7115c83f80da920b0f0c2fb48fb8c2629fa469cf4f14fe3932459c457008522be12a81d08383186c0e048ad851221460cf80e08f7b0994144827b200a084c0fa8b988363186423d825f1fd2309c32681b104351ece6f0867b1bb91e267c6867b1f111a8635086830cfa3e722c7c0ef0b1e1e820c1c07f10a20cdc13282370476060a3b3c6830cfa3e4239dc9311eb619ec7ab46fb9bce19ec6f546db84ca1f02350cf990cf63e5234dc12f099d1a3e72a867b1cb117ee53f8e448b8f15cc5af418b805a187420a818b199e171a2fbc02920ed0d2630d81ff081631441a486348b5319ec3418ef48b130f0485543498a4242d2123c2470691160e30c9028818f18dc063458187821fca2b2c8af1289152645688b2894317dc25044798be211e2294c58311a5133e26787bc8a1b007448c44b3878a24221dac00f0b510b0618d8ec2832312cc0c841c98bf60722118c0bd04620ed44198e10846302f4160850d017a385c11883b51c22077470683c71846385433f86390532382a286c231017a0ed47088df30a1e0f1c0ee8e0d1846183c18d8e07073a13ac4938d0b042e14848c881ff068a303c08c811d142108c605e823105831b1c7044231817a0c6c1da8e1112ba02f41da8e1103ba383470b86391c2619ec1608b1b1f821e644218fd91c1616240d084070e7614842278d8109d608c43ac873712a23852160c0bd1c2637cc1da8e1103ba383430887591c2a18e433d831b1c0e2f6c3cc8b1b108a17040ca8d0b0e461c94009839909e2033415f82c105760ae418f82d91f7a152433882670a4644d42408528876b02f455040cf8ae618e43418adb10a60e543b188930a19031e341869a817b033c06380bd052b1b1c76841958db21a44090868e817b031c06780bd1dca0d34776831b1d8606540548ef8832b031c06780bd1dca0d34776863b06363b0c09787671ded033e18d8b71017a04e430e83c30606033a0c6c6150721033e0c685e1019d063605e818d1dce033c1ed8ee31d9a18ec3d9418d819e0f6c48280cf0bc2063431d83a8831b063409780fc831b033c08b909b05b21a8473140cf8d8e033c47d84010c6e160456d40cf920a0d3409c80bd818e0c6c05e82951d861b0476183e71df2049431b80cf1dba1b1c7688797103e101c3d040cf9df218dc24286150d8e3b441368797103e1e247f5886b0f42033c5b290eb0a42100c0c680010026113c4878194852b253c14a83b50bc2045c73788390c76398a1dac94f22ea0a5608b87e71ce102f6063831b0aca1bec14a856507b6253c4a680bd0db6255c31d8ed3076a3b524abc0fd12ad02f630d80bc92af121441c8bc51dc1253e1f3895a852b1594063831b052a1bee76186c187b602a47764295929a0c6c2b283db0df61f2407e89290c763b4c76a8525052a203c36c887f16fa1b024a6c5e10ac91bee1f381248acb0f9c063831b0d8e15944b086b308022b6c81387630df63b047df8ece8df72b6c3b19027090a0e547648fbf1dad15967618ef51df23b4433d86390ac91aee2428ff08acb1be476840c7863625344a785650a1e41ec0ee8ebf1dd61d341b8850f12c60e7427584ed1dc6249c69b86371b5a03bc3638ecd04da1f943cb82cf0f1233a4063818d0a6205c435d8a2a8acb07744a7895706363afc77383cf1d9a15940ee83db1dc618ec37d4963885a25724abc94f03ba3bac77383cf1d9a) (ReplayFast.packedGroup 6 0x452c1708521099e1a3c0cb81aa851b3a7c6cf8e9508a609fa121c06704863dd47c48de7080e115c85282e10c5a133c479868e8487184c33d80670f3240a47ec818b1c762624679831f066240bc0d0823b1811062e4bf827908ae376a061c0670116125428d842501a6030c7598f8d1ef237ac6bb840b0a0207fc2c788ef1171030e033808b092a034c33d80c31d3e367c13f8e948187184c033808b092a030c069cf751f12379c6b9845713d2429420687ff099e0b647e088550691030e033867b013607fc51b82d913120ae415e82c90662096c109865703a1026e6ad81a91a05022e00c83a70136022c7438067022e3d3a045c61901a60a34045806701361cec00c86190782045c747882d1a4615cc0ff83b91fe22b6c22790ab0ef2409c1f08df70806030a069c08b0136090c41b408b8136090c30c80671e8e022c1468d528117026c03382431e8e223404d806704863d1c8d0873b003218641e08dcd03fe2b6c2fb87791c5e03bc0c5803f0bde022a04dc019074e034c04d83010782006403386a10c32045c4638a7f0bee37f2180c0d30136090c27740d38136090c00c86190782019c180900b01b2034c7e881171d4a37ec341902881a7019c1e080192016036431d8619022e3a94341857307723fc4814844f08fe03ec6fd80d307c10c0604d824300ce0c0409784cf003218641e0811706fa40a42fb8e0486fb15cc180811700ce04bc26780190c7618641e08391082a07fc8558e010eea08ec0c5847706f9105600c8067025e133c08b8391005a18641e085f7205218ec70181ff0d6e1edc7f84391803218641e0902912310c0608b8ea50d06006430c83c121561ff2146c61d0721026e00c83a70486019c23984950136090c0338495096e11cc00c8619078213a40978067092a00641e085f7005a006430c8a7f1caa395c0ff86b7080610548818301051913a685585fa896f11cc00c86190782019c53f90ab1a2d12068238eb08137006430c8067110217ec20c809b1fad11ce03384cf025e1e22229ceb30cf63aba1f8c3f12025090e3b4824287e30b34164894f12a1099e3f78d16848700641d380670486168c12180190782099c1f88e8f21561f9c6fb43f1822e099e03382430e76006430c91a1078224dc8558e2e848700641e083f113ba019c1f8826708a61a8423988c7048511ce03383f104ce045c229c6a10032186424a888111a5099e1f8801900ce0f0430c8267068a160c31d8881022e38142b990471fee380c4e8854084cf006430c83c100ce0d142c1826713ba37fa133c0190782277400c8067078218641a285830c7639646c58bfb17ee39548238fb91cae214c4268fbb10b221fc42181950e461c94239823b044e089437f86f504ce3fdc7f886bd0ce2114c241911288e718645b387cf20410fc6239806707e21a8400c83c10902231c85582428903045c239c3f100ce35b40338f95092a18641e0904709963e5a1f8c0190c760f0416d83f1022e23fc30c863b05b60fc408b83c1208e11cc68488ed1c0511ce00c858887e3019c1e0861900320d1431d82db1636162468b90470b82395a045c40301150d1682384ce85b7006430c81748487006430c8a7f21f508f608b8e0482eb1b8c3cb413b985a311c1f241159b16045c6bf40678276262406d86c700cd036e19d907b0b1a442c616817480cf17d408a8067027607748dc80db1e723d146e58457047a43242aa82d9081a353a11ec1dd022a019c8dc80db1e723d1409d8dcb08ae3a147a6897f1e91036e12180db0c2626240088027059225140d0c6131181036e09d81dd03420fd406d8ddd1f223e0c6b38f8f08ae19fc48f40db87ea07744a68605100a3fac06d8e9d1ac6140453640db83ba036c44541a183ba3d8c7b58d571ece19ec4aa8e3700f2035c0cb856d0297324425b8ff08283009467981971455045630c8019131204ec1cc8c2d0a16050408a406780ce186400c898902760e64616850b0296050607d81410889052e03381158032262409d8619073230b401389d30c32006401382c90732142c0a0844508e60df408a825a8283006430c802705920e64283850b09ce14e40ba821d066211cc12d837c822b0454176814080cf17d44c4813b00ce052c1fa81a1054a1e7c1d3800309d20b4411e82ba834314a479f8f511b9e22c422b81a08297052c121c13b05a20aec19882a5131208f61e3872b0c2e084c12d867523e62434150847d00a617a42ed866a8297019c29483f5078e3f940a5813b053215944ab80b301ae15b42038fee816702cc6f7414b827626241e38cc319823a5c6ea8f6f1ef61afc71e87f91aba07fc20580d7215600940cb8cf30ada15ec6748ff31612037c18f87d11032148427d822708762d7c1a288230b3a08f412184830902052c16d40d185921c12033c5f50c261a141e390471fca019c45880d1053220b445a850104f20ebc40186b910b2004444f41a988ae25fa068c4c51e823cec58d87110b8238a43fc8d4c80cf184c1e390470d0a04ec0d483f10532231c45a850102ba0ebc29086b909d6459c00f801122d2019c24480d10ace17e489343f18d0a180c2a48565131a140422b86f307e106a61e38613208e1a14262896f03511fe600889f6835304ec1e38613208e26243fc81a90022009c1648971930e251410941a99f723eec58d83c7208e)) (q (ReplayFast.packedGroup 6 0x52c7c6818b1f45052e033804d014a020406381b30c72052c0e283011f110716033804d014a02040d9814b0c721fc20a5c3c50cf644cc1a240c79d66114c6958e9f0c721a1a045c067014a01341e2808b1f1a3e8c6bb8ce10ffe3f043b88fab120e22e2045c067085a06cc31c80c7011619ec89940c78c72019c0a580c7035318e404087f081170c046b9808b1f11052e0c784ce828f00442ee804c814b0134498804d069a019c0528f79009a04b604082a6818f0f1427440a58c72019c0268081054e0b8c121409b833220f2045cb1b10aa2b6c81386050eee207c20581ff19221704628829d168e1e8c1f58635008200fc13584bd0b7a0c2424382df0eda20aa026c067009a168c04d804d01160e9c864801500220b640528d9712e6348a052c117011646c402680670116026c6e68457074e004486481d91aa5022e04d804d011602940968e8b1d1e22340638e84825b045c04540a58116026c02681171d163a3c41683f10259022e0268067011610fc39d809b23423d6c7ab80a51b9a43844468f46814b019c0d48e888137019c026808b07b1013602682d10136052c46383a721920aec001801500220b6418f814723e607d40e280a51bf9052e02691b1009a026c08b82d100ce12541d380030022432415d82d9063e051c8f981f5038a0294726409b809a022c04d814b03b6051c8f990c905b20e9c0088015049236944b98d30849318ec86482d905a20aec18f81f5038a0e9c34185730492115c8ea8817103a3f64449870d0e4225e41e94249802200540018d7f014b334c05241db829646c40338d9f08ae0e9c00890c91a56076616c840c829746c431d82d1074e000c00890c905760ddc395898904b6084c8f982a10fca02946fc409b822e01348d8809b009a0e9c39590c905a20aec1bb831f05b20044001863b00ce2624109814723e607d415081c5014a362c4b98d16828f432416882bb06ee1cac12d409b822e01348d8809b0c760134168808b00ce051c3f28e3a828f01342b183a68137022c0338f65009a019c1d380111ab60b4431d87e51c76432416c840b03fe2d1c41187c70a421ddc0a383f6809b01340ec80151fc6019c04d86a10492231c37c8dfc8137076400a804d0136052c7f1811703b63adc70086830c76005447d41db822e00547f1867d0c762b6c01681db1c0900b633e863b0c0a20c427a8573072a455c23f85212296100c01683fa83b301341e1809b00ce105435081d90f72092475488c7025e3aac8a58411019a34a415f80110fca42ac6fe41d9882a076404d4415809a026c31d814b022e0fc46d08eb70b8e1a0c7f343f18cfa13d4429914b11b620bc2018da50ae60e5401690cb22ad052e026809b0116019c17181170c760f0c309814b002242ac53f8df882973a6c692863b19220e54132826d08fe1f4c6fc404d8136022c033814b009a1a841f8808b0136052c026886683b3022c433404d802a105408b81d91d423a9433e8613009907660eb84731d6e184c7f480e9059a0b244c3821b04261f9c0ec8e0088e718ec00a867d018e24a421786051c0a3ae440f861301d20b243de82f50f81105631d801500ce0b8c08b8e911d360e543f3847f1bf23f443e9860904ca1ef4172857c83b301c4080801d1159052e04d808b00ce052c35081d907e31ee41248e9d118e4382124c11701350766045809b10ce052e31d814b022e07646d08eb70d06236a0ecc67d025a236c6d2412d89ea15cc09680c71b35052e03382e3022e3a4474d86130ae618ec7dc8adb0fce0e547dd90271bf211fc03c87d3032e09940a5900503c60764692409b81362234124428d8046206a124c09b00ce1254045828d1f2a019c7ba8de708ae06cc89982490022008c1f88a7f0fea1fe472a43f180ce0f0c1a242499eea35cc206891f05b20924267428d8116019c04d8495051a3db435080671d4e1404536914b1ada100c008861308ea234a146c08b00ce026c24a828c86fb411c6f4428d80ce0f0c146837d1b3e114c22b891f1a5600442fb861310490df6033850106fa004434d80672296224420188b308ae29fc23a8d8a86fb140434d889108ae29b4681428d8786019c1718adb0c26409c1468d5b002229fc2fb8e3a851b0a7471d81ab80f21b2a04dc067092a022c04d81ab00ce12541468e9f1d2a114c58d88550c0a207c56d90270ef200540428067080e2f1407c87a108fe34ac6ff8071003a3fd488c87bd06930b245ea428d80ce12541468f8900ce3dd4033840706920df48528bc52296113c242919f0e290df60d984cf22660fc21a4c1d7036644cc4b2428d80ce12541468501002a019c28d834906fa3e34203914b1302133c24288b90c120fc21bec0150cf625fc3cc844f1fb209e4309825f0dfa17ea1a4c501084a0c0433d89350c8a135c477826d11710c06280864522950a3603382e3002a125412186131fd203a453f8211059a38ec4a887bd00e2040400e88508487181440f8adb204e3d940eb8d5b19222d1c132886f2085026e03384950116026c0d5cf6d1f021a847ca8ea701a7140487040c3859a009a04dc08b00ce125414680c30022034c04d8f8d1ef2062e6bb840b12d1026e0eb867b013607fc64887990c0a28dc1328fd9103e0b640c58f650f82410a061c0670116125414680c304863e347bc8fa31bd61404203845702ba) (q (ReplayFast.packedGroup 6 0x28dc24e9004848700140eb841b119d08be45d896f11a101461e3822f074200147708edf0cf23b6c2fc80d70ada16142bd8ff108fe111c0848051043a14c41fb422f800a3b8476f8ed9099634d2059c98d0165071e3f781c6841f256c4b141c7910201e401280d7032e06b42bd80df09ce14c410e84a100c61fa20e1c88100f2009406b8197035a15ec06f84e70a62087405784930942018c56c86c307ba11b4303866480af015c3ac41c1885a00140d0c1d7024905366ab814d0a7506760fc91c3077a2f7a0c9caed0a7e065c0c9414d9ece19ec7b54147802a048c30b82552326254209dc4e31fdd03ae01484a301d503a630b872f01d23fa409d82d505a6083c4a8874504e21c6209dc6170e5e03a47f4825f0c960b4c33a821a826b01cc080801d094a067204dc271013501ee0cb807a82470844861411f823e018600a8fe904be11ec0308ac6823f097c36e81b0823b00947e4410380e2422201bc56d06e9001601b86131702001419c84ad049e336415e905b061a09da033c1230719001600283db006d01661098675121900160028977006d001601b80050c260d9402c811d00ce0c2202cc11d00b23fa40fa80e9057e097c00a80370c26075c86a86750542193422781030b42426c19d807305b207843e38feb023e13e408b8e931a523aa41178eaa823f18ec21b8b5f08fe15b433481790c1604d40064103806e097c3098fe903ae03a486a86750c9a113c15085a1074a07d4164836500ce426c16c81e102061f1c4028feb028e18ec21b86470bfd016608e8037000a047c09d86131826000c84d8b6d06760b6417281c703860d4c33a91f50c9a1ccc607844f00b205dc159856d04ca078c3e38feb16be053209dc067006e184c1b28c130006426c5b6833b05b20b940e381c306a619d48fa864d0e66303c227805902ee0acc2b6826503c61f1c7f58b5f028d047e08f8037000a047409d814d89f2045c16f8e92827700dc002814d21360b641a286130c7604ea0a6c11703b5047e0338037000a184c1b2909b05b2047c0a3c2db1f01047e01b909b05b20d14002861306ca047431d811f0277252c12d8242823f019c3098037046624e422b894b04b607440fa81e10f8e201432340058c26411c30d8741000a12641a2825b038207446698752823b00dc309806700320474234814b068a2d84399849704b60f7a08ec11f023a0d0c01b861300ce0d940c58f591eae3d1c6a9840b16fa0d7a08ec11d023f047c01b411d8c260d9408e813b0c7613bc09d863b0c06075c01b81b103420f04309811d0032045c0a3844911da194a09dc0370686184c08e836521360b6409d8117029a349a0d0c33b182633ca09dc03706860064309811d06ca426c16c811703b604ec438841f0891051e1c88d288277045c0a68d2e823b00dc08e811f8c260d241b28019182606841998745092e0af438c837f16c203ec4408587094e0ca4335863f07c1047603381d7036200dc309836506860064609813b068a1b9410382bf009a051c7c08f891d3e3e2c31d80cd0db2047408f89a2868b0b244b382b8828f00dc033834321360b640a382db9f2e3e541b18d6c828f00dc033863b05b621c40a38d1686870f044ba4309887e062c7ac8f571aa60ebc79e4301802a22ba16fcd291d520ebc755418b822e062c691429d92962542135c12f1bb509263ef8f568487223c0e841db8d020ffa0ecc11703173a2c74288ed1d1905360ff8b47146e1f1c48e84e10c01051e72b84cb1ca900de01b80c7849e029619b8c68809b274c0ad87af07c900de0528555014a00dc0268067018e051c35a90c905b20d3431581d91a9d051e06380a5006e051c86482d105b2404c20381171a463a342928abe828f031c052803700ce01346a9840903fe0e9c864800305b228645f740c7806e02942b5806707b102960268067006e031c052801101ea051c3158613031e3a34292844d087e057474140a5818e013401b80a5028e3a2c3158d230a7a062c74640a5806e02941b980c6828f045c063c04d00ce00dc7ab80c7087e3cf4309818f12623d641d78d52818f013400c80a5029a1132052c04d0c3200641a6839a811719f43418eb6806f0134268804d069a051c06382d10116013405281db1d363a941d390c900220b64698840920263ae4292803704da10a470241db814a051c06382d1011601343418639074e000c00887e5085237ec3f88df883b313dc28a41478ad6031e0a380c6838b19f472e40c7809a0d34045804d018e006405281c51d6e3a6c6988ea50a7a062c75c41c581160294063804d0316006431c8683038a3a4469383f914d9071600c86390d06000c3f88e991d2e23b4692418b8c26063a063c08b009a0f14063818b014a3adc74d8d311d4a14f44ba8eb88317013430c839a82970f8483183e4818f184c052804d031e022c06384b30c721a0c53f896b1c0623a46fc40c787360132052c11701170134045839f068601341a6808b0aaa0294033808b009a35dc0338f8d074e4324001801905b2031c7bc40a5814a0d3402640a58116155403380a5009a18e404582d10c2e0e9c00190c90fca0b6431c818f02961fc46b28e4501e6113c48f414b8cfe35d47c580c78bfa2d1a052c639011601342aa806705a20e9c00c87e5085238ea045c04d069a01344988067014a013404080c70116) (ReplayFast.packedGroup 6 0x55407f800504622c6c7d5810705b2078c13287d308fe2f12083c605103e24f43e0401b8212006a07fc00501fe041c0da40ff8c1e00141188759121e097c0e340fd800a0314133848f018a03f41338005056603fc1e484430bd60b4a07fc0050792110c16a80ff04610b568a5840909690b4e6d98db5085e36c2159c005048608c207ec267000a05540db40dd81fa037477b427b9b6219f46d9426785320014419823104860d2a0aac00510ca08c2083c005046201e4173901305ea1f5c3e58155059e0cc40838212836b19548c6418f88c23bb2065c26d18fe06d480240c580a203140658267031d09c643c8f770cfe3de2133c0050fba08c20c7ce37000a08c42da8e41031e38ec34188770c0a361440f913108fe0fac3938d14831f063c00282310b6a390433f83f51c7d032e0628051019617d437c83c5000a08c43f282bf0f161844144867f0d0609c2065c5f50196063e00285970461052e7fc811583f21e0402340cb800a08c42da823d000a08c42da86830cfe1a3c72b8615031d031602880a1018a032c4338f6c819738e4002823101960fd47b840cb8b6a3dcc33f87a4818b001411887dd125e38dc1e38005046216d472080c51b0a0fd471f867f0af21b7c68840c5800a08c42da8e4107ea0b5471f40a180a2028406280050462229c0658005046216d408a8e9f1d4a1a0c3d24115802e0f040028231022e01cc36f8d6508f207dc3ba876104760c7c308847b07ca052c34f8b02819716d40658e9f1d4a366c34187c481971f9408b82bf0196376a062c1150df2001411885b50fca0afc062892702eb05d47c883f5129905d633f867b07ea3e3a062c26d050216d406282411a020e743d94115822a05d46c389271c8e001489c823082eb001411885b50b96392a08ac005046216d42f38393128d028602880a102ea045437c8005046216d411e411582ea1be408a419d98fe1f9c492411582ea04540ce83c1000a08c429d86df1a11067608a800504620f0429d811704cd045600282310b9604520bac005046216d40ce8289002e08f413d81171f3218440ba427b9d66022c13d8eac8513001411885b5047a1f9415f80c5048224ac6f5423d847a396213dc61502e9099e36f8266833b001411887dd033909c6062824106f90676341867b0cfe0f0472a85cd1cad0286050819d002e18441cc8927158e100c302881f07da1484308832d08f6184400282310b6a1cdc3398444833b02840ce86f9000a08c42da88771b21067605086f90142001411886110a76172c67c8d7f073a004c6c68399058613c41fa89848143001411885b50142249c09386bf03230fd42b2412787ea1a22050c127000a08c43ee8005046216d40508d90824f18441e0867f000a08c482387dd000a08c46c780a184820672028c05104e20acc0c8827b1eca16d47b58683093e03cc25982c704ca3ecc22380a1024e374213dc1911eca3d8c13d8f690b6a3dac2b986830f563fc4813847f11422a1a13dc1911eca186c16985b51ed61a0c43b8dd08323064413d849f01e60a2425980a1088d0a262da828910f20b1c214826500623ee47dd8127078a045c3c142899eee16d47bc867f078a0b1c13282891ba60e846388d5a851309047d8427b8322404c17a87d7004a0b1c1a884f306f209ec187821283230a244338289061206441a985b510f203fc1a1415582aa0af21a1c5b510f20d0c59c847f0fa6099459c84830a4a15cc56d8605077215043b1883109ca13545e18bbf0bc50d0e2da887910ee375a0c8c28906120d0c0c883538b6a24b20c8c573010a0e541dc84830b6a21e430288310a76357c5c98b97032215021a1c5b510f20d0c6ec86411ac10d0e2da88790b96232a194c3b5026a1642184c2890c360c24169d01305ea1f5c012835109e60c54169807106850c262da901305ea1f5c15f831f06122c6c7de8fc10db50c2634180351bb10a267b682890b6a3de41948f770cfe0d4c07fc0ff057a0b6419c40ff8202003c03880ff02aa0b94184826106aa040a0aacce502a90d4e2da8f791eee19fc2bc8d5a865301c480982f50fae0d4419483438202055219ccb1b146e3f047d581f503c647241328403112d0cce16c8b3e8653356c29d8d5b03ee16d41718c231ab600140eb8425042e2212144c5b51ef20a247bb867f10ee374a144cdd3048216d47bc90130fae0afc18f875f0b95055607f802509e6055418440ff85120dec07f4309842609ec61042d382b62b8429a86d28567001413880511dba00147fe427180a209c415987ef0eba0b4a0a0c15b02810b7e2da82db822e103a169c88105a50b5633f887685a70f042da81ad804a065c0d642b38fde09c402881c107822204012819710e206b62f287f3035a1642138c6c5000a090e80987d7004a065c1a886cc836f16a42008ef880a301441fa81b70486097e01283c7074201c4152819701be14e4298821d020a02ba121c005078e1c1c084c079054a035c0cb85850f2a007600e821d021202ba117cde10cfe377a0dbc0bf036d071e6da867f1b6d06de49381c2829b3ba433f8eea80a30fd41e3805107b6053411781b7038e0e8412f41c78d520f6c1178243036f001421681d712b905360db805187ea071c1e3814d074201442da822f04bf2b6c80c88771baa3f2c6cc414d80a216d411785b5029a00140eb841b0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c81386050eee077403984c701f2345a011c1dd007202cc011861d0f4a07746c587f51c9900e656d9019000a00e47e280cb0b4d023e07f808f018100a607f8071018200a407280ce821b045c69840e587860e840b38605100a0f0c30e84750806204408b853b0311033e060802901fe01c4414808f08ea100c302880503ba14ec6958b3502e9023e2da81dd025e0b142674029818203fc03880290b2e16d4047402981fe01c40148adb0ec6406439680c100860d92014c0c10646030401480ff0b6a07741f3810d032218743108f990cfe24fa047c4dd0d061a04047819104b220141e980cf089e331a067c12f1f3d023e0ee812f034101c607f80c1011e063c09c80cf01ca01c408b8df918f23492038c0cf01ca01c408b8d25032e07dc802826501d5033e09d86b102ce045c067800503ae0e3a067cadb2032045c2da9005037609b4110834d1c0a37f430e80ce831f023c07f80c1031e21dc45e81171b31063e45e80e58b6a0774072418d860636320c4c3031a59059e09782de811f030404780fe8277106456340e5825e09c2047c0e5011e04e601183c31035039630e85b503ba0f0c0eb80e5117a356c82181f7027103960ee808f078611d45a5855b094618742da81f90d6246bc0728265027304ec802408f827206ac30e85b503ba0f9c0fc816701ee21dc71d818d011d059e2da816682eb18740ee83c3060635ca09cc1ab03ba0f9c09c41679b1609b408690048273059c0ba813910ed05d66c581390f49059e68180f71a2d04ee18182e2827307dc2da8643021b09ac0d040ff81820d3400bc0ff000a08c406083c30c3a11d42018017021a0c0c1e48a65229504361e48005046218741e18139021a0e84181823108ea2d2c2ad81dd036e03741d8842a827318740ee83c30606063a086c61d07860c0c002823108ea100c0ee813b04f5005e06080ff021a001411883c30bee005c7fe410d800a06ac11840ff8182077400282310786187423a840301fe043476e8605100a39ac59a83031de904360608005046211d4201861d03ba0f0c20c8d3b03fe0c0c77a86b70c22411c77b40ff800a18740ee8eed07860c0c00281dd015206da07ec1011841030606085970116001407e8ee5000a04e207ec005011608c406080c5015600147718005078e08c4302884d16361ddc48488431f5636b41d080f91a6d030604580c101fa16d407f8107922a3e3207fc5b501fe19fc3418f8b20261f5c15f831f0ebe00d411d8ddb020e1f74722410780e61f5c19882f50e561e343e581970a8614d40078167021a2a7207fc7670f1103f60028ee50d061a0433e8eeb1dd23b9c17a90130e82186c34e86d08183022c06280fd0b6a0f1c07f80c1020e0fd44a3826d0fca0afc14086df02e9041e35483c7074216d41fa817503ee041c012872b00e20f1c1d082a5032e037c2988539043a056c08284f318420b6413281e10e021f0c15f8fbb11560aea0bacd6b0cfe35a2060c5b502ea0fd44a380c1045d05d605585b507ea08bc0c081079f0e19fc7c240ff8b6a05d207ec08b000a20cc1fa814c8167345c3e28d02811703f40458596811f1a3c34181c48117031407e80b3011e1bc4083808b07b60f1407f87bb0f2e062434189330dbe404c8e68d1c83130f6c1e28e590cfe308c72b40ff80ee1e741ed81890e4e045c07f41898e4e1f7468b4107818a02cc2e280fc81ff34ac3418d3081170f6c045810707b6133c08b868f0e4e404c136876b01fd041e1ed808b07b60f141d080ff03ee1a4c3df81e105b20ae415f86a5089e03ca047c0c501fa02cc08386f103120a2433f8683048206443bf808f100a207c20385930fba31b41f583d108b2116c6ff8bfb0dd5062637882890d061f746c54107820e06243dd885f032206720d0c2db122106760fc87850086083a0c8c7d50f761cb20c4c07d03c9041e08383db0bea133c04581170d1e07ac37d4107800a0f6c2fa810681fb0014059842d034102ce05980fd0322078c29d86f90312071c08b8dfd067234a20c4cfb91f76134c2da81171d5a36740ce824111aa08946fe831f04ca01e40cb8cf302e2215c3e981890e9d078e2da86831235064605980c501fa0644378884d0b6a3e6475385cb1bc61a4c6b686f91c9a071c19c4191816603f406281e30b6a099c89781911846404c3eb82bf063e1d7c11d83c9080e07e42c987dd0486113c37e8e4c84cf14dc1e385b507ea1b7c13341e38b6a1bc489781e31bc5099e4648d6e832316d40c886a084b3115c43440b381fa02cc2cb41c7909a3fe434b40b3818a03f40e3840703f20a1c0fc8407016616d4378860f079200140eb8eb30cfe3ac424085930fba0b9c22784571bfe367c12183290dfa08ec12c821511c61c2c5ef4243800a075c10b842511bd071e06280fd0de2071c2da87dd0b26101c0fc845108aa1e148be83d1022e048472c8bfb17ee400433f87b51f8231b42a283ea841f101c0fc90010c6a0f4415f918883c7404c3eb82bf1281071e20381f90f0a0f44090900103461ed416c8fc118da14843c640b38166165c2da808b038e045c3ee868e8117022c22941c7800a16d4083c243099d03fe49a86830cfa35ea059c29903021afc1e385b507ea152434480b30742083c0fb84090dee411423f87bf113103f6062800501fa03fc734800503ae257408b8eec81ff) (ReplayFast.packedGroup 6 0xd4c30e805b00ea1b1c002823100fa3b2c31d80508123016c03a86c7031a0dca03ec07500b600140c78eda80eb01d430d805b00fa16d4301861d01821b1c8c5407580fa016c0fc85b50c3618740ce80cb0c0e01d407880912342058c43b84071e8d024603a85b50242059c089809082cf3e3431b8f808123218440381f9080e170c1e886351f2e13c457e87b50121048656d807f0bb103c6363861b0c3a032c02d819d00fa01d42da80a901e2063412080f70e12145c72c40f1880e07e47ac80f1200216fc3da40f1993a27d434282bf01e21f1c0b340f1880e207c4028c6d080a0fac4f483d10b7a12ac22d8121084502a62da81751f1901d62da80a91f163e346ed818d1e8e01d42ec87ab07aa3e02054c1f90b6a181c2038163015237ac0c686371b9a03c46f140a9880e07e4054807714321eec898868b037502a620381f90b6a468403a91bb0bb213c4409880710c2153c31a80911f2e2bf43da407d833a016c002861b0c1608c405481a1036a01f448541a1800a1b0203ec05b000a0674118861d1dca3be40d0813b00fa1fc431c8ed083433bb48d1827e8153186c0ce805b000a3bdc118861d1dca34ec2e087ff0c8e113c0798eed015206d48d18b1a833b067402d80050c3a186c30f81a103461b1c76a41a3800a008c31d81248343067402d861b0342045c74685b5031a3ae20d0c05b034201fc2ec84d88343067430e861b1225067630e805b033a1b1c0d081a3029e00a42da91b90353045c31541a3834216d40608639122906860028ecd0182001431d86391dc60f6c775419d80b60014065861d0c3e14940ce84070fc242ec40484f11ff2210c04881a1024a00cc45b4091a00207e415f86350dae02420d0c7e110123f64203805b000a187430f82310eae068412981250796257a0d0c0050a3208c20cec5250d02275a0c7c05b0313001430e861f12c105d60c686b4829f001476685b51e99019e30d861f0d8e3c2a02dc05b022e187c73a805b022e187430f8e7700b6045c30d861f1cfe101c033805b022e032c30f85250a8242ec31c84f100663a02033c05b022e187c3638e7280b7032c30f8f1300ce3c1c02d8f2501060eec0a5c325065e1cac20e405b8c3e186c797861d1e3a052c798805b1b82115c4be84850a3238820a5c67f0c6e2f14852848508ae38848a08dc080cf187c30e8f1d1e26101c63b8c730c363cbc06586850c16181c0a58f250c76019c6e0814f1e6219fc3d58841178a42948a590190a46149c242845519aa388441a811d0742140c1608121069d053e30f86070196187478e861b1e5e3c4c0a580671b82252c3958b6d04c21e6a033cf250c763c4c2038085189a115c3ff88050c5a429442a87550d5a3cc431a819103ea019c160414b8c3e187478e861b1e5e052c1ed8f30829719fc0d4413b85060b1a078c407010646fa065c61d0c36187c30580cb01fe03c409d814f000a05d400284f5029613d42da81891d463a941d7818d1a4e175c742418983f205ee27a8786829f00147508eb51d5e39b420385250fc216d42a0815d10263adc31c881521b904ee002861d0c3604ec08b8f891f423bd42da8fa3031a3d5c03a85d90f5642647ca413b8a02001430e861b0c1604ec11881171dee0ebc1d08d3a8277045c0c440f18c3e186c30e80cb01fe001430580f11eca3b747bb8e951eea16d40fc8f79108e06343da8f3d0b82175c6ad40f18c3a053c30d861f0c3a032c07f88c50c16001429281171cca3a5c2da80f11a4a0e8439385d71bf23a0c26287dc81ff47ac07280ff1e3a3cbc73d8f2d080e09e43ff880310aa21648808c3103ea0b0c7f482c081ff431408b813a8197187430d861f019600148f580dd01fe39ec73b813ba16e39fa07fc61f0196001407c86070c3e186c30e80cb01ba00148f581171e3a3cbc36c840704f21ffc401885510b218d461881f5057e073c12e825701a21fb415c40dd800a0392065c61d019603fc0fd40cb819604ec08b817b0a02187430d861f031e03747728407024a452c21680a92345063e30e861b0311063631c802283130b0c280829b21a63e2a0bdc61b022e3bd47d08de70b6a07f47d185cb0d8e3d5a09dc61d0c3604ec7508eb51d5e39b420385250fc216d42a0815d103e3adc31c863721ba1ee40418c5e8277187430d813b02eb39ac7588e9f03f21b6420386350a3a218415f902702cf0ccc15c413b8c3a186c27a813b0297152c733413b8c36076c27a861d0c3607e409d87871d4504ee0fc85b50c3a15842038d9b1d4a172c09cc6c71d0903fe065861b01fe399474a8d9910b6306c60f8e991d2e16d40fc85251d360dbc15f80290b960aec15c86371d060cbc19282e51d26020c20e40ff8dce032c30d81171ba608cc76e8f770b6a0b0c14d8f790346172c16c82bd066e10fa065c61f0196039673a81171e25032e30f861b0c3a033c065861f0c3a033c8f580e501f3045c79640e58c36187c08b8f2f058219e436c82c31c8609e2067d0c51e39032e73e8e7b02c239fa059cf1112463caa047c1171d0101c60198f268073045c690402d864a09da014c683029605ea011c0ff00e203040148023069a059c37c83c3005a0a340b381170a763422016c167005a045c46d8dfc805b18742da83c31b223624016818c804703041a6808f005203fc03880c10f4a008c042884d1086)) (q (ReplayFast.packedGroup 6 0x19e0478f3080b7021c04e8ad680a3031402885b502a90146062800500b601440ee80670d661bc48dc406f880e07e484c8a192032409c42f900103762a1c0f086310c660bf417f8347051e0dac25781a680cf17d4028c05b00de031402891a11d121ad400b80051da20f2448b8f57087e0482028c06f018a00141d4805b079201440798067078a01bc08b83031d1503ce033805b00de031427a81a921a6058415f82c320263a32033c06f00cd016e03780f300ea03cc037805b01ef21b46a9405b80b60f62079c06f018a00142fa86b90d6620b4262861100261d6445a839d0a520b7414d406f8c7201bc35c85f5021901be062806f01e607748dc83c7000a1acc31d86390dbe118c07b8713110204247b98ead1f3a1404090c2c321a503de00280f70d6503ce03791a1022e231a037c3c50c72001439381210272052409d80ab1bd63be403780f304820c0c22781e71f4504ee31c80050275052631c8005022e04ee7388da5069a03cc1208ea5089e2cb209cc6390e4e00141188139022e381407b8da4827317d400282310c7237ac07b8e58824323c474d81170bea3de2086c10d1aed025e04b82ea821f259c17b825a818b0c6c062863b021e350c090812c80e313c427a8070825b236479241218c760c7414b8f112216148483d84f103ba057478d410f818a18e408783db022717d4798410f821e031202dc05b076d043e31c83db011d03c63088017202d03be0568f12818b03142fa80e6818b0314073c08b1e0d032e20383cc818b3c143c78d3d018a3c040ee8f03080e032c70c87a110123f641e884f100664742065c3c71a7a0e840ee8f031a7a03147808f050f1e36e422b862d0a42442a062c0c51e0e032c78282970f1d032e06282b11e0d031626980ad802e18ba050c4f109ea00cc784408b822e39ca041c31b1d75012e423804a80fb077403ad1a100cf045c416404b822e3e8a00bc017022e014401c861d00ce0f6c12581c1009606346d280f708d203cc702404b8c36012c3638e8c809700e403380510c3a070400b804b00ea020c29285d9102643641f7840308fe05ba03ac52507ae23c4691406780a200e400b861d0c36182c363806680db00147348e630c76022a033c0050792019c118815500f221743f781ac80cf16d40338e8f1d5a18ec06240678b6a063441680288097012c30e8039000a399c2da8ea5031a04e2025c117002d00e600b861f00ea2dc400b804b014200e2025c0cb00721bb403a801700a2186c30f860700da039c033863b09be012c2428ac7080615044388e248097039c08b842d009602b403e8013071d019e30f861b01ce019c292909b0d8e0b6478486d910e22bdc2428e1881cf1a0433e8f3280db00e402880330a261cbc28881c9067601b2056c63b085a012c8788adb048201f480c8763205e06fc056829106820d9c13987db0641032e00b861d0c3e431203ec63b157900e600b861d0c3e431403a801700a2186c30f8039049611a4079823100fa045c3408e811b2a1b1c2e58e72807301d400b80510c36187c073801300fa2dc406580390a6618dc04740e780ea005c30d861f0c16039c07780f1011e18dc39e90ab0a663432078cec71a923cdc34187e70af238943578f0a81df039c00b80510c36187c0778f370fce220471240ef81ce005c028861f022e3a0408b873d110237d2073c075002e014430d861f0c163b047948f2b0d02032c36f88fd1b7e172c78240cb8a4a350c205820518a21c3c404876f0082046c73c4075802e187c03a88d9025a0142050c61f07b62362048c019215501d630f861d002e4314048861f0c36014400b80750ad6187c30d861d014200e430d861f21360b6403e840b0a4a4364407887f164602a2050c0a1218902a608b8e7c8143045c73f8e811a42149431b86288123005c30e861f218a187c30d801712ee045c73f8e810e7a1fe46fa407d822e39fa03ac0190d0219f41d38f32802f187c00b80750d8e3c1a03ac61f002e01d4160861b0c3a014400c83a71e5a3cbc33c80911e3a182c30390ab1c4201f42268f24812318e431d8f3107b63c9203ac61f002e186c30e805100de01d478386070c163c7479280911c42182c01280791756212443181ac812318ec797848500fa19e433f8f2d1e6202443d0880d20360cec21d856d0f59024631d84030816351400f81b9089e43ac40b881b16da3fe40738dc080eb01fc00b861f00de3c9430d8f2f0c3a3c740288607067a3cc433f86370f56406403e8e210eae08ec5f2807480fb121487889030026351203ac85d1a8901be30f801700a2092c6e0861d1e3a01bc783808302763884478807d047601d48fb406f8c3e005c028824b1b82187478e824100de3884478807d9a8a1c0c254406f8eba014202dc0130291005e02d8189002d016e00b805104960f6c02d8deb00fa0f6c7ad80f70eba396202dc61b002e016c0c6807d00a2005c1258dcd0c3a02a40fc80050c3e020442482170852354c717840b07ae03bc291806f15ca043c21e865d12a501f600b808307b601441dd814b06c101d63308ae480b70f6c02d4017800a186c00b8ef70b6a016e7d2818d0d8e3d6200bc00500b606848d180170529016e30e80510792186c2da86c7234202848c58f5b0c4a3d3a028c05b000a01d40288edd0b6a3de40c686c71e79014603a805b0122) (ReplayFast.packedGroup 6 0x1af439087390e2d01d6000829880e300142da823080df13c401991ea80a3053c781404b802e0c0a003c019018600ac600828504260ba400340399296034412d40078c3e0a1410481f08003012c1ed804b0f26001c028820500960d34028800701020c6c01c823b03761ed43dd8fab00de18e4000817f1e461e7478c84690be6032a000c0390476014400381bb0f6a3eac3dd804b069a01c4040831b1c96389c3ce81e11c820b64000406f807208ec028800703761eec025834d00e2020418d80751c3238ac037879d05b200047144075807208ec028800703761eec025834d01020c6c03a8f030f3a3c0423485f31ce6045c0a54075807208ec00381bb00e2012c03782d9000201ec238807480f7012c03880390476001c03782d9000201440dd87b51f56077c3dd877f0ee23f041a6831b00f6113c5f98dcb0446372203dc04b00e200e411d800700de0b6400081bb00eb17cc1a683d90f6a3eac3b88fc100a2088c0d48f46800302045728469113a1134246857f0002122c56887e906da0542038c0c7009501be3d48050800f012c00384b88097001c0258231007201bc359805100620cec4a588210bda01c2025c06f009616d403a871300f201ea03ac06f009616d402881f7007208ec7e287b51f56077c136807d2372026c03a407d8b6a01f203dc04b00a207dc01c823b1f8a1ed47d581df04ca3f048a282d900de16d40cb87c101d646e2038c07902120aa4610406f80960314003806f0461012e003831b009608c4760863b00de3aea025c007063600e411d804b0d8e04ec7828b6d067620cc4a5868d057e005c7838261037e18bc6dc87bb1e022014050884e80df00e4129805100620a0c03d404b8c76087c028800702762db441982bf002e043431780708077117c12f88728073001c052803907b602041e28051018e08c418d85f5002e0c0c02580e90076052c78482050ade3c2c3e490131e020afc3a4403b807601bc1e28303069a041c079862f1e79041e3e483d881e7076402840e9878a0c0c1a6805100623c0c7a38f4901d23ce43e4818a81d307dc27a8411075e229432f8f4a809700e42fa834d07b618e40838639007217d418d83db00ce18e401c85f500a2001c063823107b6012c3d3823c8097001c01c80c7046218e41e285f5002e0c0c1ed8081047a01440fb863904da05fc14087c70f7e0afc40f879d1ff2404c0258eb301d21e2c6d240e980a23dfc20590d8818f014401886a9085100e60528007007208c443286b28073031c2da8038818f0144052831b027607dc06383c303ba04bc30e8303234222d42948577117a1312063c0a5063604ec8dc809b2342005c02891b9081607dc018862f098a090c181817b0a51026e028831b027607dc1fa88b50de20f5c20585c1098a14843da9031037a14a415f890106bd00e6052800700a22ec45b68833057e043401c862f013618ec038cf1100e2198a04dc0511e0202843314007800e00ac07982851802084c1788327059a0ada003c007000a026c15380c70242001c04d80c700a20f6c1a68005054e18e478c8f230176032e047814a813703cc04d832b0471026e002813b000e03cc3098051006204f40658015029203a404d81cf04360abc122864b0c9a1ccc131851f20f6043a04dc01504ae097404d825a81d300140658149021e001400a813b000e163483d91fb067605da065c13d0196182c002813b000e03cc30980510062003410380170b1a442c83d85310a7204e409b8a9d01d245a209ec0cb0c16001409d800701e6184c0288031003206c40068207002e04e6885907b026e47ec44140cb800e00140658139004a1d6c00280cb027204ec3b2810d000e014409e81551e223ca403890670ffe3f0409f81451e350556003800500a218ec7858f010142419c3ff8fc1027e3c0c0a2c88d0d9504f600291750275032e002813b0c5e45d4002813b0eca04347f283c3027a18ec7808f030142032a09ec00502762e047938f111e52058478d4007800a01fc0408007029204ec0398c1301b6043e08b810c812f005c30640078016184c04b800703d21832003c097000601cc03f8081000e03cc30980510062043c220813d0a4205ac0cd81690332096c10481d506ba1944325844f0ce6187c0f986590cb61c6c0a2821d08ee3314262862d23710516568855907c5043e04b80730102001c00180f30c260144018815b0f5e157c0a281990545025e003800301e6184c0e8810f012e096a079c1cd01e601fc00189670102001484d813a82870c5418c81d281e70014079820b06260c340a1909f16da04ea0a1c3db0285052e79886391e0d050e079805104160014153830d06320d340a181210c723c640a58e8082870d341538005060e093c8ce813d028608dc179816d08fe122c81d8531089e03940288b57019d03ce00280c701e60a9c0e68051024218e41ed8f191d020d340a5cf230176021a090ce731e0201441a68f030176473a079c0c7000a03cc090813b8f1e0c74782412180a2001406380f3024204ec08683c703ba442c83d8521026e13c40068019029618ec78d915d1e21052e781815d1e01052673c863b1ce504ee46c863b011504e670c863b1c3d04867f483ab067620f2086d1a91e0d04263e98293184103ce01582e90c3e07c2062c18300a102760ee8087822e3cc2028c6c700a1))) (q (q (ReplayFast.packedGroup 6 0x478880651e4e0b441d3901300223ca473c8d4301463c9434088f68147000478881dd1e36226c33f80b280cb000478888d91e4a07741fa8f1b1e521f8c2038805117d0156096800100320e9c793861907ea015201ec67d0cf200f202ec0011cf200541d38f2700e6017430c8f11111245d41fa915b1e361a842978d4280bb0bbc00a80270592095400a802705922624177821301960e9c79381d1055a0abc1509069089e017433d85a11e55017600081b11e2242940978f1a80ab009c1fe8f28807b3ca41fa8f24803b00241d0400d801e0034004c00f010a00c430483c100120f1c18d801d0366001401e8211028630240918bd500ca028c053851b23d60c5c46688c311ea238447c859f0aae0464061403d8c1200741268005078e0c6c1e0800b001e00c4072803d028e0c0412a895101e602d40ea833f07460d6c372851b23d602c447388eb11ca23e402e8367051e1d44461403d833203941e383c301c20154072803d0c160bb415e80e30cd90156072803d19ba0bb4668403d8202067c01e8cd1018e157c02a40e58012002c0728101115a02d600e8609001e09544a880b503a90396072801d078e182400583c50c16003c07480fb028e09544a880f303aa0d6c07582470b4a02e207dc3c3078a182c17c87470daa19b4333822b098503ce00e8609001e09545b4895081d703a400e86090016003c075825512a207541ad817681d70be43a38199071503a6072801d06361824126800b0c160e8c0718951070e0e1417c86d50a8605e41e3800b078a16440c3817081cb00743048c130539038e304801d049a0c6c1d1884a81c30e0c0708cd102ae221a070c38907060152063c3c700120f0c00580e319a217442a340b586b6040a01ec00900160dfc1c080e0803b00f400e83c706360f14096401d878e0c6c01e83c101ca0f1c18d803d0786033c000803d0636007402680b5090a141205ac001016a0afc00e83c7063600f4026848504621b1c1e083c318e631dc7838e7b00d22edc1f58bc508a21154404880d13023fe47dd901b00de13f410081bf037a43bc798823f04061c2c2b8822904de1fea05ac01d078e0c6c01e804d090a2db405a901300023cc4797867f178902d6000831b057220e408b82f51cfd00f6000801d04621b1c1e383c107860f140388023007a02d47168e2b1c5e38a471a83cb202638ca05ac00100461b1c1e383c1078602d40638f391e7a3d0c39e90131e81031e00086c700460f0c06386c7057202d416c848505fe470a05ac00100460f1c1e280ea807b0004011801d00e208c436383c7078a00f405a80e901d73d3c0148f5481d3000401183c3090a031e7a68001078e008c1e180291e8d02d6000802300e20f1c71780291c6900f600086c70046007403883c707860f1401e8e2d1c5638bc71a868309bd00f6000801d00621b1c011803d057e02d411883c107860f140638f3b05fe3d12063c01d00e203cc00080230d8e0f1c1e180d10002007411880310d8e008c01e82bf05fe02d6000802300e208c436383c7016a031c07981bf0f763fac21b80eb01d103ce00080230d8e0f1c1e083c31e723cf43f38f4281d7000424281bf08a211543da87bb1ff23f047f5884d10d60fac21d918b0a9a13842db86ab0f2103a61e383c301a320dc7a340c7800201c41e38e2f176a38d205ac001078e0f147a78bb51ea9007600e800b01f901a678984071e39007636383c70636002c1e280c700d20ecc346828b06760ca484580c706361b1c1d9828b026a1a34005818702be00740ac850d0a5a40e2034c0c70d8e0c6c00780690516084c19381850bda040a034c00907820f0c005800f0542042c14f806500d202d42b4836881970d244c48950818f0dfc49d40c5878600145598d4481870c1485e8153072e1f32052c0010c0901f6309919a80f70004313912080d700048544061884210c40f7404f80022c6a026c0a52259011600087f080571b1c000831b014a0014118802300f6011471a8df7005607e433d8742808b00040ee831b014a001401182311c5601141ce850f206218542908948808b0004002823100461bc4714402b80d601f400280191c4600ac02280491c9d0116035807d000a388c216806100320f04015800d0c32073402782f1004e013402291f880fb000418d8e2300460f3c718406180c201aa027c027039a09f4106911b009e0cd2035c06b1c8e0774232406b88ca000406383c707ce38f406280051c4600ac03e8adb0ec6030c1068011001a101c8a584f109d614c4035813316b607b411d8265045a089471840c38186346203ec1cb0c4601f2063c07b024d031618d8e2300f6397471e80c5031a38c2062c0010636388c11883c70bea393c29d85af1a32175c6c640c38002102472d85411caa01ec344889a814b17d400080c51a1a029470d81dd1c3a387c0618e2307ea389403d8e270cfe1b1c70c840b0af2213435b8231108a07d404d898b02e503160528e1b0026184407d817c8187029434281dd1c3a386c8ac850f073a0efc8188d0d0e7e08c2052c1dd1c3a0fd4712807b1c4e028633f80748137000418f82bb057a0afc16c86910dea19c203ec49105f501ee18d910b0a7e01c4712807d00f6388a03ec0bf00e2386c0ee80711c3a101c490407b800219e44298859163621ec33c8071221616346fa8521032a) (ReplayFast.packedGroup 6 0x41c069859b097616e40d28e81107613dc2ba40979e32115c1e984f1012e1dec40b8e81020e42840214097812a06fc5338e80807f007401f8d4a81230e9c454408d87ea3cc2036c3e700d902262fa878a810f001401e40858c261922038c3c100e23c8c0ee8ab30aaa0362038c0851102013201bc03f1b8e102401b8126807f0f9c216803f00e2013201fc08f1e6225b47648e810812021c0268089007a081409e847f0ee61de4076803e8113021c055804c810f021c01e809d1e4602142428f19022e04f479840878bea021a042ce81010e01ee051803102720fd445140719e4600f42428109028a3cc2037cfc110aa1b8202ec08901c5016e37780e280a719bc03d40439e6213dc78c40398cfa19ec7984033819e028c018811f1d7e39dc161844b09e218443ac80cd1e41003e16081dd1d7d002e005862f0c3e02d2005cb6d21360c2c15f83db06761bb404c80330c1e184c28d82d706361fdc1d6835b06b2002c10a856d00720214039800f0c9e113c059843300e200f4037803100a603ec046841b1421003e039833b0c7a02e405b800f0866109a01ccb6d21360c2c01986130c1e0b5c1ac835b01320c6c28d833b008600e431e805b00f210ca02dc07113e601bc02d4039813200cc309831b00162db484d830b0c1e0b5c3fb83590bc20f6c32782630826218c1d18090806702645b6909b061617841ed833b0072002c3fb87190706017404b835904a20aac16b91b50b5600ca04bc6510c9613245a0405da1360cec5b6830b00721fdc38c8383013202cc5b6909b06160984039801710421e6c87984ff05ad00e601c805d0015014e06580fb1e26205c42281170d2a39d201cc09918262db484d830b07b6252c01c821300a60a8400b90fc80a7084c02c867500a6024202ecb81000a15b404c805d1762223407f405d9fd2304c5c0800501322db484d830b07b60bbc064805d0bbe00c4037890d089e03ec079867d1e25002e04c8b6d21360c2c19d87ad0e3e1c7424b85b30e661cd416b861304b6002c3cf8073002a3fa40bc85df05420ab40d785d507b60d940488821094d002e19d81770016025a04cc33b104e026205ac0ad1066304c08f80da814f0e9c01840a38d8e0c6c05382bf0a1e13ac29083bf073a07740518269017602d409240bb8146029c16582cf124e0e7428784eb024600ac2988140816b00f40118698814709a428781dd01522bb428784ed124e029c1678ce90e9a13ac0518c550579028e28784eb0c2a464439080a705960afc276856d077e249c1ce80a306e2077418f82b502da476424483dd089e00d406388951fd6032a01ac6ed0cfe053411780351e9502a601e80231e89029e28784eb0c2a1a9c15c855d06221b2437440a3863602fc051874d0c2a143c0ee8f23109213ac1df8d4b0a4214ac76440a3817e00140eb81dd01463bac0118051073a2cc46b582bf03ee428c16c80050e023baa051c393073a001430a850f03ba030427585210e56035435382bf0d8e35543878ed68123005c334407f863e1c84063402d80fe08d4016823680ab403409940419e1a054476440318146077478f83c700aa3c540208ec50062351c00885f90dbe17740268dc30b7600f2018c1dd1e3e015478a80411d8a00c4048804d015600ec4b68025032e00f46e1846708ae22a407c409183ba3c7c02a8f15012202ec01e409183ba3c7c02a8f15090a04f202ac0411d8a18641e080911fca411c00b80551151024605180411d8a024402ac11f00a902460538f1f0152351c0488f2d0bea00f444081390099024679a80a71e3e010476286190782411c79980a91a8e0f0404888f102a502a601880411d8a06c405480411d8a006430c8027068a0b344b840a981523cb402ac0411d8a304c06d4041816a06cc3638f09022a3c540548f2d080e1dcc3bc901900aa00f40c081451b861214026801d1a8e13042cc8041023639f208ac1150145054e026873d007904561e08611208e06cc3638f090bea00f44198f35115225642bc804d086a351a000c001022900a60008028804700040114151800206420a7c0010b2d030600080c08297000435d4149800218a20a3c001123d051600086ce828700044a1413d80021bda09dc0010d0d04e60008710826f00045364135800221d2099c00111a904b60008728808f0004023412780023fba091c0010e610486000914a823300042d7410f800214ba086c0010a75033600080cc821700045e2410980021412083c00123a9040e00087e28203000481740fd8002150207dc0011fb903e600090a481e700047fb40eb80020b82074c00115b50396000885281c7000442640e180023ee2069c001086d032e0008438818f000438640c38002089a05acf1f014f0774051c0a91e59015673e85f501f100f601e80551d8100f601e8f1111b2028c792403d91b23c941e38e790c22015476090471e5202d400088d91e4a00f4053844b1e4e13c43a540a7814e00f409640a7924e04b201ec001014e3c9c6df8e7910163fe401e884c814f029c788861103ba3c6c287839d1a861cfc27540a780aa3b04051c1dd1e36029c1fa8f29014619fc4138f2a8147028c1e386df014e36fc4138f2b0b9602d63638f048167002436f40a79e4e00f405340b180022c4a053cf271cf2000406940a3825a000444d8d4280cb000444d405580aa)) (q (ReplayFast.packedGroup 6 0xd3401e400f801200f41ed8001001200f41e2804b000200c401c801f006e003c7898009007a1b1c78385cb1b8201dc022400f80020024078803c8013000407780010016007c021867f1e5e00043638f070016007c0078dc1004e00c48c08009089e0b9c177826105ea16c433a864c80870004013803123021b1c783800b003e003c6e080b3026a3512013c00b003e000473d80010d8e3c1c3cc867b0935002600086c71e0e002c00f8043006200240138036808700043638f07026239ea004c0010d8e3c1c005801f001e370400b83030012351420480eb00d6009433f87cb1e5d009e00f8027000239ea013c001026246041b2400f800231cc63b824108ae05443bf88051fd6025404983d3189a041c0698595096215442b8883f0fb216540a88805001e172c281870b14ce009a00ec01d1a4204fc3e58e7e8083000436380e6806f000436380370046034201dc241016221f40804037800200dc18d8f1c806f0c6c8624035a316053a019c00101ed009e02a83f2801b00ac00280271cc616d40868e8f01c2348c2b9901b020e365c039800d003a1fac0a58df680570c6c739402780023a22012c31b0099006e2038103100a2cd2000c0010bea006a007c67b0b9500061fa800f00160004011831b1151004e1f9887d0265003e18d800f0026009c00080330046002c363802d00623c5c6dd85cb00e2004407180e9006e21143b1823b0136030a007c0130bea009c000803300460c6c01e80010016008c0168dbb0b96003c09c802b004a035c0cb803b01bd00ce18d85f500260004011803d001e04e4015800b0385004e2fa80010046003c009831b007a04e43f7802a802717d401380010046003c36383c7002600ac00e831b007a34fc2bc811d00e1004e0008023001e04e4009402780ea003a009c31b0079000618d8013001e0f1c20380011846009a000c01300021b1c007800b005a0284785401380261b1c000831b1e01009e019812c802711bc00986110146000436380311d7600640138399057e13c41fa80cd1e15004e23780130146000400586c7005a00c47398d3d040a0102019c00100161b1c4588165008600b2009c2b1002617e40518001001e002c18d802b005a00c44bd803c800300cc0718ff90002003c01986c7000a00d4027861103ae08c43ac888100c500d6019800f00ea00cc00281d70d8e053c038403380161b1c01983f5116100ce00281d7001e028c02985f500b9003e02382bd063e0ae415f800f004600140ee86c71d9a00cc0eb8051001607e402d85c900ae00d2019c00f004600cc00281d7014602342fa807a808f0b640ee800f00461b1c00281d71d9a0144023867f07ea3d2a019c1dd0d8e003c01180051d9a002c2e4810d0166353a007c31b07ea077479084d300ca003c2fa81dd0d8e3c0c0058f230cfe172c6de8033011a038c00d8059006101960ee8f2103ba184c73b800b1e4619fc07288590d8e3c0c2fa801b0062065404d8721020208ec01b91f50ca2005400c8673157611f201bc613006d018e75d8ed50b8234ca02fc06d1cc1016624d8e7680a710b400d403b806200ec016867b004a16142bd819700f202ac01e856d0a62139c10e80af020a12843398063010a11743f480f311663af2021c67b006100de0e8807d03ea014a00dc0a307ea1cac00d8617219246c42aa839f05a20bb415d80370086174c09585ad06ae017c10e82130cee096c02c91f3097e334c33540438b9e14e406f401b87ea028c18d8065003600f478b8043106600b2021c0a3011a1b1c78080710cfe04e42e58579008600aa00dc0a30636019404686c700e20fd401185b51e763d047a1867f0272006c015408d8d8e077479c80231e1d0196363831b0e560fd40ee84d300ca02a403d8023001e3c840c08dbd0c1e0354046802d0cfe04d40598d40811b183c395894b0e5e0984046407b8d8e077405483f51e963b3478180510cfe043408c8d4f0166372a032c065003608c2032c6f100f61b1c18d83f5007a3c2c032867f10663c32032c6c700ca04e408c8d3d005600746dc407b8636008c03d803c811b1e6c351407b803600ac24281448037028c1e390ab04be006a038cebd00463b2a02ec6c703ba00f409280230de23cea021cd3f003a36ea020c67b00b900fe00b8c40806f1424353855d09d500b601b801f1d92004403384d3005a0234048402d80e23c64021803d005a371c22b806703ba03e4791402d806e007c764801100e23c6403381dd1e46010c01e803f009a12140168091021500b603384d30119007e01b801f00e23c640338043007a0fd403d80310e56023c6e384570082060411d802d1e19023e01b8067078e206a03dc06703ba3c8c79b80711e32010c01e81431146013408c803f1b8d01c601b806703ba3c8c1e38043007a01ec0518013009a00c47d7801d1e1a371c0388ec907ea22a40718ff910163a02038c037008601c401e403780ce010c01e81dd1e46352c01b8f19014600c403d804d078e1fbc6e390ab00323a040c98ec91152038c7fc880b013e3c32021c08f022501061e4804109e202643be8801012e00f474081110085026602084f10792025404c81bf1d021eec0218805012e13b42c5803c80830f4c58382bf100a06cc15d8337008102660948e80812f3c6422b8c8307a631342a880970f761dfc7f580950126) (q (ReplayFast.packedGroup 5 0x340088d4500060d3400c400d800200540438005074e47ac0188e7b024200040408005001a0314034400d821e003200cc13b006d005e0078015010e005c3418005022e24c4022401780021a0c0708a97001e001427890f709b60b4410c807f057500560008005002e235c08b8d95002a00641d390f68033045c00288d70ae61a0c0528831100a0e546ca84e507a222341f48036802f0004002801923d600c473d80171306370444680690241006600b8001000a46c46e084570aaa051c6a2401780020014009c67b0cfe00c42a98f2e801f000418d88dd000f008c3638006801b0d3401b40078032003401b8007002e003c69984090026006c07e8ed48037003c11887cb002f003401b80170026003c00c831b046203d408b805e8033001400f8012801b003400c802f002e0122006c01b0019006600c80050081006e00c8005002e004c33e80a70036006600b800f120a08c200bc013001e005c0078083002200640008011000e0f2400d801d099a10fa00ec007026e00ca00dc165002613342354019801e020c00980071ce634f427b81370cfa1a0c0188b810059003600980070792045c00640138002001c1e4800f1da2004c0028f07006e05947ac802105e213346a984171eae10fc0fa8cf4802700040078ed1000a3c1c0b28f59000e1334744801b1ead001e0098001000e003c76880051e0e3cf42b581650491004e00080e31086001c0078ed1000a3c1c0b28f591e7a15ac7ab80131aa61b6403080370816052431a852103ea2a9488d817319160e143d840138002001c0078ed1000a0084783400786e6003c00386190751001e00c801d000a001c009804c800f001c00e4019803a006400283c1022e4344739401d801e0ea200bc0050751004e00780bd000a022a007c00f0026000418d80090b6a00d40008f3d025e404c17a8037057e000418d800903f2101c80087b5002e01ba009c0010159003e08b831b001216d40148e8e801b3a1c0068e828013009c004801d022e004c73a800f007a002446b8d94803b00ec01b80090d06013c7e0800f007a1f9c0128013022e007473a401f8d8e00aa009c00f007a00ec01b80090016007c1ca87e708fe009400088810fde09d42f885e90b221602007c01300760024021800f007201dc01b813b0e4e3482021c01301123f8400440138086002408b8012808700e400440138d8e03a480c87631ce6004c6ca403b80760b14018403b8086003c005801f1cea0024341803b09ea36540598045826e3482021c0090076045c5ce8d948057045c015403b80761b1c0078e728077002401d80398d06009e005801e801f045c004c00f0012) (ReplayFast.packedGroup 1 0x7063600240078003000200fa001c31b0006003c00080dc8007003c0018001000a002c03340038002003c0028017002600040028015010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32537 : (runProg 6 (evenMask 217) (s32537,get4 s32537 0) p32537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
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
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32537 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z1002 52),Z5069,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1817,Z6160,Z1817,Z1817⟩,⟨(R u112 Z2487 112),(R Z7050 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3856,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u119 Z1189 119),Z5337,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1978,Z6445,Z1978,Z1978⟩,⟨(R u49 Z2907 49),(R Z7226 u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z380,Z4732,Z380,Z380⟩,⟨(R u32 Z1425 32),Z5671,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2156,Z6722,Z2156,Z2156⟩,⟨Z3117,Z7568,Z3117,Z3117⟩⟩,⟨⟨(R Z695 u13 13),Z4882,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1604 96),Z5960,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6887,Z2332,Z2332⟩,⟨Z3380,Z7769,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,Z5106,Z1044,Z1044⟩,⟨(R Z1865 u116 116),(R Z6196 u74 74),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2615 113),Z7100,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨(R u96 Z1232 96),Z5375,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2020 119),Z6481,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2993 u121 121),(R Z7262 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 Z469 9),Z4754,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R (R Z1489 u13 13) u25 25),Z5760,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2189,(R Z6751 u74 74),Z2189,Z2189⟩,⟨Z3158,Z7603,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4917,Z777,Z777⟩,⟨(R u32 Z1642 32),Z6000,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R Z6914 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3451,Z7830,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3759,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1101,Z5211,Z1101,Z1101⟩,⟨Z1906,Z6356,Z1906,Z1906⟩,⟨(R u118 Z2775 118),Z7136,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,⟨Z1323,Z5406,Z1323,Z1323⟩,⟨(R u112 Z2061 112),Z6557,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3023 u51 51),Z7493,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4779,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5801,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2233 75),Z6809,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u119 Z3248 119),Z7650,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z920,Z4935,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6062,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2408 48),Z6964,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3500⟩⟩,⟨⟨⟨Z186,Z3800,Z186,Z186⟩,⟨(R u118 Z1141 118),Z5269,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1951,Z6401,Z1951,Z1951⟩,⟨(R u119 Z2832 119),(R Z7202 u74 74),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z347,Z4288,Z347,Z347⟩,⟨(R Z1385 u11 11),Z5543,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u9 Z2099 9),Z6624,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3075,Z7529,Z3075,Z3075⟩⟩,⟨⟨(R u77 Z648 77),Z4818,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1560 96),Z5859,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6847,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,Z7687,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5032,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1761,Z6117,Z1761,Z1761⟩,⟨(R u48 Z2469 48),Z7008,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,Z5073,Z1016,Z1016⟩,⟨Z1822,Z6168,Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z7083,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨(R u119 Z1194 119),Z5353,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2002 u55 55),Z6454,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2959,(R Z7231 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z386,Z4736,Z386,Z386⟩,⟨(R u32 Z1432 32),Z5706,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,(R Z6731 u74 74),Z2165,Z2165⟩,⟨Z3121,Z7575,Z3121,Z3121⟩⟩,⟨⟨(R u77 Z707 77),Z4900,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1608 96),Z5976,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z6893,Z2338,Z2338⟩,⟨Z3388,Z7779,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5142,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1869 u116 116),(R Z6205 u74 74),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2646 52),Z7108,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨(R u96 Z1241 96),Z5379,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,⟨(R Z2997 u121 121),(R Z7269 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z478,Z4762,Z478,Z478⟩,⟨(R u89 Z1499 89),Z5770,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2212 u11 11),(R Z6756 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3181,Z7610,Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4921,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z6026,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),Z6947,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3456⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨Z1124,Z5216,Z1124,Z1124⟩,⟨(R Z1920 u117 117),Z6365,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7143,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4152,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5413,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2070 112),Z6568,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,Z7500,Z3035,Z3035⟩⟩,⟨⟨Z579,Z4789,Z579,Z579⟩,⟨(R u32 Z1531 32),Z5832,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z6816,Z2242,Z2242⟩,⟨Z3260,Z7657,Z3260,Z3260⟩⟩,⟨⟨Z927,Z4942,Z927,Z927⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R u112 Z2428 112),Z6972,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3506⟩⟩,⟨⟨⟨Z190,Z3829,Z190,Z190⟩,⟨Z1154,Z5277,Z1154,Z1154⟩,⟨(R u118 Z1956 118),Z6412,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7207 u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z351,Z4512,Z351,Z351⟩,⟨(R u75 Z1394 75),Z5562,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2130 u121 121),Z6644,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3103 u116 116),Z7537,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 Z658 77),Z4839,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u32 Z1575 32),Z5866,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6854,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,Z7739,Z3335,Z3335⟩⟩,⟨⟨Z971,Z5053,Z971,Z971⟩,⟨Z1770,Z6122,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z7020,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5081,Z1029,Z1029⟩,⟨(R u52 Z1834 52),(R Z6182 u74 74),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7088,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3869,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5363,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2009 119),Z6460,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2968 u50 50),(R Z7248 u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z403,Z4741,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5716,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z6738,Z2176,Z2176⟩,⟨Z3135,Z7589,Z3135,Z3135⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4906,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u32 Z1629 32),Z5984,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2342,Z6900,Z2342,Z2342⟩,⟨Z3397,Z7795,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z141,Z141⟩,⟨Z1082,Z5168,Z1082,Z1082⟩,⟨Z1874,(R Z6224 u74 74),Z1874,Z1874⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z7115,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z294,Z3984,Z294,Z294⟩,⟨(R u96 Z1247 96),Z5393,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z6492,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z7276 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z547 75),Z4769,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5776,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u75 Z2219 75),(R Z6763 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3190,Z7617,Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4926,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),(R Z6036 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),Z6952,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3465⟩⟩,⟨⟨⟨Z178,Z3769,Z178,Z178⟩,⟨(R u118 Z1130 118),Z5226,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1925,Z6372,Z1925,Z1925⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7150,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z330,Z4184,Z330,Z330⟩,⟨(R u89 Z1342 89),Z5417,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2076 112),Z6576,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3047 u121 121),Z7505,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z4797,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1546 96),Z5844,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z6821,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7664,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z932 u81 81),Z4971,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6090,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6992,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1165,Z5291,Z1165,Z1165⟩,⟨(R u118 Z1960 118),Z6420,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7214 u74 74),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z356,Z4576,Z356,Z356⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5610,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2136,Z6652,Z2136,Z2136⟩,⟨Z3107,Z7544,Z3107,Z3107⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4867,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1580 32),Z5871,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2309,Z6862,Z2309,Z2309⟩,⟨Z3352,Z7746,Z3352,Z3352⟩⟩,⟨⟨(R Z986 u81 81),Z5059,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1796,Z6134,Z1796,Z1796⟩,⟨(R u112 Z2478 112),Z7036,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u116 116),Z5087,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1848,(R Z6188 u74 74),Z1848,Z1848⟩,⟨(R u113 Z2558 113),Z7095,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R u32 Z1218 32),Z5370,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z6465,Z2016,Z2016⟩,⟨Z2986,(R Z7255 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u9 Z460 9),Z4746,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1456 96),Z5748,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),Z6745,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7596,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4912,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u32 Z1634 32),Z5992,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),(R Z6907 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,Z7802,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3721,Z161,Z161⟩,⟨(R (R Z1094 u81 81) u117 117),Z5192,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6349,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2699 49),Z7129,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z298,Z4052,Z298,Z298⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5401,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z6540,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3015,(R Z7292 u74 74),Z3015,Z3015⟩⟩,⟨⟨(R u75 Z557 75),Z4775,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1510 89),Z5785,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u75 Z2228 75),Z6798,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4930,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z6050,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6959,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3493⟩⟩,⟨⟨⟨Z182,Z3793,Z182,Z182⟩,⟨(R u118 Z1137 118),Z5248,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1937,Z6396,Z1937,Z1937⟩,⟨(R u119 Z2822 119),Z7157,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z341,Z4216,Z341,Z341⟩,⟨Z1360,Z5505,Z1360,Z1360⟩,⟨(R u9 Z2087 9),Z6600,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u52 Z3054 52),Z7522,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z611,Z4806,Z611,Z611⟩,⟨(R u96 Z1556 96),Z5850,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6840,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7671,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z941,Z5014,Z941,Z941⟩,⟨Z1751,(R Z6104 u74 74),Z1751,Z1751⟩,⟨(R u48 Z2460 48),Z7000,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3533⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3850,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u119 Z1181 119),Z5322,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1968,Z6424,Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R Z7219 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z374,Z4664,Z374,Z374⟩,⟨(R u75 Z1405 75),Z5652,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2146,Z6713,Z2146,Z2146⟩,⟨Z3112,Z7551,Z3112,Z3112⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4876,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1600 96),Z5954,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,Z6881,Z2327,Z2327⟩,⟨Z3359,Z7753,Z3359,Z3359⟩⟩,⟨⟨(R u52 Z993 52),Z5064,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1812,Z6142,Z1812,Z1812⟩,⟨(R u112 Z2482 112),(R Z7043 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z1004 52),Z5070,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,⟨(R u49 Z2499 49),(R Z7051 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3857,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1190 119),Z5342,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1988,Z6447,Z1988,Z1988⟩,⟨(R u49 Z2910 49),(R Z7228 u74 74),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z382,Z4733,Z382,Z382⟩,⟨(R u32 Z1426 32),Z5690,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z6724,Z2159,Z2159⟩,⟨Z3118,Z7569,Z3118,Z3118⟩⟩,⟨⟨Z697,Z4883,Z697,Z697⟩,⟨(R u96 Z1605 96),(R Z5962 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,Z6888,Z2333,Z2333⟩,⟨Z3382,Z7773,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5107,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1866,(R Z6200 u74 74),Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z7104,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z287,Z3878,Z287,Z287⟩,⟨(R u96 Z1235 96),Z5376,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2022 119),Z6482,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2994 u121 121),(R Z7263 u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z471,Z4758,Z471,Z471⟩,⟨(R Z1490 u13 13),Z5764,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2197,(R Z6752 u74 74),Z2197,Z2197⟩,⟨Z3164,Z7604,Z3164,Z3164⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4918,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z6018,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R Z6915 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3452,Z7831,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3760,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1103,Z5212,Z1103,Z1103⟩,⟨Z1912,Z6361,Z1912,Z1912⟩,⟨(R u118 Z2776 118),Z7137,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z310,Z4096,Z310,Z310⟩,⟨Z1327,Z5409,Z1327,Z1327⟩,⟨(R u112 Z2064 112),Z6559,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3030,Z7494,Z3030,Z3030⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4782,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5813,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2234 75),Z6810,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u119 Z3251 119),Z7651,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z923,Z4936,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6063,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),Z6968,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3501⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,⟨Z1142,Z5270,Z1142,Z1142⟩,⟨(R u118 Z1953 118),Z6402,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 Z2833 119),(R Z7203 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z348,Z4296,Z348,Z348⟩,⟨(R u89 Z1388 89),Z5547,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u9 Z2102 9),Z6626,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3099 u116 116),Z7531,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u77 Z652 77),Z4819,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1561 96),Z5862,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z6848,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,Z7733,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5038,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1762,Z6118,Z1762,Z1762⟩,⟨(R u48 Z2471 48),Z7009,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,Z5075,Z1017,Z1017⟩,⟨(R u52 Z1828 52),(R Z6177 u74 74),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2513 113),Z7085,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3863,Z263,Z263⟩,⟨Z1195,Z5359,Z1195,Z1195⟩,⟨Z2004,Z6456,Z2004,Z2004⟩,⟨Z2962,(R Z7235 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z391,Z4737,Z391,Z391⟩,⟨(R u96 Z1440 96),Z5713,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,Z6734,Z2167,Z2167⟩,⟨Z3124,Z7576,Z3124,Z3124⟩⟩,⟨⟨(R Z723 u74 74),Z4903,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1624,Z5978,Z1624,Z1624⟩,⟨(R u77 Z2339 77),Z6894,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3393,Z7780,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3688,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1070,Z5150,Z1070,Z1070⟩,⟨(R Z1870 u116 116),(R Z6206 u74 74),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2647 52),Z7109,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨(R u96 Z1242 96),Z5380,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z6488,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,(R Z7270 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z485 u2 2),Z4764,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u77 Z1500 77),Z5771,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2214 u11 11),(R Z6757 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3182 u54 54),Z7611,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4922,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z6028,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),Z6949,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3460⟩⟩,⟨⟨⟨Z174,Z3764,Z174,Z174⟩,⟨(R u118 Z1125 118),Z5217,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1922 u117 117),Z6366,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7144,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4160,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5414,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2071 112),Z6569,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,Z7502,Z3044,Z3044⟩⟩,⟨⟨Z580,Z4790,Z580,Z580⟩,⟨(R u32 Z1532 32),Z5834,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6817,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3264,Z7658,Z3264,Z3264⟩⟩,⟨⟨Z929,Z4948,Z929,Z929⟩,⟨Z1723,Z6070,Z1723,Z1723⟩,⟨(R u112 Z2429 112),Z6973,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3509⟩⟩,⟨⟨⟨Z191,Z3830,Z191,Z191⟩,⟨Z1159,Z5288,Z1159,Z1159⟩,⟨Z1957,Z6414,Z1957,Z1957⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z7208 u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z352,Z4528,Z352,Z352⟩,⟨(R u89 Z1397 89),Z5564,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6648,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3104 u116 116),Z7538,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u77 Z659 77),Z4853,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1577 32),Z5867,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z6855,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,Z7740,Z3337,Z3337⟩⟩,⟨⟨Z972,Z5056,Z972,Z972⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6124,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z7021,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1036,Z5082,Z1036,Z1036⟩,⟨Z1840,(R Z6184 u74 74),Z1840,Z1840⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7092,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3870,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5366,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2013 119),Z6461,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2970 u50 50),(R Z7249 u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z404,Z4743,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5743,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z6739,Z2179,Z2179⟩,⟨Z3141,Z7590,Z3141,Z3141⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4907,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1630 32),Z5989,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2348,(R Z6903 u74 74),Z2348,Z2348⟩,⟨Z3417,Z7796,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨(R (R Z1090 u81 81) u117 117),Z5176,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1879,(R Z6226 u74 74),Z1879,Z1879⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z7116,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z295,Z3996,Z295,Z295⟩,⟨Z1250,Z5394,Z1250,Z1250⟩,⟨(R u48 Z2041 48),Z6534,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R Z7277 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z548 75),Z4770,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1505 89),Z5780,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u75 Z2224 75),Z6794,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u118 Z3192 118),Z7630,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z883,Z4927,Z883,Z883⟩,⟨(R u96 Z1652 96),Z6045,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),Z6956,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3488⟩⟩,⟨⟨⟨Z179,Z3771,Z179,Z179⟩,⟨(R u118 Z1131 118),Z5228,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1928,Z6373,Z1928,Z1928⟩,⟨(R u119 Z2818 119),Z7151,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨Z1348,Z5422,Z1348,Z1348⟩,⟨Z2083,Z6592,Z2083,Z2083⟩,⟨(R Z3049 u121 121),Z7509,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z591,Z4798,Z591,Z591⟩,⟨(R u96 Z1547 96),Z5847,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),Z6822,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7665,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z4981,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6092,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6994,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3847,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R Z1173 u55 55),Z5309,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u118 Z1962 118),Z6421,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z7215 u74 74),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z357,Z4584,Z357,Z357⟩,⟨(R u89 Z1401 89),Z5624,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2138,Z6704,Z2138,Z2138⟩,⟨Z3108,Z7545,Z3108,Z3108⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4868,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1581 32),Z5872,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,Z6866,Z2312,Z2312⟩,⟨Z3353,Z7747,Z3353,Z3353⟩⟩,⟨⟨(R Z988 u81 81),Z5060,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1797,Z6136,Z1797,Z1797⟩,⟨(R u112 Z2479 112),(R Z7039 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3665,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1040 u116 116),Z5088,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1853,(R Z6193 u74 74),Z1853,Z1853⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7097,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R u32 Z1219 32),Z5371,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2017 119),Z6466,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2987,(R Z7256 u74 74),Z2987,Z2987⟩⟩,⟨⟨(R u9 Z462 9),Z4749,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u96 Z1457 96),Z5749,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),Z6746,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3154 u121 121),Z7597,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4913,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u32 Z1637 32),Z5994,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2361 48),(R Z6908 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,Z7815,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3733,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨(R (R Z1897 u5 5) u33 33),Z6350,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2700 49),Z7130,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z299,Z4056,Z299,Z299⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5402,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z6541,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3018,Z7489,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z558 75),Z4776,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z5786,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨Z2229,Z6799,Z2229,Z2229⟩,⟨(R Z3232 u55 55),Z7644,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4931,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z6053,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),Z6961,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3495⟩⟩,⟨⟨⟨Z183,Z3794,Z183,Z183⟩,⟨Z1138,Z5258,Z1138,Z1138⟩,⟨Z1942,Z6397,Z1942,Z1942⟩,⟨(R u119 Z2823 119),Z7170,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z342,Z4220,Z342,Z342⟩,⟨Z1369,Z5508,Z1369,Z1369⟩,⟨(R u9 Z2090 9),Z6602,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u52 Z3060 52),Z7523,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R Z617 u74 74),Z4807,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1557 96),Z5851,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z6841,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7672,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5017,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1753,Z6113,Z1753,Z1753⟩,⟨(R u48 Z2461 48),Z7002,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3852,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1184 119),Z5330,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u118 Z1969 118),Z6440,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2898 49),(R Z7220 u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z375,Z4668,Z375,Z375⟩,⟨(R u75 Z1406 75),Z5665,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2150,Z6717,Z2150,Z2150⟩,⟨Z3113,Z7564,Z3113,Z3113⟩⟩,⟨⟨(R Z692 u13 13),Z4877,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1601 96),Z5955,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2328 77),Z6882,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3372,Z7766,Z3372,Z3372⟩⟩,⟨⟨(R u52 Z996 52),Z5065,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1813,Z6143,Z1813,Z1813⟩,⟨(R u112 Z2483 112),(R Z7044 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z1005 52),Z5071,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1820,Z6164,Z1820,Z1820⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7052 u74 74),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5345,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1990,Z6448,Z1990,Z1990⟩,⟨Z2946,(R Z7229 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z383,Z4734,Z383,Z383⟩,⟨(R u32 Z1430 32),Z5702,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z6728,Z2162,Z2162⟩,⟨Z3119,Z7570,Z3119,Z3119⟩⟩,⟨⟨(R u77 Z705 77),Z4885,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1606 96),(R Z5964 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2334 77),Z6891,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3384,Z7774,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3675,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5109,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1867 u116 116),(R Z6202 u74 74),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2617 113),Z7105,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5377,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2023 119),Z6484,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2995 u121 121),(R Z7264 u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z472,Z4760,Z472,Z472⟩,⟨(R u89 Z1497 89),Z5765,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2203,(R Z6754 u74 74),Z2203,Z2203⟩,⟨Z3165,Z7605,Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4919,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z6020,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),(R Z6916 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3454,Z7832,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3761,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R Z1121 u54 54),Z5213,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1918 u117 117),Z6362,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u118 Z2779 118),Z7138,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z320,Z4116,Z320,Z320⟩,⟨(R Z1329 u25 25),Z5410,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2065 112),Z6560,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,Z7498,Z3031,Z3031⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4784,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5815,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2235 75),Z6811,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u119 Z3252 119),Z7652,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z924,Z4937,Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6064,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),Z6969,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3503⟩⟩,⟨⟨⟨Z188,Z3826,Z188,Z188⟩,⟨Z1148,Z5274,Z1148,Z1148⟩,⟨Z1954,Z6404,Z1954,Z1954⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7205 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z349,Z4344,Z349,Z349⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5548,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R Z2104 u33 33),Z6628,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3100 u116 116),Z7532,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u77 Z653 77),Z4820,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1573 32),Z5864,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z6849,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,Z7734,Z3331,Z3331⟩⟩,⟨⟨Z967,Z5043,Z967,Z967⟩,⟨Z1763,Z6120,Z1763,Z1763⟩,⟨(R u112 Z2472 112),Z7015,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3645,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1018,Z5078,Z1018,Z1018⟩,⟨(R u52 Z1830 52),(R Z6178 u74 74),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7086,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1201,Z5360,Z1201,Z1201⟩,⟨(R u119 Z2006 119),Z6457,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2965,(R Z7236 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z392,Z4738,Z392,Z392⟩,⟨(R u96 Z1444 96),Z5714,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,Z6735,Z2168,Z2168⟩,⟨Z3130,Z7577,Z3130,Z3130⟩⟩,⟨⟨Z724,Z4904,Z724,Z724⟩,⟨(R u32 Z1627 32),Z5981,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u77 Z2340 77),Z6898,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3394,Z7781,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3697,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1071,Z5153,Z1071,Z1071⟩,⟨Z1871,(R Z6208 u74 74),Z1871,Z1871⟩,⟨(R u52 Z2648 52),Z7110,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨(R u96 Z1244 96),Z5381,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z6489,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3002,(R Z7271 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u75 Z544 75),Z4766,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u77 Z1502 77),Z5773,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2217,(R Z6761 u74 74),Z2217,Z2217⟩,⟨(R Z3184 u54 54),Z7615,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4923,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z6030,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),Z6950,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3462⟩⟩,⟨⟨⟨Z176,Z3765,Z176,Z176⟩,⟨Z1127,Z5220,Z1127,Z1127⟩,⟨(R Z1923 u117 117),Z6368,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7145,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R Z325 u3 3),Z4164,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u89 Z1338 89),Z5415,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2073 112),Z6570,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3045,Z7503,Z3045,Z3045⟩⟩,⟨⟨Z585,Z4792,Z585,Z585⟩,⟨(R u32 Z1533 32),Z5840,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z6819,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7659,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z930 u81 81),Z4960,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6074,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6975,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩⟩,⟨⟨⟨Z192,Z3831,Z192,Z192⟩,⟨Z1160,Z5289,Z1160,Z1160⟩,⟨(R u118 Z1958 118),Z6416,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7212 u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z353,Z4560,Z353,Z353⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5581,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6649,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3105,Z7539,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z660 77),Z4860,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1578 32),Z5869,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z6856,Z2295,Z2295⟩,⟨Z3339,Z7741,Z3339,Z3339⟩⟩,⟨⟨(R Z983 u81 81),Z5057,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6130,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z7034,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u116 116),Z5085,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1845,(R Z6185 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z7093,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3871,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5368,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z6462,Z2014,Z2014⟩,⟨(R Z2971 u50 50),(R Z7250 u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z405,Z4744,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5744,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6740,Z2183,Z2183⟩,⟨Z3147,Z7594,Z3147,Z3147⟩⟩,⟨⟨(R Z749 u11 11),Z4910,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1632 32),Z5990,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),(R Z6904 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,Z7800,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z159,Z3710,Z159,Z159⟩,⟨(R (R Z1091 u81 81) u117 117),Z5179,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6228 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7117,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z296,Z4012,Z296,Z296⟩,⟨(R u89 Z1281 89),Z5395,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2044 48),Z6536,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R Z7290 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z555 75),Z4773,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u77 Z1508 77),Z5783,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u75 Z2225 75),Z6796,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u118 Z3193 118),Z7631,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z894,Z4928,Z894,Z894⟩,⟨(R u96 Z1653 96),Z6046,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),Z6957,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3489⟩⟩,⟨⟨⟨Z180,Z3773,Z180,Z180⟩,⟨Z1133,Z5229,Z1133,Z1133⟩,⟨Z1929,Z6376,Z1929,Z1929⟩,⟨(R u119 Z2819 119),Z7155,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z336,Z4200,Z336,Z336⟩,⟨Z1351,Z5425,Z1351,Z1351⟩,⟨Z2084,Z6596,Z2084,Z2084⟩,⟨(R Z3051 u121 121),Z7510,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u75 Z599 75),Z4799,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1548 96),Z5848,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),Z6828,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7666,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z934 u81 81),Z5002,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1749,Z6096,Z1749,Z1749⟩,⟨(R u112 Z2437 112),Z6998,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1177,Z5313,Z1177,Z1177⟩,⟨(R u118 Z1966 118),Z6422,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z7217 u74 74),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z359,Z4596,Z359,Z359⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5635,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2144,Z6708,Z2144,Z2144⟩,⟨Z3109,Z7549,Z3109,Z3109⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4869,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1582 32),(R Z5887 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2318 u13 13),Z6867,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3355,Z7751,Z3355,Z3355⟩⟩,⟨⟨Z989,Z5062,Z989,Z989⟩,⟨Z1798,Z6138,Z1798,Z1798⟩,⟨(R u112 Z2480 112),(R Z7040 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u116 116),Z5095,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1857,(R Z6194 u74 74),Z1857,Z1857⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7098,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨(R u32 Z1221 32),Z5372,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6467,Z2018,Z2018⟩,⟨Z2988,(R Z7257 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u9 Z463 9),Z4751,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1458 96),Z5750,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),Z6747,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7598,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u77 Z765 77),Z4915,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1638 32),Z5996,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),(R Z6909 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,Z7816,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3756,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1098,Z5198,Z1098,Z1098⟩,⟨Z1899,Z6353,Z1899,Z1899⟩,⟨(R u118 Z2772 118),Z7134,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5404,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z6542,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3020 u51 51),Z7491,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4777,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u77 Z1512 77),Z5787,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u75 Z2230 75),Z6806,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3235 u55 55),Z7645,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4933,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z6054,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2406 48),Z6962,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3496⟩⟩,⟨⟨⟨Z184,Z3797,Z184,Z184⟩,⟨(R u118 Z1139 118),Z5259,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1948 u54 54),Z6398,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 Z2830 119),Z7171,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z345,Z4228,Z345,Z345⟩,⟨Z1378,Z5511,Z1378,Z1378⟩,⟨(R u9 Z2093 9),Z6604,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u52 Z3061 52),Z7524,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R u77 Z646 77),Z4816,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1558 96),Z5852,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6845,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3320,Z7685,Z3320,Z3320⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5019,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1759,Z6114,Z1759,Z1759⟩,⟨(R u48 Z2464 48),Z7006,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1187 119),Z5333,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1972,Z6442,Z1972,Z1972⟩,⟨(R u49 Z2901 49),(R Z7224 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z377,Z4688,Z377,Z377⟩,⟨(R u32 Z1414 32),Z5668,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2151,Z6718,Z2151,Z2151⟩,⟨Z3114,Z7565,Z3114,Z3114⟩⟩,⟨⟨(R Z693 u13 13),Z4880,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1602 96),Z5956,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z6883,Z2329,Z2329⟩,⟨Z3375,Z7767,Z3375,Z3375⟩⟩,⟨⟨(R u52 Z998 52),Z5066,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1814,Z6144,Z1814,Z1814⟩,⟨(R u112 Z2484 112),(R Z7045 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1010,Z5072,Z1010,Z1010⟩,⟨(R u52 Z1821 52),Z6166,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2506 113),Z7082,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3860,Z261,Z261⟩,⟨(R u119 Z1193 119),Z5351,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2001 u55 55),Z6453,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2958,(R Z7230 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z385,Z4735,Z385,Z385⟩,⟨(R u32 Z1431 32),Z5704,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6729,Z2164,Z2164⟩,⟨Z3120,Z7571,Z3120,Z3120⟩⟩,⟨⟨(R u77 Z706 77),Z4887,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1607 96),Z5974,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2337 77),Z6892,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3385,Z7775,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5117,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1868 u116 116),(R Z6204 u74 74),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2645 52),Z7106,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5378,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z6485,Z2025,Z2025⟩,⟨(R Z2996 u121 121),(R Z7265 u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z475,Z4761,Z475,Z475⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5768,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2206,(R Z6755 u74 74),Z2206,Z2206⟩,⟨(R Z3179 u54 54),Z7609,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4920,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z6024,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),Z6946,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3455,Z7852,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,⟨Z1122,Z5215,Z1122,Z1122⟩,⟨Z1919,Z6364,Z1919,Z1919⟩,⟨(R u118 Z2780 118),Z7142,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4124,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z5411,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2067 112),Z6564,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,Z7499,Z3032,Z3032⟩⟩,⟨⟨Z565,Z4785,Z565,Z565⟩,⟨(R u32 Z1530 32),Z5816,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z6815,Z2236,Z2236⟩,⟨(R u119 Z3255 119),Z7653,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z926,Z4939,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6066,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),Z6970,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3505⟩⟩,⟨⟨⟨Z189,Z3827,Z189,Z189⟩,⟨Z1149,Z5275,Z1149,Z1149⟩,⟨Z1955,Z6410,Z1955,Z1955⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7206 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z350,Z4396,Z350,Z350⟩,⟨(R u89 Z1390 89),Z5551,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2110,Z6641,Z2110,Z2110⟩,⟨Z3101,Z7536,Z3101,Z3101⟩⟩,⟨⟨(R u77 Z654 77),Z4828,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1574 32),Z5865,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z6853,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,Z7738,Z3333,Z3333⟩⟩,⟨⟨Z968,Z5052,Z968,Z968⟩,⟨Z1765,Z6121,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z7019,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z5080,Z1027,Z1027⟩,⟨(R u52 Z1832 52),(R Z6180 u74 74),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7087,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3868,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5362,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z6458,Z2007,Z2007⟩,⟨(R Z2967 u50 50),(R Z7237 u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z401,Z4740,Z401,Z401⟩,⟨(R u96 Z1445 96),Z5715,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z6736,Z2170,Z2170⟩,⟨Z3131,Z7588,Z3131,Z3131⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4905,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u32 Z1628 32),Z5982,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2341 77),Z6899,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3395,Z7794,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,Z5158,Z1076,Z1076⟩,⟨Z1873,(R Z6221 u74 74),Z1873,Z1873⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z7111,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z293,Z3976,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5387,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z6490,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3003,(R Z7275 u74 74),Z3003,Z3003⟩⟩,⟨⟨(R u75 Z545 75),Z4768,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u89 Z1503 89),Z5775,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2218,(R Z6762 u74 74),Z2218,Z2218⟩,⟨(R u118 Z3189 118),Z7616,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4924,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),(R Z6034 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),Z6951,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3463⟩⟩,⟨⟨⟨Z177,Z3767,Z177,Z177⟩,⟨(R u118 Z1128 118),Z5225,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7149,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4168,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),Z5416,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2074 112),Z6572,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3046 u121 121),Z7504,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z588 u11 11),Z4794,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1535 32),Z5843,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z6820,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7660,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z4969,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6089,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6979,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3517⟩⟩,⟨⟨⟨Z193,Z3842,Z193,Z193⟩,⟨Z1162,Z5290,Z1162,Z1162⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨Z2840,(R Z7213 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z354,Z4564,Z354,Z354⟩,⟨(R u89 Z1399 89),Z5583,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6650,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3106,Z7543,Z3106,Z3106⟩⟩,⟨⟨(R u77 Z664 77),Z4861,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1579 32),Z5870,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,Z6861,Z2306,Z2306⟩,⟨Z3351,Z7745,Z3351,Z3351⟩⟩,⟨⟨(R Z985 u81 81),Z5058,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6132,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z7035,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u116 116),Z5086,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1846,(R Z6186 u74 74),Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z7094,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z3872,Z275,Z275⟩,⟨(R u32 Z1215 32),Z5369,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2015 119),Z6464,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2984,(R Z7254 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4745,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1452 96),Z5747,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),Z6741,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7595,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4911,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u32 Z1633 32),Z5991,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R Z6905 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3432,Z7801,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3719,Z160,Z160⟩,⟨(R (R Z1093 u81 81) u117 117),Z5189,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6230 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),Z7128,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z297,Z4020,Z297,Z297⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5400,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2045 48),Z6538,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3011,(R Z7291 u74 74),Z3011,Z3011⟩⟩,⟨⟨(R u75 Z556 75),Z4774,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z5784,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨Z2227,Z6797,Z2227,Z2227⟩,⟨Z3207,Z7632,Z3207,Z3207⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4929,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1654 96),Z6048,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6958,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3491⟩⟩,⟨⟨⟨Z181,Z3774,Z181,Z181⟩,⟨(R u118 Z1134 118),Z5237,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1931,Z6392,Z1931,Z1931⟩,⟨(R u119 Z2821 119),Z7156,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z340,Z4212,Z340,Z340⟩,⟨(R Z1359 u74 74),Z5474,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2086,Z6598,Z2086,Z2086⟩,⟨Z3052,Z7511,Z3052,Z3052⟩⟩,⟨⟨(R u75 Z600 75),Z4805,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1549 96),Z5849,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6839,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7670,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z936,Z5013,Z936,Z936⟩,⟨Z1750,(R Z6102 u74 74),Z1750,Z1750⟩,⟨(R u48 Z2457 48),Z6999,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3849,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u119 Z1178 119),Z5318,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u118 Z1967 118),Z6423,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 Z2876 119),(R Z7218 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z360,Z4644,Z360,Z360⟩,⟨(R u75 Z1403 75),Z5649,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2145,Z6712,Z2145,Z2145⟩,⟨Z3111,Z7550,Z3111,Z3111⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4870,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1599 96),Z5907,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,Z6868,Z2326,Z2326⟩,⟨Z3357,Z7752,Z3357,Z3357⟩⟩,⟨⟨Z992,Z5063,Z992,Z992⟩,⟨Z1799,Z6141,Z1799,Z1799⟩,⟨(R u112 Z2481 112),(R Z7041 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3668,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1042,Z5105,Z1042,Z1042⟩,⟨Z1859,(R Z6195 u74 74),Z1859,Z1859⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7099,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z284,Z3876,Z284,Z284⟩,⟨(R u96 Z1229 96),Z5374,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2019 119),Z6468,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2991,(R Z7258 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z466 9),Z4752,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1466,Z5751,Z1466,Z1466⟩,⟨(R Z2188 u74 74),(R Z6750 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7602,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u75 Z767 75),Z4916,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1639 32),Z5998,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2363 48),(R Z6910 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,Z7817,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3758,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1100,Z5208,Z1100,Z1100⟩,⟨Z1901,Z6354,Z1901,Z1901⟩,⟨(R u118 Z2774 118),Z7135,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z308,Z4068,Z308,Z308⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z6544,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3021 u51 51),Z7492,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4778,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1519,Z5788,Z1519,Z1519⟩,⟨(R u75 Z2231 75),Z6808,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3236 u55 55),Z7649,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4934,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z6061,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),Z6963,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3498⟩⟩,⟨⟨⟨Z185,Z3799,Z185,Z185⟩,⟨(R u118 Z1140 118),Z5261,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1950 u54 54),Z6400,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 Z2831 119),Z7172,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z346,Z4276,Z346,Z346⟩,⟨(R (R Z1383 u11 11) u25 25),Z5522,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u9 Z2096 9),Z6620,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u52 Z3067 52),Z7528,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u77 Z647 77),Z4817,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1559 96),Z5857,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z6846,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3322,Z7686,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5030,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1760,Z6116,Z1760,Z1760⟩,⟨(R u48 Z2465 48),Z7007,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3568⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3855,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1188,Z5336,Z1188,Z1188⟩,⟨Z1977,Z6444,Z1977,Z1977⟩,⟨(R u49 Z2904 49),(R Z7225 u74 74),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z379,Z4720,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5669,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,Z6721,Z2153,Z2153⟩,⟨Z3115,Z7566,Z3115,Z3115⟩⟩,⟨⟨(R Z694 u13 13),Z4881,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1603 96),Z5958,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2330 77),(R Z6884 u74 74),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3378,Z7768,Z3378,Z3378⟩⟩,⟨⟨(R u52 Z999 52),Z5067,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1815,Z6158,Z1815,Z1815⟩,⟨(R u112 Z2485 112),(R Z7046 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32537 ok32537)
