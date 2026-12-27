import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s28630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297870665461944008728) (lf 57349) (lf 57349)) (node (lf 855780697969049742) (lf 9371927876426256826426) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 738665108095582216) (lf 7583965201) (lf 7583965201)) (node (lf 9372081034555501002938) (lf 137447141654550) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1171471) (lf 9298086838244058185752) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 88520082178060) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 738667307118837772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 7305658340891777351716) (lf 3293455) (lf 3293455))) (node (node (lf 50029859659787) (lf 9150341752166807830558) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564861) (lf 882795697723179044) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 909805195020681230) (lf 1810593) (lf 1810593)) (node (lf 3522881) (lf 9002893904764476096550) (lf 3522881) (lf 3522881))) (node (node (lf 3691372583) (lf 8043591156435308150824) (lf 3691372583) (lf 3691372583)) (node (lf 1486237360290627659) (lf 108862456643654) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8523751535) (lf 91262015455254) (lf 8523751535) (lf 8523751535)) (node (lf 3187075) (lf 9224263857341322543172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 9371702677753190219800) (lf 2617434119) (lf 2617434119)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 64327403610195) (lf 747672310437429256) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664527069) (lf 891803990382395418) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26939175854089) (lf 8855148809891132719132) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705696443) (lf 141296774529038) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820749) (lf 9002749775282748817420) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 1125990074983792676) (lf 3162395) (lf 3162395))) (node (node (lf 10478164998020239958028) (lf 7600878300367170224158) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 882796797234806822) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9224110705267177717774) (lf 15906676933) (lf 15906676933)) (node (lf 3260747) (lf 91267384623142) (lf 3260747) (lf 3260747))) (node (node (lf 11342766245) (lf 7896107275837910876200) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 10805428306) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867061) (lf 90167335747606) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441023) (lf 1098986069137719364) (lf 3441023) (lf 3441023)))) (node (node (node (lf 110512261177481) (lf 9297942723055982067736) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622757) (lf 747686057956655112) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 9224254817156718952456) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056893) (lf 909834881834975258) (lf 1056893) (lf 1056893))) (node (node (lf 1482909) (lf 8043600157037493141532) (lf 1482909) (lf 1482909)) (node (lf 12685058221) (lf 134148203487254) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 1125976880844259340) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 909817292064899108) (lf 3211559) (lf 3211559))) (node (node (lf 104464343359630) (lf 8043681222930297585694) (lf 104464343359630) (lf 104464343359630)) (node (lf 125358554316997) (lf 111061479538738) (lf 125358554316997) (lf 125358554316997)) (node (lf 136355549839560) (lf 78073244827662) (lf 136355549839560) (lf 136355549839560)) (node (lf 3391829) (lf 107760058925106) (lf 3391829) (lf 3391829))) (node (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 10805493870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298262528114529304756) (lf 129749620244502) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 6715425569931664982032) (lf 1098987168515080262) (lf 6715425569931664982032) (lf 6715425569931664982032)))) (node (node (node (lf 24740957921293) (lf 7379535382582227583000) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465954168998) (lf 88520081489932) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901657) (lf 1098953083788886024) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 1098989367538040858) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238889312262) (lf 8855419025868775440412) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325103) (lf 111061479538714) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 738668406630432782) (lf 778333) (lf 778333)) (node (lf 3277107) (lf 1098968476951674916) (lf 3277107) (lf 3277107))) (node (node (lf 29139809902597) (lf 9371927861033094037534) (lf 29139809902597) (lf 29139809902597)) (node (lf 40136939708425) (lf 107762944950340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868428) (lf 909805197436993550) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3342701) (lf 134148203888690) (lf 3342701) (lf 3342701))) (node (node (lf 15906218125) (lf 9371909859828724056118) (lf 15906218125) (lf 15906218125)) (node (lf 122609439694991) (lf 7231763262812585050120) (lf 122609439694991) (lf 122609439694991)) (node (lf 16712114361) (lf 108859570569238) (lf 16712114361) (lf 16712114361)) (node (lf 8043483061248158040088) (lf 1126010965705277514) (lf 8043483061248158040088) (lf 8043483061248158040088))))) (node (node (node (node (lf 2483101701) (lf 6641584554839210524696) (lf 2483101701) (lf 2483101701)) (node (lf 3288702993) (lf 9371900864724097204300) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 74774709747720) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 90163309215770) (lf 2072701) (lf 2072701))) (node (node (lf 43433863553039) (lf 9371909843336049639448) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 141296640376844) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139083) (lf 891789696731136012) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490065) (lf 747687705479266340) (lf 3490065) (lf 3490065))) (node (node (lf 10404368998033204142090) (lf 7895981169550786134046) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 2105535) (lf 141298250694692) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 1098956382188814350) (lf 2105553) (lf 2105553)) (node (lf 3260741) (lf 8707755006783841157158) (lf 3260741) (lf 3260741))) (node (node (lf 11678318759) (lf 7896026211044618059816) (lf 11678318759) (lf 11678318759)) (node (lf 120410416455883) (lf 1062960573539254346) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523735119) (lf 5503139862) (lf 8523735119) (lf 8523735119)) (node (lf 3309947) (lf 909834884787814468) (lf 3309947) (lf 3309947)))) (node (node (node (lf 13745036271623) (lf 7600833261072361553944) (lf 13745036271623) (lf 13745036271623)) (node (lf 168228903354419) (lf 9372081028500401651824) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544200349672429731908) (lf 882780298319118344) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445872513899808129212) (lf 91266847391770) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 82209907429036952849072136) (lf 6420223628153316507676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 10804740118) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 7231871351402665394188) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 882795694300626980) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 7527109338470707314718) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 91270270304294) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15369543845) (lf 747675608972312590) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 9224434977634488516646) (lf 3391821) (lf 3391821))) (node (node (lf 11342766217) (lf 9371864816135868874792) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114897932) (lf 141303619682386) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675407238955171892) (lf 882796790993436694) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 7895891089861657165840) (lf 909835983762571334) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 109962438246537) (lf 7600869289869380583448) (lf 109962438246537) (lf 109962438246537)) (node (lf 1499191) (lf 909815644542287880) (lf 1499191) (lf 1499191)) (node (lf 122060287959238) (lf 891787500929466376) (lf 122060287959238) (lf 122060287959238)) (node (lf 2105597) (lf 107760058925082) (lf 2105597) (lf 2105597))) (node (node (lf 14295474329) (lf 7600896313666168111132) (lf 14295474329) (lf 14295474329)) (node (lf 16980091053) (lf 17247944726) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 891789697536802828) (lf 8523604055) (lf 8523604055)) (node (lf 3522857) (lf 1062939679261343780) (lf 3522857) (lf 3522857))) (node (node (lf 999903581619609742) (lf 8043699237328807100446) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4899528711) (lf 141303082745906) (lf 4899528711) (lf 4899528711)) (node (lf 136355549610152) (lf 882783597793673230) (lf 136355549610152) (lf 136355549610152)) (node (lf 3359067) (lf 1062958370958917682) (lf 3359067) (lf 3359067))) (node (node (lf 11068316686594672459788) (lf 8043618184630142189620) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535523139599) (lf 141303619698804) (lf 44535523139599) (lf 44535523139599)) (node (lf 69827109511223) (lf 891820483057057814) (lf 69827109511223) (lf 69827109511223)) (node (lf 8043681215233716191248) (lf 1126008766682021958) (lf 8043681215233716191248) (lf 8043681215233716191248)))) (node (node (node (lf 42334217805837) (lf 7600959361861928157208) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515577) (lf 738667313360044044) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 7305550241306580729868) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 134148203888666) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210760) (lf 9372026939125384740892) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 10805428250) (lf 12819292319) (lf 12819292319)) (node (lf 1056857) (lf 891790796242731022) (lf 1056857) (lf 1056857)) (node (lf 3391797) (lf 909818389160411174) (lf 3391797) (lf 3391797))) (node (node (lf 1315079681179164676) (lf 7600833269868454576168) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 119310502125765) (lf 141300398473284) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639725) (lf 78072708218894) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457393) (lf 1099008059235991602) (lf 3457393) (lf 3457393))) (node (node (lf 8707709976289488437388) (lf 9372062982216054931510) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936862535504150670) (lf 9002650693891923230728) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 69827377979451) (lf 111058056986646) (lf 69827377979451) (lf 69827377979451)) (node (lf 6420178589958019465240) (lf 134148204118098) (lf 6420178589958019465240) (lf 6420178589958019465240))))) (node (node (node (node (lf 4630814725) (lf 7527028270378879615000) (lf 4630814725) (lf 4630814725)) (node (lf 7583703057) (lf 9372062994310682837068) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 7453223270889304653832) (lf 16174948497) (lf 16174948497)) (node (lf 68727329366109) (lf 90165456699418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 81605370723245044522893318) (lf 6641539521041959993372) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1531963) (lf 88520215904270) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 76973733003276) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227927) (lf 882795691481907236) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 6715425577628246376478) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 141298250924068) (lf 2105533) (lf 2105533)) (node (lf 1990885) (lf 7231862345302922264590) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 909818389697478694) (lf 3293511) (lf 3293511))) (node (node (lf 22542605918217) (lf 7379535391378320605224) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491853515) (lf 141300801060938) (lf 128657491853515) (lf 128657491853515)) (node (lf 111225898279995991998988336) (lf 7919058966) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3416479) (lf 1098986069003223108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666164741) (lf 6862972505321892069400) (lf 22541666164741) (lf 22541666164741)) (node (lf 31339638579237) (lf 141303619682337) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368581) (lf 74774709944328) (lf 14564368581) (lf 14564368581)) (node (lf 115457138711704186634616894) (lf 108856349179930) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 114908697043081) (lf 8043537106642709839900) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 141300398063638) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 747674511339733004) (lf 16980353243) (lf 16980353243)) (node (lf 3440925) (lf 891802891676336164) (lf 3440925) (lf 3440925))) (node (node (lf 34636696870927) (lf 8043618172535514284062) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857246212) (lf 141298385141798) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 974919) (lf 747675611388231694) (lf 974919) (lf 974919)) (node (lf 3539277) (lf 1098969576463302694) (lf 3539277) (lf 3539277))) (node (node (lf 12416524425) (lf 8043744278822639026216) (lf 12416524425) (lf 12416524425)) (node (lf 121509793849541) (lf 141303082762348) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028021) (lf 1062940778772611094) (lf 139104933028021) (lf 139104933028021)) (node (lf 8043483056850111528976) (lf 1062958370959016006) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 1812045835) (lf 7527091320773662916632) (lf 1812045835) (lf 1812045835)) (node (lf 34638307680279) (lf 88519813742600) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 909801899438981128) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 1062958370958917658) (lf 3187075) (lf 3187075))) (node (node (lf 17044108140551) (lf 9150422815860589019164) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341791) (lf 141298250317850) (lf 4228341791) (lf 4228341791)) (node (lf 14967070927) (lf 909804096046317580) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 1125990074984054820) (lf 3457325) (lf 3457325))) (node (node (lf 270361) (lf 8043735266125826129950) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 10805493810) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 7453376396575170412558) (lf 16846250187) (lf 16846250187)) (node (lf 3440993) (lf 111056177938482) (lf 3440993) (lf 3440993))) (node (node (lf 11879686309) (lf 8043618185729653817398) (lf 11879686309) (lf 11879686309)) (node (lf 52232104534031) (lf 630578716099051528) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523800663) (lf 1098986069003108374) (lf 8523800663) (lf 8523800663)) (node (lf 6198808653873847435288) (lf 111058593923146) (lf 6198808653873847435288) (lf 6198808653873847435288)))) (node (node (node (lf 112711552868493) (lf 9150485864056349065240) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 88520081686540) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 9002650696090946486284) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 129750291808282) (lf 3383707) (lf 3383707))) (node (node (lf 972878685320454280) (lf 6715371534432717832222) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 10805493786) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 78072707727374) (lf 1827037) (lf 1827037)) (node (lf 3506487) (lf 1098969576328544294) (lf 3506487) (lf 3506487))) (node (node (lf 125906229469349) (lf 7600842277067709333544) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125705) (lf 108862456348742) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590605) (lf 9003074035555431710734) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309941) (lf 137447141654578) (lf 3309941) (lf 3309941))) (node (node (lf 61027123585039) (lf 8043708259921224646714) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436465225) (lf 74770146312200) (lf 5436465225) (lf 5436465225)) (node (lf 1702429936633724986) (lf 7382646806) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 7379409281792660979736) (lf 137447141720146) (lf 7379409281792660979736) (lf 7379409281792660979736))))) (node (node (node (node (lf 4764803079) (lf 8043537104443686584344) (lf 4764803079) (lf 4764803079)) (node (lf 11879702673) (lf 9372026969911710318676) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 9002749773083725561864) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792889672658288700) (lf 90167872618522) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 113261375783055) (lf 7526983236581629083676) (lf 113261375783055) (lf 113261375783055)) (node (lf 67623924949019) (lf 909815644944941070) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869909) (lf 7453223273088327909388) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 1062939679261081636) (lf 3424537) (lf 3424537))) (node (node (lf 10478020867438799962124) (lf 8043591150937750011934) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1450145) (lf 141298250989604) (lf 1450145) (lf 1450145)) (node (lf 2007269) (lf 8707601871202370748430) (lf 2007269) (lf 2007269)) (node (lf 3457353) (lf 909818392113397798) (lf 3457353) (lf 3457353))) (node (node (lf 10920724719606218129416) (lf 8043618178033072422952) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928820162635) (lf 141300801126474) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846332147) (lf 891802890870751254) (lf 16846332147) (lf 16846332147)) (node (lf 3539325) (lf 9003074065242245660740) (lf 3539325) (lf 3539325)))) (node (node (node (lf 40134926082057) (lf 7822203197156533583896) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 1157502079175065608) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 882780299258789896) (lf 1761367) (lf 1761367)) (node (lf 1153061709118423230) (lf 7382384666) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 7674638256168252833928) (lf 8043564128240474112028) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 10805198870) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 909804095509250060) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 891802894092255268) (lf 3178789) (lf 3178789))) (node (node (lf 52228882882575) (lf 9371783745845017919518) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026937276964864197) (lf 141298385207334) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16712081609) (lf 78070828908558) (lf 16712081609) (lf 16712081609)) (node (lf 3227987) (lf 107757643006002) (lf 3227987) (lf 3227987))) (node (node (lf 12483674284) (lf 8043618180232095678508) (lf 12483674284) (lf 12483674284)) (node (lf 121509793849485) (lf 1157562559026380908) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298276040563618513108) (lf 107756703334422) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 7526983229984559317008) (lf 1126008766681727046) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 5033385995) (lf 8043600154838469885976) (lf 5033385995) (lf 5033385995)) (node (lf 34638307581975) (lf 141296371941384) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 1062924286232985608) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 1126008766681628698) (lf 3252619) (lf 3252619))) (node (node (lf 47830836371463) (lf 8043699236229295472668) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341879) (lf 107762944606234) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 1098955282677645324) (lf 17114587351) (lf 17114587351)) (node (lf 3326257) (lf 9224434976534976888868) (lf 3326257) (lf 3326257))) (node (node (lf 1319065) (lf 9371909846634584522782) (lf 1319065) (lf 1319065)) (node (lf 14362984647) (lf 107762944720964) (lf 14362984647) (lf 14362984647)) (node (lf 68727060930637) (lf 9002902898769591320590) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 111058593857586) (lf 3539297) (lf 3539297))) (node (node (lf 11611185293) (lf 9371864823832450269238) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 639585915353808904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 113643749955258445950812216) (lf 108857154650134) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 7379400274593406222360) (lf 111058594152522) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 112161729937549) (lf 7822347312344609701912) (lf 112161729937549) (lf 112161729937549)) (node (lf 8120639529) (lf 909815644810723340) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905995) (lf 76971317051404) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 134148338384922) (lf 3162383) (lf 3162383))) (node (node (lf 32437539397643) (lf 7600815249972386922526) (lf 32437539397643) (lf 32437539397643)) (node (lf 1056829) (lf 1157516374705487908) (lf 1056829) (lf 1056829)) (node (lf 1826977) (lf 747675606019424270) (lf 1826977) (lf 1826977)) (node (lf 3408193) (lf 7453367402570055188518) (lf 3408193) (lf 3408193))) (node (node (lf 125356406538405) (lf 7379508369780556333096) (lf 125356406538405) (lf 125356406538405)) (node (lf 13490495625) (lf 108860309094470) (lf 13490495625) (lf 13490495625)) (node (lf 8855504637150434525356) (lf 1125977980356378638) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3449251) (lf 8707755023276515573828) (lf 3449251) (lf 3449251))) (node (node (lf 11879702671) (lf 9371909862027747311674) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 1062924286098063368) (lf 7583965261) (lf 7583965261)) (node (lf 139105067032763) (lf 1099008059235991574) (lf 139105067032763) (lf 139105067032763)) (node (lf 7895918115857467949080) (lf 137447141720174) (lf 7895918115857467949080) (lf 7895918115857467949080)))))) (node (node (node (node (node (lf 90117) (lf 9371657641756916432920) (lf 90117) (lf 90117)) (node (lf 3288719377) (lf 9372026955618059157562) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 74770146344968) (lf 14027448525) (lf 14027448525)) (node (lf 9372081034554964132026) (lf 134148338384918) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 17043571204107) (lf 9371873814539030609944) (lf 17043571204107) (lf 17043571204107)) (node (lf 16711622839) (lf 141296640311308) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 747674506507796492) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 7453232293481722200100) (lf 3408145) (lf 3408145))) (node (node (lf 50031738740763) (lf 6862963501421172195358) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 1157532867380150308) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 78070828711950) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 882796794349125670) (lf 3547567) (lf 3547567))) (node (node (lf 10846928735012546469894) (lf 7379517376979811090472) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486230763086635018) (lf 141300532691014) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 7584210991) (lf 3355656214) (lf 7584210991) (lf 7584210991)) (node (lf 3219847) (lf 909834882371895364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 6420241640352802766872) (lf 4764917767) (lf 4764917767)) (node (lf 11879653521) (lf 9372081014206750490710) (lf 11879653521) (lf 11879653521)) (node (lf 51132995625029) (lf 747672312316477448) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664527037) (lf 909818389160312858) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 44531361898505) (lf 9150296715071022415900) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 1098966829294845966) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 738667312621846540) (lf 8389369941) (lf 8389369941)) (node (lf 3195163) (lf 7305793448880598712356) (lf 3195163) (lf 3195163))) (node (node (lf 12684861581) (lf 8043600158137004769310) (lf 12684861581) (lf 12684861581)) (node (lf 46734412161093) (lf 1157532867514368038) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 747675606824828942) (lf 15906676901) (lf 15906676901)) (node (lf 3293515) (lf 1125991174495682598) (lf 3293515) (lf 3293515))) (node (node (lf 11879653543) (lf 8043681228427855724584) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 8657944658) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 1098968476816801814) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539327) (lf 9224471022924181962820) (lf 3539327) (lf 3539327)))) (node (node (node (lf 110512261243017) (lf 9371729699350954491928) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058213) (lf 88519813251080) (lf 12685058213) (lf 12685058213)) (node (lf 65427317907479) (lf 891787498513547272) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056889) (lf 107757643005978) (lf 1056889) (lf 1056889))) (node (node (lf 1745053) (lf 9371765730346996776988) (lf 1745053) (lf 1745053)) (node (lf 12685058205) (lf 134151224066070) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 7305793435686459179020) (lf 6376087631) (lf 6376087631)) (node (lf 3260711) (lf 9002920925262728740900) (lf 3260711) (lf 3260711))) (node (node (lf 122056529404046) (lf 9150485867354883948574) (lf 122056529404046) (lf 122056529404046)) (node (lf 1630279) (lf 141300800766002) (lf 1630279) (lf 1630279)) (node (lf 136355549839528) (lf 1125977980355887118) (lf 136355549839528) (lf 136355549839528)) (node (lf 3424597) (lf 1126007667169984562) (lf 3424597) (lf 3424597))) (node (node (lf 59926672416805) (lf 9371756733043346669614) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132620) (lf 17247944814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298276040562678857908) (lf 7382384662) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 7896026197850478526480) (lf 108859570896966) (lf 7896026197850478526480) (lf 7896026197850478526480)))) (node (node (node (lf 42333143965709) (lf 7600896311467144855576) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465954168998) (lf 76974471200780) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564384981) (lf 639588114377064460) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 111058593857562) (lf 3326211) (lf 3326211))) (node (node (lf 10256777044239291965446) (lf 9150566931048665137180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325087) (lf 10805198874) (lf 12819325087) (lf 12819325087)) (node (lf 761945) (lf 747675606019391502) (lf 761945) (lf 761945)) (node (lf 3309875) (lf 1125990074984349732) (lf 3309875) (lf 3309875))) (node (node (lf 10773132750418941878276) (lf 9372026940224896368670) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12101460473106039095364) (lf 141300398407748) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1639378441600868396) (lf 9002920913168100835342) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3285391) (lf 7919517746) (lf 3285391) (lf 3285391))) (node (node (lf 97318390243469) (lf 9298140897932261146678) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439662223) (lf 7305550239107557474312) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153058410180837560) (lf 1126008766681628694) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 9371648634557661675544) (lf 129749754937426) (lf 9371648634557661675544) (lf 9371648634557661675544))))) (node (node (node (node (lf 4630585349) (lf 6715371531134182948888) (lf 4630585349) (lf 4630585349)) (node (lf 7583703085) (lf 9371909871923351961676) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 6125057697579801018376) (lf 14027432137) (lf 14027432137)) (node (lf 68727732084845) (lf 882795691481792538) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 81604190059559036492267526) (lf 9372026936926361485336) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416524441) (lf 88520215707662) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 76971317084172) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 9002758795676143108132) (lf 3522833) (lf 3522833))) (node (node (lf 10404369013426501156891) (lf 8043555122140730982430) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548473) (lf 1062939682818326564) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 78073244631054) (lf 1712289) (lf 1712289)) (node (lf 3293509) (lf 891803993067012134) (lf 3293509) (lf 3293509))) (node (node (lf 12215189671) (lf 8043600163634562908200) (lf 12215189671) (lf 12215189671)) (node (lf 129207314800843) (lf 1157554860163170378) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523735087) (lf 129749620047894) (lf 8523735087) (lf 8523735087)) (node (lf 3342715) (lf 9224281871739832057924) (lf 3342715) (lf 3342715)))) (node (node (node (lf 13745036271621) (lf 7895981166252251250712) (lf 13745036271621) (lf 13745036271621)) (node (lf 168229171789875) (lf 9372081032898448162936) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544308438262711230546) (lf 74772294025224) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445872510601273245884) (lf 1098969576328445978) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 82209907429036952849055752) (lf 6862945485923151052828) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 141298250317846) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 7305658327697637818380) (lf 8389369885) (lf 8389369885)) (node (lf 3326235) (lf 882795694837497892) (lf 3326235) (lf 3326235))) (node (node (lf 17044242358287) (lf 7600896314765679738910) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953868503918762827780) (lf 141298384912422) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 974959) (lf 8707610878401625505806) (lf 974959) (lf 974959)) (node (lf 3440973) (lf 1098969576329035814) (lf 3440973) (lf 3440973))) (node (node (lf 101716168319113) (lf 7822347321140702724136) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 10805493842) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664576213) (lf 891803990382395414) (lf 139104664576213) (lf 139104664576213)) (node (lf 5829873768000938803216) (lf 9002920943954426413126) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 109962438312073) (lf 7896017195049270280216) (lf 109962438312073) (lf 109962438312073)) (node (lf 31339772796951) (lf 88519813513224) (lf 31339772796951) (lf 31339772796951)) (node (lf 122060287959238) (lf 9224263824355973709832) (lf 122060287959238) (lf 122060287959238)) (node (lf 2105593) (lf 1126007667169984538) (lf 2105593) (lf 2105593))) (node (node (lf 14295670937) (lf 7822257242551085383708) (lf 14295670937) (lf 14295670937)) (node (lf 16980091037) (lf 137449758998550) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 891789699415851020) (lf 8523604047) (lf 8523604047)) (node (lf 3375405) (lf 90167336124452) (lf 3375405) (lf 3375405))) (node (node (lf 1318945) (lf 9371864810638310735902) (lf 1318945) (lf 1318945)) (node (lf 5839118407) (lf 10805428274) (lf 5839118407) (lf 5839118407)) (node (lf 16846266603) (lf 882783599672721422) (lf 16846266603) (lf 16846266603)) (node (lf 3318163) (lf 108859033698354) (lf 3318163) (lf 3318163))) (node (node (lf 11068532865974057410572) (lf 9371864822732938641460) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535523106831) (lf 1157562559563251828) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147479) (lf 909834881834975254) (lf 8121147479) (lf 8121147479)) (node (lf 9371864802941729341456) (lf 1062960569982271562) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 81000833945388945089052676) (lf 7822320290746845429784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825655861) (lf 1157515273583230988) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 7453124193896525578252) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 7919517722) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028833030774792) (lf 6346436652957855711262) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 17247879194) (lf 17114325175) (lf 17114325175)) (node (lf 729121) (lf 909805195020648462) (lf 729121) (lf 729121)) (node (lf 3424565) (lf 91264968441894) (lf 3424565) (lf 3424565))) (node (node (lf 1315079681447600132) (lf 6641611585233067819048) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13490512069) (lf 1126007669787672644) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091597) (lf 1098956382189273102) (lf 139104396091597) (lf 139104396091597)) (node (lf 3482023) (lf 129750291808306) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 9372080996614564446262) (lf 1433647) (lf 1433647)) (node (lf 999913480378728590) (lf 639585921796259848) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727731871803) (lf 1098989367538040854) (lf 68727731871803) (lf 68727731871803)) (node (lf 6641539518842936737816) (lf 7919747154) (lf 6641539518842936737816) (lf 6641539518842936737816))))) (node (node (node (node (lf 1006706695) (lf 7600815246673852039192) (lf 1006706695) (lf 1006706695)) (node (lf 91882494582086001678942224) (lf 9372081008709192351820) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 50033618231379) (lf 738665111182671880) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329366077) (lf 1062939679260966938) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 113811198713999) (lf 6715326497336932417564) (lf 113811198713999) (lf 113811198713999)) (node (lf 33539064487963) (lf 882794047180668942) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453719216330) (lf 6125057699778824273932) (lf 137453719216330) (lf 137453719216330)) (node (lf 3277079) (lf 891802890870865956) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025421) (lf 6862999530218191224862) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 1098968479837356068) (lf 1515697) (lf 1515697)) (node (lf 1990891) (lf 7305649321597894688782) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 8707773021182350671910) (lf 3342663) (lf 3342663))) (node (node (lf 26940786647049) (lf 7600896320263237877800) (lf 26940786647049) (lf 26940786647049)) (node (lf 128657491869899) (lf 1098989370558283850) (lf 128657491869899) (lf 128657491869899)) (node (lf 13577380161132323012656) (lf 747687700647411734) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3441021) (lf 107760059039812) (lf 3441021) (lf 3441021)))) (node (node (node (lf 22541666230281) (lf 7379481339386699038744) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864371) (lf 134151224172660) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832804037) (lf 1125974681821003784) (lf 14832804037) (lf 14832804037)) (node (lf 115457138711704186097745982) (lf 111055640870938) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7674566190327676371080) (lf 6862963500321660567580) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 108862456250390) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 9002758782482003574796) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 8707755005684329529380) (lf 3473693) (lf 3473693))) (node (node (lf 52228882915343) (lf 8855274911780210950174) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 1098969579348983846) (lf 117111747322053) (lf 117111747322053)) (node (lf 974887) (lf 882783596854001678) (lf 974887) (lf 974887)) (node (lf 3359055) (lf 1125991174495977510) (lf 3359055) (lf 3359055))) (node (node (lf 6789194545579406164104) (lf 9150548923247225389096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871749) (lf 1157559260491448428) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905641074869) (lf 91266847391766) (lf 136905641074869) (lf 136905641074869)) (node (lf 6346391609265000529936) (lf 108859033796678) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 5033271307) (lf 7600878297068635340824) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 1098966828892192776) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 74774173335560) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 108859033698330) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 9297996768450533867548) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341883) (lf 91270269943834) (lf 8523341883) (lf 8523341883)) (node (lf 17114587355) (lf 909804097925365772) (lf 17114587355) (lf 17114587355)) (node (lf 3506477) (lf 1062939679395774500) (lf 3506477) (lf 3506477))) (node (node (lf 270353) (lf 8855392005370522796062) (lf 270353) (lf 270353)) (node (lf 117661570236615) (lf 17247944754) (lf 117661570236615) (lf 117661570236615)) (node (lf 2056427) (lf 891790797048430606) (lf 2056427) (lf 2056427)) (node (lf 3473761) (lf 1062960569982206002) (lf 3473761) (lf 3473761))) (node (node (lf 11879686285) (lf 9297996782744185028662) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556239) (lf 6124949611188743929864) (lf 61028197556239) (lf 61028197556239)) (node (lf 8523800631) (lf 107760058925078) (lf 8523800631) (lf 8523800631)) (node (lf 6420169582758764707864) (lf 9003074068540780544074) (lf 6420169582758764707864) (lf 6420169582758764707864)))) (node (node (node (lf 112711552966797) (lf 9298059816646293913624) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 882794047046451212) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 639588120819515404) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 134148204118042) (lf 3211529) (lf 3211529))) (node (node (lf 17044376608779) (lf 6862945487022662680606) (lf 17044376608779) (lf 17044376608779)) (node (lf 9371806279240076607646) (lf 17247944730) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827033) (lf 1098956382188781582) (lf 1827033) (lf 1827033)) (node (lf 3359035) (lf 91267384360998) (lf 3359035) (lf 3359035))) (node (node (lf 125906229502117) (lf 7895990182247599030312) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512009) (lf 1157554859894734918) (lf 13490512009) (lf 13490512009)) (node (lf 139104127393965) (lf 1062927585304739854) (lf 139104127393965) (lf 139104127393965)) (node (lf 3252619) (lf 134148338384946) (lf 3252619) (lf 3252619))) (node (node (lf 11142328850567662002190) (lf 8043735281518988918842) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965263) (lf 882780298318888968) (lf 7583965263) (lf 7583965263)) (node (lf 140204713140467) (lf 134148203888662) (lf 140204713140467) (lf 140204713140467)) (node (lf 7526983234382605828120) (lf 1099008059236008044) (lf 7526983234382605828120) (lf 7526983234382605828120))))) (node (node (node (node (lf 1543626759) (lf 8855193843688383250456) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 9298276022413756923988) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 738665113598590984) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792889672121417788) (lf 1125990074983677978) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 113261375897743) (lf 7822131141761518780444) (lf 113261375897743) (lf 113261375897743)) (node (lf 94905178124558541550665754) (lf 88520216166414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 738667310205927436) (lf 6241869901) (lf 6241869901)) (node (lf 3473689) (lf 90167335862308) (lf 3473689) (lf 3473689))) (node (node (lf 10478164982626875817996) (lf 6863008537417445982238) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2105521) (lf 1125990077601628196) (lf 2105521) (lf 2105521)) (node (lf 1876165) (lf 738668411596603406) (lf 1876165) (lf 1876165)) (node (lf 3162443) (lf 1062940778772971558) (lf 3162443) (lf 3162443))) (node (node (lf 97318121824421) (lf 7527172394363048755240) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 1126010968322555978) (lf 59928551710789) (lf 59928551710789)) (node (lf 16779215091) (lf 909817289648668694) (lf 16779215091) (lf 16779215091)) (node (lf 3359103) (lf 1098986069003452484) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79790579942186610048679940) (lf 7895990173451506008088) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11363464596172608782372) (lf 725157614459142152) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232641470535) (lf 882780301137838088) (lf 52232641470535) (lf 52232641470535)) (node (lf 140754602934462) (lf 134148203626522) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1286297) (lf 8043591149838238384156) (lf 1286297) (lf 1286297)) (node (lf 12685107373) (lf 129753177489430) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 76971317280780) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 9224263839749136498724) (lf 3260709) (lf 3260709))) (node (node (lf 52231030431767) (lf 7527172388865490616350) (lf 52231030431767) (lf 52231030431767)) (node (lf 116561924391109) (lf 107762944606258) (lf 116561924391109) (lf 116561924391109)) (node (lf 16712081577) (lf 1062927584633176078) (lf 16712081577) (lf 16712081577)) (node (lf 3277139) (lf 1062957271447273522) (lf 3277139) (lf 3277139))) (node (node (lf 15704899756) (lf 9371864818334892130348) (lf 15704899756) (lf 15704899756)) (node (lf 130305886871693) (lf 134148204118049) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298276040563618513076) (lf 108856349179926) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 7895918111459421437968) (lf 1062958371093446726) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 1155085) (lf 9150404799263056248856) (lf 1155085) (lf 1155085)) (node (lf 65425170161687) (lf 1125988426656464904) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973385241) (lf 1062924286769856520) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 111056177938458) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 9371864809538799108124) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 107760797122586) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1062926485793112076) (lf 14967038111) (lf 14967038111)) (node (lf 3162419) (lf 1098968476817408036) (lf 3162419) (lf 3162419))) (node (node (lf 1319057) (lf 8855419026968287068190) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 141300398178372) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 891790799464349710) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178861) (lf 1126010965704917042) (lf 3178861) (lf 3178861))) (node (node (lf 15906218149) (lf 7896134305132256542774) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300615) (lf 6051171642093026263048) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872528070710259286072) (lf 1062958370958917654) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 7526974227183351070744) (lf 1126010965705211978) (lf 7526974227183351070744) (lf 7526974227183351070744)))) (node (node (node (lf 918828892453732493) (lf 7896134288639582126104) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 88520081948684) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195859) (lf 1062926485121318924) (lf 67626341195859) (lf 67626341195859)) (node (lf 3211535) (lf 137447141720090) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442059) (lf 7822176178857304195102) (lf 50029725442059) (lf 50029725442059)) (node (lf 466993) (lf 90170758414372) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 78068681228302) (lf 1810649) (lf 1810649)) (node (lf 3440961) (lf 882796791933206566) (lf 3440961) (lf 3440961))) (node (node (lf 125356406571173) (lf 7600869298665473605672) (lf 125356406571173) (lf 125356406571173)) (node (lf 7969930299079227113608) (lf 141300532625478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9298240007368015970476) (lf 1098956382323769358) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3473785) (lf 891820485741428804) (lf 3473785) (lf 3473785))) (node (node (lf 12819226791) (lf 8855419042361449857082) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 74774172844040) (lf 5436448785) (lf 5436448785)) (node (lf 138005018534075) (lf 129750291808278) (lf 138005018534075) (lf 138005018534075)) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 141837671120900) (lf 6346436649659320827928) (lf 141837671120900) (lf 141837671120900)) (node (lf 7583703087) (lf 9372062984415078187066) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 882780298318921736) (lf 14027448521) (lf 14027448521)) (node (lf 9298289549712696230074) (lf 137447141720086) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 25840603766799) (lf 7896161310237346398232) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 1157559254048997388) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 76969169600524) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 747687703600218148) (lf 3440913) (lf 3440913))) (node (node (lf 50031738707979) (lf 7379472335485979164702) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564849) (lf 909817295487451172) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 1062927584632979470) (lf 2105561) (lf 2105561)) (node (lf 3178821) (lf 7453376409769309945894) (lf 3178821) (lf 3178821))) (node (node (lf 100617059377319) (lf 7600878305864728363048) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360156401674) (lf 111061479604298) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69826572574799) (lf 107756703137814) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244411) (lf 909834884250943556) (lf 3244411) (lf 3244411)))) (node (node (node (lf 4765048839) (lf 7379472332187444281368) (lf 4765048839) (lf 4765048839)) (node (lf 16174686377) (lf 9372026973210245202010) (lf 16174686377) (lf 16174686377)) (node (lf 64327672045651) (lf 9002758780282980319240) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445872513900345131196) (lf 91264968343578) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 82209907356971112272592904) (lf 9297870667660967264284) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124085) (lf 88520216461326) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 9224110704167666089996) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 7453367401470543560740) (lf 3244315) (lf 3244315))) (node (node (lf 14832345229) (lf 9371765731446508404766) (lf 14832345229) (lf 14832345229)) (node (lf 42336097181701) (lf 891803996489564198) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547845) (lf 7231871352502177021966) (lf 16443547845) (lf 16443547845)) (node (lf 3342667) (lf 9003074048749571244070) (lf 3342667) (lf 3342667))) (node (node (lf 101716168335497) (lf 9150485872852442087464) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344237589254090412032012) (lf 17247879250) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329169461) (lf 90167872618518) (lf 68727329169461) (lf 68727329169461)) (node (lf 6715299469142098378768) (lf 909835981883523142) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 92369178460297) (lf 6715425574329711493144) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443154597) (lf 882794046778015752) (lf 16443154597) (lf 16443154597)) (node (lf 65426780905495) (lf 891787500392595464) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056881) (lf 107759522054170) (lf 1056881) (lf 1056881))) (node (node (lf 1745077) (lf 7379535384781250838556) (lf 1745077) (lf 1745077)) (node (lf 16980091061) (lf 134149076582422) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 882782498282045452) (lf 8523604059) (lf 8523604059)) (node (lf 3424553) (lf 909817292601770020) (lf 3424553) (lf 3424553))) (node (node (lf 122058542678175) (lf 9298059819944828796958) (lf 122058542678175) (lf 122058542678175)) (node (lf 5302198343) (lf 10805198898) (lf 5302198343) (lf 5302198343)) (node (lf 131956697792680) (lf 7305793436785970806798) (lf 131956697792680) (lf 131956697792680)) (node (lf 3539285) (lf 909835981346619442) (lf 3539285) (lf 3539285))) (node (node (lf 59927477723173) (lf 9372062977818008420398) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898083468) (lf 141304022384750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523817079) (lf 134148203626518) (lf 8523817079) (lf 8523817079)) (node (lf 9371765723749927010320) (lf 1126008766681956422) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 42334217707533) (lf 7896044216647034552344) (lf 42334217707533) (lf 42334217707533)) (node (lf 12752191671) (lf 141296639623180) (lf 12752191671) (lf 12752191671)) (node (lf 14564384969) (lf 6051171644292049518604) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 129749620506650) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 9298140883638609985564) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 17247649818) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 78068681195534) (lf 761937) (lf 761937)) (node (lf 3326259) (lf 882796790993535014) (lf 3326259) (lf 3326259))) (node (node (lf 1315079681447624741) (lf 9372080983420424912926) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12101460473106039078920) (lf 1157559257807093828) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1639371844329504812) (lf 909805197973864462) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3408241) (lf 137447141425202) (lf 3408241) (lf 3408241))) (node (node (lf 103915460010125) (lf 9371927874227233570870) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378728646) (lf 639585919380340744) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2056315) (lf 111056177938454) (lf 2056315) (lf 2056315)) (node (lf 6198817661073102192664) (lf 1099008059235991634) (lf 6198817661073102192664) (lf 6198817661073102192664))))) (node (node (node (node (lf 2483134469) (lf 6862945483724127797272) (lf 2483134469) (lf 2483134469)) (node (lf 3288670225) (lf 9371927886321861476428) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 738665109035188232) (lf 14027432081) (lf 14027432081)) (node (lf 68727732084829) (lf 891802890870751258) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 81605370651179753903570950) (lf 6198817663272125448220) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16711622825) (lf 738678859104550926) (lf 16711622825) (lf 16711622825)) (node (lf 122060556427466) (lf 76973196132364) (lf 122060556427466) (lf 122060556427466)) (node (lf 3162391) (lf 747687706016137252) (lf 3162391) (lf 3162391))) (node (node (lf 10404369013426366930954) (lf 7379481342685233922078) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548465) (lf 1157554857613033508) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 6125057700878335901710) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342661) (lf 9002902911963730853926) (lf 3342661) (lf 3342661))) (node (node (lf 12215238823) (lf 9150404808059149271080) (lf 12215238823) (lf 12215238823)) (node (lf 119860593524939) (lf 111061479833674) (lf 119860593524939) (lf 119860593524939)) (node (lf 1974385) (lf 7382188054) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 1062957271447388228) (lf 3375485) (lf 3375485)))) (node (node (node (lf 22541129293829) (lf 6641611576436974796824) (lf 22541129293829) (lf 22541129293829)) (node (lf 168229171806259) (lf 88520082333708) (lf 168229171806259) (lf 168229171806259)) (node (lf 12544308438262509879364) (lf 1062924286098292744) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69827243729007) (lf 91267384262682) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 79724190736521) (lf 7379454319987958022172) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 91270269943830) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 747674509460684812) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 9224254832549881741348) (lf 3375389) (lf 3375389))) (node (node (lf 34636696870935) (lf 7822257243650597011486) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459208065542299652) (lf 1157554857747251238) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 909383) (lf 747675610851360782) (lf 909383) (lf 909383)) (node (lf 3457357) (lf 91267384852518) (lf 3457357) (lf 3457357))) (node (node (lf 12416524453) (lf 9150512894450206359592) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323595) (lf 17247944786) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664576181) (lf 909818389160312854) (lf 139104664576181) (lf 139104664576181)) (node (lf 6715317483540607893520) (lf 909835984299442246) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 900812294652559497) (lf 6863008534118911098904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772698647) (lf 1062938031873163272) (lf 31339772698647) (lf 31339772698647)) (node (lf 14899937495) (lf 909801897023062024) (lf 14899937495) (lf 14899937495)) (node (lf 2105585) (lf 909835981346619418) (lf 2105585) (lf 2105585))) (node (node (lf 14295670941) (lf 8043618171436002656284) (lf 14295670941) (lf 14295670941)) (node (lf 1564735) (lf 90170758299674) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 9002902897670079692812) (lf 8523603999) (lf 8523603999)) (node (lf 3391789) (lf 1098968476817178660) (lf 3391789) (lf 3391789))) (node (node (lf 270367) (lf 7896134291938117009438) (lf 270367) (lf 270367)) (node (lf 5839052807) (lf 17247879218) (lf 5839052807) (lf 5839052807)) (node (lf 15906726091) (lf 9002893891570336563214) (lf 15906726091) (lf 15906726091)) (node (lf 3375457) (lf 1098987168514752562) (lf 3375457) (lf 3375457))) (node (node (lf 11068532865973856010252) (lf 9298113875234985246772) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028197556295) (lf 137449758998646) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 107757643005974) (lf 8121147447) (lf 8121147447)) (node (lf 9372026932528314974224) (lf 111058057052234) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 81000834017446539126980612) (lf 7896107267041817853976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655849) (lf 747686058225090572) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 639588118403596300) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 129749754937370) (lf 3514795) (lf 3514795))) (node (node (lf 12416393353) (lf 6420223629252828135454) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 134151224066074) (lf 12819226783) (lf 12819226783)) (node (lf 1056849) (lf 78070828679182) (lf 1056849) (lf 1056849)) (node (lf 3506485) (lf 1062940778772709414) (lf 3506485) (lf 3506485))) (node (node (lf 99517413531813) (lf 6715398561528040243240) (lf 99517413531813) (lf 99517413531813)) (node (lf 110514274869385) (lf 1157562556342026308) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 78073245089806) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506545) (lf 134148204118066) (lf 3506545) (lf 3506545))) (node (node (lf 61026184060943) (lf 8043681238323460374586) (lf 61026184060943) (lf 61026184060943)) (node (lf 999913480378695822) (lf 738665108095549448) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827243499579) (lf 111058593857558) (lf 69827243499579) (lf 69827243499579)) (node (lf 6715326495137909162008) (lf 137447141654610) (lf 6715326495137909162008) (lf 6715326495137909162008))))) (node (node (node (node (lf 1543577607) (lf 7822176175558769311768) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 9372026966613175435342) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 8707601867903835865096) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 114852675792889672658419804) (lf 90167335747610) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 95668115996815) (lf 6862900449926877265948) (lf 95668115996815) (lf 95668115996815)) (node (lf 67624059232283) (lf 1157532865903755278) (lf 67624059232283) (lf 67624059232283)) (node (lf 137453853434058) (lf 738667308058443788) (lf 137453853434058) (lf 137453853434058)) (node (lf 3293463) (lf 909817289648783396) (lf 3293463) (lf 3293463))) (node (node (lf 51129237069837) (lf 7379508364282998194206) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 1157559255659610148) (lf 1515681) (lf 1515681)) (node (lf 16242262244) (lf 7453223274187839537166) (lf 16242262244) (lf 16242262244)) (node (lf 3408201) (lf 909818391576526886) (lf 3408201) (lf 3408201))) (node (node (lf 10920724715757726105608) (lf 7822257249148155150376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679437) (lf 1157559258209747018) (lf 1679437) (lf 1679437)) (node (lf 13577380161132188794928) (lf 90163309215766) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3473789) (lf 1126007667170099268) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40133852274697) (lf 7527055291976643887128) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834789) (lf 137449759055994) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443416773) (lf 7305793433487435923464) (lf 16443416773) (lf 16443416773)) (node (lf 115457138711701987074490430) (lf 5503336474) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7674638256168252850316) (lf 8043555121041219354652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 111061479538710) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 747674511876603916) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 891802893555384356) (lf 3490077) (lf 3490077))) (node (node (lf 52231030431771) (lf 9150422816960100646942) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 91267384262689) (lf 125907840344261) (lf 125907840344261)) (node (lf 581671) (lf 891790796242960398) (lf 581671) (lf 581671)) (node (lf 3162451) (lf 891820483057057842) (lf 3162451) (lf 3162451))) (node (node (lf 12550791341) (lf 9372026945722454507560) (lf 12550791341) (lf 12550791341)) (node (lf 112713566560397) (lf 141303082827884) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461493) (lf 1098969576328445974) (lf 139104664461493) (lf 139104664461493)) (node (lf 6715326490739862650896) (lf 1098987168514850886) (lf 6715326490739862650896) (lf 6715326490739862650896)))) (node (node (node (lf 1812062219) (lf 7822239225953552613400) (lf 1812062219) (lf 1812062219)) (node (lf 65424633258023) (lf 1157559253780561928) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 1098953083654389768) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 1098987168514752538) (lf 3219847) (lf 3219847))) (node (node (lf 47830836387863) (lf 9371783744745506291740) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 141298384551962) (lf 4228309039) (lf 4228309039)) (node (lf 14967070879) (lf 909804098462236684) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 9003074047650059616292) (lf 3522861) (lf 3522861))) (node (node (lf 1319071) (lf 9371900839435329765406) (lf 1319071) (lf 1319071)) (node (lf 13826064583) (lf 891820489163980868) (lf 13826064583) (lf 13826064583)) (node (lf 1925323) (lf 8707754993589701623822) (lf 1925323) (lf 1925323)) (node (lf 3490145) (lf 111058056986674) (lf 3490145) (lf 3490145))) (node (node (lf 15906250925) (lf 7896107283534492270646) (lf 15906250925) (lf 15906250925)) (node (lf 61028197523471) (lf 7305541231908302716936) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 1126007667169984534) (lf 69826975031351) (lf 69826975031351)) (node (lf 6715317487938654404632) (lf 1062960570653573194) (lf 6715317487938654404632) (lf 6715317487938654404632)))) (node (node (node (lf 94568470151309) (lf 9371846792941266337816) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120639541) (lf 1157532865769537548) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 747674506507763724) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7919747098) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 7379454321087469649950) (lf 32437673631771) (lf 32437673631771)) (node (lf 499769) (lf 137449758998554) (lf 499769) (lf 499769)) (node (lf 1827025) (lf 78073244598286) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 1125991174495420454) (lf 3350935) (lf 3350935))) (node (node (lf 98967590600869) (lf 9150368779262130241576) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399365) (lf 108859033698337) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167116) (lf 1098956382189502478) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408249) (lf 7453376426261984362564) (lf 3408249) (lf 3408249))) (node (node (lf 11142328850567594819598) (lf 8043744288718243676218) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465169) (lf 891787497707847688) (lf 5436465169) (lf 5436465169)) (node (lf 140204713140459) (lf 7919517718) (lf 140204713140459) (lf 140204713140459)) (node (lf 7600770210677578252312) (lf 1126029657402884204) (lf 7600770210677578252312) (lf 7600770210677578252312))))) (node (node (node (node (lf 2617368583) (lf 9150341748868272947224) (lf 2617368583) (lf 2617368583)) (node (lf 11879686313) (lf 9298140915524447191126) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 9224110701968642834440) (lf 1744981) (lf 1744981)) (node (lf 114852675792886373586534460) (lf 91262820859930) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1187857) (lf 7895918118056491204636) (lf 1187857) (lf 1187857)) (node (lf 16845873339) (lf 1062938032275816462) (lf 16845873339) (lf 16845873339)) (node (lf 8389369947) (lf 8707601870102859120652) (lf 8389369947) (lf 8389369947)) (node (lf 3490073) (lf 1098968476816916516) (lf 3490073) (lf 3490073))) (node (node (lf 10478164998020239958042) (lf 7379517371482252951582) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105505) (lf 1157562554194542628) (lf 2105505) (lf 2105505)) (node (lf 1876133) (lf 9002749776382260445198) (lf 1876133) (lf 1876133)) (node (lf 3195211) (lf 91266847752230) (lf 3195211) (lf 3195211))) (node (node (lf 101716168335525) (lf 7600959370658021179432) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336231399437) (lf 141303082745938) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 90165456699414) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 107760059269188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605864921497911300) (lf 8043564126041450856472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11363716799950966136882) (lf 88519813054472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003847) (lf 9002893888271801679880) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105473) (lf 7919255578) (lf 2105473) (lf 2105473))) (node (node (lf 1482905) (lf 6863008536317934354460) (lf 1482905) (lf 1482905)) (node (lf 12685107357) (lf 10805428246) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 76973196328972) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 909817290185850916) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614550765582) (lf 7822320294045380313118) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125358017413317) (lf 141300398063666) (lf 125358017413317) (lf 125358017413317)) (node (lf 16174882985) (lf 78072707956750) (lf 16174882985) (lf 16174882985)) (node (lf 3293523) (lf 107759522054194) (lf 3293523) (lf 3293523))) (node (node (lf 15704998060) (lf 9298140892434703007788) (lf 15704998060) (lf 15704998060)) (node (lf 121509793800333) (lf 134151224066158) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298276040563618382004) (lf 111055640870934) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 8043492064049366286352) (lf 9003074066341757288518) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 15944059559941) (lf 9297978751853001097240) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633159703) (lf 725157614727577612) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 1098953083654619144) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 1062960569982205978) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856673923078) (lf 8043708243428550230044) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8523341855) (lf 141300398063642) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 1098955282677874700) (lf 17114587343) (lf 17114587343)) (node (lf 3195187) (lf 90167873224740) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 9150566932148176764958) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1062957275004371012) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722466349) (lf 909805195557945358) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244397) (lf 129749620506674) (lf 3244397) (lf 3244397))) (node (node (lf 12684992653) (lf 9371873831031705026614) (lf 12684992653) (lf 12684992653)) (node (lf 122609439695047) (lf 6124958618387998687240) (lf 122609439695047) (lf 122609439695047)) (node (lf 13872528070710125068344) (lf 108859033698326) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 7600761203478323494936) (lf 1098989367672602698) (lf 7600761203478323494936) (lf 7600761203478323494936)))) (node (node (node (lf 112161730035853) (lf 8043708241229526974488) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416639157) (lf 141296640081932) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905947) (lf 76973196099596) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 747687701452734500) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 7895963155152276619294) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056825) (lf 90168610930724) (lf 1056825) (lf 1056825)) (node (lf 1810641) (lf 882783596853805070) (lf 1810641) (lf 1810641)) (node (lf 3473729) (lf 8707745999584586399782) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 7822230227550390878248) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1098987171535028294) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 1125977980356444174) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3506553) (lf 9002902928456405270596) (lf 3506553) (lf 3506553))) (node (node (lf 11745419407) (lf 9150566947541339553850) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 1098953083653898248) (lf 7583965257) (lf 7583965257)) (node (lf 9372081034555501134042) (lf 134148204118038) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 8855148807692109463576))))) (node (node (node (node (node (lf 872488965) (lf 6420223625954293252120) (lf 872488965) (lf 872488965)) (node (lf 3288703017) (lf 9372026963314640552008) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 891787497707880456) (lf 16174948559) (lf 16174948559)) (node (lf 9372076526007534436538) (lf 747687700647411738) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 43432789811215) (lf 9150548914451132366872) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 88520082243596) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 882782497342177292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457297) (lf 8707610890496253411364) (lf 3457297) (lf 3457297))) (node (node (lf 10404224882845128286218) (lf 7527046288075924013086) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564833) (lf 90170758676516) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 78072707760142) (lf 1777825) (lf 1777825)) (node (lf 3227973) (lf 891803991187963942) (lf 3227973) (lf 3227973))) (node (node (lf 100067236446375) (lf 7822239234749645635624) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486237360290619402) (lf 141300800831562) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826572574767) (lf 108856348983318) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277179) (lf 9002920942854914785348) (lf 3277179) (lf 3277179)))) (node (node (node (lf 1122313) (lf 7527046284777389129752) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 9372063014101892137072) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 747672312853348360) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513900345000124) (lf 1062940778772611098) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 82209907429036952849072140) (lf 9371657643955939688476) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 141296774594574) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 747674507313201164) (lf 8389369933) (lf 8389369933)) (node (lf 3277083) (lf 882795692421578788) (lf 3277083) (lf 3277083))) (node (node (lf 990895282853224588) (lf 7379535385880762466334) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 46734412128261) (lf 909818394999078950) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 7305658328797149446158) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 1062940779444273190) (lf 3375437) (lf 3375437))) (node (node (lf 12416524455) (lf 9298059825442386935848) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 134151224066130) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1675405039931916340) (lf 91262820859926) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 7526956208386795044880) (lf 8707773038774536716358) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 109961364504713) (lf 7379508360984463310872) (lf 109961364504713) (lf 109961364504713)) (node (lf 1098981675520925860) (lf 1157532865501102088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215151174) (lf 9002902895471056437256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105599) (lf 1098986069003108378) (lf 2105599) (lf 2105599))) (node (node (lf 12147990681) (lf 7527109337371195686940) (lf 12147990681) (lf 12147990681)) (node (lf 12684992669) (lf 10805493782) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 882782500161093644) (lf 6376087583) (lf 6376087583)) (node (lf 3506473) (lf 9224281854147646013476) (lf 3506473) (lf 3506473))) (node (node (lf 999903581619609742) (lf 7896125284738862252062) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5839069255) (lf 129753177489458) (lf 5839069255) (lf 5839069255)) (node (lf 136354744303784) (lf 7453367389375915655182) (lf 136354744303784) (lf 136354744303784)) (node (lf 3359063) (lf 108857154650162) (lf 3359063) (lf 3359063))) (node (node (lf 59926403915789) (lf 9371765743541136310324) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 134151224082548) (lf 1695823) (lf 1695823)) (node (lf 69827109511255) (lf 7919255574) (lf 69827109511255) (lf 69827109511255)) (node (lf 8043618164838932889616) (lf 1098987168649347142) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 42333143932933) (lf 8043618169236979400728) (lf 42333143932933) (lf 42333143932933)) (node (lf 104465954168998) (lf 738678858970333196) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711885015) (lf 639588116256112652) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 7382646810) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028833030774806) (lf 9371927859933582409756) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819292335) (lf 141303082745882) (lf 12819292335) (lf 12819292335)) (node (lf 1056861) (lf 882783596853772302) (lf 1056861) (lf 1056861)) (node (lf 3375413) (lf 891803990382493734) (lf 3375413) (lf 3375413))) (node (node (lf 1315075283132653572) (lf 7379472340983537303592) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 114912455614661) (lf 107762945015876) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441399271468) (lf 1062927584633438222) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3441009) (lf 129749754937394) (lf 3441009) (lf 3441009))) (node (node (lf 130303739076749) (lf 9372026953419035902006) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 639585921259388936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827377979483) (lf 1062960569982205974) (lf 69827377979483) (lf 69827377979483)) (node (lf 6346391613663047041048) (lf 129750291808338) (lf 6346391613663047041048) (lf 6346391613663047041048))))) (node (node (node (node (lf 4630618117) (lf 7379454317788934766616) (lf 4630618117) (lf 4630618117)) (node (lf 7583703081) (lf 9372026965513663807564) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 7231862342004387381256) (lf 14027399313) (lf 14027399313)) (node (lf 68727732019293) (lf 909817289648668698) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 81605370723237347941498886) (lf 6346391615862070296604) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622809) (lf 747686058359308302) (lf 16711622809) (lf 16711622809)) (node (lf 137453853442267) (lf 1098955282677186572) (lf 137453853442267) (lf 137453853442267)) (node (lf 3211543) (lf 9224119724561060380708) (lf 3211543) (lf 3211543))) (node (node (lf 10404369013426501148682) (lf 8043564129339985739806) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548449) (lf 90170758905892) (lf 1548449) (lf 1548449)) (node (lf 1925349) (lf 738668407570071566) (lf 1925349) (lf 1925349)) (node (lf 3211591) (lf 891803993603883046) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 9371765736944066543656) (lf 1384489) (lf 1384489)) (node (lf 128656686547147) (lf 111059332350026) (lf 128656686547147) (lf 128656686547147)) (node (lf 13577380161132323242064) (lf 134148203429910) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3391869) (lf 107759522168900) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40133315338245) (lf 6715398552731947221016) (lf 40133315338245) (lf 40133315338245)) (node (lf 1482805) (lf 141303082745889) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230532) (lf 74774173073416) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69826975227999) (lf 107756703334426) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97316511015049) (lf 7600815248872875294748) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094074909) (lf 141298384551958) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 8707610877302113878028) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 7453376408669798318116) (lf 3391773) (lf 3391773))) (node (node (lf 52228882915351) (lf 7896044219945569435678) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463588810756) (lf 91270270533670) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 909351) (lf 9002758783581515202574) (lf 909351) (lf 909351)) (node (lf 3490125) (lf 1125991174495911974) (lf 3490125) (lf 3490125))) (node (node (lf 11342749833) (lf 7896161319033439420456) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082829) (lf 141304022384722) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028053) (lf 91264968343574) (lf 139104933028053) (lf 139104933028053)) (node (lf 6862891436130552741904) (lf 9224281872839343685702) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 1006739467) (lf 7379517368183718068248) (lf 1006739467) (lf 1006739467)) (node (lf 34638307680295) (lf 1157554855733985288) (lf 34638307680295) (lf 34638307680295)) (node (lf 122060287959238) (lf 909801898902110216) (lf 122060287959238) (lf 122060287959238)) (node (lf 3162371) (lf 108857154650138) (lf 3162371) (lf 3162371))) (node (node (lf 116560313417880) (lf 8855274910680699322396) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 90168610816026) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 891789699952721932) (lf 14967070935) (lf 14967070935)) (node (lf 3440941) (lf 90167872995364) (lf 3440941) (lf 3440941))) (node (node (lf 270365) (lf 8043708244528061857822) (lf 270365) (lf 270365)) (node (lf 12027664488512367419398) (lf 134151224066098) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1941739) (lf 882783600209592334) (lf 1941739) (lf 1941739)) (node (lf 3408225) (lf 108859570569266) (lf 3408225) (lf 3408225))) (node (node (lf 90673421238059478307602444) (lf 9372026952319524274228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 141304022384758) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440148023) (lf 107759522054166) (lf 66528440148023) (lf 66528440148023)) (node (lf 5829873772398985314328) (lf 1098989367538106442) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 95118293082253) (lf 8855337958876459368472) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655833) (lf 1157516373094875148) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 639588120282644492) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 1099008059235991578) (lf 3547567) (lf 3547567))) (node (node (lf 14563877001) (lf 6641584558137745408030) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 141303619682330) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 1062927584632946702) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424567) (lf 91266847490086) (lf 3424567) (lf 3424567))) (node (node (lf 125905692598437) (lf 7379481348182792060968) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 909835987185123398) (lf 14564270279) (lf 14564270279)) (node (lf 132507057627309) (lf 1062927584767868942) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539313) (lf 7919747122) (lf 3539313) (lf 3539313))) (node (node (lf 61026049777679) (lf 8043699252721969889338) (lf 61026049777679) (lf 61026049777679)) (node (lf 999912930287337614) (lf 747672307484508168) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1702428837122097210) (lf 129749620506646) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 6862900447727854010392) (lf 1126034055449444434) (lf 6862900447727854010392) (lf 6862900447727854010392))))) (node (node (node (node (lf 2617319431) (lf 7895963151853741735960) (lf 2617319431) (lf 2617319431)) (node (lf 11879702697) (lf 9298239993616737894484) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 738665113061720072) (lf 185823237144659) (lf 185823237144659)) (node (lf 114852675792889672658419772) (lf 1098968476816801818) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 113260302041231) (lf 7379409283991684235292) (lf 113260302041231) (lf 113260302041231)) (node (lf 34638576115739) (lf 891801246435426318) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810525) (lf 7231862344203410636812) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 90165456814116) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569883) (lf 7822230222052832739358) (lf 51131384569883) (lf 51131384569883)) (node (lf 2105529) (lf 90170758971428) (lf 2105529) (lf 2105529)) (node (lf 1941733) (lf 738668409717555214) (lf 1941733) (lf 1941733)) (node (lf 3424585) (lf 9002920926362240368678) (lf 3424585) (lf 3424585))) (node (node (lf 10920724719606218145800) (lf 7896044225443127574568) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535388921925) (lf 111061479899210) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011597390000) (lf 882795691481792534) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3506557) (lf 1062957271581818948) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40134926016521) (lf 7600842268271616311320) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325524299827) (lf 725156514947497992) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269854716100) (lf 7453367386077380771848) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140754603163838) (lf 129749620244506) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 7674638256168252850312) (lf 9297933718055750565916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 141300800765974) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 882782497342373900) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 9002902910864219226148) (lf 3490079) (lf 3490079))) (node (node (lf 34636696838159) (lf 9297996769550045495326) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377215173) (lf 91270270599206) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369576617) (lf 909805195020877838) (lf 15369576617) (lf 15369576617)) (node (lf 3195219) (lf 909834881834975282) (lf 3195219) (lf 3195219))) (node (node (lf 15772115117) (lf 9371765739143089799212) (lf 15772115117) (lf 15772115117)) (node (lf 130306960629963) (lf 1126029660020228204) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104664330421) (lf 91267384262678) (lf 139104664330421) (lf 139104664330421)) (node (lf 6862900443329807499280) (lf 108859570667590) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 5033287691) (lf 7896026202248525037592) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258007) (lf 88519813808136) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401625) (lf 1125974681821265928) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 108859570569242) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 8043681221830785957916) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 10804936730) (lf 4228309023) (lf 4228309023)) (node (lf 14967038159) (lf 76973196591116) (lf 14967038159) (lf 14967038159)) (node (lf 3359023) (lf 1062939679932645412) (lf 3359023) (lf 3359023))) (node (node (lf 1319069) (lf 8043744273325080887326) (lf 1319069) (lf 1319069)) (node (lf 14362935495) (lf 909834887673495620) (lf 14362935495) (lf 14362935495)) (node (lf 1941613) (lf 891790798927478798) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 1098989367538040882) (lf 3514795) (lf 3514795))) (node (node (lf 12684992677) (lf 9371846809433940754486) (lf 12684992677) (lf 12684992677)) (node (lf 61029271330831) (lf 630578722004631560) (lf 61029271330831) (lf 61029271330831)) (node (lf 2039929) (lf 909835981346619414) (lf 2039929) (lf 2039929)) (node (lf 6862891440528599253016) (lf 1098989367538335818) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 112160656195725) (lf 9371864807339775852568) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825541145) (lf 891801246301208588) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278171) (lf 882782497342144524) (lf 51133398278171) (lf 51133398278171)) (node (lf 3244301) (lf 137447141654554) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 7527028273677414498334) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 747687708901818404) (lf 499761) (lf 499761)) (node (lf 2105567) (lf 738668406630465550) (lf 2105567) (lf 2105567)) (node (lf 3375425) (lf 7305793449980110340134) (lf 3375425) (lf 3375425))) (node (node (lf 125355869667493) (lf 6715425583125804515368) (lf 125355869667493) (lf 125355869667493)) (node (lf 14564270277) (lf 108862456578118) (lf 14564270277) (lf 14564270277)) (node (lf 9298240007368016167084) (lf 78073245319182) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424633) (lf 891820483862380612) (lf 3424633) (lf 3424633))) (node (node (lf 11879702695) (lf 9298122885732774887482) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 74772293795848) (lf 5436448841) (lf 5436448841)) (node (lf 139105067229371) (lf 129749754937366) (lf 139105067229371) (lf 139105067229371)) (node (lf 7822131139562495524888) (lf 134148338385006) (lf 7822131139562495524888) (lf 7822131139562495524888))))) (node (node (node (node (lf 4764852231) (lf 9297915701458217795608) (lf 4764852231) (lf 4764852231)) (node (lf 11879686289) (lf 9371927891819419615318) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 7231871349203642138632) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067245805) (lf 882796790993436698) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9346855575561) (lf 8043492070646436053020) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845889723) (lf 88520216395790) (lf 16845889723) (lf 16845889723)) (node (lf 6241869853) (lf 738667312084975628) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 90167872733220) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 7527091324072197799966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445588753034933305504) (lf 91270270042150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443613413) (lf 738668412133474318) (lf 16443613413) (lf 16443613413)) (node (lf 3244363) (lf 1098969576328806438) (lf 3244363) (lf 3244363))) (node (node (lf 92919941079177) (lf 7822320299542938452008) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 7382646817) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 1062939679260966934) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408255) (lf 1126007667170328644) (lf 3408255) (lf 3408255)))) (node (node (node (lf 110511187435657) (lf 9150368770466037219352) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 738678858701897736) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 47834326425623) (lf 882780301674709000) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056895) (lf 891820483057057818) (lf 1056895) (lf 1056895))) (node (node (lf 1745049) (lf 7896026204447548293148) (lf 1745049) (lf 1745049)) (node (lf 16980091067) (lf 17247879190) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 76973733199884) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 8707773020082839044132) (lf 3326245) (lf 3326245))) (node (node (lf 122608365592719) (lf 7896107270340352737310) (lf 122608365592719) (lf 122608365592719)) (node (lf 125358554284229) (lf 108862456250418) (lf 125358554284229) (lf 125358554284229)) (node (lf 16711753897) (lf 1098956382189010958) (lf 16711753897) (lf 16711753897)) (node (lf 3342675) (lf 1098986069003108402) (lf 3342675) (lf 3342675))) (node (node (lf 15704998062) (lf 9372026947921477763116) (lf 15704998062) (lf 15704998062)) (node (lf 8707854109071898132676) (lf 141303619682414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150688575524852891828) (lf 5503336470) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 6715371526736136437776) (lf 1062958371630317638) (lf 6715371526736136437776) (lf 6715371526736136437776)))) (node (node (node (lf 42332338626565) (lf 9371765728147973521432) (lf 42332338626565) (lf 42332338626565)) (node (lf 93696104730989123407757334) (lf 88520081457164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 1125974681821495304) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 111058056986650) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044749778950) (lf 8043735265026314502172) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325111) (lf 108862456250394) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 1125976880844750860) (lf 14966972575) (lf 14966972575)) (node (lf 3227955) (lf 1125990074984284196) (lf 3227955) (lf 3227955))) (node (node (lf 29140078370853) (lf 9298140884738121613342) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 1157554859760517188) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 8707773007988211138574) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309933) (lf 7382646834) (lf 3309933) (lf 3309933))) (node (node (lf 15906349229) (lf 9371900852629469298742) (lf 15906349229) (lf 15906349229)) (node (lf 113813078204559) (lf 639585917232857096) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114393) (lf 1098987168514752534) (lf 16712114393) (lf 16712114393)) (node (lf 7895909108658213191704) (lf 9224471026222716846154) (lf 7895909108658213191704) (lf 7895909108658213191704)))) (node (node (node (lf 918828892453732493) (lf 9150512885654113337368) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639145) (lf 1157554856002420748) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 76973732970508) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260687) (lf 7231871364596804927524) (lf 3260687) (lf 3260687))) (node (node (lf 32437673615371) (lf 8043537107742221467678) (lf 32437673615371) (lf 32437673615371)) (node (lf 96718788214909369626001440) (lf 141298250432548) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 891790796242763790) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 882796793812254758) (lf 3506497) (lf 3506497))) (node (node (lf 3154452519) (lf 7896017203845363302440) (lf 3154452519) (lf 3154452519)) (node (lf 50033081294923) (lf 1157559257941311558) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298240007367613317292) (lf 90162369609750) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539321) (lf 891820486278299716) (lf 3539321) (lf 3539321))) (node (node (lf 12819226767) (lf 9298140900131284402234) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 74774709714952) (lf 5436416017) (lf 5436416017)) (node (lf 9372081034555501134010) (lf 7919747094) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9150296712871999160344))))))
set_option maxRecDepth 524288 in
private def p28630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f943f8906b0fce0acc38f8337058a200425581210d6619ac36881c8866f1f9c82a8c97194a033c19b83330a7a15e238fc2b30fe20724368866b0d66048425284a909561fdc3f988010666192464b8a730e3e32a2835cb1d0fe2044427387eb055e418c16488010c8212ac09086b50cda1e5c30c85a120d314fc3ff506389ce418c10e831f14da068453350638fd619243258a7510021ffc06785a1086a2a1264ecc97034232a22bcc7f30ffa157464e854b0af129ae294817a89cf0874160816d14d6299c18f41d3822204ac017802b005a02840a9809d0102001c004802700ea01dc0e9826906060c2c18b905320c61f94142827f0fd61fb4157905b208e06d40f087e905aa19742738801047e1674821505b855e416a831c269050e0a2c140828f20ba23cc48088f111de06d415788ed05aa02fc27388fb0b4608fa0e9c09d022201dc03a8153010221f40e98305163a1f943f881d9036607ec29e890d031a1ff417582df100606fc2c385531dbd40e620580cf08d612d419984370a6e14fc2dd85150ae618a42a883be963b1a8483180bd08e20abc48a41d38222074c0ee81d9207241943f88537163a154c28a859920be033c23584b520cf0ccc21b4b1d96362c7418f506582b21a84282831ea0c71a8405e80bf08e211cc48a893d128609d425285a320c3048411f86b10ef21baa43ec08102aa050482880fd10f9417e0b682c1048d41761548269050e0a2c14088ef11e2416e11382cf09ce08ea82cc5170a29415e160821d063d415628e817a90fb0c1c040814305da13cc26a84df0d4220f4044887ca0a705540a05051860e02040a182e305da13cc26f86a1209f218c0448830a08f23cc14587eea08b1ad417f866d0dfd410e25c862a934f207c07889a6a07340e40a0831f0fca1414350503982aa05643f24afd848206740bc490d921a03c43f44747883640e4347471f83360c7a078c15908e203c2350c15901e119ee33d87830e39045e3508117005604ac38f87468f0b0e143c0c6bf0e711d1e00387468eb71d2c3c447478a5e32f238fc2990e3d1a8608b802d0056001c350812b0a66144c65f82530e3e1b0c399c29103d606fa350c12b022e1ccc016802b0256002c00380090006000435082530e3e037436182910d1e07ac0f780890caa06fc38e8555070e334a399c02b0016001c00480fd0d421c7e000825301ba1a3c32a86dd04591a8664a8cb7198214a4346c5530a2919e62aa85148cbb0adc1ec46358ee619f22b0c5550725132e31f84cb0c69130e31f863487b3190425582ff02421be41a9c7910d5d0966322859303030bfc3b4876b0df9045e088812b005602840518153013a002c00380090006000412c811703de02240c0825301ba1a3434786510caa1d6c36e871d045a0a4c07e838706a601d40ec81e11da50d4e1a9837f8c8219142b14181822200ac0a9809d03020adc004800b013a0f641bf800300ee0e541c190430e35111e001810f0d4e1974390838686ff01d403b81d91d220ed474a41818012002c08883d9088e001c001800103020374346868f0ca219543ad871d06a60dfc1c1435386a612ac09086af0d66199c33587650e5a164c1d2856486a7159c2b184a9074a164c39487910ec9093639c81e78ee61e1208bc12b04b20444015802d013a002400186c304a6111c12682a9056e045c0f3810f06a60f6603a81d903c23a621a9c09d005a00ac36182530146000c000852f0a6a0d4c04886790ca21d6c2b3837f872a01da1a9c00b000e002400083c709860d4c21c80df0d1a19443ad856706fe0e941ec87330e4d0d4e03a81d91d223a4c1b5835283cf00b401586c304a60274004800300021a8435186510caa1d6c33d868f0122037c1e3834b087201d403b81e7072a159a223cafd04bb076403a424d805a00ac09586c304ba094c12c81110142028c0a9809d0016001c00480030002093437b86f90dfa19c4333866b0e8e1abc3b4812109c2138c24f84a5095212ac29a8561208e41141c2871d0e3e195432c868f0e72111c06f4561800215842b380df0eb61e043465045a08a01d212cc111013a070403a424d849a096417f504d8a4e1452399c79d0e65079e1ac8f4903ce3a4a825c4190e7b1cf42d486610ee141263c0875aa08f01dc1da83bb1e7541167a981e71d29410628e9040a08719443ad8566a08309140bd44478832111a2b0c52f0a6a164c223856108321d6c3c0873489cf1ba437586670cd21be435882ff09ce0482361c0010306037436186938ec61a4a388c74b0e21405e80b83868caf195c002503fa02a1a9232fc0050cc2197a81ec12b021e0244351903b8f0619ea387c70f20731e0c39b46bf8ee61c7a332c6650d7d40a63268649205140de1da8340a06b402c39a502d8c9a19248165003800a400c0b550338456409420c50318e961cf2817c7630e7540b60ed8576a0570dac2a05029876615d2813c41b045a409639e874b0dc5408e5e4842716d140861298ac8a03f1b6c80ec7810d71406e11c822a8ceb1e0433a46e18ec61b8280cc385202f001438f90158ee6195a809c01102cd4036806832ca0231d2c391500f87360e12806c71b20171e043825009815a0262803c333077d40160b4800520071ae43c0864ea0031e0c3874fff8a6614bc5e146c18f061b027fec43908293fee1fe820f0b25) (q (ReplayFast.packedGroup 6 0x16943aa85eb0c321e4c3ca86690cd61d0c396842d09020e92179c12b005605040138009000e002c0a980a3014200b4017811703a6410c3fb87f10b0e175448680890fea101418487cf02ae000c000812500e61fcc25082f90eaa0a44650880305e618fc12480dd0d1e19543518109098a10a43fc846509ae1432214c453082613bc214905d8e9e41463c887409943101418482cd05d613743f6850d09ce11bc32187fe8eab0b3400180010fde041c16f82e50d461fb4401865504d618fc34782ff01be1bfc22984c90e5319b43aa84ee8bab0b8465087ee85f312842c382cd0282009c00480070016054c05180a1005a00ac017812b022e074c001800105f20a943f7810705be0b9417086a30fda200c486865501121a3c06f845309921754277874d0e9e19c4333879b0e5218c41d28485088d410e095802b004e0024003800b02a6028c050802d005e045c0e9814101861f3a650c2cd05ce0bbc3f688030e5f18fc2734587825600ac0138009000e002c0a980a3014200b4017811703a605043e780c10b0d073e250855d039d1b4e29b83408b0f04ac01580270012001c005815301460284016802f022e074c0a087eb0fe21f943e7858705460b1c16581230fce200436587f30da60ccc19a87f702f61694650853f0b851b4e64b853702f51b46228846508de11ac3fc87ff0fee09d42d184a308851b2e253855f039f073c1d486d30c671d5c397458782a60284015812b022e009c00480070016028c016802f03a605043f590430f9e055c3f887e5013a0c7c10e8225042e1f9c3fe890d055a191404487f503920b6c0938497096e12ec25e87f70fe620042d2855f039e1874368876b0f290b6e0ab812520a1072632282ad000e00240018001097e134426e84d70ff6200c3fc82db0b0e417406e868f0caa1a8c08385ed039218cc82a86caa0bb09ac2ea82ff0986416e37b90558f3a1e6a828c4050fd61434228846508de11ac3fc87ff0fee09d42d1844300f212643fd83890919410e0048003000218f432386490c96200c40087ff0562168413a823f0dd2199c37c82ff05a60b6408380dd20731a8c654c7830d1d2c7631e86470c92192c40188010ffe0b6c534c2b104ea1b3e2d086ce8283009c00480070016054c05180a1005a00ac017812b022e074c04081550282050c17482ed05e2414416684df0e3e1f7443e863f09ce251606087d2928720cc0448868927706340d949159da2120476344e7854a09ac11382ff09ce08ea482c7910dd121f6421808911051f76417808910a51f4e416808910911c7e3e980890fb9074e04081590d42114427984fb0a0a11b4238847308d2050c47a893f127a250c44b8643018e24542d1827503a6110c25084a312762514165831f024e0b340398905055a1b3e11f82ff09cf1ba43c886f88887190c21787410cce1d3c3ba84ef088617620e9c21d120a0ab411f86eb0cd21b3c0e44117825600ac01680a102a60204003800903a6179408b826906060c2c82984e70fca0a1413f87eb0fda416c15090468b5706d43f344e786160c0c145905d054223ca1ecc1b511d5045e0e98117025600bc015802d0142028c0a980070012009c43e8b1d0fca0f643f885e50016001c00484e706021c7c6548a69192e16ac29f87f70ffe40e42ce824699531c7c184830102da410c3f34c9d85be0b840c6471f86120c042f28111019e32a42d5906e89cf002c0038009193a139c15c82430fde0a6464a44e789ce1c7a64ec1110016001c0048003019e107464e9055192a326c14c84830832418e08787390d4b1dcc352505583ae415264ec11120c61c7e38f87e687b3009c015887d025600bc0048007001602740a980a3005a074c58e87f10fca028464e830906020b3408883d90a7a14fc3fe87ff0c8a03143fb903900ea167482f503988b2129421787410e86199c33487750d62177417a81208b570c241808433086a41b431382b710010f6608887eb019e0abc235906d00ea01dc81c84b5086e14fc2d587ff100209d41ec4c9d804e00ac43e802f0fe200b43f28111013a002c0048c9d20e6044483a82c100e941d62f2811120ea087403a50758a6e41ec83c903706820ef41509074a0f72c0c580831ea0f3044483bc33300ed41d624987ef01fa1fea839c11104b93276015802f0fe200b43f2809d0016002412e80cf00ea01dc10e833316062c04748831f05320aec3f743378a360cfa162c16d00e9074e08b8111025600bc015802d0142028c0a980810016001c00481d3058a0c0c185831720a60cdc3f287f1050a1fac1578ca9033a327464b4ca98fd60abc0888ca9193b41b40674337850e0a2c140905d11e60cdc0ba818b19250cde64e8337192532760bc852919520cde0da8186858b074c08b8111025600bc015802d0142028c0a9800b000e0024013887d058a0c041848b1d0fca1fc464e87e7066e410e15980c50fee129409086b10d6619a433587430da2073c82182470a7e16743ff907188b210ba821c171048a06842ab8ca9068214f482187fd0ab6200264ecc9d02da3294649855320e132760958b1d193a1fc2838c29f03f606fa64ec7eb055e0c241808111019e41b464e506f8342325a836c433066610d43f984a902421acc335872d0752155c31588010ab214f43fe506b8a9615f22bcc435048d0b16088812b163a) (ReplayFast.packedGroup 6 0x135c70885d90b0e3864273844113110be60da82f8847725ec4d68303115d046644688ef120223c4157864302321abc35886670cd21be437582ff04a208ea361c1530d86021409b896b11520c0c4ba46c3911a23bc48088f111da0abc32182d504b510a609b8303855e190c12d41ad8112021c3f4417182360a2c13f828506260c0c0a1811700560274040800b000e0024067817100ee320464286c3033a08020b8c333035a382a08dc143022e00bc015802d0146054c003802702e2046c40788f5115a1a8409c845108da11cc4cf89a5094a190c214411b82e2050c08b802b005a054c04e80810016001c004802701e21f9404281370272021c403811b1025207e170831e8f37166428a411b81e21f443f2881f14c229946408c8714c614a40bc81770466090c10a8819063e321424f82ef05c20b9c08d8821101a202c35685ed04ae19c43cd8630903f03c440f8405060e0c24173880b01b6205c23284d706a214341bd83e70a3610cc81b481f880a03c440f807500ee085443e82c1076a1f741f5483786660dea40fc0cf05f201dc10a833310f91f8e268850c858b0b141664233880a1344119897d0a1a0e2423583408fbb13dc27c831e8e3f0ccc25a83c08de7134420286548d1f134432ac38907d50b160448087121908ce25684af068105c640f8143022e00bc01580a102a602740058007001208cc3f88085026e20cc16280c502e21bca162c2f9097e211c3ec82c5019d12fe17782e105ce2182162c2af02321abc33386f9042e21f43aa8433086a213c135865d05fe21cc31e8645059218ac2b6886e846708cc117881f022e00ac04e80810016001c00482c5097e321c6428c8b0caa322c1bb836b0d1e135c22546c38e3e20ba25fc40500ea01dc0b68e0b06d60ed41f442c5846608bc162881f0286045c015802d0016001c0048027097e32046428c8b0caa1f740f586c28fbb1f7438fc253031a320a25fc305013a01d403b816d0366382c1b583b51c1a383c1e781fb059b1fd40428836846f1be417f4233858a0c2418382cd103e045c01580a102a6002c00380cf08d621d46438a63190a322c2198435191e1c7c202850d097e134426e84d70d1e0b7c32a8233046e0bfc37b86f90ce2199c3cd86af02321f7c3f187e10fae11042f686308e3f045c0038875103e3214531800919020b14015802d01421c7c0f582e70d871b0c0d08c8290eb207c06780090016027408b8874858b207c0a18117005602740038009132e0b144a18075190229846428243128a0c7a162cad1058a29924cbc009000e002c08b809d05f2087443e881f019e0ccc03b8a6114ca32040eb831e90fb2b747058c8715b221f24c0c001087e0d3a361c2530d86021c429468f932e324232ac001049208a436e86550d1e03842208c9090eb41dc12e8e0a8fa7036c429471f859a054c38f87d3055e046435786670df20bfc13a887492fb10144c0850c928b085c0cd8c8304c2094c417c7ed010a20ba4a1c16d159a415a43ec1e5063d207e08b800b000e002401386a108da11c4379809d02e20be40b7833f04ba321a0b8c2c502e11bce19b8e0a85f301d46408a6b190d05c66408c8702e20cfa178c6310537416c17f414382aa02040a1829b12fa0bc417682e905c60be401580a102a600243ee887d209e18fc1798944853725f417882ed05d20b8c18482cd05f2055408b802f005600b40508153000e250c40787d11042203440588070c7e0aa4044811910261ab435784df080a19c433386f30df20bfc138824b103a0a6c23785ed0bd2143440c84b1103d250e4be82f902aa045c017802b0142020400389430287137c0a1494385e20bb417482e3059a250a4cbc44104ae215a4a1c1530fba250c43e904f0e3e18fc15481190d5e199c37c82ff04e221d629f887f011220fa430c86110e926560aa814293030da41f3497d8102414a47bd0550d5923ae337875890c318fc3664755830a0982366c84f108e0bcc43042f98102009c17c830320a517664cb8999028226522c3c98112fa05044bf442d8cd21dda214c11b074b13bc35787910e9d0be60aa86a109e6050a0a0c4990281096e822811883a71e443664141898210a208bc15301460284016802b0256045c0a080810606414c0e987e5051a1ffc000800300120a143f5827f0fda190c17981070d46195434780df08aa1f3c134825b0392168c06187f685e70b3c273425b82a6028c050802d005604ac08b814101020c0c82981d30fca0a343ff82850fd61f3c18582690016000c00082ad054a1f9c08381cf0d461fcc32a868f01be115406187f70b46128422141d3861609a4005800900060004143828b05020a3c44688f111de240406488fb0b4611640e482ad054a23ac08381cf0d4623dc32a84a10d1e110c06f41c98c8608fc37486670df21dd417f825b0bb10506095802b004e0024003800b02a6028c050802d005e045c0e981410f9e03040e441cf82ae12ec03981268393009c00480070016054c05180a1005a00ac017812b022e074c0a087f10b0e1fac2ea890d01121fd418483010f9e055c3f2809d05e61f9c156853d0ffa072416d8127096e12ec3fb81cf0fe50bce2c38301025600ac0138009000e002c0a980a3014200b4017811703a605043e7815720861fdc1798127092e12cc25d84bd0ff61fcc40082f90c82))) (q (q (ReplayFast.packedGroup 6 0x1014061881506f6114427984fb08ca11bc40b881d01b60504405881904fa20242d18443094220441c4897d078201cc0ba8e0a8273046c185826902a60274040828504fe0a3409c81ad010e0a1c4278869108e21c406d864310da1b3414d886b08b2168c0e482ad0562209443981cf097a05c214dc4d7062e055c25b846302e2100c28641718616055c0b88126850f0a3413f828504d2030c14382a305360c0c42b884b110e11642d181c9055a20ac15281b510c90a8e146827f050a09a4424885310fe21e432184590b460bcc0e48863055a06d441442878872036c1818853108a216c22c85a30886101432184a105e21a3c42841ad851a09fc142826902a61fac3f687ff0c860bcc82380c30fee11642d181c9055a16aa0b8c1b500f104e613f811b010206b441782cd0272021406d8833053620ea09cc11b035a0b3413f882f051a0a1418b830b04d2054c3f887eb0ffe190c06187f708b2168c0e482ad0fce04e423287f905f2110a09cc40502e209ac3fc81410ff5046e18b826902a60a1c1458281051e046c1518139010e0af44bc8983134a190c17989910192267c22c85a303920ab40da8966857b0a3c140828b050e0c5c134847101920f64202826b08d20af44bf89b3135e26c432184590b461264162446981b6262c4bb8987131a126422c85a308850f6613489ad12f626144d5864308b2168c17981c913260ab40da896885470a3c140828b050e09a447788f11202190c17980c9208e23ec22c85a303920ab41ec411b823623d4042896e8237046c0a9847101920a8c042896d01b60af44b942a3880a09ac48088fb11fe0af4321814111f9046e08d8085010e25c208dc8ed011223e2078c1190286045c017802b005a028405181530102002c0038009004e046c07887e5010a04dc04388071026030415144298a3a05da151c809054618f4324864b134e29a440e42a39012203c202823b054620541bd845109e611942378817103a050413a85a31032110c250865510210dee40a840504d60af440c8141102d0a8e407846b05450af6202815709ae0d44286837b0976146c1a042a3901e10140ab84b70a1a135c40b80db10160b9c151831f042a05d47058e11087e0dac70642a3901e0a8c16382cb02ea20144d386cb10220ccc70540f182a6020435080f1018e032422884f30a0611cc23488f512f2267c4d289a1010e168c32182750282267422189a3094219544cd411b8232050c017802b0142054c04080090176046c3f88085026e20cc060821702ae211c25f82bd063e18f4324864b10e629a443842bd897e085c15e82cb10e6190416d86cc82370464060811a8607215406d888485e3036c42a814110b10b16277905d085d09ae0ab85868237009c004800b01460284015802f0286046405d811702a6020408d81370272021c16282f108a21414232846f08d610a424b8303042e055c2658857110e221413586430b460bcc0e488650546207a265c0db10b6215432182750b460504221885909421bcc428449790f60c0c3e942f1842e125c26584050a7e0a6c181815705e2215c443864305e6219415e82e1063e191c44485c915e50bc606d885b09ce0bc4323885f0b8e2bca178c157063e0bbc170885f109a171c17888590b0f12cc3f144e784ea190c15182cb05fe217437c85a10cce1376374823e8997085c0ab830310a609ac26e853f10fe190c1798863057a0c7c32484cb1101137617782e111061cbc431449790920a6c214c84b01b62114181c2e706050b16042815702a60204162882d080a10a422884f309f61414232846f08d620ec41f88390c8609d42d18141088620f425184a1108220d41c4897d07820efc039857102f6382a214c405010a04e409b8153010214fc41f864304ea0a6c41d80db105e125c21486491082132e15886ce8853055c214850c892f12cc25b883d028220e2214c45504ea190c26884dd107a210c2e382f11062096c10e8823055a0cd617f86fb0cd21ddc2ed42f184ea190c178429b880a135c1a883ec8237009c004800b01460284015802f0286046405d815301021fac08d81eb042e175418187ed20d204640ab8143005602840a9800900060004321827505e60a6c3f78091057a19f418f86590c921a4440080df0562168422a81c88607085c16dc18504010a6e13a864302ae0bcc3f782bd063e191c324864d100620043fe82d90b920ac42c2829b0995046e0a9809d058a24343f58b1d02ae14fc3ff82750236114427984fb08ca11ac36887f90fee20042d182cb024e110c16d82f98942073c3f9411b8fd62c740b8811a85e30a942f682f084b7055c15e82df063d05c6202815709ae0d44286837b096e12ec369411b8fd6055c58e853f0ffe190c13a84050ff2115406187f70b46110c0a084970fc61fea08cc143022e00bc015802d0142054c003811b04d204640b8880f11ea22b4143828f026e25e418189a482e309a4142828b051a211c3f887d9085221c208cc11b04d2050c08b802b005a028405181530016001c004817102321f943e88085026e201c11d825b05520acc40681b5100908ee3218645103a14e440d411984d2054c04e808108e20a1c140828f0d86046409b808704760be46408c870a5205e217cc317062a0be403b83351c160ef628e8178866b101419a8333077a05e4119850d159e) (ReplayFast.packedGroup 6 0x230a156c64700e6192c4f4864913d6114415642f38cde1b22156c6470c9627a408f885f04f60d8c32689e70086275c22e83fd018e19244f5863d0a1213fc5d985dd0ab21dec4ec866b0e320bcc1b282ad06420f12179c647023e217c02189d7004e00d417987c4823f01cc323864b13d2010c4eb845d018e19244f5863d06360c44221837b019603244e388c3056209d42ee811f0eea07a4333815d09b90dee03986470c9627a4324837b13d5110e1b180730c8e19344f3864b13d2031c32489eb136e156c5d9837b8b42032c4e343638c9a192c021837a855b016c323864d13ce192c4f4804313ae11741fe863d04f617743bb8669023e054434288c300de1f1410880aa823f016c323864d13ce192c4f4804313ae117432489eb0c7a0c0c08f85590f8a01c44ec407380860cdc324864713d6192c4f489df0b3e19344f3804313ae031c28484ff062e0ab44ec83c500b60fe45d9855b136e01c403987c511860d8c13c8275131e417c4e343f98c9a192c1bdc5190a810ab62ac832316bd010e06386470c9627a432689e70c9227ac02182ad13b215641bd89df0b3e2ecc1f98b5f0a32150c00585c3031e08bc5a482290db609143288b0d0d7205a21f9c52506810dee323864d13ce19244f582ad13b2156432589e908a20dea156c64d0c96141427f82ad07e60ccc2a18519086d0fce323864d13ce0ab44c78043004e19244f58505062e0fe42ad89b705e61f1401983f287f3192432389eb0c9627a44ef859f072a031c5d9851908910ab615680c707f22ecc1ca853708861126021835b018e191c32586490a0a13dc2e1822f176a2e745a482290db61944382846916be0dac5b98449087a2782234c00b0659110e15683f906f7191c32589e90c9227ac31e837b018a030c4e388c304ea0c0a1fcc6470c9627a432489eb0b3e168422189de855b010c01380c70c8e192c4f4864d13ce19244f5850909fe156c1fc89b705e61f1415683c500b601cc461836313be0dec08f84518b42110e06289c686f7191c32589e908c202fc42f411f8c92191c4f582b7095619344f384010422054c32589e90c7a0c7408f43638c92191c4f582b7095619344f384010422054c32589e90c7a0c742cf8459023f17743ba87770cce19a435786850ea2047c05384ef026602040788924855b191c32489eb07f2192c4f4863d06420ccc4ef859f08b2128c2ee87750cce1d04217413b8c92191c4f5863d09ee0c7418484ab056e13bc17f813b028a2492021c0c70c8e19344f3864913d6142427f80430ab615644db89d907f20ab41bd83c500b601c403987c51186054c10884ab056e0d8c34186670d5e04821fcc6470c9627a4282831704f6110c1f9c6a110bd0ab6323864b13d2277c22c864913d6167c32689e7008615644ec855b136e031c31e831b062217743bb86690d0a0fcc1798a550f8a146410885c306c60ab40f443f38c8e192c4f489df08b219244f5859f0c7a17743bb86690d0a19344f380430ab227642ad89b7018e142427f845106c60de41e2436380b601c43e2815306c5010e06386470c9627a432689e70c9227ac31e8a4f06e60de422883f30ece19a43bb84430086277c2cf84590bb9010e323864b13d2031c527844306e60de432689e708a20fcc3b386690d8a2dcc1fc846110be010c4c78535032d110e13c827b131e010c42f43f9818e293c1b983790c8e19344f3845107e61d9c33487770d3228bc32589e90c9227ac31e85dd0bb6168422189c701d2032c42f43f3818e191c32689e70c7a142427f84f70b2a0fe41f9840113b227743e283c5015a0fb2228c20f0422263c02087c48887031c323850509ee0dcc5b9844f088a27821bdc0c70c8e19344f3864913d60ccc4ec855906f2293a1b1c4010155031e28b86470c9627a428284f7018e11541bd40c78c9a19242a785750aae191c32589e913d618f428284ff09ee031c2ce859f0b42277c4e384370196033419083b30666217c46189d702a212ac15b83630cce1abc3c7811d0c3612344f28483090a2e1a1b1c6470c9a279c1fe864b13d209ec0a8863d0a0a13dc34b87150eea039c1b185db088a0dee22689e0818f155c323864b13d219344f3864913d618f4284831d0636031c461814f09560adc181861d05f609e413d878f0f2e263c42f86670cda1d9435a859502420ff4200805b13ae1f1402180b8818f1934324854f0aea15dc2ab86470c9627a44f3863d06f617743ba87770efa199c334866d0f1e1d9c34e80c710be0544075802705e61f141ecc21108021652063c6490c8e27ac31e80c9018e277c4e384a3074b0ac430e437b84f609d442f80c7138d0c0e15b84ab0bba18743ba82f98f221e3a179c509063a0c6c03880b885e3192c326854285ab1c34332816a859b1af415ec74b0e150ad6337869e855b05b42a142a38a26143c3258649048a16ea14dc4ab02410a1e2958bbe84e313fc18e8311024d09a602b83828477106c0e4c0050e761d8c32d41ad88fe10620b8c64d0c9600440b3818f0a85050e32686490a9e15d20a0c21d02da06ca09cc13905560a9c45b413991660ad4469411b88aa190c13882d50b9e0cd208cc40b106d045e1d2812081e30c2427b8146805f00bc015802d0142028c0a98081001600240138117028604640ab80f104d20c5c08d81390fca203c04388130476)) (q (ReplayFast.packedGroup 6 0x11c444583170612099402180d30c8e192c3268a270a0a13dc564844d085115e617f80e90df615763bc869889e71bec17f44e789ee0c74184814489bb0c5c18882468997146c2a044bf82a203ac05584978d321de4342447b8c92191c3268a290c96289c2cf85a11432032c4e7447180b60c7432486470c9a28a43258a270c7a13fc27b8309017e02f405d81451432273c06388e912c6128c2cf82b11462115457786b501ee19b4512879708df123c2f2861888bb1d5c34e4455856e04821d2c5a107491146277843d8d321de43a843fd8cd61a1a151c521068109660758363024105ce0b082a302e6146409b4173887a010c037850509ee11340b983fd07e60962221c3eb06b110f618b830904c50ff6326864b0c8e0ff21fccb3d07f22da2151c64d0c9614642a18541031e0d6c0a182a3087a2da40a4804307f3095c558413b8c9a1924323813b07f228a221ec5190c96192421e85bb018a16e221ec18f00de144c2cc8443045e091421e8a4f17722c3400581690d72194436d822b05322b9a221c5990a26192c32480c7083a110c5278b9d1772002c19787050ca21cd420c847508fe0e445c5444380de10f61cd84ff09ee0c5c184848f04ca0e440218b9904ae2ada151c06f0c96192427f84f716922cf41cd843d16862bfc12282a30b760e442cc848e887b01bc32686490c8e004421e841d065e1c2c33086bd02ce2d242ae855f145110f6325864909fe13dc2dc85130b322d241cd8b43091e0e420b1c01102c60b34197425996922ed418b830904b10ff61fe8559144e10a62e78a2087fb192c32486471456173c51143f98aba27021f9c51f028504ee326864702750ef6326864b0a9105ce5a99021167104ee2ac855f137d01be09d806f0b3a01fc02d864b0c8e28443248a130c7a141427b831d061205144a5814d02e6236c25582b702421abc33387750bba11542268a0a82e7192c32480c30182031a0b0c43507e5052618b830904c904ee323864b142209ec13a8877017a272a037c64b0c8e28443248a1300de0c5c18882471396168413a82b10c7a141427f84f7175204ec50584550bba1dd4333878f029210dc50484a30826186450685e5091d052628d833d06d62dfc21e8bc88277141427b84390276146c19e836b089504ee325864714221924509806f062e0c4412389cb0b422ea40a4818f14622c5413a82b10c9a283c09d855b0c7a141427f8b65086e0044504816708b2128c35c86bd0bba194433087750eee1cd438586670cd2106c196878f0ea20ff430c847b09dd0526325864714221924509806f062e0c4412389cb0b422c5432689a90a92150c0b0835b0a1e144428d8b65065a1c143288735029210e45d4841b08ea0e442fe8b9508fe2f2a0a4c64700de0c5c18882471396192c50886491426168450585cb179104ee037813b0c96191c508864914260c5c1888149048e110c5d9414982e6063c0a44173827601bc58686470c9628443248a13077a28242cf8bb3018e0fcc1fc822f16be0d6c008817306590ef609d8b4900de2c34323864b14221924509841d077a2d7c0088331049e1c1411785a10ca22ecc36d87350a3216ec2cc8b9d176a2ee420b84190b9e17ac11643bd827601bc32586471422192450983bd1396168421a8bb2877b0c5c188857885370de419e424f866205ce16681688293146417841378c9a192c0d4854280ff01bc09d86470c92284c3268a0f06360c440f489bb026e1f2c03f827111b504de037813b0c9a191c507864914260c4418d81e91376156c284831d017202d47ff8b2d01e306a4066c1fd03110326337868a80df01bc21480c900de192c326817281930ef4037c24f0c8e192c5088649142601bc2d0859f139628240b680cd00f901be127805b02ba192c3238a110c92284c06487cb00de236c03e84ab056e05b44e58275029e4182037c24f0276191c3248a130c9a283c03789bb0ab641045d940c98276191c3248a130c9a283c064816d1376156c1228bb2819319343238a0f080208440a9824f00b605743258a110c92284c31e89cb056209d409b8877047e1ba437586670cd21a0c37c86b1014e0bfc064829b11b50326040864b0c92191c18e80c901e2031c4a5813115dd04de32586471422118413a864914260ac43268a0f080208440a9824f00b6057431e84f7063a0c2411f86e90cce1a0c34b86f9014e039c17f8081026e05244a540418a120c7418d80410171093e09d864b0c8e28443248a130c9a283c12789cb08ba11bc0b684511376236c2ad8bb3019a167c504446f8a3a0bc222ec647049e09144e544518c8e093c4e5813b0c92284c3268a0f0a120c7418d816d035e26ec05c807f0f95112628e864d0c9606842a1425988922cb2127c64b0c8e284413a864914260ac428e864d141e142418e831b062e0c242a181af034202e413187cb0086054c10884010b9a2d4c59c852f049e0962224c26304aa010a221c5a1139505ce0b9854286f70cb4166816686c71abc3c88696855b19ac3b4420b8afe143c2bd413b8a2e050a03fc1110382156c030807f14fd047e3b58718818f170c28885bc80e7145c2a040438c8e19344f3804313ae0ff432589e90c9227ac15689b70ab618f410585950ed219ac3a986fd0ece19a434c8363018e2ecc2d089c7023e217c13d815100e6117406680e70276) (ReplayFast.packedGroup 6 0x482214c6410946169430e43f5800a40fc08343f384f61184277843d01cd0fc6132818c87870d440db43bd83fa06fa1d2c64d0c960dac26543a18a0a13dc226436d8a9e148c8164363876a01da18ec7570d1109e61088401014d09c628c851484171924323831d09ee0c240a289650c92191c3258a2b0a0a13dc18b8309089a099451180430b9e036c56441b783fa026a09dc4ab08aa04ec30e417386da0cf209dc797024f1d5c35a411d86220c2409382a1024e16640b9850909fe04ec08e83c3078a15540c0c5250a2904ee13c81b70a29049e27f8311063a049c3238271041604ec2888513037a07040b9839509ce03141b181db0301031606288e711aa040c45343638c9a192c5328ad1001a150c2a0818f06b60dac1bd8adc830309c4105813b0a2605cc0df81bd0a1213fc18d831106120f0c0f4818108920802062c0c5127203dc500413b89fe14241b1854f0aaa04ea1b1c1bd0a2a09e618d831104eb149c28f81e884e3192432385990aa617fa105c4ff09ee123a0c0c64b0c92142427f83df071a0e4c28785130a9a0d542dc814386660f1209dc3c302e5047632686490a3e153c2bb40cb83021652062c0fd01ea2582037c299204d01061b68046807f191c3268429007e09c4474403f88521924323864d1452192c5138509063a0c6c18b83110612031405c90650f9a222c01f806f00c628e401a8033140e26d40b98a850b42273c020820b027629fa020c31b062205b429b814303d100fe323864b0c9a289c18d830906220c5c0629065111609ec2308509063a10a405c87cd007e192451482b70956032c2cf8a1906c61c7c50380350081032e2848429007e13fc1e185570c8e192c3268a2706360c241888317018a4194445827b08c21924514863d06050316323864d004e09e450c80cb1116192451484ab056e0d8c3258a2708c20312020c14f0081032e1b1803f0c92191c3268a29056e12ac0a784290c96289c31e850909fe0c6c188847b0196273c08e86b10d6a19a433686eb0f2e09d430e815d0aae07a42de4363807e193432384ff09ee0c74184836284f300fc323864d09fe13dc18e830904f20d8e0a2896301ee1234512407f8cd201fa13cc6470c96193451384590c9228a42cf803f056e12ac0a784290c7a142427f811d0d621ad4334866d0e861e5c217861d06420f04037817307462a12062c14f04f601060758363023900fe1be864d0c8e00fc51286470c9a0c2427b831d028a258c26380f70c9228a415b84ab029e0c4408e86ad0ce21d2424385e50bd60a84501403f8c92191c3268a29056e12ac0a7803f0082222c23d811d15de1ad4336879707490106323864d061213dc062831d028a258c282804080ff1d0c215403f8c8e193418484f7018a0c740a2896301ea280c097850506220a842f2803f143202fc445804181aa1134510403f8c92191c3268a29056e12ac0a784290c96289c31e8509063a0c6c2cf84590c321e3c3c987970cce19a433686970e9e1d0c35a84ef085e11541d0807f071228541fa83f10f9a281c05c8041007e009c4da888b04f203aa1d2c2b7095618f427f84f70b3a11ba062c6490c8e193451484ab0af6199c062863d0c96289c3c783bd0aae0e944e782b707e618721dec57b0cce1abc2dd84dd0c8e19342148311063603140f489bf09fe14241de83c3063a01840e387cd016a15540dd81fd1ffe2be226ec6470c9a03142bd86670f1e192451482b70956192c513863d074a18744e783f38b3a13721dec0c508521934323831b062201bc1de81e9137e04ec0348a7e877b03142bd86670f1e1924323864d145212ac3258a270c7a155c1f983a509ba273a062c64d0c8e1924514864b144e0adc2bd86670f1e12ac31e83bd0aae18742cf8a19074a03144e743bd877a15ec33387410c92191c3268a29095610a43258a270a1213fc2c383c506420ccc50c859f20e1161e2bd86670a0a13fc2e1858702e610da2c3c58706f20ef22e1c06f0f1e1924323864d14520adc255864b144e18f450c859f08b218743a086af0956053c22a83a3085d16f61e1813b00dd0ef62c381af077909d62d08275047d161e2bd86670d5e1924323864d145212ac0a784290c96289c284831d063602e43e685c30b42273c22a8061137e05b41de86470c9a15ec33385bd0b0e28622e1c64d0c8e15ec33385bd14321e3c357864914520adc255863d0c3218742ab85e50c8e1934284831b063a10a405c87cd0c9228a415b84ab029e13fc27b8455023a018c03f83c5086a123c5d48483144916f6323864d0a120c6c18e842901721f343c787410d5e192451482b70956053c3258a270c7a13fc2cf84590c3a155c22a842f00c60c841e2807e8b77191c3268649145216ae15b85a3895615fa2c3c4490c8e1934284831b063a10a405c87cd0b0e0ccc03780631ffe29ba2c3c51d0c8e1934284831b063a10a405c87cd0af6199c3c786af0c9228a415b84ab0c96289c31e84ff0a8615fc0308063137e01fc0b683c5139e155c1d2457f829e04822bdc6470c9a053c3258a270d2e15ec445846104f6039a2bdc6470c9a15ec05e89ce8af71a5c323864d0c96289c2bd888b0afe116405f8a188aff191c326864b144e09d43248a290b421dd431e85dc8af709d40a7846101cd11c60a884ab08a909660a882588853191c32684e712c6)))) (q (q (ReplayFast.packedGroup 6 0xaf4213832f0ed2105208ec11d0a9e41623fbc54f03c206ea35ac5230a29162e28b857684c70be4337414988fe106a08ec149023a162c2c1803e823b176c1d285db0fee063412482630292193432485110a2615dc0e0811d10122d94288864d0c9615042248373167a2c0c35a8a46901316645b6862d16d104762ed87f70312098c32686490a22144c2bb864b0c8e082c4e2880916ca078408e48098b3a168433589c2900b0e942ed47f782920c6e297852b1671098e3fb8263031a092440285110c92193428985750aee20241dd818f029207041ca864b03b606fc148831b06b6150218dc813063620562958bac90272a1458a82cd801e0b34357431b884e0ca438686650d3a404c1168afe84c7193432485110a2615dc2ed83170612098c0ed831a8d73013c35c431b8c9a192c18d831712760dcc2a0480f975a18b45d7480d8a562f3a221c44d0885202619085110c92193428985750a1213fc1e081e10aed201e0f083c0900b166418483110a260a840df4803878e0e02400c801178505265e18149100314cc5984149829206323ffc19f03110b36166832c8c77148431d47fd8a9a0e3a3fbc51705e11fc610884010fdb1db42ca47eb8436165a3f4c2ed028d1f9e5498a950a191f9604d80970fc7086405c46d983d61b623ecc1a10ece062c0bc827d05ce09923e9c6bf07051f461ad83568f9b186417c82368ee709240c542218a3a06bc1b9877302ee0d5411087488f97006c3ac47c58b9e1a14084479d8582085418f479194fa29ec18f478f95ca2b8c18f4777884e16a23bac7770e0e1afc1c183c70eea0d623c3c2210b2d1e0e21685dc8ef71afc1c2477988ea10623bbc32906b60d5c3bac4390e991dce28e81af06e615123b5c4170ed30d6c21c83568ecf06840c44765872a0d020c3c93b030d0cde1bc83368ec7151410d87488ebb002c00a86568eb70e6c19847598cae1d2c35f86c28eaf08b4243c6e10b9d0bae30285ff05d6121a15fc6070bfa0afc31547558506178a3a9c25704591d4637e83308d871b0c1c147238a661c8a3a7d00b06591d3620b87390e6a1afc80583830d860ca23a5c6fd06591d2620385968e871e0420c42718b3209c2366c4810d991d0629b818a8e77095c37f472f86b20d5c1e3835b201a0e0a396c36706a9180e1b583548c03180c28986008e4714c439146c980121b22391c52b1e151c7e39b87199952038a35ac23900121ad238bd02f08351c5634f82fe8e170dac1ab470588ce178a381d02f0d511c0628d85148dff08e411446fda016001237dc22f02f51be605680488def09240c7818a8deb067c0ba46f38cbe1b8c11446ef8cc61c941c146eb881a02da374c24302f51b962f985148337066c0c44469873611a236cc24903191b5e35486d5870e1b4e21c86d1878e0d62367c48106aa0d5c1e384390d9b0e1c3c086a88d970f1c35f83868d93005432f46c586b60cb2164c2c90c551b0e1ad83c706a91ae6009809f000e195c33b806c8d6f08e435ac229203e05aa357c00d02cd06062cc81808d5b105c81a83308d57166482646a98902106a257c2ad0cf9053e257848e822f053c08b44cb87fe132a1f9c15107e504ee0a7813a86071904181465d829e1972269c45b09a510f6320843c88ab053c22a463184fe1d522eec6430bb9054e31f8630814b054c05246178c82185a055c1530155029e0a980a68b1f19142c745958c8a1652075c15101d5039e0a880e681d3054407446198c82186230ec6410c39185632086148c37190430d45918c8a1642353c7030da91a7e3ab86b684271bd410946638dea198a34ec6f50dc91a6637a86aa8d2b1d2c354468f8e961a52345c76b0e591a263bc87168d0f1de437746858ec61a9a340c7730eb919de3b986768ce71e0c33944ef8eb213ba33ec75309dd19c63a884ee8cdf1d3c277466d8e9a13ba17fc6ff05fd193e37e82fe84271b6410940058c9e0012331c6630009194e32980048153054c054413d829a04f2243c647090d0b2e32482ca88df056c2374429856210a213cc15304f10f6632283d8823311ac08c4141850a0502335c28520bd02e60ad80b88167056c05940b782b602da05ac15b016905160aa81448b2f19342cb46698c8a3fea31dc54d205118ae324862a8c73191c31d45e38c96178a0a3c155028d18de32386388c53191c31b46278c9218a2312c6490c4d0b1e3248624839f0b1c0e74667832e0bfc37d86618ef21b1232dc2ff09de23ac38046598dee0bfa1f7c2ff0e061c021f4c3ef09ea0fa226ec05509b919563ce86d68ca30ed40f445db8bb62dec2958b828c7b092411645db8a5a14c45e145d98be21d6c39145d58a9e07840de45cf8cb600122e6c1fd0319171e04f808e8b8708e40b245bd8e961a022c3c7630f0d15ee5e18b4d04ae2afa021c5870af6192402185870bd2278a2c9c6490c8e164c2bd89f90bce27da2ddc62d0be116e602c859f890a0e1a2c9c6490c8e164c4fa424d8be2093420d4593943a17a450f45878c92010c4e885e713a515ee2f685eb0415139e4dc85e913791376095801b0122001480a867c89a7053c13b80ea899700d41048061097d121e269863a85970b2c314440b881612bc286447b8c8a164a237c40f0169116632482890b62178a21ec2b70c350a6e28d829a8243054c03184a9024110ae0a782b300c2) (q (ReplayFast.packedGroup 6 0x11ea24bc27b08c203a424b80a888d711ac2318356896713c427e83ea83cb0e441ed83dd062212cc24740b3816602d43ff41e383c6079408e4863882e218681a832e90bf0f7c1c7485d887e105a01fc18b05ce09f401f485b86f60a040c5485983b206f21bdc04508de0dea163c2c70c5613c425886390c0d07460de81bf03ae07440fd811c8aef07642bb48578a3a06bc0bb81db044115de0dd81bd062e15da05ac219012602d242ac4270a1121460ec81db0789213e2aa82ef05ca06fa426c55505ce0b7c0df48498c02181c2cc862a908f1554420c38f0ac220be1aa835904d7133c135457783b215dc417884102f5098e1318618908707ac0dd483f837a06ec0bb817b107e0ae4421484185722102421c2e11083085c08e483f82f60a140bb482f83b215dc142817a902f067c40b4823896a058a40bc177058205e2328c3b30ca120561b0832c901f11fc40746f18de20ef215dc1bf057606ea232c1a9031109ae232826a901f0e1c3c0841a9003077c3fec29d03791fe635f826880f3078403c47cd87620da40b1479d8aaa1bf60df86f1831206ec16f827f0c911a7e16f81bf0c9206ea33dc3d3070e19ec048464d83d60242325c5550379192610e82bb0239176e0d085468b27056c0ac819f008914360ad81550a09142627f83308a0b07f404a44ffa06a1062275c15b02aa0252224c15b02aa056443d87a9010e1fe2205c15b02b201121f8c2e309aa05121d2c0b9043206ea0e9c4e309d213ac2f482d30f99072e0e981ca87430ecc3fe431f8a6e145218dc2710c550c5e0dd82e103790c4603e8077043e02da143c01b207632a404886d301c500fe01f879c84d700fc2054233807e08ca12dc03f04d5075601f825a82c700fc286411d807e0c7a039c1d5037500fe18d803f07e21a340398af31ffe2ce408e8aa700aa16642ed864d0c9615041d2837306b62da48118a590016004c37e832e80e700fc1f8868d0b3201cc143411d87e20e8401f868d0bb615441de83df0bf61582039c509074200fc2a88073052206f40e083f10bb63ffc326864b0a56150c2a083a51662063c1ad8b630892109c588823902c501ce01f83f10d1a16642ed8fff00e6193432586490a0a13fc18b83110a56150c2a083a517622cc40c7835b16c610dc22484271622091c08e823902c6157c4e644f7872a0f1c1c743f98d3e1bc218dc815174900fe01f831b007e2002184c4750ac1010e418895e807f00fc40b85db0742203c289850509fe13dc18b831106120a84247844d04ca06f41c88593008607041ca8309062e09940c5818f09ee1414226835706b611241d283f9030a2c642208aaa807f208c01f85da841703dc469403f975a2e9440b83f10c9a192c316803f041620bc2ad85430a8211241d2818f06b62c240c28b5a901f0e841f886788a1314ac5a643a1901e176c18b83091ffe0e84557835904ca142241ec4270d5920de26682dd0cb51f7e44e80d30fbd1f5644980d50fa9203e2ed850509ee0c5c184844d04ca0d6428485db09ee14142268359078e203c7ff8ad516562ce402c88368a1314240c6483b91b2252407a89ee9073223c48580fd120520de22086cc86db0e1c1e3836d06b120d61298228906327fc07a88e4901f203c5c8482380e6208c5d8482da03a05a2415c4810831203e2958b98901b1afc323c059070d17fe008832c8af71b8411443f1901a203c1f88bc500e62ec432586490a0a13fc5e1851b0a322d8c21b8bbf084e182c10585c514350fc6287857b101a14443248647062e0c242ff8fff036a0fc4598457b8af6143c0de831106120a822bdc80d0a1e06f414881bb101e144432486470bfa3ffc23a8b3115d607f45508bc3157e15ec220882a905340740b5480f974a2036414880d105a20c4406882d0bca203c105482d901a20b44148519106a156c305803f0c5a2f2241ac4ff0a32141428d8437101a1934324820b0c5a16048118a169067120c03748318a32182c5d4482d901a20a42f2882d105e203c316864d0c92141427f85191792182c28d8b69086e109c2c08a16905f00fc2ac820a905b14ac5d6882d0a322f22416c60b0ace1d7c15e851b0a3a2da458c8011084e0cc2406c82d0a1e191c32485110bfa2032416c4750a22143c324864709fe13dc24785ff05221464416852b16a520b62ed852b0a3614745d68bc916d22c64008901b10121b8a415c12b00360154087903901c520a60398822904b18b412648238a562ed2410c055003640f240fc92f1236035c3f748078bce24e2402c0550e951b3e1da838e8c77011429b80468b170164367457783b205da2bac2490b99142628484f703fa0faa1bdc19f00950db621c841a85e3004419842d5833e05da039c80500e50616008837a80e701cc32686490a1213fc2a785170aee201c2ba4137a06a105a08ecb1116c62d34008832d0e1a1a7480d40738c7615340398b63023a193432485090a0a13fc27b852f1646145c17881370aea15dc0c28a47072a0eec0e085cd14ea1ae43f342cd825602420b8c2d5065901ce326864b02e20d6c03941718a9a1934324858b0a2e07042a686490c9a15d41dd836d072a0b345418b11001e0cb4386866502e120760c79012859b14ac1ca82f1031e2a241668b1890370704809481984ca062a40bc80d17891c5e38b87089027015432f4809a062) (ReplayFast.packedGroup 6 0xcac4bc89690c2225d24bcc1551262055c4bbc2dd0b6d25a60ab832b119a0554498830f0a020abc15b89c912d220c24bac15910ce056c3e3814b05fe25cc29f89ec92e7117422f897092bb16742d7883109561862308c15b0f8e083410889990a7627ea195c4e702b605540a587870c2203d415487bd065613a4271845b08be11844a8894112ba1d142d0896f07de083410888ff0a7a256a4b7c15504ee14fc47f45a18a0e0c540aa87990bc616742d785a08e8b05540ab87448657055430880f502ae0cac47f896f0b6d21be13b886e92df1e1c13b815b02aa03d43de82a9029618fc169886e8657055430880f50f0e139c4b7832b04de09ec139892312ba246429d862f12b525a62d8862a8c5f05540ab80f512ca03140ad87bd08020aa4283814b08b21d543d1895f0c0216745e686190f2a1e5c15687290c5e13f2195c15502ae0cac3a2c2d30b6f2594062432b8c2203d40ad81550f7a142c18c832b042225a2195c61101ea25bc0ad81550f7a0aa43c3814b09e615744b88941065614fc4ae45a18c32257a195c61101ea055419589190f0e056c3de814b12de0aa4279855d05fe25c44a0853d12b6049c1f787450f3203e418785010b4218ac2ce85b712a21294217432b8296184407a896f055213cc2ae8787065603aa217c0eb024210bc014802b0e95168630882a901ea139c0aa81570f46257c21e86190b42156c2ce89190cd620e24b8c03501d525be0aa86450c86256c29d895c8657055430880f50a160c64195864512d3165c4ad432b8c22055407a878702b61ef401480f90056198c3868035128208bc15484e70a0e052c0ab850b0a020bfc0938121107623944a8832b06662dac1df855104e210da472c15702b2107406748e38b6216bc067486f8066083443780ea8c23055c308860711c917162e281528c0f140418786270c5616644b285530c0d18460aa8157113e0b443c382ab12d2238c13d84610c2218244b286008c23055c0aa84e709f20c1c5db8637018a05540ab889f099a19040ad87b1029625b4470821108020fbc32d877f0c2217724b6c50b0632165a4b4c6090f0e2594300896892d716cc46f496989ce055c0ad87b112ce296c01a803311ae14fc458496782b605644b3853f0089259e0ad8159008d259627c83070c7118162a9860489cf13e418385e50c6e139a4b1c15b02aa1edc108893291a305540ab893501ee2342105c15502ae082a3ebc15502ae05643eb80f70fdd1fee47180f512b91e8e07a84ab12bd1e1e0aa815702b21fec07a87e089cf140418785e50c4e056c0aa81570a1603144ac894b0f8e258c3d182090422139c3c389fa8f47055c4668501061e179431389ff09560adc0aa8931099a0b740ac886702b61f1c31f814b12ca0fbc3d184c312ce27ec2e289fd0a7227b41ff845f0cb5259e0a583ef0ede056c27e87c692cb055449884cd02b2219c0ad87c70c7e052c13b827b133227f429d89fb080214fc23d89ed0eda117c394496382aa055c0628501061e179431389591296142c18c85970b0227ea38ac0d304de1c5409e495982aa055c2f685e90085252e0aa81570bce082e10589368bb30ed4367839110be08cc19e459f80b20a64242859f0c5a17624a2c46b02c5250e23a839292770d541ac835b0872218a406c80d0e7124e60a8814d087e037a26dc4db028924962aa838e8173087c05c490d80aa198a485c3b307211b3602c86cc92070d5c20283589203000409580dc91f721a4241906291f30e44201839291eb152c2cc861f0c092056005881491e3004c1e9901691df1c941c348ed83fe07e408e48eb876a0e32474c16b0456070414881bc857f154415f48e7874213441c848db83fe02b408e88d581da0112427c55506020a7c427884891a70dac28d85448fcf1f9c457c50109f212323f3c8af0fcd230e2968a80915f22bc45bc15b02aa14d42968505165d1f9e28584f90fce22bc1a183ec915f22bc45b850d114d22de3f3838910ed22ce2208824915f1f9c1c4838b02b6055c441885f115e2a3c027807714d922be3f383890716217c0ad81570a5e2a7c027807715011f9e2aa87e6915b0a44115488982aa05644f0895901a622223f3c7e704e2140427c848e9153110481347f582aa05643fa80d712991f9e3f3815b02aa025c453c8a714ba015453048a780a2013c54548738a662c9242ac5350a622cda3f3c38f072a056c0ab8363114e1f9c551805515d91f9e28088730a0e13e4285847510aa1f9c02a8ad8913b091c06748558006215243ec52f16ed21e621f8253204d21ce43988791116227243cc879009e2a6a43cc87910f9229e0ad8155012d22765b8887910fa013c54d815b02aa141429a8b289117056c0aa83df012d21e643c8a9b00aa2b8a443ca9f0a562a92442caf10a562ba243cc87302b6055443c887691072ddc2978b2491032dc41b08191030921fe29a8ad290fb0c541878319060e1e4243dcadf06c228f243cc389012d21ce4398b8490ef056c0ab807690e721cc02c8057151521d62978a9e90e71434439805915a614bc5744873964e14bc5c64171802205c2438cadf0a622bc2437c55d09e501e60ad83bb00f121b615b861890d729042998a56816b102405a427d850a09f40c548698906106a432c37306a91ea63dd80d30f511fe600f83cf0ff2195a27ec2110802))) (q (q (ReplayFast.packedGroup 6 0x3ec08980430c8212ac07982fb041a08444cc89fb0a7615bc2ac89ef08c20fec031857f022e1ac4097855d01cd03ce08980430956056c3e38155126203ec2ab84f90a1605944fd856f13de0fec031827907fa1a2c05383a70102021c079427982b61f1c07d8113008605944fd856f13de02ac359812082cb12ac320815b0f8e056443381551262221407d85570296055c26984010ab225e41ec876d0ede0ab418e858d133214fc4b289ed018a117c266867c822702ac0ad87c701f615b42b989fb13de018c25481130d6615fa089c15b0f8e100410880fb0aae13e428583fd0d160ab413c83a70b2202041e980f386fa0fac4f840ab910a055449880f302b61f1c0ac886701f60bdc1598113055e0adc4dc89c913fe15b44fd80ab006605944cc859d0cd502ae0ad87c7080203ec2ab80ab063a1fb20b2c9b901f615a44e4815b0f8e05644338033006a00ac014899913da197c0b686bd02ca0c7c2d68b128197084420080ca8b6b055c0ad87b1119a221407d8209042222d42b685a2895f100425783d88ae322142da80fb11ea16742ab815502ae05641a980c511c6055c0ad87af0fae0564105894b093a18543ca82ad07b2233c29d85390ae222aa2dac0fb11ea1674442855702b605540ab815901fa040c3d587cf06a603142f685a5114a0aac30b8795055a0f64450853b0a7215c444645a582b2055c471423d82aa055c44280fb11ea0d4c062889f05a21e1c2ce814b052a256414c85b1117609cc11b89050479168e0aa815711c203d44ad455b82aa055c44284f9060e18dc062878702b6056429d8539009a168c2ad803300721f222d1c15502ae22c407a88fe8b1b00cc13b80ab02260fba2c2c15b0f8e0564433853b0a7226642b8c04d0066156e52d8a570c5a29422acc8850ab227f2021c88502aa055c021455982aa055c3fd44fd910a05540ab89d1123603dc45e44e784721cf420b447b8a9615c437244718a9a0eec1c8445d82b605640d7804488af056c0ac8379008d11560d7817686a713e41838636866b07040de40fb81f62212195c27b08c20cd2131c63703a7074c2f585e912c1074e403893081f70cac0ab826301f6040c0ad815501fa1eac4b688a10802084432281590f9e141c18a830f0a02074c31588a5093a0aac4b280c505a60d4c23085e311450d4e0aa815902ae1f3c283814b0cb609bc13d88930eaa228a0e9c32b02ae098c07d810302b6055407e87ab12da228420082110c8a05643e784e70296167430388a5093a0aac30c87970e52116c230889b114616cc4b28891018a09cc0e9432b84c6055c0aa842e863718e406240fb82b60554285831906361edc07d84010b2e24ca07dc50b0632165c13187d701f62344230814b02aa055c18d8895093e0d4c4b280c5098a1ca43b6815b0f6e24cc2c084fc82870ad407540fb86a6055418d826302ae0cac0a180fb085f13142db435382aa055c31f85b68287055418d815704c61f5c273845b08ae117c496892f124e259406281430a72258c0aa893312ca0cac0ad87b709f20c3c285850102b214fc479803301560c743b6847b0b0a24ac1a883e50aaa21240228a5a828705540ad87b702ae2254285850100b6018c0a18928865705540ad87b7033310041ff89330a72249a07dc26302aa055c18d8895093e056c3db87d702961ca433784ef0f2e1b1c1a99051056a03ec499853b0a7223cc493827712e103ee131815502ae0c6c44a80fb093e056c3db87d709ce0c3c28585010b1a0844195859d0c56082c21e85590ab624a441c8199125a10bc489827308e225c402d8143124d10be0aa8157112a0adc217805b0b4510be187850b0a020c640f483c50a3a05b41998544833305540ad87b702ae225418783190b4a1154489805b03d205740b688f3006609dc0cc432b82aa056c3db8157112a0c3c280886d126e18ac2d785b1125a244c13982af12e210ba18dc26302ae0c3c2808159063618ac19588e311a10cae0ab826301ee25b4263815512ca031431f8501061e0c6c315859d0c4e21242a887d704f6118428785d702b6055c3d788cf0802052c28585010a8217743be872909361264463900711950c6e0ad815704c603dc3d7896d119e1004108815512ca031431f831b098e1f5c273814b0416180424e8bb70656234413d84610cb61ca4309877d0bb90cae0ad81570f5e259c52d80350066231429f88aa8637055c0aa897684c70cac285831904c6165c4fd426382b20cac433826313fa118413d831b02ae23340ad87c702aa24c40a5830f0a02134c41886270c5616644bc8135055e27242da868c826b04d420082110cb60bfc08a831d08ba09e409580e6826b084409a44d38422118413d82b709a604d609a812f05fe117407344d3856e12ac200821108c209ec32d812d07e5098e18d832b02b2219c0ab815b0f8e055449884e70a0e0c544b484d304ee09cc4cc89c90a7625944fd80c5080213342f1815910ce055c46681551262052c2ce85b30b6227cc41884a508b6098a18dc32b02aa24c42738157061e140431f8641146a031441885f50635134e195897912d218440ac886702ae23340ad87c702aa24c4273814b061e140418c82ff046e13cc18e845d12e60be433089ed12ea266401984d313e6257431588310a7212ac21e819913f60574200855b015626e402d81e892eb) (ReplayFast.packedGroup 6 0x1ec410688b102b21f8401a853d11ad02160aa815700f6227c0ac87e1119a221408a81350256021417a82a5117603cc2ac846101ce03ec0ab807b022a23340428885054e22d42b685a301ea155c34d82ad0b2902160aa8157110a03ec03d8115026a020444f815b0f62021c46e8117018a18fc09588cd05a205643f08507062a052c04281410ab20484279855d01d2116c2f185af11bd0506230827b0af1045e27c850b060e18dc1f5847b0a960e42042c14102ae01ec0aa889f02b61ec409a8085117222140998081022a233416881590fc203ec0a58033006a22c446b853f0ab2190c13d865909e6415421681cb0a96045c0e980c4822f055c18c830702a6172408b414182ae01ec0aa889f110a045446682d102b21f840a5830f0a02050209ac11502ae01ec466888502aa227c16881590fc2052c1878501026a05062f282950c4a16741a980c50c7e08f42ac846104f61e0c2794135822a055c03d88cd110a055444f80ff02b21f840ad87b101f605940138033005600a4458865f0d7a04d415382a5116a059c45d8569028205b41de8a8c826b05640ab807b0fc204540ad87b102ca00cc458803511ae14fc2ac827b0c8623340aa889f05a203ec0a584f3085a072c2a5813503a717cc18f413582ae01ec4668155113e0b440ac87e1110a0c540a58307018a133438a8134839705640ab807b0fc222c446b853f0ab209ec230830f0a0218942ce85dc82cb045407a815700f623340aa889f05a2056c3d880fb0a0e0c540a580a9063a05942ac85e30242116447a88bb146a0a9417f416582ae056c03d87b101ea055444f81590fc20c54183849701a604d613288c0824305640ab807b0fc209cc07988ba822b03d40ab807b119a22140aa889f01fe056c3d88043022a129c251883b11be02ac4b286010242059409a80a882cb05640ab87e102b61ec401a802b0052235c3a5833316d504d6055815700f6233402182ab0c82055444f82d102b21f8407d85570a0e0c540a58683063a0be417f861704f616742f1855882432594300815502ae2214055807b113e04ac565411785b6230208ac043022a02ae2f284f9060e05540ab8885008601ec05588cc822b055c03d88cd0556190407a8155113e0b440ac87e1110a03ec2ab8507062a052c30d87970f320fbc13d82730ab222ec4b280c5099a1ca422d896b0bc503d60ab807b119a055444f82d102b21f840ad87b1110a03ec2ab814b09da13941fd84011076168c2b7856b008604e407a861b0f320fbc13b827b1162044e29d855881eb221427c815502ae0c1c2f280ab8bd2029e31b80c480f72214055811300f61d14053407b82b6055444280ab01ea1ef407d81570c8a19042d1895f0ad615b44a4807b00c628b2089c4f9060e18e40ad8155110a02ac07a87bd0422168c07d8157041220e42b789490ada1e8c02182a90aae074c21e8797024e0482053c155110a02ac07a82a90f0e052c0ab830f0a02029c271845b08c2117c4a88559128225944b780c507de16842f289590b5e1892053c155110a02ac07a878702ae029c137827b04e6248c2ac891912ca0314079860112b2156c31785a281e7141c22c40a782b6055444280ab01ea1ef4154878701f6155c0a581570c9e08dc17f82ad12e603cc43780a70226196c3d184a9107615ac06585a28227221405580f502aa23fc4a080fb0aae044c2c8853d0b45044e0408155110a02ac07a84f902ae142c18383d7129e0fb41a8895709920c6a053c14b01560aa411b80f307de1e6432783fd02b6055444280f50f7a03ec2ab84f902ae0c1c08a80a709c201840318839107615cc021861b0bca098a079c15b02aa221405580f50f7a0aa407d855702ae0fec200883b0b4615bc41c8061039502ae44280fb02b605540a5815702b224c443387c7015603cc08981170ab2190c230827911ea0d4c06282dd026a05944fd41158c9e196c1fe8115014d09e60ac8867022e15642308643022602ac0ad87c702aa24c444280fb0296055c187850104f227ec2698211080204d44ff82dd026204b431280c5092e152c2f98033006a266418f89ec84f30554498888509f2055c183827905ba0c6a13cc15910ce045c2ac8461022603cc055815b0f8e03ec0a581658c86155c18185dd13fe1dfc2b683ef041226e208bc11301e602ac0ad87c702b2219c44280fb0aae052c4bc81171466032c4fd853b0a722664026803314a5045e4428979022603cc055815b0f8e05644338155126203ec2ab814b02ae23d41a980c50c7e045c4fd8211026a0fbc271845b0f3227cc30e85af13fd045e0aa8157110a03ec47a83530b0a0312089c0f30156056c3e3815910ce0554498888501f6155c0a5815705fa09ec13985591392259406284cd022616c42d9804313e612ac22d861d02761e5c03080630e5226e441d84010ade27ea089c15910ce09ec2ac826f09fa141c3aa40f382b2219c283859d01e609bc13d84fd0eaa1562079c15b0f8e03cc4dc8209015622140a5811309d2138c215812712f20bfa089c5010b3a056c3e380f31372056443388850a0e05540ab84cb13da044c25484a51076419c4f9411382b61f1c0ac886701e626e426589ed00c208240558155126222140a5842b04b21ac409380330aba2664073853f025a156432182fe81e702ac0ad87c702b2219c0aa8931110a)) (q (ReplayFast.packedGroup 6 0xb3c6a88d550eb61c2481783d887ff12041c243d987b2105a167c51700220b3c1fecd631ae21d6c384902f10ba33ca1fdc6bd07af1b8c184c3f302d10b3e2988517059e09cc672820705e10b3e6b983d70299081e384902f10b9050e1bd8517028635646aa8d35002208e410382f10e1a199434e816b20360aae0e082910c95081e2878395072211d420c904b0e6a157c414414d8472004420b84e70e6a4074805816b0abe0bc20a1c52d1aea14c429680110642143c0a682bf086e118c2368d3d047209b435e86e30ee205a40b582290456169c3bb8207059e0aac321814307ae212a136c2bd20620c220a6c52d029a10fc678414d802205f428784170e6a1cfc80e900b0d3a0bc4197839506c20e441c784d1132a34f411c84e7045208ac0b4816b122e190416782ab04da081c0a6866687e7063c3b9822887b30f5c67484411ab50f5e298843f19e90e9628b8d1886f7346c1a9c52b1a3d0cce153837310ca06a41ed818903161fac0558548865706a4025431d8a5a346a18dc73f0e1a0c2620b8347065d0bf617e8d2e8607008415942ff9a3a109c68b42fd8a5e35d217dcd75084e35a217bc2f70a5e14b469342f79a5a14d46ab42ef8a6635da168c2ef05a10bd62978d6885df14cc174c52f1aed0b6e16882d38a5e346a168cd2d059714ac69842bf895a12d41c8425b854e143c49d835712060f741b7816307720e4412d8310856f0acc39f86a8856b0dbc0b142b380b2198a157c4810c8d0ab620a873520160bc2154c1c110850a563868294854f0dcc1ab42a58902016480c42958fa20cba13dc239106909e61148191105a1b6a13bc481206509ce69b839b1a75098e675839b19dd09660ac8157019d072e23885110a1e072c1c8423d878e0c22043c1dd010d08de1dc81628423192c0ee811d0fba1404105c48f0051082611c81d38532120c81941cb87720afa0ccc4750331066e417839283330e541c8416586b61d2a0a9c1c90831054631f88368297067c1bd414382a20caa0a0c0570ff104ee0cf885a81671024059413986ce1f3209ac6fd031904b615b813a8243008c49c41178766239a08ac1fb0311044e05c83a481fb1e740c640fb83ee066a07bc54d121503d62928435067d03ce2a9880081d314742ed40e785de18e2065c5550721031617484da8157119c3aa40a98aaa06fa053c4bd0595021e2a987fc810b0c14189826080f712542788492808705441398236805313e40aa8157060e221418d807b110a010c01480fd02aa05640ab81030f9e09ec230815b0f56190c07d8557029617b426282d3010a229424e82ab0c361e5c3cc872907de0fec2008209113222842b78838810b00a4169804300f6221407e815502b2055c08187cf04f6056c3d5864301f6155c0a58085093622642b58573114220e415380ca810b03ec4428043005203f4081808505a613142f6807b02aa05640ab87cf08c2190c0a5866d20aa1712042c15702b605543d583fb080222642b588a08053055c0218885010a03dc08087d70156126c24c8477119600a407d8885008602ac24e820b010a03dc0ab815b0f5e029c4678401042201ec3eb827b08c2155c0aa80a9010204ac04380e911921a6c08b82ad018a16042c8402982ae231c0ad87af006a00ac01488c50e960ccc5ac40a982b6055c3d78401042202a418e87f08157056c0ab8043110a021407b87af014e233c263807b0fae118432180fb0aae052c25740a782ae010c442808501ee131c03d87d708c2190c07d814b01e6029c45580e709de0ad40ad81570f5e1f5c13d846101d600d405540e78086221404280f702ae029c455815b0f5e0ffc055c53d1189029e07d8885008603dc079815b02ae1ebc263807b0fae09ec230864309f205540a5830701ce0fec463856b041602ac2f285e7014d02ae07b815702b61ebc0a587d7098e03cc07383fb118e15ac105856f027200cc10685570156186c09687930aba03a2079c157093a126c105856b118d039e019820d01e613bc06480a88157056c0ab87af0aae052c27283fb118e15bc2b5813904160fbc3cc861a810b01ec44280430fae09ec23080fb02b605540ab87b7112a127c04288f30066259407383fb080224a4499856f10720acc0308258810b010c0aa8157112a127c0ad87b700f622143eb827b08c2190c07d85570296259406284c50156021449340e7910a010c0aa8157018a131444a849f00f61f5c321850709f20c54183815907e60994226881e810b05540ad87b7029614f404240ab806a0ffc0a184ee810b12bc499407b8086221407d855702b605540a5815702b201ec07b849f01fa1edc3f78935010a14fc29d8927033224cc22f864507b21db42178728810b010c442807b01ee055407e893502b21fbc0ad87b701f6055c4798033010a23d41a985a5018a252c2058a5a810b2214021807b01fa055407b89350a0e0c542f1407b8086221403d815502ae234408188a280f7010c28383150ae2178a021c88502b6055c03d88cd0f62021410682111162168c089807b010a22140ab88cd02b61ec410885a301ce0834458820311720bec0aa889f02b21f841838461008603a406986311181010e03d80850b6a010c0ab815b0f62082445a80fb110a233410885a30ade236425382f70aae1a5c17c80ab0c3503ce095813308a203a2073c15702b6) (ReplayFast.packedGroup 6 0xd7422f8003064a0d1c09580e301be023425f809088bf198c02a8e148407080c28c80110a1e04dc1c8847506860bac00f852d08be0154331873f09e6106222fc52d040614640088d8f084e09b435e86e309c5080e21f85190022143c09b839108ea0d0c175801f0a5a106c39f866300aa145c71c8e6d029a39ca09bc51906860bac09b820304df14b46d04203887e0d0c1758519026e0e5400f805b0a5a0d1c02a812b1db6109c20b87370e6a1cfc81d8ca92016198c06f80e30652002c22f826f06ba0d14048820301190d1e29a843f1c2e109c20b902f0e6e1c24654832906b60d847038c010352062c195824901ca038209bc4f10a5a00441ca801f026e0d1c3a580551b1904de2968395026e13ce2138dfc89e310fc0088395003e016c2968137083e13c402a812b0e96173c32b836106ba0d14349863509ba037c071808d097f09bc101c203097d13c61ca8137084e39ca09bc13705e113be81d8ca901221b6407142eb8a320baa276c50d0a1e13a60fe86f10b990bae27482ff095611ec17544e18cca1a7405d42eb87760e5429a852d0a6213b47b785ff0e1a1a7433284e105d63caa270c01109c113b62968361068e317462c814d185d11b6213846c89d312ac29a852d05d63a22273c0231b5d0bfe17f84ab0a5a14d41758f1c85ff146417f44e58a6a14b477f42ff895611ec17f44e39b86138611c80ba85ff0bfc29a852d0a360bac77f44db8a5a134e28d8ea885ff143c29684d309b60d8417f85171bed136e28b8c5889a7143c1c8847509a6004426d852d0a6a138417f82eb1b6513862968361068e31740a6c4270299136e2968c2f1eda0d84200c4270801134e2968edb182e109c1b0800b080112ae28c84aa830b011c022835b031e0612255c4ab09a5132e39b90271952132607f80e289571464108851b095d02ee28788e8816302c426580bb00ed11ee26480ad09b602b4287847b0c760e4c0ac80ef0955136e03b80bb0c75132626484d38422146c6a244c989920ed410884ae899702c420280468993143c1c884750a3612f41088d111a6635346738239087e106c39f85350d3a349411484c783521dca262ceb50a5e3a0223dc38908f512f60a18d48895f14c46a744ab87c208da254c023087e0ada103c361084e081c1974153890201640a944a580b2120415988ee894710fc366449f8a323ed224ec5171f61126e2968f8e88f702b423d84d5012d0bae28682ea892f14b4765447b815a402404b82ed028911b62878393071e11d41ca850885d707f420542c78a3635220e4c02303922172160c2c705d505c63bd87068287050c10882c102e110be365835887fb0af480886c30bfd086e43281a90312062c055821a85830c0405e82c103520b3a1d7c76b065d05c60a182110a2e05c218ec23702c60f6c1c742f788720a9a16dc39b0eb10ad62978d6e84c70e4c1c784cf029d05c6060822f04c60d5c48182a706b60c441608395048e0c4c13981c102e20b6a142c3dd046d098e06080bd045e143c21c828505b60044131816b02d207040c781bb00ea0b3c10c827284c7004435d82630dc2118418282b5084e34a413d8cec84e701d4375807c84c71af435d82bd20621b84178841704c609cc694827b1ad50a1615c824706260c541428289085e211a167c373009508460a1821105ed0b0e0ab815b00e90b0616182c1075e0c3416182c1016e01d213bc0230cbd08462368517042208bc28782cf1a26354c6a88d5500221d6c386866502d607040de8cff052209dc21542cf842208bc18e82cf00220ff42968cf10a5a004442e826d0e6a1af43b8900b02d616a4178855f1add08461088087060309f412342b985820ae4325421184fa091c180830d05720842168c60b0bdd0a06812841682870b440a1851705010496092807c87e71b4432342ff887e008c23d42fb8a5a341a140c2ff08da1184140801105f60ad421383f2856b35ac6b18d0919e6162c1cd8373054a00545f44281883a2394199850f026a211c0fb81fb07b60f7405b8749092a04740d3818b05020a0c0678549024a0ad224ac12303ba01d2249c3610e9511ee1c8838f08ea0f1c20d870f069d11de3928345070511b622d852d05f511866b384271ae1116e6ac84271aa50c1669c84271a7d068e1828313034620621d7c07d081a01d211bc3af046d11660d4818a88a313544ca421b86a2086c217443d843202da217c3510e921522216c1690af61aea215cd350a5a34f210dc21b0a91102e28780a9037606240c681a7109a192212ccaa50a622a5a0a1c2d102860964205424f8472093a205cd6907e714ac6b643098cca1a74184425986f6004412c840b1ac63424240858b08320d6c430424f80221d6c1cd870d07e6093a205c25906f6145c205870d0e121a748178419082e10e41ab85370316092437f8d37090233ea205c01105e20cbc139835b06ae0d5421c83c7029a357c3668d0484b309646ba852b1af5096612c837a84b708e418442598022096439a900b08150966190850f0832105c23a843907220d5c12d83b906de10dc12c440b881608e420acd3d0a563502205c5170022143c178832f072a0d6c1c8838f08ea0f6c40486bd0ee205a42d3818f0bae06243f58548880313fc19743f38d3a0fca1ecc2910ba9050e0a18d53059f14b46b4414385a20dec0a180110a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x17142738059090208ec21f855b8a2e14646fc44ef9e2613b46af44779cba147c730426f8a3a04dc136842704de2174818853d0a2e3afa137c5171bcd09b628b85191fa5084628e826d002208441cd84770ab609bc27785a980b212043c2849684df01641cd826f0bd612041c2872106961c0a2adc39b079e09a42968721205e09bc7658497884e20aa137c5eb0d9a10fc137426d8a3a11dc108839b05d609b424b805907360d1415284ef8a6a065a175c01f121a0f3c392826884db01641cd84e7068a0a942f5421188ee156c136851d0022000c000859d026e16dc75e84271b36217421f87370bda04dc1a184ed04223b041ea82ea84db147409b826d09da13bc2968ec089df156c23b81370b5214f42778d5c84db04dc13685ed8a6a3a0a136c55b026e14f413685351e2116de008800f1931156e09b85190a5a3f5a29dc4ed1e2111de28e81370a76156c7078c810736014c00785b70e96198c23b45b7803e00942c8455b8a76156c2d480111b1216dc64545a9802209b429e455b8ab617b402985a88ab704dc2ad460780ae0d1229dc53b0a5a38522fac5191d8514ee2fa86070bea004409b853d04da396c02b853a8c0f04dc2ad80570b6b14d428c85b51a1109b6008826c8c0314647e745f58bda16742fa801f004a008c0a184ed1b0117d600885f38cbe14f22f6c1370ab6139c1a2455b8a32398224bc497084e04ea273c01f004a008c10743458022198c386872507360e0c1a285fe821304ac2e783f50d0a0a4408481bf08ea156a24bc02309cd065e74284ed1a2d04de28e8137032e125a2f5c5190a3a3b322f3c5191ec1177628b85191ed116a628c8c8e8693145c2d4420f8a32083a09bc197069236fc2ee8137001a0d240cb85e70a7917a628d8efa89cf007c27345e79b120144277865f09cf33b427684e68bbb065c1a485db8a3237ca09bc349032e04dc63c45d79e3613b46b345c989be05121a4c3490a5a065c28d8f8e8b8b145c28c8e6e8b6714647f244ff8a3239a21a4c0230b660d240cb85c50d7a13fa2e2c0110cbe014471a44ff8a2e38d40288011000a402c32b86771eba0e8c0e3874b102a01b4357835b09fe30aa1a4c5b3069200440cb85b78a7a004413b8051009e14ee68184ed0a7516ce2d98137032e32ea2d9c3490022065c09b853d191613bc0cb813718da13b429a8cac869316cc0088023032e146428b8fe51cd20e8c0e380510e9609dc32b835b06c21af433b834918a916d62768e2a8b67065c09b851919b116c628c8f3e841b146c22f41978a3608340cb852d1e7908360cb820c8b5f109c6e245ad884e21722d4ccef09da36c22d2cd3f09da3bc22d1ce1d09da33ea2d0cda709da33922cac3a300a21d421a6c0510cc50d2603684ff02cd083609b852d197a145c28c8f6d084e370c007843f00462174356873f0746198c0288e368297146476d413b869a0d2443140bd8a52143c63b8a5f041a31d4005808101f62f4409d814b0ffe074405e81b50de911be022846f0095164670384ed19ed15ee6c984ed19c1134e1d180510e95065e0cb81370a5a15ec2c8800f0a3a134a2c8c52d032e147428d8ea9032e14b409b85190b2a164428e857b0746109c356843f1b41165628e8eda8b23145c2c6c51d1da516160cc823a8aff143c3a88663072a1cfc3bc83908af7147464f416f837605bc0c44197832e004400681370a3614b4663457984520a4412481bd031607042b7c18f0b85065e2b7851b032d083e67984ed1b69065e0cb84ef20620af428785350a32083c028865f04ee0d341a4841b08ea0e441ca832d1b5213b4673420f8a5a14d409b857304da331a106cc6309da31d20cbc4fd046208d429e875f0dc61af4296851908be04dc29a852d0af208340e3816706fe01441d18565041e15ec6da80230cc600143868675032d15ee0c784ed031635d412486b9045a2eec14b8666841b145c7f94197838e0e8c0b385650bfe2054036820d0cd2065c179876e8af3146466e4573996613b4638457180a2197a2b7c51b0a5a15bc29e8e4504db109c136456f8a3239ca09bc51b026d15b681d808c8ad7145c79d4569821e1a543714075813a01d22adc3930ab307ac2a4c3c709b91426287850900aa04ac1e3865720060e4c35281c108ea06f429cc291021d12ae2968e44893714b47b642ff83de13720bac0e501b904de0ba8137093505d628e82fe8183030412182008183076410c821704ba03040ba424383b20b0c07d81ab04e603040918175033a04720d5c1ab0dea090c08e42ff85fe04dc24b42ff82ba146409b83430ab2152425582ff08f613b41ca8539002214f415e88150a6a30822acc01102ba04dc1a18559095613b429a8f1e8ab33fa45d38e691be60f5426e81eb03de102c78f4549802204dc2a484ef002214f429c45498a5a399a29ec23909f914ee29a8e248a7314b47af450980aa143c28444e7804a139a284d0030552137227fc18f013a012227ec6bd0dc602ea279c733045913c631a808c89df007c40944e38a32145c7cc44bf8a6a36a222fc5191f350d7e38c86dc826f04dc29685310a363e721a3c29911f50bae09584ee8483146c6e84203803e24320d5c1ab048205d209bc51d040609bc101850f026e0e3c1e3839106860bac28c843f08ea007c02d841b0a5a1cdc39f9001207632a41a7835f06c2) (q (ReplayFast.packedGroup 6 0xf4c008805700361bba073c51d01cd0fee1c98285072106ae0fd81d1036a06aa0ccc1990661047e0128e530a5e3882073c11f01ce13ba18bc50f09c60fea073c11f0aba039c58280251d5e109c2878ec10a5e3a0c27681351a2a07ac00d812b00aa0754608800b0a9224ea08fc51d023d066e445819a8183076418b80c1037516861ef888b108d1636280850b02ae056c12e83c4898b211c2ac80fc88db2ef46ba884701fa0f1c0f584dd1ce5090e0ec831704850ebe39f870d075d0756153886508720f1c20b8737207632a404680df013a185a073c42701ce1314236858d02ea14bc0ea458d80160004095857904a614bc60b82a708721c7c20b45799d1215ce2958e8c88db1314213846d0af20f7c0ba852f1a19131601284c481cf155c2ce842709da15cc199858d00162f6c60b8a3f0256211c07e83db07ba1fac4ca839912a6160407389548b1b0dec2bcc01b00aa15fa2b9c0250ad73ad42958eb88abb109c012850f0022053421c84410a7a0af4271832f06b60d5c7d644ef89de1422294c52f1c29142670a84f38a563862277c427004a143c008814d087214f415e84e3065e0d6c1ab8e4c89c70af481883f785e206660cc8418823f047c1fb447d803624320eacaf708fa34320bacd1b161e11f20a5cd2d165e11f2025c1a50095047e012850f029617b40088175023e14bc0ea84ed0a322e4c6b181350036015409581eb0ca6137414383c704921d041aa44db84a6008428780550256197c32986e309e60a1a0bac5191f55052e2ab81750296009425f851909b614bc74544db9626211c1ef8d1d078e143c09a833303d6306400584dc897f146475b4479828615ca0bac1750a5e117c21084790a320bf4599847c88f305d422f852b09da14646bd4421804a0ffc276842088bf0044287801b00aa042409585090afe194c32b8111045e107465486a5019e039406f80dd0826089c0874175804a109422f847902ea146417e8bbd08fb0f7c42344798a323caa22fc025084a13b422f85191ae9117e008850f00360154084812b0a12194c2bf8111045e32a420e80cf01ca056406f80dd108e04d42098227078e07ac41044258a323f02210c5191ab105d612980210022143c02a8109025614242bf8653022208bc20e8ca902ea033a1ffc5191e190e66287839887ef1464739852b1cf10f2e1d183a887130e2441743a9838e1ae21ccc2bf1289066e42f83df0335009628e8024826f0164240900e80ef01641ff4025804a01dc28b858c804b01dc09b802506cb145c6e04137826e01dc01285171eb904de09b8077004600942ee851b0ad6004421381530046009400885ad0e7e14d433180570b4504de09b802500ee145c7a9407780ee009474b813700ee009474a83459c12146428d8e9d1d220b1e1cd85a880ef146c03b413b80b20f3c10188ee81d70b8c0a24077804a03ac6dc82c700ee0e6c09d85a9004a36fa09dcd890022009421385350276181c2d042c7804a14646e240eb80ee03ac0128f39004a10fc71786cd079a3cf2075c07701d6008c02c834481d703ac0088077073608340128e34841b10fc41e40eb81d6083403b427f8a3238ea13bc5190b490836011834500ae01642da41d58a323c5a08fc5191fad01de2968025026e3d52012c11f0a5201dc01284da823f01dc012852d0a3a3aa203bc11f00ee009428d8dcc823f146c08f8077004a12fa08fc20d0af24044818811f00ee009409b8dcb09020164354834b070d047e03b80251b0903ae296845e80ef03ac03b80250a36145c7c640eb81d601dc01285350a2e146c77e40eb83aa10fc0758077004a15e4818852d10ba047c212842104ee13b46834277a0221c440118057079e1b2413b834f070600341fb83a906ca1a2439541d580ee009428d84e281d701dc012813701d63f2c2908f8281d704dc012807701d614d478985211df103ae13f843f026e009403b81d5004615e42de868f2062048442e841b084a108423e82c700aa04ac36480e301be092412580eb031a15740f5809107960f5430d42c789da05f427785211a8d09fe09b807704d908761af822c83ab39042908e5c823f10fc3544077804a14d408f85e9004a047c1cc820d0c2a155c0ae84ed0af216f480882c700b2008c28783cf02560e0c0468091072a02740f581bb037e0aec0c68189043a07a413f81d500ed0e6628d8e42823f083430a8025087e047c35490310af2146c272411f8a6a009408f851b1c3d047e21f8615041a00942768579206214b442e841b083a10942108479023e146c6a5411f8d1e0484808871100ae0f3c13b86c913020e0c1ad839507320cec1b2811f15b619f230dcb8f0ce115e611c850f0d7a1b8c2bc901a8c2b146c30a461781ca18ea30ac025026e149e2968f84841b0094296820c8a47185429185271fa5185675f851f1d85184e28e85171b3d0d2628b83488c2314746ce45f58a3a366a2f6c51d0be916de28e85191c2d16ce28b85b28423145c6f740258a2e009400882110b1b14b42c643498a3a0d222d9c5191e490d2628c8ed484df145c28e8ebe804b0844012813704de145c2738e651bde147402c83491d91139e28b85b2869309dc29e426f8a2e3f2a012c21104de139c21385b70bda054c00f8025069117b628b8d8a8b6f109c01181c910ba054c02b90310a7a14d428e859089cf) (ReplayFast.packedGroup 6 0x2ec040826f09b6396c100830d06260c6410c8085048e211c3e083dd0106051c488449f802209fc29e811f093e138413f859d02ba02ec19084e700a2016425e83270a7512f625e8c6c89cf155c05d86c909ce34a419383fd1e21139e276821b17c9138600d80550be5127e05d847b9cce14ac735445f8a563f4208fc45f04721674008815d0176009424f817d0042094c13d85f30d6e1b6c0e3901d02d20644297811f00b23ea4622847b1995127e27084ed093d13860128f06893f00946a9445f8036004405d85f300aa009472743fd87360ff21f9c15520a607ec09a4371838201840dd81eb01150cc60c5818904920af213fc0bb0bce0cc413f82530042004405d802509ce127c1b88601074b016416d4371804a02ec24f802100220c9c1d280550256194c14381ef06e109fe1988011017600942738557093e09fc300839b00b21d6400a85191e3e086c62a427f804a02ec24f832704fe0e9628c8d6a84ff009405d849f0022143c28c8f1f174e09fa1b8c5191fd10cc605d84fe84df00441cd84208177145c05d41d58522175464941718ad208b2073c171066102ee28e826f03aa002c00880bb01ce384c23c8c1484df075400880e7004a147475941d58a3a09bc0ea842712760f1c1d780bb01ce0dc4240880d092d0dc670983a51c6d0c5e240831683ab09bc0ea80bb01ce17141a480210b5213b42d943498902016433183178e7e1c94354843907e509be0ea80bb01ce00946aa8e510b46054c01084ed1e1107560ea80bb00ae006c331873f0e4a09bc24086d684df075405d80570036198c1d7842701ce1712136c663075d075607380250176015c00d850f0cae1a9472884810256043c14881bf1f7607ac0a1c3d309b902ee28e80e70b2202ec008826f064e003c00880e703aa3464632851f02850756005801100060004073826d084e145c7098c1502560752136c0e70691012e18e808706e203bc025811c8177164407380bb062e09bc2c880bb062e145c0738f5308be0ebc332869d04da08e413d816904521bdc789426d81ce09b2230c427075e0e9611c84e0862f039c19383a50a2e0c9c0738d3b1ade14642308d71047214bc18b8d2a8b5314646b845a5834a2352291c111019d11de11781110826033c205c0e501bd0d160ac830f02ae0c5444e40bb8816039c05d8523084e16441a28e0e81771694205859101ce0ebc1a286650d3a38cc05d823908ed1696205845f81ce109c136440b8b22102c28b80e71c262c2c4238e99078e136c26e85a91d0d102e2c8845f0a2e102c073850f09c6169429e85c48b5307ac07e45a58a1e2d1c4238e37078e3d9c26e81eb03de04d4776445f884e039c22f85c48b47009407384270b51164607380250b4616942db80e7004a164428b8f488b23145c07380250a1e3acc2c885b48b6f109c07385170b6b00942d4c5191f79169628b8fa68b47009400885171d651646271853c88bf039c1a4845f0bb9157639f870d0ea20cbc1ca835b07220d5c23a8ffc884b0e8c02787508817143c00d80550256173c3a88685072a0e441c78475078e043c39984dc868b11f41d740e78a3a039a193c50f03350c9621c847506ae0e441ad8395065101d60888074849f0e6c12740b1880602c218ec3fb0916122418e427f908e156409a4277903606ea073c0e704fe0e6c19283450022108419385a9054a008413b43278b4614bc71c4325804a146471885a91e99086e10d82a684ff039c212840b04fe00440058325064e382474a8afb181a211c1ed83dd07be0e641b989951a1e04ac49e427f81ce109428c840b074609fc21383af127613bc23e855d0286319a277ce390a5638f2205c55701ce109428c840b0022002c74a8c0d06663a6c2978e7c8817039c21285190a1e09fc21383310d5a24ec3848439205e0a9c1ab841906b60dbc23a840b097e13bc2aec3df09da1526774852f1ea913be2878d3715222f7c1fd801509a6319a205ce331c12300c56b83df07f633ec1d48c8484ff09fc5a78f57108e0f7c7b683c71a7e13740f581ef08163bc225fc01b1009109607380250a1e14647a6842709de0e547498e311e8a1094008839108ea106439f84bf0cc514a62978f4a89df00940738e931c623d340088427084a1d4425fc0551a6a13b47a5852f1dcd1096012801b004234d42768ee681cf147407343ff8d0a043a15ec1eb050d093e03b858b0e360d6c3a740e781ce0e6c12783ff084a109c2d482bd00060044005874d08720a9c60042bd81ce0e6c12783ff084a16a421384210eb60af429e85290b2110962128011001616dc2c5851906e63062212c519084a008429782a51ce5109671582a50b1600541b98c2487ff039c1cd802507fe004425f85a91c190ffe12780e7073600941ff84270b521d6c70682bd0a790ffe01283ff00420a9428c8e54849f039c1cd84ed049e1094029800f0eb2108400a84ef084e1d6c49d8707078e1f4a277c5191a122fa423cc3730b15109612784ed01ce05f41cd8425084e11e4001801100161d3421c8441054e306a23cc59d073610843ad8143057a14f463244258a1e109402b801b084200442db848100ee04ac38e872120761a14817810f0d520a4421c81bf06b207ac1e38090884b146423c442180ae1f2a127c0e702fa0e6c0128421084e16a41278e0c8843009421284bf0842))) (q (q (ReplayFast.packedGroup 6 0xa4e122904102f207042b386090a7e031a102c52f0042020c10284270a763f6c66984830c16076437d904a840b14bc7eb852f00423f6c8208f5503b2094c14c8cd3045a003c028848683e7088427f852f010614f41cd821500b20b1c09b87750e3a1c6c39084230a6632a436090490dc21794021868d0b323dca021c02104a608b41148293052e08bc0bc817b031e07040c1837f0aca159c10286190f1a0be432a8043120207ca29ec02101061a342a985990a662e5c7ee8577084e335429dc00f0b2913fe29784e884c7098c1ac44e98a663b72270c37317d9136e11690270dc610e4808880306b10b9e1538c0c85ab154c0df422185aa088404182e709c112761e3892485cf020c29584da85ab0b541108557010636747428e110822304c0058b070b4203f442385591a2d0b56110808305aa0b9c24e8e1085cf088404184e905ce36bc55c803e85cf020c172885705cd13a611085570106367474282e5182610461b981a90312151402484110fd50886273822109d2065a27ec52f1ebd13a6274852f1be113a642b852f0042314c00585550b4203046b48cd700aa04ac08483a30d721d7431a837084430884273c52f1ccd12f624283848443155c0cb84bd1bca08841cd805908c22fda25ec557044214bc25e800b18a50b5616a8ebc89c33b2c5d0803f1e39136e7908bab007d12f67e682151ccd127e2958f20893b2b8c01f8e2485cf292c01f8c2085ab2e1401f8f10842b00841d2419f902e1ffc0cf82d5031605e410a82e704fa0472230c00b002e1d621b2cf15171a00fa199caf11c5a00fe3b381a102f200fc0bb43258a5638b218ec52b1e310b96005801507490b6e095833085a70b9431c427f89720f12137c50d09d109b62a8831c849f004c48642359b3a006c68b42198736016439742118aee32fa107cf5906063bca0d5c609045e1702073c68d1fd9023e1e381aa81070094041808f1bb236ec6c385110a1e039c6ed86b50a3e36646ef8011084e14f481884e3092e375a073c0250106023c6ec8dbb1b0e143c28e8d99002214646ef8427058e039c29e41ab872a2492073c4e31bad02ce2978fb28143120402c839b01cd023e041808f1b06023c0418365011e020c6df85190b5e37141638dbd064e155c67280550142007400980b31b4d051e618852b185d047e2958d3c817b14ac6fb40a18142004428786630ab902ce1998bf08143023c041851d1b29023e0508083011e362428c827f1b1d0286041808f0a3a35fa047c0a1016609fc041821101660044050808f00b20ff429e40b38106023c05080b3058e184a059c0830c210286047808301420044059824f0ab502ce04185da8143020c28e849c811f145c10780bd011e020c050827f1b3d028605e820f084e08640508327011e020c2878cef1576015442380c118f6003c2bf811f002636c45fc80fb028e02cc2d281aa843302f4107808f010614442878de70d6a09fc6cd420f811e020c2ad413382b214041878157062a141c21b889c817b023c0418210814702d42d240a18a1e1cfc3868419064a105a047c55701060b6c169808f0022002c050849d0b3a364c10d8bec8143003c19380830a1e030405e408f85a60b6c193855708c214742ab8083011e1674213827f075e364c2bd8333121a004c5f6408f8aae020c24e826f041e146402a80830a1e2b0c5608ac50432211c09a8013078e07ac32b865f04da18d427e8423083e02440478235046204c409980a10146196a230c0830bb633b43088daf0b3a01542f9821b00262fda025c13503f607dc02542d381060b4c008852f0a3a3682169c46105b60c9c041849f084e09fc1d7811f0a3a0b4a24fcced00aa007428e85f31b39127628c8da288c3020c28c852f1bf90b6e04182db02ba17d2189c29104590b6e0418de51b3609fc28c8dea84ff0044230426f8a3236d210cc21b17f9047e00e890c8177015409581ef050e194a041c0bb0106147408f81978a5e3b2a0b7c2530ead051e287816e823f047c04180bb032e147402a8e10823f047c05d808304fd047e10c811f028e020c05d81970a3a006c2ce8083017609bc0058c130a2e086a137c2db0a2e3b2208fc147010602ec287821904de003c005811f1d0a3c4465683270181047e2ce80830176147475e811f182509be04180bb04de09fe28e8e8484df051c04180bb04de065e28e819684df147404180bb0a1e2c1c75e8847026a0f1c0f584dd1c21086605d80830bd5051e05d802501061474758411f8a2e0cca041c11f010602ec0128f47028e015402c8d39064e3d420a3c147004202ec01280831e8e004410c8d39064e3d4428b82db1eb908660a3811f0176020c5a280251e8e004428b8f5d04de3d4442383c705fe3d7a0a3c08301763bac08f80bb01062d140128f470022143c27681351a7207ac26e8f5f078e0f4c4238f50823f020c05d8e34810b199434e825a810709fc2ce801102ba02ec1908085023e138404180210be6014402c852f028d020e05d8083002209fc08f84e10431047e041811e8433145c2eb411f8176145c7324085810602ec012849c810709fc08f815d0642167400880bb093e008412985f30d6e071c2978083010a01640a3c4bd064e3f32042c49f0a5e02ec73340838a1e09fc008849f04a61adc0e081bb037a0b8401085f302fa047c11c859d02ba) (ReplayFast.packedGroup 6 0x4d42ac8e02850b3c6414a8fdc80f70c240f68083014e145402180110b3201ec2d082851b6e3ccc1108d30850b0c24053804300220a1402a8325044f006c09585cf0ca6001414b83310d0a4074124818f031a05a40f58227047b137411e810e864b010c0088083050a01542d085150b32155c5638847026a0f741ed87eb08220c445ff844d00260d5c1ad84d30e9631fc1ca81e4850b168404185150b32010c0088557154a211c09a8cf507ba0f6c3f5841106222fac226801506ae0d6c2698c73050a079203dcded1e3201ec7f08b97090609bc09a8d6507e607ac0fd8fd902561374314858912c10c260f980a71c5a0c247318325052a39e2192c0830a2a1664021819b1a16155c578884701fa0f6c3f5841118120c44192838903ca0f2c648432595e20e441fd839507523242188c36f0bbe1502184ce2d1b22010c008839b04de108468542cb8256108a14ac4270529029e0418513014e0b2c0f68679052714bc7ec40a78a26020c33c82cb03da144c021801101063c646f6868d1fc2120c14c8293045e08e47ee80a708321cfc34e847d045a15d46b240a78106144c3468557083a17042df8411014e17842ef86a1019d0b2e28980830d1a39ec2aa8e63033f11fc0cf42958086004411c814d061210e414a42938532120c0218011061208ac39f870d0f161b6c43485ef203a10e40b583570abe1b12110c4830532084602a81f1803604ac1ff85ce83db12040cf41a18a261a3473b419f8736010c008819f078e0e0438d8721201640bc19687690835067e1aa835906b610e438b85fe82972cdc2bb8cb48153003c2b8406f96a20842021c04300de02a42bc406f829601bc2d080a9044205d40cf81f106a6006c09581a103da14ac74f41ed8906015414c83470a56043c21c8b170d4607b41ac41f180de168405483530a5607c2121c69301c507c600d814b0442020c03786790b3215540548b171dc203f4423842703d60f1c29d84dd1946002c0258c1a83db40ec1e3864d01f906860a5806f010602a42ab8b1b01fa211c0f583c709ba002c2088c1c833f088403780a9029605d42958da482eb15546d08e9b02ea2c3c07e884703d60f1c26e800f0016327c60b804b1dbe120c14c8820829702a42844109896e0c42054c22100de010c42b83210aae0a4c1e385a10aaa067c0d0814b048603041658055003604ac0548bd3001e0e8c23e865709ba04243b086350b060dc42b240a98256006c02a855500161d742e784dd021218d434086e103d6160c0f881ed011a02a40dd809f05220704653822d0ac6092c32e424397de338c060800b18ea090c1d186b9084e07048208db48527211c2c68924829716842aa8b2f0296308c060884700aa004c0058db319620f1c32b812b013e13c20d0c557010600fc3b381a10a16141c3f5818b02f2150c122875483af075c374424381062ab45f785770026109463a419f82ee0c94714417781061f62037c06f02ee020c01f850b09f2141c286844282ef0884021806f02ee36040418221008601bc0cf839b02ee016416381370b161dd438d841d20920a4c6da419f82ee067c0418ab5007d067e6d68177833e090c041803f0ece068428084f902ee0b9e24681b50051090e1218e2901060e6c02c82c7026e162c3ba871b083a41241498f2a8487090c041852b0665090e1cd808300b20b1c09b82e50b161dd438d841d20920a4c42b8c2483a711041408752833f067c0418364833f0c740cf8083084e074c03d803f060e0c3c10cc2a10051074e041868d0b3214ac7ee419f810614ac0cf82190486074c5a0803e8487020c570803e83a7074c11781a102f1067e0cf8e628433020c5cd803e833f020c062819f18a2005429d419f8aa609bc1218cd4818b164c0cf406f80de36840378e15044201bc06281370e4240bc35484411db90316760806f80de366c6bf8221026e162c38d835b201611a4270406f89e60884062807b00de155c19082190736120409b82e50e421b8481786a908720d6448182e709660fac1df84df129204ac06d8d2106a30a6411642199d2a3b1c68a829909060154095810f11f61a9421c875d07860d5a062c08304421a342cc8205058e14ac770406f844211842a98043018a002c10c80cd0b9a09241a8848300de0f0c1cd81370e4240bc354843905ce0a6426d43c386e630421a8c1a91839086674184791815031627f81fd0b9a08641ac80c50135086611084610aa6010c1e185cd049201bc1a88219040901be24183570b1610e40378e9489ff010c1108e8305ca162c10c8c0b06a221921e1ce8f1d8e17342c58219018a0f0a230c04304de15ca102c52b1d89010e11084ff008608142978d8d0a5e16842aa80c119e231f41bf801d001e14ec2698663084e0d6c39f8dfd06ae1aac21c88691c010bbe23a80ca840b081427f82ef00850dfe028805518dd0bbe29785550b42030429982ef00aa04ac1bf8f6f08470084129829686ff003c005885717ad0a5e32f86530dc60a1c11681eb052202a2021c043052e14bc6c64297808613fc11082970736016416381370b1611843ba871b20921074041829310ae2ff214bc52f1bd1010e02182058a6607ce2978e74808713fc110852f03e608141cd821500b20b1c09b858b0eea1c7438d872119521b0482486e10846107404182931eda094c11682990085)) (q (ReplayFast.packedGroup 6 0xa0c419830b0ba2172c1508a0485d301547008de90b160c9400982e8817b010c05e417f8a5605fa051c3cb085e0a5c041868d0b3214ac6fe404b8aa6210409a804b01450f2e04180431bf610bc14b8e03056a064c2a7826f19ea00446ff8ac71c0a120c22f8ded04c60f6c1ee83cb0492062c15cc54f026a07ec0fb81a703be04742ef846b0572188c06343cb85320154419822d08721b8c1ab865f00260f2a22fc0550b1623c41e5442f818236942958da0884b3f5415a8fdc865b0044213832d0e750efe736852b1ce10c2600d805706490ad62a5879a852f00442138085075d080614a888b040103061df85550b4210942218043085e0084129830901820ad40958055052e003c2998cda8887020c3ec8200885f10941df85a10aaa010c0bb8f271a56389c0608257088232bc0078242884b0efc21285a10aaa010c041817d040214cc6fd4201852a076c1838319040206ea212c043010605dc6d88aad0529075e0eb8afd0239108e6fd8ac7052910860058013121a0eba200c52b1c510ff6041851506420a540ed840087e704ac14343bf87e60efc1fe853301062e5c14a43fd808614cc7ea43bf87e60efc0418321084214cc42b83b887e705dc1f98083164e010c14a8f1287e70efc0bb804301060c841f983fd0843153c14a81db0a2a1006280850b09f20b0c0de83c1043217dc2be43fd89023c9c12b84410d5220cc81387391e520a4435f855310b201dc1ce8cae87e7020c7138ad305290f0e2cf86d310490efe0bb83bf1bda14cc6d643bf82ee0efc2c5817707860f2c299837317dd0f2e1b98bfe8787120402c817700160c7400b819f833e36da1dfcd910a6636021dcc04318b639c400583108327064c6c843a5831e0e2607282ce8703016402a8d5c84330a5410c8501091d0dc60cb8e848433153c10c43658256043a14ac54f05290d4e2a7826e866712043a1807684330a54183829503ae0862196c69d075d05be010816e8623120402c8310864b11fc18ec66304761c9436a4311802a08ec3ae8439085d0c262978e6c85d30dcc5fd42e58472125c073873e8413109c10442ab88fe106c12687390d7e16241c3429583b620fa13bc483080108561838501061e082e150820a83bf15340b18135076e07dc0fd80cb023a12c40ef857c83db11fc0f2c05711e105fe2a78df680eb01d47af414d829a14bc2998fd8829b0c7478a411b8a6614bc7f540e78cca1a74474407b855608aa03ac52b1ec5010e03d8075008613f4775404380f601d4021852f0a563bca021c11b029a066c03d80e700ea085402180111dde2d2c69e8021108e01541e3800509ba40740f5817f04ed053607381ed00ea01ec2a4411b80f60794073407581ce01ec021811b04de01d46df8d39029a08f47a840758086039c08d821500f607b403a823d04de105211ec01100aa006c09586570ca6001419886a5203a063c80981c1037606f40f58291047901d61378043002234dc02a801b0256195c3298005066218d480e818f202607040e381bb037a07ac148808b07ea01d465c421580f606860d08dc28237039c03d85570106155410a8dbf1ea20b9408d421580f607962aa81ed03473d542958f58834314ac6e3411b882230aa073c4ef00f7068c07381a100f6010c00881e5042a046c297849e82373f3478e85a1023635a210ac07b0342039c0d181e50086004410a8227893e3c720f2c043002209bc0f2829505b2089c29582e8844f015411342e984de35b216ccba1098a35a214ac26f170a357409a8055003604ac0f581f703f6195c32983310c6a069c0d4808b023a313404e809f092a33420f2c55701060b940a6841117c905361cd804300221082073c55500f6039c22f8fcc81cf068c2a981a100f6010c008855701060e6c10a8059074a0b941fe801b0dc61d7c3c480e7029a3c8c2088c5681cf144c0738f1d1ad20a6431e85cc834701ec23d41a180f605ae6fa852b1be1053602c848505320e14115822d0bde17c4390823105b216043428565021a071c0e1865c80f701ec29981a3008600440b581a100f6095c220852b03da20cc0a68083052a0792121c055003604ac12185ce852b14542d082950b3235e402a801b059704ac14b42958b4211b479541e58a2a3f5c2cc8fda834715540b5807b0342095c0f68441106614ac2a98fda834301ec299807b0a5605ac0f6807b0086004404181a10a2a37a42d081a30b3237f414a8db28347155c6d98cf11c020a64241841117f6004c486873f0f1621a42e885f0834315546f4419f8a5636ca0b5c07b0a6601ec021816b033e11040a681c4833f05ac6c082951b1d05ae03d852b1c52020c0b585150b32067c03d81a10882397c2d08d070036341c04185150b32010c00885570822068c574884107ba0f6c3a4831102c611341ab835b0526013c64683b903c90a4e2c2874a833f01ec0cf82858a5639da0b5c0830a2619e40b541c58a5639ca0d0c07b032714ac6c6416b82d601ec2958e5e82d701ec041819f0a56068203dc04300220c240f6807b0526168405382e90237015416540a78a5e37fa03dc30903da029c021801100f60a141928db7166a3cc42138239029a24ec2718439078e0f7c35e86e30ee20a9c698816902d608a42d38c2709ba064c0e2811a864b029c18481ed00f60a14021801103360a545e38d7b108e) (ReplayFast.packedGroup 6 0xd1c086812f0b5623dc26140a5890610fc20d873903ce0a642f7860d05a21cfc34e822b0562093431f80230e6e32a4090883304a2092c43c8277041a08ec1598203040e0d7402883a70e4e1cc4319865505e6032435383ef0eda07d40ca80a5039a163c10940a1809602d414c80a10906012c04181f103be1f6475c40a18096028405acf4b009605fa050c04b09060a640f88011016a020c0f985130aaa036410781d5014210742e680cd0492063c11686db0dbe40740f38169035617ba107c04b09060a640f880110432083c78742199bba14bc6d5420f82de016407940d984120a64008804b09063ef47e08ddf1f5601641cd813705560a9439080d907fd07ce0258483053207c400881a302d607520f8c52b040237720eacde10422356a0b5c1fd0576075205ac557010605ac02580b50096153c00881f10baa1fdc0f082e105420c34185812303e607c40ef8273035220620f9c1fd034502d675a852b016907c60f881df03e607f415d41f180960684241829902ea07c4100c257115107c66678d5b00a207c20f9c1d503bf012c0d141d5877a173416f82a083471c8c0bb8f0e8183030411641a19e9605fe2958f4e82ef14bc2998fc2816b2e0405a8fbe82eb37842958ddc82873f242958fc48267120408fc52d1fb503ce7d4852f1e0902867d680a11f7d02d614a8eb8814f120c7d740798a5a3cb2025c0a30096003c008814300f2029a025c1c50a9e028c04181d5023e0684025816b0346168413183c701e602d40ba8483082a04ac02a84dd0b9e07ac3428539037d03ce20a823d014f3a7c2958e9a809707540d0811f038a153c05180830642067c0f985a1014e012c05a82010266211c1e3817f03be014402a8c668097020c0e2854f033e07cc05385a101e607540d080a3064205dc0998847026a0f1c0f581f703f6137408e830518ce012c0288bdf002a077a0f9c1a1023e07540e2854f01463d647ab8441084e105c39f847d1a6e09bc0a641a1814606820efc6630ea21cfc1ca82ef0831047e0ea81c50a9e028c0d0811f04de077c22086a90e7e0acc010852b1ddd047e0f984410d521cfc23e811e83e7350423e831683bf0df4107831683ab028c27741c58146010c7b580430a563d9a03cc54f01060a541fe807914e105fe21383051de20bfc7b641759dea3dc417f8d4282d70a5427c8218816b008400d8ee90b42348a024c189016a01220a1c0110016010c74c88571859031e02b865e8183174c2f840a783c2175423883bb0bf215f2051c0a30236028c11380c70022030402180a3014e05ac2a7814304ae14ac13782d9174235a41c08135003604ac15e8652828709bc00880a317563fac6b68135047a07ac0a18fd082d73f8c2958fe6818f020c02180a3018e2ca478d82951d09031e05380830086028c06080c704ae05ac2a7826f088608d468b8b0700aa04ac09a81eb050e1b743298753001e0a442ea8c9a82d7020c02180a3018e14ac7f140c79d9e2eac14a8fe68183028c23d40a782d6028e0518533018e028c06080a704a60084008817d0a5e0d240a685a11aee015416540c783e6028a060c0a30a66028c060852f1db902f6220842705021cea051c0c7014603040ba80bd04ae1104196817e833f1664346417f82fe1004419852b1e5d05fe041868d0b3214ac79540bd8022010c0418e2d1e4e153c05e8f31056a3ccc14c848302fe0844698417f8b423c64188858b06e6309a0bac0430106381c7468e8704ae11042a788330a2a3a3c2cc8e8b084e105c39f869d0ea60754007824312761ab468683df073a3a0a063c0a3033d02f600884270472039c1d740a3814605d40088297018e05fc13780bd04ae11044198243038a14ac6bc41c584ae1104121826f010614542cc852b1ae9069622082570b9e08ec34986e101c6040c3a940bd8106145414b8011034a179414c84830b36084413780110086020c5528d73038a02f46b241c58622162c1b98bea834b09bc00880430106069400d823d00aa04ac2e7865f0ca60cc434286bd031e059c0e081bd0522043c24084251fc106966bd8d7d056a35ca0c9cff90b323fda0bfc0430a9e154c0bf8257088220cc2958ff482ff15542a7804301063f5420883b8818f05d40088043010605fc2f280c7032614542cd852b15d209bc68380431cda020c1848e5f017b02f442041938a9e0efa063c17f0bca05d414b80110086020c7388e790a9e09bc68583091cc62bc413180bd87b60f742a782b9017a062c0ef8163050609f415f8621018d02f62a7884107ba0f6c05e417f82ea0a5c021808302fe0a140ba829701061a342cc81c482ff39c473c82b51cf505d606080430a1205d414c817f04ae1104419417f89062c5c76b854f04de04d468f81eb00aa04ac41086d311f505d60608509008605d47718b1b1db2095c220854f04de04d469081eb00aa04ac1218287001e1b7465283d90ea505d6060850901060c842a9868d0b3209bc099813503d605fc12b852b02ea3b6c68d8ec100aa04ac24b82870e6d05fe2a9813503f607dc13780830d1a16640218ed71dc2347c079842700aa04742108c1b0096069476282db0e6e125a05ec2b90bbe0dbc2a340a3879614ac0c9842f0796028c05e8083008605fc28a859b04de004455e8cf11c0204d40fd82e904c60f6c1ee862905320ae40c5824904ca)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c80e881d009908d654b8211156508a645b8b24844f14d443e422595361ae43c8421d88ea0a4401442198032124a0c2c15b02b2061210bd03120220db2109c4310866058a107c4d7089908360c582170319082628e8454814f082472680a71f4908261048fb9090a393a104c48108fe3962092c2c302c608dc092420780aa0d920fac1f5040e12042418f8a840f3e542428f8283eb392c721847f1c8107ce0f98e1b1c2211fc70741f3922a12142418ebc83e325141f641e788821d1c0714099812a172404c41e3895a118c267816283bf014c1ce838480ef1aa43c0807683af135c1f541d5867e0cf4231882283a30ed419e41c98c6a171a0e1c427014906be29a8176822f153408b41ab8a5e2f9a0cec52f188906662cc854b0a3e1452099c01b00aa173c3708693083a04ac099419586e6151a0c9c3cf094505be2968fd8820301546b040f185220cd480140d9804610fc12980f101b20414080821c81e3094c011843f0b9e08ec078816e82f31324116406f884e01ba0a1c14302eb14640ba403f8a3a00fa0bac21b0a2e050e43282a706e606a426b854708ce1132099c21107ea11dc11541278aa209c207dc55301f5048634e835080df15540374103835e09140bc40bd83d60b52052c73f0e1a0662037c01102650126432837303520122025c06f009606ac05240798c3e41aa025c07900de012c0978dba816b3eb42958fa8814314b46f44079814a14c403c806f1bda01bc0508083016a369421182c7017902d603780a1010602d405e4079814a14c403c80a500de369404185350fb236da07dc50d03fa0ef406681bb053e069c3244079814a14c4050801100f201bc04180bd833e380a05ac0a10aa6004417240a580de012c0ba4079814215440a1406f80f214b4298806f1ce901e602580a500df02842a980b500de14c405e84270142020c03c87d904e23b82078c6930206038a03cc0a1016a01bc2138078817b01bc21380b5014202f4138849a817b02f405080b5002203c421f8023056e01bc21382711fba2f1c07d81a9034e31841b0829300aa35ec0fe83bd0d3e173207dc18b019a09241218d7a817b01bc05a801101e2109c05080830f3602f2078c023087e095c0d280d9020a04041af875281b3008c21f84cb083502f629a8f3080f314c429a82711e6101be05a80bd09460f3c037800b0106036403c853101f502f605a885d0e6a402c39b900100de020c06c80790fb202f42988981065213dc76240bd81061f6442e87371952002c011843f06b614c460d80f1065604ac205406f816a036403c885d0e6a402c197836100de02d442e873f0106008c48681c9017a03ee3ec80f1983603c468f406f816a217439f80790046020c2988e9f019201ba06cc079016a217439f80230192020c298853501b101e605a80c5016a03ec03c40bd90ba1cdc6548023087e02f207dc011010602842f285310a5a14540ca819280f301e409080b480f3004405a8023087e105c0e48737195201e405ec1d304ae132203cc0b50a6a01e205ac0bd009602d205ec1c30142012c04180bd0002003c00880fb03a2049c213819f03a9049e12b844103a6105c14887370e7e0b541de8ca90d3a07ec0718229025608bc54b8d13033a31a207dce81164a15dc65540bd838602f4050804b0106075c213812703a2110412b8243033e3adc5be845b01f6077c1de41d7824e0744220825703a6090c14882d5077a07dc0fd8a9703ae344a0e8cb811d722bf407d81d103bf0a7c0eb41279e1614ac78740bd8096049c05e84271f8e14ac7e040bd8386012c05e81de824f020c0cf80a0817b012c05e823901ce1cfc09384971f59077e7868fc70882095c0e9824305220ef46ac41d59d6e2df42bb8ccc839b14cc7d641c3809605da0cec17902f606740f140c58a6214b47b740a1818a02840b541ab8a5a36320cac5ad010a1cfa0b5c53102a314b473a414b8a8e08942cb4143884e04ce11c80e7024d0316050804b014b395c2958e528143031405280a1021b14b470040c5821a0294050808302660044005852d1dbe031462f4133814a043409980a10a5a3dc2099c0a1028615540998059023d04ce011843f026608ea0a1c0a102860154296816b1af1050e01180a1034a04b62968ff8824f1c3439f83f6821b0294050810d0a6a0292086c52d1e5d0296050804b02850286086814b024e0294050804b010604b4005852d1d360314617414b8022049c05280a1009604b4086412f8a5a370a096c43f004621a439f82b3040614b47aa842b0aaa05aa093c0a50142048629a852d1ddd0296052810d825a0282052c10d01420a64241843f08361cfc34e822b0046032439c81e70d4a20cc128824b040209342f782b1014a08fc37386ed20aa049c2d5810b025e14b426140a58a5a0292086c0a1021a0484096c5310a5a37fa090c483053214c41048011087e008c20d8833049a08ec39b87390e6a1cfc124824b04a2014465486a503ce4074805869d024217bc115852d0562062c0c79013025a183c2af81c305e217fc32e841f06ba0544085412d856218fc096810b025e130c3cf82f90852187425382ac821b052c050810d0a5a36ca0a5c5350141043614c8483040221e403c40d982963a32064c00f06990296241843f08361ce40f386a51066094414c8201049a17bc0528003001e) (ReplayFast.packedGroup 6 0x28da01bc00f006e00f407a8507062a2a1c2f1853301d229b201ec00f006e0dac16d403788ba001c5258a43048e141c27c8315060e09942268a570882095c0ad8157117e01743e1400f806e00f4007403780ca00dc02383bb0152003c445806705720e541ad837300be1d2a023c065006e0ae40c2850709f2142c2808046801f019401b82b9030a141c27c850b0a02003c023c1250789003e023804d00ca00dc1dd854d17020ae453b800f10e6019401b82b9030a13e40ad81550a16192c2828291046a0fb44a1404d80ca00dc1dd824700ce0ae40c2815b02b2008c05486630e1a01a410480bd06b601340d48854817b0ae401b83950bfe0aaa034c06700ca00dc1dd80a9057201a41b0827c815300dc15c81850022003c0058a67041228da023c0370a16140402383c50572019401b83bb14c2003c1238adf0046019c1ca815b02b202a443f81a902ca0132054c2b914c2003c56f806710f601a6123802305720ac401b406780ca091c28384f9062a056c0aa830700ce011c453888b15be00cc2828ae915ea18dc2278af104ce0afc316888880cf014403280370572061428384f90a160494540852b150d0196280850b006e0f04023c0470571017e16f8246806f00dc02f887714e5017e03282ef048e00dc56c8067152604ac18a8155060e2cec034800d000e2c04522859316420984129805f123d01a601b8067152608540328ad9048e24941e3806880cf00dc11f8065806e08540198a93048e055456c812b00ca22bc4a4828716b101961238037042a01940198a9315b204ac00d8b5710ee29cc029839f16ba076c580800d0ca640ec036806300cd01b6123801b0b9e1a140364065806e21dc5398065006e08541238033152604ac56c4067848a023201bc037001e0c541878319060e21dc0334079887e008c11d4037842a00dc0658925006611d41e3807900962a6a03cc24700d20c1c18783150632012c3c740698422137414880bc806f01a401b804714c100de1238069042a00cc545801b15c20e74054805b00f2070401b86b904ea28f40648237159901e6123821500662a2c00d86630e1a0e74032807901a6050456f80d1159a17fc1ad803c81a3410456b82ad044d02a60298ae080cb0194168407982ae05643ed815b02b2209c03087a680db04ac083821d058d01a6068819900a20854019807900d20e7401b855301521b8c113822f037a22b415a4037800a19d40ab8159038201b43a8841d019e08bc3a5900306b6040c35c8035006e2a340b6881082070d140ac8157019e056c0b6804d0096292a034c21501a2066403c803300a2016c1238b93153204ac03282d100d20e8c5c481db160a400c11c8b4080d32a64123815b02b20a0425f835b044e19ac026406582b605540ab8065113201843dc406582b605540ab806900ca1eaa03cc07900962e1203cc03300a2016c1ce8079038209d4064803300962c1c112823714950326081804b044a292a03cc39d01521af4064872500a2055c0ac807920821d443a5841d019e08bc1658b0b026e2c1a165c35b00a2091c0ad815502b2400c0b481c7031e2a74026812b149a1fcc01a87b880f3147c03c4199842a00cc0cc80d1048e011c453865f0dc629c43a98a868333034410a829100521f9c331872508ea011c53c864700660b2c52e40d1842a00cc123801b1532091c00d8021151e005451d8593151a0854187831902b221dc52e839d05ca06640f48a9d038e209c06882d085cb164c1878301044d0b7e00a801b14750b6e4618a7685b3121410842d182b605540ab8907111e018c3d942cb87a62a02163c01b02561f12033c04b0f21017e0ad815700ce017c3d642bd878e405a0e4c1c90cad0ae65b0852b16cd08fe0ad81550a0a222c11f4275861e0c6413a42b585722cea149c01f0cbd011e0238876848f2af42958ac68453003480142278a0e055c2808159086e033a023c185058500f61ab850709f21132019c03302b605542828229044e00ce0ad803302b20dcc023403382b60554282803d057a222c15a8b1f164e2ab400a815b02ae00cc57b825d14da2cdc029825716521104003829280670c5418382610aa609c45998aad061e057411c82470066095c59b42bd916e0af2128c251166d0afe554844515e10af60ad81550a0a220a01ec15b02aa1414435402d805a00f215cc04b16890abe1e982ae856b14bc2998bc085630e543a542ad845e1bca155c531162d0a5e004819120090a5680d8009090d0a4e11d865f08ea1b8c1898028850f2b642408b56806700240ad8159108a1f04019842c842b13e410a42858506275406a891c8507035c069893e85032a6452486b914f109f62988a5684ef10fc2228baa806313e428583e702aa092c22489db01a62532016c6730ca500ae0ad8159005a1efc015880a805b056c0ac8031005a1e92125c27716de092c5bb4277879e0f545c6426390ea2a3a11fc23f164109461298b50849b05543fa892084970f341e98a96848b0f4c5b0423f8a6a2d520c3c3150632061a112c315061e0c641838224847b0c3c18c8650830b0e542858501064221440e08185047e08f40258a4b00962ca45a280a3110108fe025823d1572056c0aa850500962d140258a9b0022012c57180a314962dc41b084be847b012c58341858096061458342378022056c0ac874b000a)) (q (ReplayFast.packedGroup 6 0xd0c15983e91eaa3c542ba8178804f0d6c00c8663004a012c01380d903a204d41f0837e804f0d6c0128031009e009a018c35b1c8a04d41f08d06804f39140e88c8c804700e402d80350e7e01dc101805b0e6e32a400c843f0072008c06f8129004e012c01884e5036e12ba018c129004a030c018852d18dd016e39b8ca9003210fc01c802301be04a40ee80e08073006439f80770cc61cdc21f8ca9205e009c012804b00b604cc0278053007238cc7208d01006204a4071824904a6173471140398a6a006439f80770cc6013c817813300b6009c0258039028a00940188cf9036e0bea01cce1f19fa05140db402381fe008c01ac035018614b46464035809612aa011c535004500c604d809700fa06d43f140238e7e01dc10180ff02c6009c012804b022619e407f856108ea24942aa816301ca006439f80770cc610fc34e87390d4a009c012834302f209240698023021608ac088822f019e046405e881f050600e42fd803511fa053c3d4822309ea02dc01881b702f6049418581b2817b061c05e402381a609240728027052203e43258031039e1eac011803500c6225a0bcc73f0d3a1cdc6548178822724942aa81d901860eac08941d99dca06dc69941138226025c63340ff82c6006439f80770cc61cdc21f8ca903ca038c29a81d9040603fa0ecc1d9036e0bec02b81e283cb058c00c81dd8e7e01dc33181dd03c6015c29681e51c72094c71441e5836e341a0eec01900ee1cfc298824902c6009c159820303ba14d478c41dd836e0634106818b18d607ec0d3803703ba048c13940ff8d3a0acc07f822d1dd206dc69b41638a62058a0a2c5550ac2135422883f1028a07fc0df4163803210fc39b8ca90252038c12480770a6a058c0c682ed0b9a414a0f1c52d1cbd058e39f81631c5a32d415980c31e3107662968e2882c7012c78140c38aaa1b3a03ec1630fc901de296800900ee385401f85351c5101de21f800903c6001c03e853500ed01f60048531007e3b7203bc02519623a2403b83410186076403e4077872a0ed403b8f1483c7012c754803f0a6a3bfa06ccf3d0566080c06c8f851a963bfc0edc55504dd07561cf805308fe40620a5c14b0a8104f6266813c83a73e6c0258fe8836b103419e40d781ae34a201cc0390509036e26c82d280ff126403f40d780963492011c0230faa036c06b87ce8283134424483db0081045e33187130e4a050418d40f78902079205cc52107660e8408b80b8817f01541f940b986820cf420280be805316840b680f7022e0e8401484ad017106960568098826b009409a406187ba0f6c05f813500c20d020ccc4b90591061e27a8503089506161d5804082db0f6c39641658a1e144c2df4163880a103c04b415b86ae083c1aa400f8a36003a09bc409026d056660d852b182d03f61ac872d01f9055e12b81e682ab013c009809f0ada194a0a0c34f08260e1a039c54f00e5034628d82a7066e05cc4328463096a135c0688040827315440c0403386f200cc19b400f8e16180c1b5800e826f024c21e4135867a0cfc20180be8267014400385ce824b0a8417081ba823b146c81588d3051a1c143854031881a00c2081c473051e178a07ed037017a23aa074cee50a5e3cf206acf870902391a03fc4c10826114c03f867081a3100c1ba833c801f135c19e8403001d03262a8819a801f003c0ea40bf801e084a05ec00f03c502e600781f0807f003c01f40a9801e0e62044c00f04d901b600783fa80d3003c2ec4067801e23b2032c00f11b5018e007826a80c3003c09c405f801e211a02ec00f01f901360078134808f003c1194041801e058a01bc00f023900a61d98521005100ce05f832a806301c405c402b8cc61c4c1a7402986d60ce2007c4f9061e1404183800f0415008e3ef88be801f00dc4388033006e008c007815702b60d8c0208887005214c4123801b00562dc40d28b3e8053091c443812b001e055c0ad802306c6010428384f9006e113c015815517022a1c036827704861eec031809f00c2251c52b8909047a164c1284023806e008c43b8395006609641238885006e00ac23e872500522e5c5c083cf04d100a60158247003600dc442853116de0a945b84023806e141c27c844f048e0c5418388af00520a441328033114e013401182770062011a026c247006e00ac5c08b3f16e22b7c54b813303a5011e015824715222a9454581a5153500de27c8507089a00da020c033114d00f61e685b8806f1c2c007402b860e0c54132802b007a00dc007815702b60d8c27c85010586010417381868083056c0158155006e003c0ab83630a0a013428384f902b20104227824b09f2142c1f5824702b2093401880db01aa214a015c0370586011c007815702b60d8c27c8501091a00a40da802b00ba0192015c067007a0c5418c80270366017c0154067862a0c1c130406589f21404007815702b600dc1b1848d00520a4412381551492292c51e812b0902243c3de8089088d017e032824704a6017a032c03d15ee0024520405f807a2bec0048a4280bb115c007404d801e00f454d824702b2056c54680091476010454b843f02ae00dc1b18a9910ee0e5403b8a8a808f00dc007815702b60d8c27c850104c60b0c01984eb036a1244014403d82ae056c12e8037801e00dc01e800d000e115c51f403d806e003c533800908ae) (ReplayFast.packedGroup 6 0x38e1c888f904fd0386385860308720f1c40740df853208aa065c925008e032a06dc5530c0a036c2fe40dd85121c1206cc36b0a36052a06ac16d08ce010426b860281870ec40c240bf924a050406540bb82460492057c5331a9d02661db83ad008100de01b8067015e0262034c003076a40dc0e88069071a05cc235836707be0f74084804080d3000c034838b01f9000e28d8002813b0f1c048c05500360b32046c09100420232048c09119c6005c5ec4091803a006c048409b8a5e3baa04ac0951eca12147a840958902120c7ad409380b20402031c01300c502460098bee811b006c00a8bdc80e30144038408ba076022a041c2570485000e049800280db110412b80e28007020c0018dce80c7001432f901d07ad00962978efa80070094041806300063612012c091004a01b4061808300aa147428b85190436018c0018d9704822fcc009808c8123018c2978094811707ac0fb81fb0116027424a85a5006d01b603680830a3a02446cb406d80da018a04ac083000636a2036c06d0129025e2978f8e812b020c0488d848127000c03140918006024a012c02500c501b6041806d004a0c9c0018dca804b020c012809080db020c012806d0123000c6e4406d80da020c28780030a32374411c83170b160dcc073800917e501b604180031b99018e0418f39010616c404180931a66143c03181eb009a3b940f78f3c80c7020c6dc8e2f012a024c699801b0256015403183c70b3a009479a84dd01220034004867f196e30a4817809709023cdc1ee806c812f0bdc20d406d8a1e11d4241806d08e23d0c27d81cb109e18e2031c0831c5e025c04180251e6a018c79b835908721b3204bc083012634cc0128f3500c63cdc1e98f3c812b020c28e8e908127020c27680e880fb3e4c2958f8e80cb3e842958f9a8007020c032851d0006095c75540658006095c12982490106019422c8f0280e3071c114406580ca000c12b82530492020c01280711efe020c61f82390106005403e8e1f011a016402a80d8811b002411c850f01e20a5203ec50f0012039c39f80830316063c29b816906ae1af435d84390d921b8420d822b020a3922038c51901063e82032c00304ae020c7c940038a32020c012850f00fa000c7bb8f9104721bfc36e86db203a019461c80090d6e05a40e081911df606ec13781eb1a9202fc72140658a32020c7c886ff0db6407436e86c11952145c0128f770a1e086c1538efb0872008407080e5059e063c2e182a90305000e03e809b00061464041850f00ca02340f5804d037606fc0e08291045a1b7436d8ca9203a024c04b809508720a9c038409581c602540958be0812f0004010801b0d6e34ba04ac0e101c6039409582cf0ade3532049ce47180a387c2e182a70042063c21c838901c1023628c85170106023410d82a70872024c7238e1f0dfe008436e8ca90d820252049c2a70872145c28c821b010620cc0498ca90d8202fc6928021012b060c1d280e08127146428b80830a22143c36e8737045a1bfc20d82911f4611d406a81bd0c0a06641c8408d810630f46028be1012e1bfa032c003010613b4032807110ca0dcc049863b01de056a032c4ed0a2e1474041850f037606fc15d807110ca01941f181e901d6087c04a4071983e14bc61d4065815a069417180948007146428b8083004a3de471f8f7d186a1bfc36e86e3207632a434a80650002003466180031a8a02b431d849501ca03b406e806702520252001c0030002020c012850f02562404072863b013a023404583c703d606ec0df807105220e3c10384811ee9019604180250472143c35b842d0382071c0c781bb198601946a2801b00aa1bca032c065015a125204dc07d0a32020c012850f002a002404d8e3f1efa08e435b86f3085a070402a8191037635140fe8ef6813701f400480150a32026c1a480090106143c72382390d6e1bcc21681c100ae06440dd8cfd03fa387a04dc0090a32020c04d80bb1c8e387c11c82788177146400a80090136020c06f82391f0e3c0419381d30176030a06fc00901061bcc21680550322036669283271df1026e00480150106143c137804d03d6030c04d80d39c8a14ac72440c3810602f66a580b78a56353a04dc055013501f628c85170a3a020c01285110a1e3a8c75380bd181e382c0618ea500c60c9c1ee83c71a22265405b812b1cfe01cc02681fb192e07ac09b84dd092a01f4017829105321ed41608eac8187147404180bd181e00540128ea30a32145c288850f0b160c5c18f869d056608b400382910532325c7568087016e39fc0c58115058102f604185190a3a00947518517043639fc05bc0830a5e3aa2054c3950665026e05f8652812f02fc36e407d81063a440018083064e018c1e38d1100fa006c705812b04560244042c5bd0dc501f60018083064e018c1e38d1100363aa41ed83dd015208bc70589951d4e2084095848301223ab433f86930d0a1b84083822d0a5e04441248e7f019e062c0c6820d01ca0a2c0fd80df006e104c14e892c80c70d5428783590726018c1c7406583f2019203bc00b043101ce003815480b7015c33d403980b212f201ac2dd027900c6008832e804f07dc03940238e6e400439f8019009610fc03b8023078e0d3c1ad852d0a6a009c0188e391c8a38a407a803f1ce6021470a40318a6a14b421f873f0cc6))) (q (q (ReplayFast.packedGroup 6 0x3a4c75d80ef1b32029c14c82011d71041e0258526802b000c0048014812f000c11590330dc610748088096815302a409784a90a5a00240198c2e81ff012c07f41039e7a14b479a40ff9f0214b47cf40fd999614ac66740f9988a14ac624408981123dea079c0491d2d03c607180e68197032c296817e8197032c7a540eb8a6205ba074c5310259039e7db852b1f65038e29680dd8a623faa065c5311edd02262958f7e802b005404440ab81960a9c09380ab08b101be03780fc81b7012c74840c78026031a06cc555008d035e0f583c7018d014e02b8052815f14b405740c7809e031a060c7010182166a06ac299040d03461ca82a2818f001c0e440c18a4a140c1bb85df029502be2988edc813734843168d1e812b198c39f872506d61c2c3018439078e025204bc7650709025620b8383083a0e5419d4021801e028c08980a300fa0082041c299078501f6051804280cb11fc080404386fa005c0248065015e002403e80bd019a0d4c2e681a701de07d41328059062e0c7464e8665002a010a03ec00906fa015c00981f5063901962a980fb04e201f405e805700c6019203ec37d002e02ba033c53f02c9018600980c68093003c012c0a300f9005e00b80ee803b11fc10b4017802e050c0a6401781a211e400e80171ebe026c1b981a90df2012200ec4790146007400b8f8f06a6009200ec0ff0146025c77d401790ae005c0308083012a050c23c8e971dd634e4008801d00b2019a041c061002e050c23c80c11d0a345c76880831b39030606a80c105ea34a2060c299090a004402c8865078e191c80b8721003a1b842c380c11e41035679185331fe1020e02c82530119018600b84791a923ce47ca8f931f1e0f4c2cf401782860a9c21c8865078e11e400b837100c200446d78f2101ae020c77540178d9a3bec00b8ea6808707f406681b9031e07040b38d970086367a065c17501f103267c280c38a563e2205fc52b1ac902be0578c3e81673ab40048c40801702cc008800b181902ce7488009185102be2958c3a811b04ac14c848502e1014e0298c64808b032c19e401782ba005a020c29905b100de2958f0280433c0c2958efe802f02cc00b8011001a00240108535008a003c62180371991008629a8017008202cc07780090042003c05f402180120034008852f187600dc6634017823614d406780af008203bc0258059011a005c010804b1b9211e45f940af815e13f2043c0871e7902be29a80af001e14a2057c0af008203bc0258f35062e0c0c0048479185102be057800f1b7502be0258db8808301040648535008202bc06140c9801e0322061c0c31f0502be29a8041015e003c0e640af8082012c05740cf801e06ba064c17d0a6a03ca043c52b1e8101166628c39006f021c056803701da0112059c06101dd02362a980510a6609c47d040718a6614bc7b740618a6a010406480cf00c202cc004808d001201c2059c0cf00b202cc00b866301aa003c18b8d4881ab000c6a980891a8902ce0678071011b003c0468d4880e3354c5f180711a89019e15e886480c3010406480cf00ce00242978061001e03541ac83c71f1e00742524061803a0024067800300c202240594067808203240678067001e025c007852f08f230ea033c067017e02ca06ac01d08720adc04b406180b2198c39280611eed033e02580cf1aa6028c69c40cf8096033c05184fc819f007400880591e8e154c02882711f690326061852f015e003c7d440c380963e940518f50817f0674038c29b00e20cda057c5331f1102a62988f588133120409d408d88f22f82044c153083a0d041ca82a480e310740544061855e3dea020c061032e010427380618a6a0224038806101d501be06a806e811301c402580e880df042403740718a5e0104274406f818602fa028c65f0dc608e4078901a808314d42a88177033604540208177011205f42a88271008e023408c805101b235346738d3301ce2f82028c009022101060bb8551033604540bb8109015e02fc061804100a2005c00e8be080a302bc0bb8109017e030c020809900e1010608a810b019215441388041019e0144633806f18e1033e008817d0cc6045a020c55102ee09c400880af021202fc061839501320154083874b083a0d6c1aa835707b6050402080e30976036c288814b0206037406740af82fa0454046811902ee0454057800d001214bc5eb40af8aa209c406a80af01b3035402a852f0cbe1b8c08e40d58a0613ec01480d501b104760e98f3d04f6373a06ac0d50e15046602580c8822f070c17e40718aa209c42978cc71e7a3e6c0388f96822b03240bb804b01a2044e29785331f3904462978c3b076a0da4218833a80c3146c03086028217005c00e81aa808f0ed436783910a36011c19e40678a663dfa01bc03700ce0a7c16a410987ba122c2b0410780aa00743a840c98a5e0322038c23900e103262a882711f6603247f48d6900aa00747f58f5f04aa08e414b86f318a600440688f8e81fb154c0c0826f023a1c2c301840703ad03be077800f01f904161b0811681fb03f406941018026015c18e40638472002403140ff8352119410d837310ca14643b140fd809611ea077c0ef0a5614c472940f983520652077c1511cad01160d8804481d714bc72940e98a5e3912073c23901cd00c61b0803081cf00240c882530859) (ReplayFast.packedGroup 6 0x14b46b08be7007235a2005c0050002002c296801f00263f6c1e78c5f1fda04147cf4013802610d42928341072a0bac7ed401385261b8c35e825b1fbe02647f7400b8002001c2a9801f00a2002c101870d003e004c7e68c53173e2e8c7c783cf06c201dc018802b072e01fc80b4013803e004c2988fd880270f3c252400b8aa606047eb8fe9095237f2003c52d000100160008007000a15542968be7003201440938d74800f00040748555003e014429681270a623fda002c52d1af1000e2968092800300042b58001000a3a5c0018ea1000e3a5423f8d0f00ae005c606810101c2002a003c143000200146878c0d000e00b464a40079d2e01a406d400582860004002800303e603bc07980070026345468d80831a3d004e0028001000607cc07780f3000e028c0078ea51b2e0c5c34c80d4800b0004002801b00be0f7402e8007000605643f48012803701a40518d108027017c02e813703f601a424a80a30046365c1508e0b044204ac14c802f0f6d001e00080030146003c756400582860014000800300260124029801d0f1211fc0778299062e17c40ac80070136346a003c0ef009211fc12780071946020c64f40138002004c1028ec0802705641bd802d193e14ac65140058002000c6908ca5183a3b7c0038ed1005a0094763400180420684010807d0036008400280130052039c033805708fe00d40008011004e03bc6ee808d0256035412486a301160632013c52b004d00d601a852b0096009a01ac0ef00823772014c0130352116423281fb03ee11bc0768264804f00cc7bf401b8006008400980330035004e0108013001203e2009c003004200140148035007a039c02b8021000611fc07c801300c207b4331823b202e2dd45bc873f0e4a0f241e88027007610641c28fbb0472114c250839b058900f6073805900ae11fc07c801303da198c665873f0e4a07540d681df070a3eec20e80d11ef5009e2a7802703c2175405d827280771b8c06f80ee806b008400280b480533ee462580091f5e3f14012c0f701dd006e7dc804b1f010016010800501b2018a002c005004200cc0314005800a008407e4005800a0084073400580420164014804f0aaa03e40098663004a08bc04480a5000a063c0af81890d7207ac1ca849d018d001620e804f0026001433a86530ce6027c00d803b06460394291806a8053146c02780590052058407a839506b603e400986b90036057c01240298aaa016404280b9011e0e5402240258cbe400c371807a8043008420a802100ea012c0128035002e00840078f37001600a201ac02100ea00d401080690096021a01ac1430042017402f81eb078e051c01a80c7197900d60a3805f078e01740f5852b018e32fa014c0651851009601080031eca00a47ad801700ae30cc0048013004a3d6c04a8f6480533d940a1805d00be30cc0f583c7018e3304034802580963d0a010c003004a00a401a80211ac100d601080be8053028c01a80291a9500d600780b680531c2c301855500520f74060844c804b028c0128017001e000c01e8035187600247cf80651f0900d60078025007a005c001804d001200d40f680c2809b008461b401b8026006a012c00f028600940078003009a028c7cf8c3b001239141108dce809b028c026852b187e002472482211ba5013602f83c700ba07ac0598e4b09ba375200dc04f003500b6009805d01ae017a00dc09f0059000e00180cb000601bc043804b00e9000e001856b0146003c0118d110aa6013475581eb1b2e382c00d812b00b601b4752869100be18d404e405b890204ac0ab805b1db9000e001808100c7022402580e6800700cc001808100fa154c138806700ae018c29580731f81018e62480631f8d01ce0318c44800700cc09c8003008a0ed41ca8081017201ca047cccd188e0ea47de407380fa01cc6038c8907523942039c55300aa0164039808580c6014400d8bf480e701cc66640818146008400780c90156003c05180bd00be0f1c0018553009a003c0f5819f01460204069800900aa13740318dd0810330fc61e8bf3180a0244042873a80e7311c6ef8fbd02560ea4047807280fb355c2958d5a80cf03ac05a401581f6005202cc00d00122f52021c52d0a623e7201cc00900320adc1a584a4802b005401c8353038a003c01ec0491e7100e600a80f080473a5c0518ea6802b00542e682490b42008c02580ef03ea00e401e804b010e1684025804305323e147c488b31b9500f62d0803480733a947488ead02420c5a01acf8b00fa3d0a011c00f002b012c00a8103002a076c02580350112012c083852d1b9e10fc0a48e45004620cc2638c3a806b03fc00ac035034200d4053806701de00e46ee80150066311201cc0a7006a00f4033847f01de016414c8097047200e400a82010066312201cc2990006377c21a8341072a00e439085870b763782033c03503b602d201ec1db1f5e03bc6f180150066312a01ac0a703b603bc05480ef014e02b424182990142016404b8239046202c424180590532025c117808102fa00d46fe843501ea09bc03380cc806b016414c84830a6200f439086850dc2161c087822d0be20b5c01a83f904bd028607780ad03b60284058c43f0aea20ca056c1db01de029c0fe811f021a12a4296800d0012337c62f80ad2012069428280b1027e0f92053c1db015e)) (q (ReplayFast.packedGroup 3 0x12403a4001807e0002002c1af0009002678e804b1dfd001e78e852d1e0d00160028f0b0a623cb2002c52d0345000e03881af0146033c0894001802a000405780030002038c0258042800700cc00180c50001000e0008003001214b45f38001000614b400280ef0012313c629819317f50016004800d002215542968c3b008e2f5a001c00102d600040028003000a01542aa800706fe011c6b4804b1a9500160028001001600040038d69090601e4678400b85261b8c06f823102fa14b406e829905261b8c116801f0b9e1a14101873f0f12120c11088690a6210ec087813104be1a1c3d084c30be1001600580050002) (ReplayFast.packedGroup 1 0x6003c00080048007000c00080070012012c01b40078236002c00080068017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28630 : (runProg 6 (evenMask 217) (s28630,get4 s28630 0) p28630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h67 h69 h73 h74 h85 h116 h119 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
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
  have good : Claims4 f s28630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4935,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1199 u119 119),Z5746,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),(R Z6779 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3154,(R (R Z7394 u75 75) u119 119),Z3154,Z3154⟩⟩,⟨⟨Z300,Z5034,Z300,Z300⟩,⟨(R u96 Z1445 96),(R Z6086 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z6932 u77 77),Z2313,Z2313⟩,⟨Z3388,Z7492,Z3388,Z3388⟩⟩,⟨⟨Z633,Z5205,Z633,Z633⟩,⟨(R u96 Z1643 96),Z6362,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R Z7074 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3619,Z7594,Z3619,Z3619⟩⟩,⟨⟨(R u51 Z954 51),Z5347,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6594 u123 123),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 Z2792 51),(R (R Z7294 u75 75) u77 77),(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3866,Z7740,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4951,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2139,(R Z6811 u105 105),Z2139,Z2139⟩,⟨Z3201,(R Z7414 u77 77),Z3201,Z3201⟩⟩,⟨⟨Z359,Z5069,Z359,Z359⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6156 u119 119),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2359 48),Z6956,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3441,(R Z7521 u89 89),Z3441,Z3441⟩⟩,⟨⟨(R Z697 u10 10),Z5250,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z7094,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3666,(R (R Z7616 u105 105) u123 123),Z3666,Z3666⟩⟩,⟨⟨(R u116 Z1019 116),Z5376,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1937,(R (R Z6638 u105 105) u119 119),Z1937,Z1937⟩,⟨Z2959,(R (R Z7316 u75 75) u119 119),Z2959,Z2959⟩,⟨Z3883,(R Z7766 u123 123),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z186,Z4977,Z186,Z186⟩,⟨(R u74 Z1347 74),Z5978,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2205,Z6847,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7445 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5133,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6281 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R Z6991 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R Z7542 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5272,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6502 u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7126 u89 89) u123 123),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3708,(R (R Z7695 u89 89) u123 123),Z3708,Z3708⟩⟩,⟨⟨Z1095,Z5508,Z1095,Z1095⟩,⟨Z1972,(R (R Z6694 u119 119) u123 123),Z1972,Z1972⟩,⟨Z2997,(R (R Z7348 u75 75) u89 89),Z2997,Z2997⟩,⟨Z4826,(R Z7791 u119 119),Z4826,Z4826⟩⟩⟩,⟨⟨⟨Z261,Z5002,Z261,Z261⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6042 u77 77),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2261 48),(R Z6881 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R Z7465 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R Z536 u9 9),Z5183,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1600 96),(R Z6318 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),(R Z7054 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3559,(R Z7564 u123 123),Z3559,Z3559⟩⟩,⟨⟨Z897,Z5306,Z897,Z897⟩,⟨Z1822,(R Z6554 u119 119),Z1822,Z1822⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7148 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3817,(R (R Z7715 u89 89) u105 105),Z3817,Z3817⟩⟩,⟨⟨(R u85 Z1131 85),Z5697,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2018,Z6738,Z2018,Z2018⟩,⟨(R u116 Z3093 116),(R (R Z7368 u75 75) u123 123),(R u116 Z3093 116),(R u116 Z3093 116)⟩,⟨Z4916,(R Z7817 u123 123),Z4916,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4939,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1215 32),Z5801,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R (R Z6791 u77 77) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3158,(R (R Z7400 u77 77) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z310,Z5046,Z310,Z310⟩,⟨(R u96 Z1452 96),(R Z6096 u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2329,(R Z6937 u77 77),Z2329,Z2329⟩,⟨Z3397,(R Z7497 u119 119),Z3397,Z3397⟩⟩,⟨⟨(R Z640 u9 9),Z5216,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1647 96),(R Z6376 u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),(R Z7079 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3637,Z7600,Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5357,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z6610,Z1899,Z1899⟩,⟨(R u51 Z2804 51),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3871,(R Z7746 u123 123),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z146,Z4958,Z146,Z146⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2158 u10 10),(R Z6829 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3208,(R (R Z7419 u77 77) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z378,Z5074,Z378,Z378⟩,⟨(R u32 Z1522 32),(R (R Z6234 u75 75) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),Z6961,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3447,(R Z7527 u119 119),Z3447,Z3447⟩⟩,⟨⟨Z724,Z5259,Z724,Z724⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6422 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2558 113),(R Z7100 u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,Z7626,Z3672,Z3672⟩⟩,⟨⟨(R u116 Z1025 116),Z5389,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1950,(R Z6644 u105 105),Z1950,Z1950⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7322 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4745,(R Z7772 u119 119),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4983,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1360,Z5998,Z1360,Z1360⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6854 u123 123),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7451 u77 77) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z498 74),Z5140,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1560 96),(R (R Z6288 u75 75) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),(R Z7002 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3515,(R Z7547 u105 105),Z3515,Z3515⟩⟩,⟨⟨(R Z775 u75 75),Z5280,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u51 Z1775 51),(R Z6516 u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7130 u105 105),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3733,(R Z7700 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R Z1116 u21 21),Z5603,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1981,(R Z6704 u123 123),Z1981,Z1981⟩,⟨Z3006,(R Z7353 u75 75),Z3006,Z3006⟩,⟨Z4863,(R Z7796 u123 123),Z4863,Z4863⟩⟩⟩,⟨⟨⟨Z267,Z5013,Z267,Z267⟩,⟨Z1413,Z6047,Z1413,Z1413⟩,⟨(R u112 Z2275 112),Z6892,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R (R Z7471 u77 77) u105 105),Z3333,Z3333⟩⟩,⟨⟨Z590,Z5189,Z590,Z590⟩,⟨(R u96 Z1604 96),(R (R Z6334 u77 77) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2466 48),(R Z7059 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3564,(R Z7580 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5319,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1846,(R Z6564 u123 123),Z1846,Z1846⟩,⟨Z2769,(R (R Z7154 u105 105) u119 119),Z2769,Z2769⟩,⟨Z3829,(R Z7724 u89 89),Z3829,Z3829⟩⟩,⟨⟨Z1147,Z5706,Z1147,Z1147⟩,⟨(R Z2026 u119 119),Z6745,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3109,(R (R Z7373 u75 75) u119 119),Z3109,Z3109⟩,⟨Z4923,(R (R Z7827 u105 105) u119 119),Z4923,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4943,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1221 32),Z5815,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z6798,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3175,(R (R Z7404 u77 77) u105 105),Z3175,Z3175⟩⟩,⟨⟨Z326,Z5060,Z326,Z326⟩,⟨Z1466,(R Z6126 u89 89),Z1466,Z1466⟩,⟨(R Z2345 u77 77),(R (R Z6944 u77 77) u123 123),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3425,(R Z7512 u89 89),Z3425,Z3425⟩⟩,⟨⟨Z671,Z5235,Z671,Z671⟩,⟨(R u96 Z1651 96),(R Z6388 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2508 113),Z7085,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3649,(R Z7605 u105 105),Z3649,Z3649⟩⟩,⟨⟨Z992,Z5363,Z992,Z992⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6616 u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2864,(R (R (R Z7305 u75 75) u77 77) u123 123),Z2864,Z2864⟩,⟨Z3875,(R Z7751 u105 105),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z155,Z4968,Z155,Z155⟩,⟨Z1309,Z5942,Z1309,Z1309⟩,⟨(R u74 Z2177 74),(R (R Z6837 u89 89) u123 123),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3234,(R (R Z7435 u77 77) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z392,Z5083,Z392,Z392⟩,⟨(R u32 Z1532 32),(R Z6256 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R Z6967 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3454,(R Z7532 u105 105),Z3454,Z3454⟩⟩,⟨⟨Z738,Z5263,Z738,Z738⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6436 u119 119),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7105 u123 123),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3679,(R Z7630 u123 123),Z3679,Z3679⟩⟩,⟨⟨(R u116 Z1035 116),Z5403,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1955,(R Z6676 u119 119),Z1955,Z1955⟩,⟨Z2985,(R Z7327 u75 75),Z2985,Z2985⟩,⟨Z4763,(R Z7777 u105 105),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4993,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1372,(R Z6014 u119 119),Z1372,Z1372⟩,⟨Z2242,(R Z6861 u123 123),Z2242,Z2242⟩,⟨Z3318,(R Z7456 u77 77),Z3318,Z3318⟩⟩,⟨⟨Z517,Z5145,Z517,Z517⟩,⟨(R u32 Z1575 32),(R Z6296 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2429 112),(R Z7009 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3531,(R Z7551 u105 105),Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5293,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,(R (R Z6526 u89 89) u123 123),Z1796,Z1796⟩,⟨(R u113 Z2724 113),Z7137,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3760,(R (R Z7705 u89 89) u105 105),Z3760,Z3760⟩⟩,⟨⟨(R u85 Z1122 85),Z5658,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1992,(R Z6715 u75 75),Z1992,Z1992⟩,⟨(R u51 Z3016 51),(R Z7359 u75 75),(R u51 Z3016 51),(R u51 Z3016 51)⟩,⟨Z4905,(R (R Z7801 u105 105) u123 123),Z4905,Z4905⟩⟩⟩,⟨⟨⟨Z289,Z5018,Z289,Z289⟩,⟨(R u32 Z1420 32),(R Z6058 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),Z6898,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3341,(R (R Z7481 u77 77) u123 123),Z3341,Z3341⟩⟩,⟨⟨(R Z616 u75 75),Z5196,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1608 96),(R (R Z6342 u77 77) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),(R (R Z7064 u75 75) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3578,(R Z7585 u89 89),Z3578,Z3578⟩⟩,⟨⟨Z924,Z5332,Z924,Z924⟩,⟨Z1853,(R Z6574 u105 105),Z1853,Z1853⟩,⟨Z2777,Z7164,Z2777,Z2777⟩,⟨Z3848,(R (R Z7729 u89 89) u119 119),Z3848,Z3848⟩⟩,⟨⟨Z1168,Z5727,Z1168,Z1168⟩,⟨(R u48 Z2035 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7379 u75 75) u105 105) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4927,(R (R Z7832 u105 105) u123 123),Z4927,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4947,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1235 96),Z5849,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6803,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3181,(R (R Z7409 u77 77) u123 123),Z3181,Z3181⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5064,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1485,Z6138,Z1485,Z1485⟩,⟨(R u48 Z2349 48),Z6951,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3434,(R Z7517 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z692 u10 10),Z5242,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1655 96),(R Z6396 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7090,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3656,(R Z7610 u123 123),Z3656,Z3656⟩⟩,⟨⟨(R Z1015 u52 52),Z5368,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1927,(R Z6624 u123 123),Z1927,Z1927⟩,⟨(R u113 Z2924 113),(R Z7311 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3879,Z7760,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z161,Z4972,Z161,Z161⟩,⟨Z1316,Z5956,Z1316,Z1316⟩,⟨Z2189,(R Z6841 u105 105),Z2189,Z2189⟩,⟨(R Z3260 u123 123),(R (R (R Z7440 u77 77) u89 89) u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z405,Z5110,Z405,Z405⟩,⟨(R u96 Z1546 96),(R (R Z6266 u75 75) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R Z6984 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3488,(R Z7537 u123 123),Z3488,Z3488⟩⟩,⟨⟨Z742,Z5267,Z742,Z742⟩,⟨(R Z1759 u97 97),(R Z6444 u123 123),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 Z2671 116),(R (R Z7121 u89 89) u105 105),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3701,(R (R Z7690 u89 89) u105 105),Z3701,Z3701⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5459,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1959,Z6688,Z1959,Z1959⟩,⟨Z2993,(R (R Z7343 u75 75) u89 89),Z2993,Z2993⟩,⟨Z4775,(R Z7781 u105 105),Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4997,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1377,(R Z6024 u123 123),Z1377,Z1377⟩,⟨(R u48 Z2254 48),(R Z6874 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,(R Z7460 u77 77),Z3322,Z3322⟩⟩,⟨⟨Z530,Z5160,Z530,Z530⟩,⟨(R u32 Z1579 32),(R Z6310 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2433 112),(R Z7019 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3551,Z7560,Z3551,Z3551⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5302,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6542 u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2748,Z7142,Z2748,Z2748⟩,⟨Z3764,(R (R Z7710 u89 89) u123 123),Z3764,Z3764⟩⟩,⟨⟨(R u85 Z1127 85),Z5679,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1998,(R Z6732 u75 75),Z1998,Z1998⟩,⟨Z3075,(R (R Z7363 u75 75) u105 105),Z3075,Z3075⟩,⟨Z4911,(R (R Z7813 u119 119) u123 123),Z4911,Z4911⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5029,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z6070,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2306,(R (R Z6925 u75 75) u105 105),Z2306,Z2306⟩,⟨Z3382,(R (R Z7486 u77 77) u123 123),Z3382,Z3382⟩⟩,⟨⟨Z626,Z5200,Z626,Z626⟩,⟨(R u32 Z1635 32),Z6352,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2476 112),(R Z7069 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3615,Z7589,Z3615,Z3615⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5342,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u116 Z1860 116),(R Z6587 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2783,(R Z7169 u119 119),Z2783,Z2783⟩,⟨Z3861,Z7736,Z3861,Z3861⟩⟩,⟨⟨(R u85 Z1177 85),Z5742,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2044 48),(R Z6774 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3141,(R Z7389 u75 75),Z3141,Z3141⟩,⟨Z4931,(R (R Z7851 u119 119) u123 123),Z4931,Z4931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4936,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1209 32),Z5749,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3155,(R (R Z7395 u75 75) u123 123),Z3155,Z3155⟩⟩,⟨⟨Z302,Z5035,Z302,Z302⟩,⟨(R u96 Z1446 96),(R Z6088 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z6933 u77 77),Z2314,Z2314⟩,⟨Z3393,Z7493,Z3393,Z3393⟩⟩,⟨⟨Z634,Z5211,Z634,Z634⟩,⟨(R u96 Z1644 96),Z6364,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),(R (R Z7075 u77 77) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3620,(R Z7595 u123 123),Z3620,Z3620⟩⟩,⟨⟨(R Z957 u17 17),Z5353,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6596 u123 123),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 Z2794 51),(R (R (R Z7296 u75 75) u77 77) u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3868,(R Z7741 u105 105),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4952,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1244 96),Z5862,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2141,(R Z6814 u119 119),Z2141,Z2141⟩,⟨Z3202,(R Z7415 u77 77),Z3202,Z3202⟩⟩,⟨⟨Z360,Z5070,Z360,Z360⟩,⟨Z1519,Z6158,Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R Z6957 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3443,Z7522,Z3443,Z3443⟩⟩,⟨⟨(R u74 Z714 74),Z5253,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z7096 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3668,(R Z7617 u105 105),Z3668,Z3668⟩⟩,⟨⟨(R u116 Z1022 116),Z5377,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1943,(R (R Z6639 u105 105) u119 119),Z1943,Z1943⟩,⟨Z2962,(R Z7317 u75 75),Z2962,Z2962⟩,⟨Z3886,Z7767,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z187,Z4978,Z187,Z187⟩,⟨(R u74 Z1350 74),(R Z5986 u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2208,(R Z6849 u105 105),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7446 u77 77) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5137,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1557 96),(R Z6282 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),Z6992,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3503,Z7543,Z3503,Z3503⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5274,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1765,(R Z6504 u89 89),Z1765,Z1765⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7127 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3710,(R Z7696 u89 89),Z3710,Z3710⟩⟩,⟨⟨Z1108,Z5520,Z1108,Z1108⟩,⟨Z1974,(R (R Z6696 u119 119) u123 123),Z1974,Z1974⟩,⟨Z2998,(R (R (R Z7349 u75 75) u89 89) u119 119),Z2998,Z2998⟩,⟨Z4843,(R (R Z7792 u119 119) u123 123),Z4843,Z4843⟩⟩⟩,⟨⟨⟨Z262,Z5004,Z262,Z262⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z6043 u77 77),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u112 Z2269 112),(R Z6885 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,(R (R Z7466 u77 77) u123 123),Z3327,Z3327⟩⟩,⟨⟨(R Z538 u9 9),Z5184,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z6322 u77 77) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2461 48),(R Z7055 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3560,(R Z7566 u123 123),Z3560,Z3560⟩⟩,⟨⟨(R Z904 u17 17),Z5309,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1839 u52 52),(R Z6556 u119 119),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7149,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3823,(R (R (R Z7716 u89 89) u105 105) u123 123),Z3823,Z3823⟩⟩,⟨⟨Z1133,Z5700,Z1133,Z1133⟩,⟨Z2021,Z6739,Z2021,Z2021⟩,⟨(R Z3101 u123 123),(R Z7369 u75 75),(R Z3101 u123 123),(R Z3101 u123 123)⟩,⟨Z4920,(R (R Z7823 u105 105) u119 119),Z4920,Z4920⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4940,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1216 32),Z5806,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6793,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3163,(R Z7401 u77 77),Z3163,Z3163⟩⟩,⟨⟨Z321,Z5053,Z321,Z321⟩,⟨(R u96 Z1456 96),(R Z6110 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,(R (R Z6939 u77 77) u105 105),Z2335,Z2335⟩,⟨Z3399,Z7498,Z3399,Z3399⟩⟩,⟨⟨(R Z641 u9 9),Z5217,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1648 96),Z6382,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R (R Z7080 u77 77) u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3639,(R Z7601 u119 119),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5358,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1911,Z6612,Z1911,Z1911⟩,⟨(R u51 Z2805 51),(R (R Z7302 u75 75) u77 77),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3872,Z7747,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z152,Z4960,Z152,Z152⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5872,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u10 10),(R (R Z6832 u89 89) u105 105),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3210,(R Z7420 u77 77),Z3210,Z3210⟩⟩,⟨⟨Z379,Z5077,Z379,Z379⟩,⟨(R u32 Z1523 32),(R Z6240 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z6962,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3449,(R Z7529 u123 123),Z3449,Z3449⟩⟩,⟨⟨Z735,Z5260,Z735,Z735⟩,⟨(R Z1734 u33 33),(R Z6424 u105 105),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7102,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3674,(R Z7627 u119 119),Z3674,Z3674⟩⟩,⟨⟨Z1029,Z5390,Z1029,Z1029⟩,⟨Z1951,(R (R Z6646 u105 105) u123 123),Z1951,Z1951⟩,⟨Z2978,(R Z7323 u75 75),Z2978,Z2978⟩,⟨Z4751,Z7773,Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4985,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1363,(R Z6002 u105 105),Z1363,Z1363⟩,⟨(R (R Z2237 u75 75) u105 105),Z6855,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7452 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z501 74),Z5141,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1561 96),(R Z6290 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2409 48),(R Z7005 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3527,(R (R Z7548 u105 105) u119 119),Z3527,Z3527⟩⟩,⟨⟨Z777,Z5284,Z777,Z777⟩,⟨(R u51 Z1782 51),(R (R Z6518 u89 89) u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2712 113),(R Z7133 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3756,(R (R Z7701 u89 89) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R Z1119 u21 21),Z5624,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1984,Z6708,Z1984,Z1984⟩,⟨(R u51 Z3007 51),(R Z7354 u75 75),(R u51 Z3007 51),(R u51 Z3007 51)⟩,⟨Z4875,(R Z7798 u105 105),Z4875,Z4875⟩⟩⟩,⟨⟨⟨Z269,Z5014,Z269,Z269⟩,⟨(R u32 Z1414 32),Z6048,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),Z6893,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R (R (R Z7472 u77 77) u105 105) u123 123),Z3335,Z3335⟩⟩,⟨⟨(R Z591 u10 10),Z5193,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),(R (R Z6336 u77 77) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2467 48),(R Z7060 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3566,(R (R Z7581 u89 89) u105 105),Z3566,Z3566⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5327,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u116 Z1847 116),Z6566,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2774,(R Z7155 u105 105),Z2774,Z2774⟩,⟨Z3830,(R (R Z7725 u89 89) u123 123),Z3830,Z3830⟩⟩,⟨⟨Z1148,Z5707,Z1148,Z1148⟩,⟨(R Z2027 u119 119),(R Z6746 u123 123),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3115,(R Z7374 u75 75),Z3115,Z3115⟩,⟨Z4924,(R (R (R Z7828 u105 105) u119 119) u123 123),Z4924,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4944,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1224,Z5816,Z1224,Z1224⟩,⟨Z2084,(R Z6799 u105 105),Z2084,Z2084⟩,⟨Z3176,(R Z7406 u77 77),Z3176,Z3176⟩⟩,⟨⟨Z336,Z5061,Z336,Z336⟩,⟨Z1472,Z6130,Z1472,Z1472⟩,⟨(R (R Z2346 u77 77) u105 105),Z6946,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3427,(R Z7513 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z679,Z5236,Z679,Z679⟩,⟨(R u96 Z1652 96),Z6390,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2515 113),Z7086,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,Z7607,Z3651,Z3651⟩⟩,⟨⟨Z1001,Z5365,Z1001,Z1001⟩,⟨(R (R Z1923 u69 69) u97 97),Z6618,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2865 u52 52),(R Z7307 u75 75),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3876,(R (R Z7752 u105 105) u123 123),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z158,Z4969,Z158,Z158⟩,⟨Z1311,Z5943,Z1311,Z1311⟩,⟨(R u74 Z2180 74),(R Z6838 u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3235,(R (R Z7436 u77 77) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z401,Z5091,Z401,Z401⟩,⟨(R u32 Z1533 32),(R Z6258 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),Z6968,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3455,Z7534,Z3455,Z3455⟩⟩,⟨⟨Z739,Z5264,Z739,Z739⟩,⟨Z1749,Z6438,Z1749,Z1749⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7118 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3680,(R Z7632 u123 123),Z3680,Z3680⟩⟩,⟨⟨Z1036,Z5405,Z1036,Z1036⟩,⟨Z1956,Z6680,Z1956,Z1956⟩,⟨Z2988,(R (R Z7328 u75 75) u119 119),Z2988,Z2988⟩,⟨Z4769,(R (R Z7778 u105 105) u119 119),Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4994,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1374,Z6018,Z1374,Z1374⟩,⟨(R u48 Z2243 48),(R (R Z6865 u105 105) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R (R Z7457 u77 77) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z518,Z5146,Z518,Z518⟩,⟨(R u32 Z1576 32),(R Z6298 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2430 112),(R Z7012 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3533,(R Z7557 u119 119),Z3533,Z3533⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5294,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6528 u89 89) u123 123),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7138 u105 105),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3761,(R Z7707 u89 89),Z3761,Z3761⟩⟩,⟨⟨(R u85 Z1124 85),Z5661,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1993,Z6718,Z1993,Z1993⟩,⟨(R u51 Z3017 51),(R (R Z7360 u75 75) u123 123),(R u51 Z3017 51),(R u51 Z3017 51)⟩,⟨Z4907,Z7809,Z4907,Z4907⟩⟩⟩,⟨⟨⟨Z293,Z5019,Z293,Z293⟩,⟨(R u32 Z1425 32),Z6062,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R Z6899 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R (R Z7483 u77 77) u119 119),Z3352,Z3352⟩⟩,⟨⟨Z620,Z5197,Z620,Z620⟩,⟨Z1624,(R (R Z6344 u77 77) u123 123),Z1624,Z1624⟩,⟨(R u112 Z2473 112),(R Z7065 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3589,(R (R Z7586 u89 89) u123 123),Z3589,Z3589⟩⟩,⟨⟨Z927,Z5334,Z927,Z927⟩,⟨(R u116 Z1854 116),Z6584,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2780,(R Z7165 u123 123),Z2780,Z2780⟩,⟨Z3854,(R (R Z7730 u89 89) u123 123),Z3854,Z3854⟩⟩,⟨⟨(R Z1172 u21 21),Z5733,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2038 48),(R Z6769 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3132,(R (R Z7380 u75 75) u105 105),Z3132,Z3132⟩,⟨Z4928,(R Z7843 u119 119),Z4928,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4948,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1236 96),Z5850,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6804 u123 123),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3182,(R Z7410 u77 77),Z3182,Z3182⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5066,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1489,(R Z6142 u105 105),Z1489,Z1489⟩,⟨(R u48 Z2350 48),(R Z6952 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3436,(R (R Z7518 u89 89) u119 119),Z3436,Z3436⟩⟩,⟨⟨(R Z693 u10 10),Z5247,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1656 96),Z6398,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7091 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3661,(R Z7613 u105 105),Z3661,Z3661⟩⟩,⟨⟨Z1016,Z5373,Z1016,Z1016⟩,⟨Z1930,Z6626,Z1930,Z1930⟩,⟨(R (R (R Z2942 u89 89) u105 105) u123 123),(R Z7312 u75 75),(R (R (R Z2942 u89 89) u105 105) u123 123),(R (R (R Z2942 u89 89) u105 105) u123 123)⟩,⟨Z3880,(R Z7763 u119 119),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z162,Z4973,Z162,Z162⟩,⟨(R Z1328 u10 10),Z5958,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2200,(R Z6844 u119 119),Z2200,Z2200⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7441 u77 77) u89 89),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5122,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6274 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R (R Z6985 u89 89) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3493,Z7538,Z3493,Z3493⟩⟩,⟨⟨Z743,Z5268,Z743,Z743⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6494 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u116 Z2672 116),(R Z7123 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3703,(R Z7692 u89 89),Z3703,Z3703⟩⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5480,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1960,(R Z6689 u119 119),Z1960,Z1960⟩,⟨Z2994,(R (R Z7344 u75 75) u89 89),Z2994,Z2994⟩,⟨Z4778,(R Z7787 u119 119),Z4778,Z4778⟩⟩⟩,⟨⟨⟨Z247,Z4999,Z247,Z247⟩,⟨Z1379,Z6026,Z1379,Z1379⟩,⟨(R u48 Z2255 48),(R Z6876 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,(R (R Z7461 u77 77) u105 105),Z3323,Z3323⟩⟩,⟨⟨Z531,Z5164,Z531,Z531⟩,⟨(R u32 Z1581 32),(R Z6311 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),(R Z7029 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3553,(R Z7561 u119 119),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5303,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,(R Z6544 u105 105),Z1818,Z1818⟩,⟨Z2749,(R Z7143 u123 123),Z2749,Z2749⟩,⟨Z3810,(R Z7711 u89 89),Z3810,Z3810⟩⟩,⟨⟨(R u85 Z1128 85),Z5681,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2004,Z6734,Z2004,Z2004⟩,⟨(R Z3077 u52 52),(R Z7365 u75 75),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4912,(R Z7814 u119 119),Z4912,Z4912⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5030,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1432 32),(R Z6074 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2307,(R Z6927 u75 75),Z2307,Z2307⟩,⟨Z3384,(R (R Z7488 u77 77) u123 123),Z3384,Z3384⟩⟩,⟨⟨Z627,Z5201,Z627,Z627⟩,⟨(R u32 Z1636 32),(R Z6358 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3616,(R Z7590 u105 105),Z3616,Z3616⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5344,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1866,(R Z6588 u119 119),Z1866,Z1866⟩,⟨Z2784,(R Z7170 u123 123),Z2784,Z2784⟩,⟨Z3862,(R Z7737 u119 119),Z3862,Z3862⟩⟩,⟨⟨(R u85 Z1185 85),Z5743,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2045 48),(R (R Z6775 u75 75) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3150,(R (R Z7390 u75 75) u123 123),Z3150,Z3150⟩,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4937,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1210 32),Z5751,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),(R Z6783 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3156,(R (R Z7397 u75 75) u123 123),Z3156,Z3156⟩⟩,⟨⟨Z308,Z5036,Z308,Z308⟩,⟨(R u96 Z1450 96),Z6092,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R (R Z6935 u77 77) u89 89),Z2315,Z2315⟩,⟨Z3394,(R Z7494 u105 105),Z3394,Z3394⟩⟩,⟨⟨Z638,Z5212,Z638,Z638⟩,⟨(R u96 Z1645 96),Z6370,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),(R Z7077 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3632,Z7597,Z3632,Z3632⟩⟩,⟨⟨Z967,Z5355,Z967,Z967⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6602 u105 105),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2795,(R (R Z7297 u75 75) u77 77),Z2795,Z2795⟩,⟨Z3869,(R Z7744 u119 119),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4956,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1245 96),Z5865,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2142,Z6815,Z2142,Z2142⟩,⟨Z3206,(R (R Z7416 u77 77) u105 105),Z3206,Z3206⟩⟩,⟨⟨Z375,Z5071,Z375,Z375⟩,⟨(R u32 Z1520 32),(R Z6162 u123 123),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),Z6958,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3445,Z7523,Z3445,Z3445⟩⟩,⟨⟨(R u74 Z715 74),Z5257,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1725,Z6414,Z1725,Z1725⟩,⟨(R u113 Z2556 113),Z7097,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3670,Z7624,Z3670,Z3670⟩⟩,⟨⟨Z1023,Z5379,Z1023,Z1023⟩,⟨Z1946,(R (R Z6640 u105 105) u119 119),Z1946,Z1946⟩,⟨Z2965,(R (R Z7318 u75 75) u123 123),Z2965,Z2965⟩,⟨Z4739,(R Z7769 u105 105),Z4739,Z4739⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4979,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z5990,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2209,(R Z6852 u119 119),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7449 u77 77) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5138,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1558 96),(R Z6283 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z6994 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3510,(R Z7544 u123 123),Z3510,Z3510⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5275,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u51 Z1771 51),(R (R Z6506 u89 89) u105 105),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7128,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3715,(R Z7697 u89 89),Z3715,Z3715⟩⟩,⟨⟨Z1113,Z5585,Z1113,Z1113⟩,⟨Z1976,(R Z6700 u119 119),Z1976,Z1976⟩,⟨(R u51 Z3004 51),(R (R Z7350 u75 75) u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩,⟨Z4848,(R Z7793 u119 119),Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z263,Z5006,Z263,Z263⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),(R Z6044 u77 77),(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨(R u112 Z2273 112),Z6887,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,(R (R Z7469 u77 77) u105 105),Z3328,Z3328⟩⟩,⟨⟨Z565,Z5185,Z565,Z565⟩,⟨(R u96 Z1602 96),(R (R Z6324 u77 77) u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3561,(R Z7578 u89 89),Z3561,Z3561⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5312,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1844 u52 52),Z6560,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7150 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3827,(R (R Z7717 u89 89) u105 105),Z3827,Z3827⟩⟩,⟨⟨Z1138,Z5701,Z1138,Z1138⟩,⟨(R Z2024 u119 119),(R Z6741 u105 105),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3105,(R (R Z7370 u75 75) u105 105),Z3105,Z3105⟩,⟨Z4921,(R Z7824 u105 105),Z4921,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4941,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1218 32),Z5810,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z6795 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3164,(R Z7402 u77 77),Z3164,Z3164⟩⟩,⟨⟨Z322,Z5057,Z322,Z322⟩,⟨(R u96 Z1457 96),Z6114,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z6942 u77 77) u119 119),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3422,(R Z7499 u123 123),Z3422,Z3422⟩⟩,⟨⟨(R Z643 u9 9),Z5225,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),Z6384,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),Z7082,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3641,Z7602,Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5360,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6614 u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2840,(R (R (R Z7303 u75 75) u77 77) u119 119),Z2840,Z2840⟩,⟨Z3873,(R Z7749 u105 105),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z153,Z4966,Z153,Z153⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5879,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2161 u10 10),(R Z6834 u89 89),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3222,(R (R Z7421 u77 77) u123 123),Z3222,Z3222⟩⟩,⟨⟨Z380,Z5078,Z380,Z380⟩,⟨(R u32 Z1530 32),(R Z6242 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),(R Z6964 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3451,Z7530,Z3451,Z3451⟩⟩,⟨⟨Z736,Z5261,Z736,Z736⟩,⟨(R (R Z1735 u33 33) u50 50),Z6432,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7103 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3675,(R (R Z7628 u119 119) u123 123),Z3675,Z3675⟩⟩,⟨⟨(R u116 Z1030 116),Z5394,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1953,(R (R Z6648 u105 105) u123 123),Z1953,Z1953⟩,⟨Z2979,(R Z7324 u75 75),Z2979,Z2979⟩,⟨Z4756,(R Z7774 u123 123),Z4756,Z4756⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4991,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1368,Z6010,Z1368,Z1368⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R Z6856 u105 105),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7453 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z504 74),Z5143,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1572,(R Z6294 u77 77),Z1572,Z1572⟩,⟨(R u48 Z2411 48),Z7006,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3528,(R Z7549 u105 105),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5286,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u51 Z1785 51),(R (R Z6520 u89 89) u119 119),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2713 113),Z7134,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3758,(R Z7702 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R Z1120 u21 21),Z5636,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1989,(R Z6710 u123 123),Z1989,Z1989⟩,⟨(R u51 Z3008 51),(R (R Z7355 u75 75) u105 105),(R u51 Z3008 51),(R u51 Z3008 51)⟩,⟨Z4900,(R (R Z7799 u105 105) u119 119),Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z270,Z5015,Z270,Z270⟩,⟨(R u32 Z1418 32),Z6050,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),(R Z6894 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R (R Z7479 u77 77) u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z605 74),Z5194,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1606 96),(R Z6338 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2468 48),(R (R Z7061 u75 75) u105 105),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3569,(R Z7583 u89 89),Z3569,Z3569⟩⟩,⟨⟨Z920,Z5328,Z920,Z920⟩,⟨Z1848,Z6568,Z1848,Z1848⟩,⟨Z2775,(R (R Z7156 u105 105) u123 123),Z2775,Z2775⟩,⟨Z3831,(R (R Z7727 u89 89) u119 119),Z3831,Z3831⟩⟩,⟨⟨Z1158,Z5712,Z1158,Z1158⟩,⟨(R Z2028 u119 119),(R Z6765 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3121,(R (R Z7375 u75 75) u123 123),Z3121,Z3121⟩,⟨Z4925,(R (R Z7829 u105 105) u119 119),Z4925,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4945,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1229 96),Z5834,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6801,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3179,(R (R Z7407 u77 77) u119 119),Z3179,Z3179⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5062,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1476,Z6132,Z1476,Z1476⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z6948 u89 89),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3428,(R Z7514 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z680,Z5237,Z680,Z680⟩,⟨(R u96 Z1653 96),Z6392,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7087,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3653,(R Z7608 u119 119),Z3653,Z3653⟩⟩,⟨⟨(R Z1013 u52 52),Z5366,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1924,Z6620,Z1924,Z1924⟩,⟨(R Z2866 u52 52),(R (R Z7309 u75 75) u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3877,(R Z7753 u105 105),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z159,Z4970,Z159,Z159⟩,⟨Z1312,Z5951,Z1312,Z1312⟩,⟨(R u74 Z2182 74),Z6839,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3236,(R (R (R Z7437 u77 77) u89 89) u105 105),Z3236,Z3236⟩⟩,⟨⟨Z403,Z5097,Z403,Z403⟩,⟨(R u32 Z1534 32),(R Z6262 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z6969 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,(R Z7535 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z740,Z5265,Z740,Z740⟩,⟨Z1750,(R Z6441 u123 123),Z1750,Z1750⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7119 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3697,(R Z7688 u89 89),Z3697,Z3697⟩⟩,⟨⟨(R u85 Z1070 85),Z5414,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1957,(R Z6684 u123 123),Z1957,Z1957⟩,⟨Z2990,(R Z7329 u75 75),Z2990,Z2990⟩,⟨Z4772,(R Z7779 u105 105),Z4772,Z4772⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4995,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1375,Z6020,Z1375,Z1375⟩,⟨(R u48 Z2248 48),(R Z6866 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3320,(R Z7458 u77 77),Z3320,Z3320⟩⟩,⟨⟨Z519,Z5147,Z519,Z519⟩,⟨(R u32 Z1577 32),(R Z6300 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2431 112),(R Z7014 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3534,Z7558,Z3534,Z3534⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5297,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6534,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7140,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,⟨Z3762,(R (R Z7708 u89 89) u119 119),Z3762,Z3762⟩⟩,⟨⟨(R u85 Z1125 85),Z5666,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1996,Z6722,Z1996,Z1996⟩,⟨Z3018,(R Z7361 u75 75),Z3018,Z3018⟩,⟨Z4909,(R Z7810 u123 123),Z4909,Z4909⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5020,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z6064,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R Z6919 u75 75),Z2295,Z2295⟩,⟨Z3372,(R (R (R Z7484 u77 77) u119 119) u123 123),Z3372,Z3372⟩⟩,⟨⟨Z621,Z5198,Z621,Z621⟩,⟨(R u32 Z1632 32),(R Z6346 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2474 112),(R (R Z7066 u75 75) u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3613,(R Z7587 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5337,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u116 Z1856 116),(R Z6585 u119 119),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2781,(R Z7167 u119 119),Z2781,Z2781⟩,⟨Z3859,Z7733,Z3859,Z3859⟩⟩,⟨⟨(R Z1174 u21 21),Z5738,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2039 48),(R Z6770 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3133,(R (R (R Z7381 u75 75) u105 105) u123 123),Z3133,Z3133⟩,⟨Z4929,(R Z7845 u119 119),Z4929,Z4929⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4949,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),Z5855,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z6805,Z2136,Z2136⟩,⟨Z3184,(R (R Z7412 u77 77) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z353,Z5067,Z353,Z353⟩,⟨(R u85 Z1501 85),Z6150,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2351 48),Z6954,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3437,(R Z7519 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R Z694 u10 10),Z5248,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1657 96),Z6400,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7092,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3663,(R (R Z7614 u105 105) u119 119),Z3663,Z3663⟩⟩,⟨⟨Z1017,Z5374,Z1017,Z1017⟩,⟨Z1931,(R Z6636 u105 105),Z1931,Z1931⟩,⟨Z2946,(R (R Z7313 u75 75) u105 105),Z2946,Z2946⟩,⟨Z3881,(R (R Z7764 u119 119) u123 123),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z164,Z4974,Z164,Z164⟩,⟨(R Z1330 u10 10),(R Z5970 u77 77),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2203,Z6845,Z2203,Z2203⟩,⟨Z3264,(R (R (R Z7442 u77 77) u89 89) u123 123),Z3264,Z3264⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5127,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u96 Z1548 96),(R (R Z6278 u75 75) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R (R Z6988 u89 89) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3495,(R Z7539 u105 105),Z3495,Z3495⟩⟩,⟨⟨Z749,Z5270,Z749,Z749⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6496 u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 Z2673 116),(R (R Z7124 u89 89) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3704,(R (R Z7693 u89 89) u119 119),Z3704,Z3704⟩⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5501,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1968,(R Z6690 u119 119),Z1968,Z1968⟩,⟨Z2995,(R (R Z7345 u75 75) u89 89),Z2995,Z2995⟩,⟨Z4779,Z7788,Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z258,Z5000,Z258,Z258⟩,⟨Z1380,Z6030,Z1380,Z1380⟩,⟨(R u48 Z2259 48),(R Z6878 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3324,(R Z7463 u77 77),Z3324,Z3324⟩⟩,⟨⟨(R Z533 u9 9),Z5167,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1582 32),(R Z6312 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),(R Z7031 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3555,(R (R Z7562 u119 119) u123 123),Z3555,Z3555⟩⟩,⟨⟨Z883,Z5304,Z883,Z883⟩,⟨Z1819,Z6550,Z1819,Z1819⟩,⟨Z2750,(R Z7145 u105 105),Z2750,Z2750⟩,⟨Z3813,(R (R Z7713 u89 89) u105 105),Z3813,Z3813⟩⟩,⟨⟨(R u85 Z1129 85),Z5686,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2014,Z6735,Z2014,Z2014⟩,⟨(R Z3078 u52 52),(R (R Z7366 u75 75) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4913,(R Z7815 u123 123),Z4913,Z4913⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5031,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1440 96),(R Z6076 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2308,(R (R Z6928 u75 75) u119 119),Z2308,Z2308⟩,⟨Z3385,(R Z7490 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z628,Z5202,Z628,Z628⟩,⟨(R u32 Z1638 32),(R Z6359 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2478 112),(R Z7072 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3617,Z7592,Z3617,Z3617⟩⟩,⟨⟨Z936,Z5345,Z936,Z936⟩,⟨Z1871,Z6590,Z1871,Z1871⟩,⟨Z2785,(R Z7172 u123 123),Z2785,Z2785⟩,⟨Z3863,Z7738,Z3863,Z3863⟩⟩,⟨⟨(R u85 Z1186 85),Z5744,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2047 48),(R Z6776 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3152,(R (R Z7392 u75 75) u119 119),Z3152,Z3152⟩,Z4933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4938,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1212 32),Z5785,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),(R Z6784 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3157,(R Z7398 u77 77),Z3157,Z3157⟩⟩,⟨⟨Z309,Z5044,Z309,Z309⟩,⟨(R u96 Z1451 96),(R Z6094 u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2319,(R Z6936 u77 77),Z2319,Z2319⟩,⟨Z3395,Z7496,Z3395,Z3395⟩⟩,⟨⟨(R Z639 u9 9),Z5213,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1646 96),(R Z6374 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R (R Z7078 u77 77) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3635,(R Z7598 u105 105),Z3635,Z3635⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5356,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6604 u105 105),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2796,(R (R Z7298 u75 75) u77 77),Z2796,Z2796⟩,⟨Z3870,Z7745,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z141,Z4957,Z141,Z141⟩,⟨Z1255,Z5870,Z1255,Z1255⟩,⟨Z2144,(R Z6816 u123 123),Z2144,Z2144⟩,⟨Z3207,(R Z7418 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z377,Z5072,Z377,Z377⟩,⟨(R u32 Z1521 32),(R Z6164 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R Z6960 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3446,(R Z7524 u105 105),Z3446,Z3446⟩⟩,⟨⟨(R Z721 u77 77),Z5258,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1730,Z6418,Z1730,Z1730⟩,⟨(R u113 Z2557 113),Z7098,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,(R Z7625 u123 123),Z3671,Z3671⟩⟩,⟨⟨(R u116 Z1024 116),Z5380,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1948,(R Z6642 u105 105),Z1948,Z1948⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7321 u75 75) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4742,Z7771,Z4742,Z4742⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4981,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1355 u89 89),Z5992,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2210,Z6853,Z2210,Z2210⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7450 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 Z497 74),Z5139,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1559 96),(R (R Z6286 u75 75) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z6997 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3514,Z7545,Z3514,Z3514⟩⟩,⟨⟨(R Z774 u77 77),Z5279,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u51 Z1773 51),(R Z6514 u89 89),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7129,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3716,(R (R Z7698 u89 89) u105 105),Z3716,Z3716⟩⟩,⟨⟨Z1114,Z5597,Z1114,Z1114⟩,⟨Z1977,(R Z6702 u123 123),Z1977,Z1977⟩,⟨Z3005,(R (R (R Z7351 u75 75) u89 89) u123 123),Z3005,Z3005⟩,⟨Z4854,(R Z7794 u123 123),Z4854,Z4854⟩⟩⟩,⟨⟨⟨Z265,Z5007,Z265,Z265⟩,⟨(R (R Z1411 u75 75) u123 123),Z6046,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u112 Z2274 112),(R Z6890 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R (R (R Z7470 u77 77) u105 105) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R Z588 u10 10),Z5186,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1603 96),(R Z6332 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2463 48),(R Z7058 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3563,(R Z7579 u89 89),Z3563,Z3563⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5317,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1845,(R Z6562 u123 123),Z1845,Z1845⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7153 u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3828,(R (R Z7723 u89 89) u119 119),Z3828,Z3828⟩⟩,⟨⟨Z1140,Z5704,Z1140,Z1140⟩,⟨Z2025,(R Z6744 u119 119),Z2025,Z2025⟩,⟨Z3108,(R Z7372 u75 75),Z3108,Z3108⟩,⟨Z4922,(R (R Z7825 u105 105) u123 123),Z4922,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4942,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1219 32),Z5813,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z6796,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3166,(R Z7403 u77 77),Z3166,Z3166⟩⟩,⟨⟨Z323,Z5058,Z323,Z323⟩,⟨(R u96 Z1458 96),Z6118,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6943 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3424,Z7500,Z3424,Z3424⟩⟩,⟨⟨(R Z644 u9 9),Z5230,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1650 96),(R Z6386 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2507 113),(R Z7084 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3644,(R Z7603 u123 123),Z3644,Z3644⟩⟩,⟨⟨Z989,Z5362,Z989,Z989⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6615 u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2861 u52 52),(R (R Z7304 u75 75) u77 77),(R Z2861 u52 52),(R Z2861 u52 52)⟩,⟨Z3874,(R (R Z7750 u105 105) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z154,Z4967,Z154,Z154⟩,⟨Z1307,Z5934,Z1307,Z1307⟩,⟨(R Z2162 u10 10),(R (R Z6835 u89 89) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3228,(R (R Z7434 u77 77) u89 89),Z3228,Z3228⟩⟩,⟨⟨Z385,Z5080,Z385,Z385⟩,⟨(R u32 Z1531 32),(R Z6244 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),Z6966,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3452,Z7531,Z3452,Z3452⟩⟩,⟨⟨Z737,Z5262,Z737,Z737⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6434 u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7104,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3677,(R Z7629 u119 119),Z3677,Z3677⟩⟩,⟨⟨(R u116 Z1031 116),Z5397,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1954,(R Z6652 u105 105),Z1954,Z1954⟩,⟨Z2984,(R (R Z7325 u75 75) u105 105),Z2984,Z2984⟩,⟨Z4757,Z7775,Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4992,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1371,Z6012,Z1371,Z1371⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z6859 u119 119),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3317,(R (R Z7454 u77 77) u105 105),Z3317,Z3317⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5144,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1573 32),(R Z6295 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2428 112),(R Z7007 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3530,(R (R Z7550 u105 105) u123 123),Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5287,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1787 u33 33),(R Z6522 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7135 u123 123),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3759,(R (R Z7703 u89 89) u123 123),Z3759,Z3759⟩⟩,⟨⟨Z1121,Z5649,Z1121,Z1121⟩,⟨Z1990,(R Z6712 u123 123),Z1990,Z1990⟩,⟨Z3009,(R (R Z7358 u75 75) u119 119),Z3009,Z3009⟩,⟨Z4904,(R Z7800 u105 105),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z287,Z5017,Z287,Z287⟩,⟨(R u32 Z1419 32),Z6052,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z6897 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,(R Z7480 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z606 74),Z5195,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1607 96),(R Z6340 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),(R Z7063 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3575,(R (R Z7584 u89 89) u119 119),Z3575,Z3575⟩⟩,⟨⟨Z922,Z5330,Z922,Z922⟩,⟨(R u116 Z1852 116),Z6570,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2776,(R Z7163 u119 119),Z2776,Z2776⟩,⟨Z3832,(R (R (R Z7728 u89 89) u119 119) u123 123),Z3832,Z3832⟩⟩,⟨⟨Z1167,Z5720,Z1167,Z1167⟩,⟨(R Z2029 u119 119),(R Z6766 u75 75),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7378 u75 75) u105 105),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4926,(R Z7831 u105 105),Z4926,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4946,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1232 96),Z5848,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6802 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3180,(R Z7408 u77 77),Z3180,Z3180⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5063,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1478,Z6134,Z1478,Z1478⟩,⟨Z2348,Z6949,Z2348,Z2348⟩,⟨Z3433,(R (R Z7515 u89 89) u105 105),Z3433,Z3433⟩⟩,⟨⟨Z681,Z5240,Z681,Z681⟩,⟨(R u96 Z1654 96),(R Z6394 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7088 u105 105),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3654,Z7609,Z3654,Z3654⟩⟩,⟨⟨(R Z1014 u52 52),Z5367,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1925,(R Z6622 u123 123),Z1925,Z1925⟩,⟨(R Z2890 u119 119),(R Z7310 u75 75),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3878,(R Z7759 u119 119),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z160,Z4971,Z160,Z160⟩,⟨Z1314,Z5954,Z1314,Z1314⟩,⟨(R Z2183 u105 105),Z6840,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R Z7439 u77 77) u89 89),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z404,Z5100,Z404,Z404⟩,⟨(R u32 Z1535 32),(R Z6264 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R Z6982 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3465,Z7536,Z3465,Z3465⟩⟩,⟨⟨Z741,Z5266,Z741,Z741⟩,⟨Z1752,(R Z6442 u123 123),Z1752,Z1752⟩,⟨(R u116 Z2670 116),(R Z7120 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3699,(R Z7689 u89 89),Z3699,Z3699⟩⟩,⟨⟨(R u85 Z1077 85),Z5453,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1958,Z6686,Z1958,Z1958⟩,⟨Z2991,(R (R Z7330 u75 75) u123 123),Z2991,Z2991⟩,⟨Z4773,(R (R Z7780 u105 105) u123 123),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4996,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1376,(R Z6022 u123 123),Z1376,Z1376⟩,⟨(R u48 Z2249 48),(R Z6868 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R (R Z7459 u77 77) u123 123),Z3321,Z3321⟩⟩,⟨⟨Z522,Z5152,Z522,Z522⟩,⟨(R u32 Z1578 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2432 112),(R (R Z7018 u105 105) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3536,(R Z7559 u123 123),Z3536,Z3536⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5298,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6538,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2734,(R Z7141 u119 119),Z2734,Z2734⟩,⟨Z3763,(R Z7709 u89 89),Z3763,Z3763⟩⟩,⟨⟨(R u85 Z1126 85),Z5671,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1997,(R Z6727 u119 119),Z1997,Z1997⟩,⟨Z3052,(R Z7362 u75 75),Z3052,Z3052⟩,⟨Z4910,(R Z7812 u119 119),Z4910,Z4910⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5028,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z6066,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2302,(R Z6922 u75 75),Z2302,Z2302⟩,⟨Z3375,(R (R Z7485 u77 77) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z622,Z5199,Z622,Z622⟩,⟨(R u32 Z1633 32),Z6350,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2475 112),(R Z7068 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3614,Z7588,Z3614,Z3614⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5340,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u116 Z1858 116),(R Z6586 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2782,(R (R Z7168 u119 119) u123 123),Z2782,Z2782⟩,⟨Z3860,(R Z7734 u105 105),Z3860,Z3860⟩⟩,⟨⟨(R u85 Z1175 85),Z5741,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2041 48),(R (R Z6772 u75 75) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3138,(R (R Z7388 u75 75) u119 119),Z3138,Z3138⟩,⟨Z4930,(R (R Z7849 u119 119) u123 123),Z4930,Z4930⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4950,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1241 96),Z5856,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2138,Z6808,Z2138,Z2138⟩,⟨Z3189,(R Z7413 u77 77),Z3189,Z3189⟩⟩,⟨⟨Z354,Z5068,Z354,Z354⟩,⟨(R u85 Z1507 85),(R Z6154 u119 119),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2352 48),(R Z6955 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3439,(R (R Z7520 u89 89) u123 123),Z3439,Z3439⟩⟩,⟨⟨Z695,Z5249,Z695,Z695⟩,⟨(R u96 Z1658 96),(R Z6406 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2553 113),(R Z7093 u123 123),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3665,(R Z7615 u105 105),Z3665,Z3665⟩⟩,⟨⟨Z1018,Z5375,Z1018,Z1018⟩,⟨Z1934,(R (R Z6637 u105 105) u119 119),Z1934,Z1934⟩,⟨Z2958,(R Z7315 u75 75),Z2958,Z2958⟩,⟨Z3882,(R Z7765 u119 119),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z185,Z4976,Z185,Z185⟩,⟨(R Z1333 u10 10),Z5974,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2204,(R Z6846 u123 123),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7444 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5132,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u96 Z1549 96),(R (R Z6280 u75 75) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,(R (R Z6990 u89 89) u123 123),Z2401,Z2401⟩,⟨Z3496,Z7541,Z3496,Z3496⟩⟩,⟨⟨Z770,Z5271,Z770,Z770⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6498 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 Z2674 116),(R Z7125 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3706,(R Z7694 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5505,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1971,(R Z6692 u119 119),Z1971,Z1971⟩,⟨Z2996,(R (R (R Z7346 u75 75) u89 89) u105 105),Z2996,Z2996⟩,⟨Z4787,(R Z7789 u123 123),Z4787,Z4787⟩⟩⟩,⟨⟨⟨Z260,Z5001,Z260,Z260⟩,⟨Z1385,(R Z6038 u75 75),Z1385,Z1385⟩,⟨(R u48 Z2260 48),(R Z6880 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,(R (R Z7464 u77 77) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R Z534 u9 9),Z5173,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1599 96),(R Z6314 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R Z7033 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3557,(R Z7563 u119 119),Z3557,Z3557⟩⟩,⟨⟨Z894,Z5305,Z894,Z894⟩,⟨Z1820,Z6552,Z1820,Z1820⟩,⟨Z2754,Z7147,Z2754,Z2754⟩,⟨Z3816,(R (R (R Z7714 u89 89) u105 105) u119 119),Z3816,Z3816⟩⟩,⟨⟨(R u85 Z1130 85),Z5692,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2016,(R Z6737 u89 89),Z2016,Z2016⟩,⟨(R u116 Z3092 116),(R Z7367 u75 75),(R u116 Z3092 116),(R u116 Z3092 116)⟩,⟨Z4915,Z7816,Z4915,Z4915⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5033,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1444 96),Z6084,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z6930 u75 75) u123 123),Z2312,Z2312⟩,⟨Z3386,Z7491,Z3386,Z3386⟩⟩,⟨⟨Z632,Z5203,Z632,Z632⟩,⟨(R u32 Z1642 32),(R Z6360 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R Z7073 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,(R Z7593 u119 119),Z3618,Z3618⟩⟩,⟨⟨(R u51 Z943 51),Z5346,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1873,Z6592,Z1873,Z1873⟩,⟨Z2786,(R (R Z7293 u75 75) u77 77),Z2786,Z2786⟩,⟨Z3864,(R Z7739 u123 123),Z3864,Z3864⟩⟩,⟨⟨(R u85 Z1188 85),Z5745,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2048 48),(R (R Z6777 u75 75) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3153,(R (R (R Z7393 u75 75) u119 119) u123 123),Z3153,Z3153⟩,Z4934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28630 ok28630)
