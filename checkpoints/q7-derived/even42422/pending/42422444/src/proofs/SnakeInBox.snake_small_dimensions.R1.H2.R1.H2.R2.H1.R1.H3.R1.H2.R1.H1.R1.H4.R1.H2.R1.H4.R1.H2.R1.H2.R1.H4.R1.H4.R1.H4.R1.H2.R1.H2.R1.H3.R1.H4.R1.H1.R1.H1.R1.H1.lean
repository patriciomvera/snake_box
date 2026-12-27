import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s39564 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 1126008769500200996) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 9298140883638609985564) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 1071945231530573838) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 78074720927756) (lf 6376054815) (lf 6376054815))) (node (node (lf 918820095555379332) (lf 3293511) (lf 1126027461332369446) (lf 918820095555379332)) (node (lf 131403519221903) (lf 8855401018067335692328) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053962173263995074) (lf 882798996258062378) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1621357445551554600) (lf 9003056020057410568204) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 116558702772356) (lf 3391869) (lf 9076707919149887209540) (lf 116558702772356)) (node (lf 12819292327) (lf 9371864823832450269238) (lf 12819292327) (lf 12819292327)) (node (lf 16174948557) (lf 1157559260223012968) (lf 16174948557) (lf 16174948557)) (node (lf 7986913395) (lf 111060204470286) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613844549646) (lf 6715398548333900709904) (lf 127557442535506) (lf 10551960982613844549646)) (node (lf 1564735) (lf 639585922534457352) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 6272640657369000624136) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140459) (lf 108861986488346) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 9003056033251550101540) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 9297942726354516951070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486430125394151096454) (lf 1044919782924886042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1827033) (lf 7748371178268217606156) (lf 1827033) (lf 1827033))) (node (node (lf 96217938927759) (lf 3391829) (lf 9076680883258471776298) (lf 96217938927759)) (node (lf 3288719401) (lf 9150503889449974857772) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989769868) (lf 137450363297834) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1925227) (lf 84671925010446) (lf 1925227) (lf 1925227))) (node (node (lf 117659959279768) (lf 1144026468625399884) (lf 16778821700) (lf 117659959279768)) (node (lf 8120639529) (lf 9150566947541339553850) (lf 8120639529) (lf 8120639529)) (node (lf 119860996235458) (lf 6124949611188743929864) (lf 119860996235458) (lf 119860996235458)) (node (lf 139104664461525) (lf 134149948997646) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351717) (lf 9150485859658302554128) (lf 1126030764296487016) (lf 1351717)) (node (lf 17114325175) (lf 1044923633363648520) (lf 17114325175) (lf 17114325175)) (node (lf 50033349713947) (lf 8781415865796572561416) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 1126027460527063066) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 84122371432583) (lf 3326251) (lf 7748398214159633039398) (lf 84122371432583)) (node (lf 128654538801323) (lf 9372026940224896368670) (lf 128654538801323) (lf 128654538801323)) (node (lf 110514274869385) (lf 891802896977936420) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 7748398199865981878284) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3195235) (lf 1126010968926142506) (lf 44531361898505)) (node (lf 16174686377) (lf 7600959373956556062766) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967751) (lf 13288874054) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 7305658328797149446158) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 32437673631771) (lf 6420169578360718196752) (lf 9002956972751445442630) (lf 32437673631771)) (node (lf 12685107355) (lf 9372062992111659581512) (lf 12685107355) (lf 12685107355)) (node (lf 134704738771141) (lf 7453124191697502322696) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 9002749782979330211866) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125906229436549) (lf 7379517368183718068248) (lf 125906229436549) (lf 125906229436549)) (node (lf 2105533) (lf 1157518572118163468) (lf 2105533) (lf 2105533)) (node (lf 138003407790235) (lf 8781541966586139164680) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 8560036937906308562980) (lf 1056895) (lf 1056895)))) (node (node (node (lf 7379454317793767399556) (lf 3408193) (lf 108862791794726) (lf 7379454317793767399556)) (node (lf 792728653582860428) (lf 9150404808059149271080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262142083443769480) (lf 1157536166049300518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 8560181039900245147660) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 9076870034442821681194) (lf 7674638256168252850316)) (node (lf 16443220149) (lf 9150666020136072118318) (lf 16443220149) (lf 16443220149)) (node (lf 8781650092566125265038) (lf 1157560357721391178) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 7748515294555805351950) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119859250970779) (lf 9297870661063897497616) (lf 8781596046065551425610) (lf 119859250970779)) (node (lf 4094124077) (lf 9372062998708729348180) (lf 4094124077) (lf 4094124077)) (node (lf 14564384967) (lf 8781343808202534502408) (lf 14564384967) (lf 14564384967)) (node (lf 1144050661371723958) (lf 8560054946807259938842) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 127005875314855) (lf 9150341751067296202780) (lf 127005875314855) (lf 127005875314855)) (node (lf 178125984563269) (lf 747686058359308302) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853205) (lf 127552476479496) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9463472261) (lf 3375389) (lf 8781559996377811468324) (lf 9463472261)) (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 179225630408775) (lf 141304022548494) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070935) (lf 6272586616372495335436) (lf 14967070935) (lf 14967070935))) (node (node (lf 1171471) (lf 3195211) (lf 16778575910) (lf 1171471)) (node (lf 105015105904783) (lf 9372026945722454507560) (lf 105015105904783) (lf 105015105904783)) (node (lf 42336231399437) (lf 909820594022334506) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 134149814779916) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671562887) (lf 3383707) (lf 8781596042767016542276) (lf 10671562887)) (node (lf 16577388711) (lf 9371900852629469298742) (lf 16577388711) (lf 16577388711)) (node (lf 1728595) (lf 17248977012) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 1126010967047094286) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12819095695) (lf 7895990169053459496976) (lf 1126027464285159506) (lf 12819095695)) (node (lf 4228309039) (lf 1157515273314795528) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 7748380183268449107976) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 1126008768829112346) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 134151425392676) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 7600896314765679738910) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120453701) (lf 1157555956453589018) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 9002749775282748817420) (lf 1810649) (lf 1810649))) (node (node (lf 113811198697607) (lf 3424599) (lf 8560181056392919564330) (lf 113811198697607)) (node (lf 7583703085) (lf 9371873825534146887724) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139655) (lf 909834885526011972) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846282987) (lf 6125057700878335901710) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261056277933719577) (lf 1135039060579942512) (lf 1126034060415500356) (lf 1261056277933719577)) (node (lf 12416639129) (lf 9150503904843137646664) (lf 12416639129) (lf 12416639129)) (node (lf 64327403610181) (lf 7453115184498247565320) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982748884) (lf 1126030758256689166) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 160531650773029) (lf 7896134284241535614992) (lf 135255903092846) (lf 160531650773029)) (node (lf 516153) (lf 1071945231127920648) (lf 516153) (lf 516153)) (node (lf 138003542139083) (lf 7305793433487435923464) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889002893308969054) (lf 16778477594) (lf 14093889002893308969054) (lf 14093889002893308969054)))) (node (node (node (lf 110510650499205) (lf 3506477) (lf 9002776811174164250662) (lf 110510650499205)) (node (lf 24741897609229) (lf 8855211866882985787432) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125705) (lf 1157540563961659428) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892547) (lf 9002776796880513089548) (lf 1892547) (lf 1892547))) (node (node (lf 82209907429036952849072136) (lf 3342691) (lf 9002956957358282653738) (lf 82209907429036952849072136)) (node (lf 12483739828) (lf 7896134300734210031662) (lf 12483739828) (lf 12483739828)) (node (lf 131405532717255) (lf 1157560357452955718) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735783) (lf 91268994875406) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738724379) (lf 7895909104260166680592) (lf 1126027463479853126) (lf 50031738724379)) (node (lf 138001394393243) (lf 8855401038958056620110) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832804037) (lf 8781289765007005958152) (lf 14832804037) (lf 14832804037)) (node (lf 69826975031351) (lf 7231871359099246788634) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1026919682362613892) (lf 9372026936926361485336) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1450145) (lf 909815644810723340) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029609626) (lf 7748542312855034740744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 9076545771971115532324) (lf 2105597) (lf 2105597)))) (node (node (node (lf 42334217707533) (lf 3522881) (lf 8560199068592405823526) (lf 42334217707533)) (node (lf 1433647) (lf 7527172394363048755240) (lf 1433647) (lf 1433647)) (node (lf 58829174317131) (lf 1157552658723962918) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 1126008767889588236) (lf 16040911015) (lf 16040911015))) (node (node (lf 18388500506) (lf 3178869) (lf 1126035158182314026) (lf 18388500506)) (node (lf 12416622757) (lf 9371765743541136310324) (lf 12416622757) (lf 12416622757)) (node (lf 7583965263) (lf 14094180434) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 9002893891570336563214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020239958028) (lf 6715371526736136437776) (lf 127556905664586) (lf 10478164998020239958028)) (node (lf 4094009373) (lf 9298276037806919712880) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 6125057697579801018376) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 9076563780872066908186) (lf 2039929) (lf 2039929))) (node (node (lf 819750800968704134) (lf 7527046286976412385308) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125907840344261) (lf 882794047180668942) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 134149546344456) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 107763145932836) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1155205) (lf 3490077) (lf 8560235096289913225252) (lf 1155205)) (node (lf 101716168335497) (lf 6715389548831227346974) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007486189767) (lf 765700457674129434) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 8559982881516640485388) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863667727) (lf 3391821) (lf 1126035157913878566) (lf 43433863667727)) (node (lf 131403384938639) (lf 6715398563727063498796) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849541) (lf 1044928582843695146) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789159081) (lf 1126034056657403916) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429659271) (lf 900827139132686376) (lf 127556503011396) (lf 14429659271)) (node (lf 16577388711) (lf 9372026953419035902006) (lf 16577388711) (lf 16577388711)) (node (lf 7718215763) (lf 1157559260625666158) (lf 7718215763) (lf 7718215763)) (node (lf 68727597867061) (lf 9002956941965119864846) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 270367) (lf 7379517363785671557136) (lf 16778936402) (lf 270367)) (node (lf 8523341871) (lf 765686712101060616) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 9076545756577952743432) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 115459056353306) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1122313) (lf 3309863) (lf 9076870031144286797860) (lf 1122313)) (node (lf 1342104577880981547) (lf 7896107270340352737310) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57729796874311) (lf 1157560354500165658) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777873) (lf 7305658327697637818380) (lf 1777873) (lf 1777873))) (node (node (lf 927837190414786694) (lf 3375457) (lf 9076689890457726533674) (lf 927837190414786694)) (node (lf 11879702701) (lf 8043591159733843034158) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 17248583748) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 7453223274187839537166) (lf 16846250155) (lf 16846250155))) (node (node (lf 1515673) (lf 6346364587667236257808) (lf 111063962566726) (lf 1515673)) (node (lf 16711622837) (lf 9371873840927309676616) (lf 16711622837) (lf 16711622837)) (node (lf 119311307530437) (lf 8781280757807751200776) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041811574325428) (lf 6125057707475405668378) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99517413531813) (lf 9372026932528314974224) (lf 16779231350) (lf 99517413531813)) (node (lf 1564861) (lf 1157560353292206088) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 107761266884616) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 9076897047244492931098) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 92919001391241) (lf 3506485) (lf 7453367402570055188518) (lf 92919001391241)) (node (lf 97318390292621) (lf 7895990182247599030312) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 1157555957124677668) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 7453367388276404027404) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059469) (lf 3342697) (lf 8781695107665167712298) (lf 114908697059469)) (node (lf 1482805) (lf 9298086850338686091310) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 945866981079924810) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 7305676343195658960910) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6107389979) (lf 6641539514444890226704) (lf 16778838086) (lf 6107389979)) (node (lf 105015911211163) (lf 9371927887421373104206) (lf 105015911211163) (lf 105015911211163)) (node (lf 65426915254343) (lf 6051225685288554807304) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386258998) (lf 91269800181786) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1324087980348211239) (lf 6715326497336932417564) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1614019) (lf 10805673996) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 9002920909869565952008) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 7453250307880231714852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1207006484530167821) (lf 3227973) (lf 9076707902657212792870) (lf 1207006484530167821)) (node (lf 61026049810471) (lf 8855337967672552390696) (lf 61026049810471) (lf 61026049810471)) (node (lf 1486246157188956235) (lf 1157555957258895398) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9076870068535266164902) (lf 8781559983183671934988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12147957893) (lf 3211639) (lf 9002902928456405270596) (lf 12147957893)) (node (lf 1499191) (lf 8855392017465150701620) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 1157559258746617938) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991730552880) (lf 7748524301755060109326) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 103914386186381) (lf 8855193839290336739344) (lf 1126027463748288586) (lf 103914386186381)) (node (lf 12685107373) (lf 2105377) (lf 12685107373) (lf 12685107373)) (node (lf 16577650887) (lf 7453223270889304653832) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 8560172040397571784730) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035927981531652230) (lf 7895990175650529263644) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747289221) (lf 909815644944941070) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 1126030757854035976) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 1126007669988556836) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1613957) (lf 3473695) (lf 9076743930354720194596) (lf 1613957)) (node (lf 128104984289445) (lf 7600842271570151194654) (lf 128104984289445) (lf 128104984289445)) (node (lf 127007083520135) (lf 1157533966220705818) (lf 127007083520135) (lf 127007083520135)) (node (lf 14966972575) (lf 9076491715581447454732) (lf 14966972575) (lf 14966972575))) (node (node (lf 1216014783430770703) (lf 3195219) (lf 8560172049193664806954) (lf 1216014783430770703)) (node (lf 8781442908838841073806) (lf 9371765739143089799212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1071950180607967274) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 7231817309306648477710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14429905055) (lf 927848737836482614) (lf 1126027463345635396) (lf 14429905055)) (node (lf 3825639465) (lf 8043681238323460374586) (lf 3825639465) (lf 3825639465)) (node (lf 7718264915) (lf 141304023384180) (lf 7718264915) (lf 7718264915)) (node (lf 139104933028053) (lf 9003056021156922195982) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319071) (lf 8043618164838932889616) (lf 130857453863016) (lf 1319071)) (node (lf 12819325087) (lf 891801246032773128) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 7453250292487068925960) (lf 16711885001) (lf 16711885001)) (node (lf 1711438235534327868) (lf 127553684439066) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 1126035157779660836) (lf 40134926082057)) (node (lf 102816082665643) (lf 8855364983772758523934) (lf 102816082665643) (lf 102816082665643)) (node (lf 99135754527527676485861384) (lf 765702107411333156) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 9002758782482003574796) (lf 1712289) (lf 1712289))) (node (node (lf 9346855575561) (lf 3490145) (lf 111062083518506) (lf 9346855575561)) (node (lf 11879686313) (lf 7896026214343152943150) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 1157536168196784198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929871) (lf 9002749776382260445198) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416393353) (lf 7600743184681767469072) (lf 1126010970805190726) (lf 12416393353)) (node (lf 9150418326558640242840) (lf 9298122893429356281928) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14832804051) (lf 5682236760618164142088) (lf 14832804051) (lf 14832804051)) (node (lf 66528440377431) (lf 7748371185964799000602) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 125906229469349) (lf 6198817661073102192664) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105535) (lf 738678858970333196) (lf 2105535) (lf 2105535)) (node (lf 138003676356763) (lf 7453376393276635529224) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7379382255801213173892) (lf 3522871) (lf 9002893904764476096550) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 8043591156435308150824) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769540) (lf 1157532867514368038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 9002893890470824935436) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 3309935) (lf 130853293113386) (lf 97316510998665)) (node (lf 1515701) (lf 9298122879135705120814) (lf 1515701) (lf 1515701)) (node (lf 8781650092566125297862) (lf 13557309514) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407143362735) (lf 8781415869095107444750) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 102265185861787) (lf 7600770206279531741200) (lf 1126034060549718086) (lf 102265185861787)) (node (lf 16845856923) (lf 9372062995410194464846) (lf 16845856923) (lf 16845856923)) (node (lf 12618104422856315822162) (lf 7305604282303086018568) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310323383) (lf 1125991176642805786) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 161631833538599) (lf 9371657643955939688476) (lf 161631833538599) (lf 161631833538599)) (node (lf 1613893) (lf 1157559254048997388) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 115457848393736) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 8781415881189735350308) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112711552868493) (lf 3162439) (lf 127554489745446) (lf 112711552868493)) (node (lf 97318524510375) (lf 7896134297435675148328) (lf 97318524510375) (lf 97318524510375)) (node (lf 129207314800843) (lf 1107976776456257574) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129453998121) (lf 9002956940865608237068) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14295474309) (lf 3424633) (lf 8560199085085080240196) (lf 14295474309)) (node (lf 12416639143) (lf 7896107283534492270646) (lf 12416639143) (lf 12416639143)) (node (lf 14027448521) (lf 141304023105618) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 9076689875064563744782) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302559) (lf 7379472327789397770256) (lf 9076870052035007725642) (lf 1302559)) (node (lf 12685058205) (lf 725156514947497992) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 8781388844198808289288) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360920) (lf 9076680874462378754074) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727112241189) (lf 9371783744745506291740) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 945833995731091470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 6051171644292049518604) (lf 6376087631) (lf 6376087631)) (node (lf 3522833) (lf 108862657576996) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1597573) (lf 3473689) (lf 7748542328248197529636) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 9371927859933582409756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 47834058006599) (lf 1157555955648282638) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 8781289767206029213708) (lf 8523604047) (lf 8523604047))) (node (node (lf 918828891648401540) (lf 3342663) (lf 130853024677926) (lf 918828891648401540)) (node (lf 105015105904807) (lf 9150548923247225389096) (lf 105015105904807) (lf 105015105904807)) (node (lf 1053962173398212802) (lf 1157532867782803498) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1621361843598065704) (lf 9076842996352382992396) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 116560313417880) (lf 3416479) (lf 1126010970670972996) (lf 116560313417880)) (node (lf 1564855) (lf 7896134305132256542774) (lf 1564855) (lf 1564855)) (node (lf 14027432081) (lf 1157560359734657128) (lf 14027432081) (lf 14027432081)) (node (lf 7852679251) (lf 8781559984283183562766) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671579279) (lf 6862972500923845558288) (lf 8781695129655400267858) (lf 10671579279)) (node (lf 4228341807) (lf 1157503178686709768) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 7231871349203642138632) (lf 5973385241) (lf 5973385241)) (node (lf 139105067163835) (lf 8781541976481743814682) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 9076843009546522525732) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 9371729702649489375262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 1157552657918656538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827025) (lf 8560027917512914272268) (lf 1827025) (lf 1827025))) (node (node (lf 113810124972175) (lf 3490133) (lf 1126007670391210026) (lf 113810124972175)) (node (lf 3288719377) (lf 9298077842039919706156) (lf 3288719377) (lf 3288719377)) (node (lf 990904631520952460) (lf 141304022777898) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960523) (lf 8781343811501069385742) (lf 7449960523) (lf 7449960523))) (node (node (lf 117659959230598) (lf 1117005970372755534) (lf 9076870048736472842308) (lf 117659959230598)) (node (lf 8120639513) (lf 9298140900131284402234) (lf 8120639513) (lf 8120639513)) (node (lf 119861130453186) (lf 6272523563778688778248) (lf 119861130453186) (lf 119861130453186)) (node (lf 139104664461493) (lf 135249460641806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29140078370853) (lf 7600977371862391160848) (lf 1126034062831419496) (lf 29140078370853)) (node (lf 12819226783) (lf 1157552656710696968) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 9002776794681489833992) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 130852219371546) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 92918464454791) (lf 3375405) (lf 8560054953404329705510) (lf 92918464454791)) (node (lf 128655344107691) (lf 6420241649148895789096) (lf 128655344107691) (lf 128655344107691)) (node (lf 128107132035271) (lf 1157533966891794468) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 8560054939110678544396) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3228003) (lf 8560235099588448108586) (lf 44533509398537)) (node (lf 16174686353) (lf 8855337970971087274030) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 17248600134) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 7453232281387094294542) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50029859676187) (lf 6715317483540607893520) (lf 9076743949046417866822) (lf 50029859676187)) (node (lf 16845873339) (lf 9372062994310682837068) (lf 16845873339) (lf 16845873339)) (node (lf 14564368581) (lf 7748272096877392019464) (lf 14564368581) (lf 14564368581)) (node (lf 69826975260759) (lf 9076536759274302636058) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 810742502202318980) (lf 9371765728147973521432) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1515697) (lf 882794047046451212) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 9002902895471056437256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 91270471270436) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1155085) (lf 3440961) (lf 8781541983078813581350) (lf 1155085)) (node (lf 846773498580123788) (lf 9371765736944066543656) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8560262142083443753096) (lf 945847192018108454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 108861046964236) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 1126030760135737386) (lf 7674638256168252850312)) (node (lf 1482917) (lf 9372026949020989390894) (lf 1482917) (lf 1482917)) (node (lf 8781650092016033906830) (lf 141304023040074) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 8560172033800502018062) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 9371657637358869921808) (lf 9002956974950468698186) (lf 1286173)) (node (lf 8389107771) (lf 9150666042126304673878) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631495) (lf 9002704737087451774984) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371592886) (lf 93468823470106) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 127004935774343) (lf 9371702679952213475356) (lf 127004935774343) (lf 127004935774343)) (node (lf 178126521434181) (lf 1157516373229092878) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853197) (lf 8781695088973470040072) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 7453367401470543560740) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1122437) (lf 3391773) (lf 9002920925262728740900) (lf 1122437)) (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 179226167279687) (lf 738678859909857306) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070927) (lf 7231817308207136849932) (lf 14967070927) (lf 14967070927))) (node (node (lf 25840603766799) (lf 3244363) (lf 1126030759867301926) (lf 25840603766799)) (node (lf 131404458746027) (lf 9298275998224501112872) (lf 131404458746027) (lf 131404458746027)) (node (lf 12249052440094493409292) (lf 1157536166317735978) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835899593) (lf 135249326424076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12282224793) (lf 3506559) (lf 9002956971651933814852) (lf 12282224793)) (node (lf 2023607) (lf 8855419040162426601526) (lf 2023607) (lf 2023607)) (node (lf 63227757764691) (lf 17248993398) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329415253) (lf 8560235084195285319694) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14966579343) (lf 8855220860888101011472) (lf 130855977467986) (lf 14966579343)) (node (lf 4228309023) (lf 747686057956655112) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 8560036922513145774088) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 111061009776666) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1368199) (lf 3211559) (lf 135250937036836) (lf 1368199)) (node (lf 8560118009301034107016) (lf 8043618172535514284062) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933166964805) (lf 1098966830100152346) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 9076536751577721241612) (lf 1810641) (lf 1810641))) (node (node (lf 113811198828687) (lf 3490135) (lf 108863060230186) (lf 113811198828687)) (node (lf 3288670225) (lf 9372026947921477763116) (lf 3288670225) (lf 3288670225)) (node (lf 44535523106831) (lf 1157536168062566468) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 6272631653468280750094) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028833030774792) (lf 1144046259834699888) (lf 1126035159927144516) (lf 10330573028833030774792)) (node (lf 16711622839) (lf 7896134315027861192776) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 7748263089678137262088) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748852) (lf 9076897040647423164430) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 160532187643941) (lf 8855364976076177129488) (lf 16779165806) (lf 160532187643941)) (node (lf 516145) (lf 1157555955245629448) (lf 516145) (lf 516145)) (node (lf 121510733373595) (lf 7453367386077380771848) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893308837950) (lf 9003083049351756234778) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 92919001325701) (lf 3391797) (lf 9076563787469136674854) (lf 92919001325701)) (node (lf 11068316686594672508940) (lf 6715398561528040243240) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 128106595147913) (lf 1044925284308811812) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 9076563773175485513740) (lf 1925315) (lf 1925315))) (node (node (lf 82209907429036952849055752) (lf 3178857) (lf 9076743933653255077930) (lf 82209907429036952849055752)) (node (lf 1491124) (lf 8043708253324154880046) (lf 1491124) (lf 1491124)) (node (lf 113813078204559) (lf 141304023007302) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 8781397854696597929998) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3959676955) (lf 6198817656675055681552) (lf 130855172161606) (lf 3959676955)) (node (lf 12819325099) (lf 9150548944137946316878) (lf 12819325099) (lf 12819325099)) (node (lf 16443416773) (lf 9002650693891923230728) (lf 16443416773) (lf 16443416773)) (node (lf 13798732086666477846614) (lf 7305658335394219212826) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 1026919682631049348) (lf 9372062965723380514840) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105521) (lf 945844441829752844) (lf 2105521) (lf 2105521)) (node (lf 9224362949183415074970) (lf 8560199052099731406856) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105593) (lf 1125991177313894436) (lf 2105593) (lf 2105593)))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 111061815083046) (lf 42334217805837)) (node (lf 26941189316623) (lf 7600959370658021179432) (lf 26941189316623) (lf 26941189316623)) (node (lf 58829979623499) (lf 11141390374) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 7748542315054057996300) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537345157) (lf 3277173) (lf 7453376426261984362564) (lf 10537345157)) (node (lf 12685058213) (lf 8043618184630142189620) (lf 12685058213) (lf 12685058213)) (node (lf 5436465169) (lf 17248698450) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323209296) (lf 9076680867865308987406) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537361549) (lf 7379454313390888255504) (lf 8781695125257353756746) (lf 10537361549)) (node (lf 8389107757) (lf 9372063014101892137072) (lf 8389107757) (lf 8389107757)) (node (lf 14430134471) (lf 6272631650169745866760) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 1125993375666094106) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035927981531660455) (lf 6715398554930970476572) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 112713432342661) (lf 891801246435426318) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 16778330120) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 8781532974780047196196) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 11074117765) (lf 3359007) (lf 115459727441956) (lf 11074117765)) (node (lf 128105521160359) (lf 7527046288075924013086) (lf 128105521160359) (lf 128105521160359)) (node (lf 113812943986823) (lf 1157518573057687578) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114587351) (lf 84671790792716) (lf 17114587351) (lf 17114587351))) (node (node (lf 1215997190170869775) (lf 3359055) (lf 7305793452179133595690) (lf 1215997190170869775)) (node (lf 131404458745999) (lf 7527055302971760164908) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 1157552658992398378) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 1126035156169048076) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429905049) (lf 1135014319756378152) (lf 8781695121958818873412) (lf 14429905049)) (node (lf 3825655861) (lf 9372062982216054931510) (lf 3825655861) (lf 3825655861)) (node (lf 63228026216531) (lf 1157560360137310318) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305913909) (lf 1126015365093670926) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 270365) (lf 7527091316375616405520) (lf 1126030762820091986) (lf 270365)) (node (lf 8523341855) (lf 1157518571849728008) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 1125991175434846216) (lf 14564368585) (lf 14564368585)) (node (lf 1135045110511911098) (lf 8781596019677272358938) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 1126030759733084196) (lf 22541666230281)) (node (lf 1342130966160048171) (lf 9150485867354883948574) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 57730333745223) (lf 141304022646810) (lf 57730333745223) (lf 57730333745223)) (node (lf 2105561) (lf 7453232280287582666764) (lf 2105561) (lf 2105561))) (node (node (lf 927837191354318991) (lf 3408225) (lf 1126008769902854186) (lf 927837191354318991)) (node (lf 11879702697) (lf 7379517380278345973806) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556239) (lf 1157559257807093828) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772246187) (lf 7748371179367729233934) (lf 15772246187) (lf 15772246187))) (node (node (lf 1777817) (lf 6420151563962208682000) (lf 8781560015069509140550) (lf 1777817)) (node (lf 12416524441) (lf 8043744296414825070664) (lf 12416524441) (lf 12416524441)) (node (lf 14564368595) (lf 9002641686692668473352) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040562678857908) (lf 6272631660065350516762) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 95119098552453) (lf 9372062961325334003728) (lf 1126034063234072686) (lf 95119098552453)) (node (lf 1564857) (lf 137449759113224) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 8781532959386884407304) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578824415) (lf 1126034057596928026) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110512261177481) (lf 3359031) (lf 8560172046994641551398) (lf 110512261177481)) (node (lf 103915460059301) (lf 8855220874082240544808) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 765703206922960934) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 7748515293456293724172) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015049) (lf 3211631) (lf 9003056036550084984874) (lf 97316511015049)) (node (lf 1387172460931514421) (lf 9371873826633658515502) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609439662223) (lf 1157540566511796298) (lf 122609439662223) (lf 122609439662223)) (node (lf 131407411798191) (lf 7453250295785603809294) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 102815008792731) (lf 6715326490739862650896) (lf 9076870049835984470086) (lf 102815008792731)) (node (lf 138001528610971) (lf 9150666037728258162766) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232641470535) (lf 6125012661583527231496) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204444672183) (lf 8781397861293667696666) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1324087980348211239) (lf 6862900449926877265948) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1630403) (lf 9396297740) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 9076707886164538376200) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 7748398213060121411620) (lf 3252619) (lf 3252619)))) (node (node (node (lf 95117487743109) (lf 3260741) (lf 1126010968657707046) (lf 95117487743109)) (node (lf 61026049810447) (lf 9150485872852442087464) (lf 61026049810447) (lf 61026049810447)) (node (lf 1486246157188972619) (lf 1157559255793827878) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1908841) (lf 8560235083095773691916) (lf 1908841) (lf 1908841))) (node (node (lf 14295441541) (lf 3252619) (lf 9076689904751377694788) (lf 14295441541)) (node (lf 1396180759832100919) (lf 9298239976024551850036) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 5436416017) (lf 1108000964973576225) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161131920359472) (lf 108861181181966) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 121506572230797) (lf 9150341744470226436112) (lf 130855440597066) (lf 121506572230797)) (node (lf 12685107357) (lf 141303216980001) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061571270) (lf 7748371176069194350600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 107762474844186) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1384489) (lf 9371765730346996776988) (lf 1384489) (lf 1384489)) (node (lf 125907840311429) (lf 909805198712061966) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353181) (lf 1126034056388968456) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 7453376408669798318116) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 13221798021) (lf 3490079) (lf 1126015366570065956) (lf 13221798021)) (node (lf 101716168319113) (lf 7895990176750040891422) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023109831) (lf 909815645750247450) (lf 127008023109831) (lf 127008023109831)) (node (lf 778329) (lf 6125057699778824273932) (lf 778329) (lf 778329))) (node (node (lf 87420906365063) (lf 3277139) (lf 107763548586026) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 8043618180232095678508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990906280989769924) (lf 1157555957527330858) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150634525732254580904) (lf 7305604285601620901902) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429905031) (lf 1144021519950659638) (lf 130855037943876) (lf 14429905031)) (node (lf 3825639449) (lf 8043708259921224646714) (lf 3825639449) (lf 3825639449)) (node (lf 12470512453668972429395) (lf 141304023400566) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104933028021) (lf 9076842997451894620174) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319069) (lf 7527172381168909221904) (lf 134155988795496) (lf 1319069)) (node (lf 17114325179) (lf 1157533965012746248) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 7748398197666958622728) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498824769596) (lf 8781695098869074690074) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1188989885655154697) (lf 3195179) (lf 7231889380094826070054) (lf 1188989885655154697)) (node (lf 129205167055019) (lf 9150512888952648220702) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614661) (lf 1157518573728776228) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 9076545758776975998988) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 26939175854093) (lf 3514795) (lf 8781559999676346351658) (lf 26939175854093)) (node (lf 11879686289) (lf 9150404811357684154414) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 1157540566243360838) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856929839) (lf 9076536752677232869390) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 119309428007049) (lf 8043465042451602014224) (lf 8560235114981610897478) (lf 119309428007049)) (node (lf 1531963) (lf 9371909869724328706120) (lf 1531963) (lf 1531963)) (node (lf 134704470319301) (lf 6051171642093026263048) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440377399) (lf 8560027925209495666714) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 125905424130181) (lf 6715326495137909162008) (lf 125905424130181) (lf 125905424130181)) (node (lf 1548473) (lf 1157515273583230988) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 7748524298456525225992) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099197104318) (lf 7305658340891777351716) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7379454313395251101828) (lf 3506491) (lf 9076680881059448520742) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 7379517376979811090472) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 891803996489564198) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1099005867796758692) (lf 9076680866765797359628) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 114910844559501) (lf 3342703) (lf 134151828045866) (lf 114910844559501)) (node (lf 16443187381) (lf 9371909855430677545006) (lf 16443187381) (lf 16443187381)) (node (lf 8191291231262545068174) (lf 17248632906) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 9076563774274997141518) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119857371906203) (lf 7895918111459421437968) (lf 1126035160061362246) (lf 119857371906203)) (node (lf 138001260044443) (lf 9372081009808703979598) (lf 138001260044443) (lf 138001260044443)) (node (lf 119311441748167) (lf 7748326140072920563720) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 7231889373497756303386) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059377319) (lf 6346436651858344083484) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 137449759145996) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 8781596009781667708936) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9002776810074652622884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112711552835717) (lf 3211591) (lf 8781695105466144456742) (lf 112711552835717)) (node (lf 97318524510351) (lf 8043708250025619996712) (lf 97318524510351) (lf 97318524510351)) (node (lf 8634058124478226456770) (lf 1157560355305472038) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66527500509225) (lf 9076743917160580661260) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295670941) (lf 3449251) (lf 111063828348996) (lf 14295670941)) (node (lf 1515703) (lf 8855337975369133785142) (lf 1515703) (lf 1515703)) (node (lf 16174948559) (lf 17248878696) (lf 16174948559) (lf 16174948559)) (node (lf 132506789224625) (lf 1126008768023805966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 34636696870927) (lf 7527046280379342618640) (lf 1126030762283221066) (lf 34636696870927)) (node (lf 16980091061) (lf 1157502079175065608) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 9002749773083725561864) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 1126007669317468186) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112241161) (lf 7527172387765978988572) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1044923633766301710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604059) (lf 6272532573176966791180) (lf 8523604059) (lf 8523604059)) (node (lf 3391763) (lf 8781541981979301953572) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 1597575) (lf 3490073) (lf 8560199067492894195748) (lf 1597575)) (node (lf 97318121824421) (lf 9372026939125384740892) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762757857351) (lf 1157559254183215118) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 1125977981563551756) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453732493) (lf 3539273) (lf 134151559610406) (lf 918828892453732493)) (node (lf 96218744414351) (lf 9150666016837537234984) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 891806195512819754) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 1126027459587538956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 116560313385092) (lf 3506557) (lf 8560235113882099269700) (lf 116560313385092)) (node (lf 16577454263) (lf 9150512902146787754038) (lf 16577454263) (lf 16577454263)) (node (lf 16174948553) (lf 141304023285864) (lf 16174948553) (lf 16174948553)) (node (lf 7986896979) (lf 9002920913168100835342) (lf 7986896979) (lf 7986896979))) (node (node (lf 14966579355) (lf 7379481334988652527632) (lf 9003056058540317540434) (lf 14966579355)) (node (lf 4228341791) (lf 725164211529007112) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 7305658325498614562824) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 9002902905366661087258) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1171591) (lf 3309861) (lf 1126027461198151716) (lf 1171591)) (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486466157489704943750) (lf 10805788698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105567) (lf 90169349013516) (lf 2105567) (lf 2105567))) (node (node (lf 113811198713999) (lf 3539285) (lf 7453376411968333201450) (lf 113811198713999)) (node (lf 7583703087) (lf 9371864818334892130348) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989720716) (lf 891820489163980868) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449960491) (lf 9002704740385986658318) (lf 7449960491) (lf 7449960491))) (node (node (lf 117659959279750) (lf 1135020368882270286) (lf 1126030761880567876) (lf 117659959279750)) (node (lf 12416639157) (lf 9371927876426256826426) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 16778379278) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1315079681447624741) (lf 7896125277042280857616) (lf 1126035162343063656) (lf 1315079681447624741)) (node (lf 17114325167) (lf 10805641224) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 9076563770976462258184) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204125884) (lf 134150754304026) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 110512261111943) (lf 3391789) (lf 93469628776486) (lf 110512261111943)) (node (lf 128655344124075) (lf 7527046293573482151976) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912455614601) (lf 909817295487451172) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876163) (lf 93467883945996) (lf 1876163) (lf 1876163))) (node (node (lf 82208726765350394861289480) (lf 3260771) (lf 115460130095146) (lf 82208726765350394861289480)) (node (lf 8855234388183685070992) (lf 9150485876150976970798) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405666967695) (lf 1157555959406379078) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666798638) (lf 7748380186566983991310) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3959660571) (lf 7379400270195359711248) (lf 1126015368851767366) (lf 3959660571)) (node (lf 103916399583387) (lf 9372081008709192351820) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443449557) (lf 8559928836122088685576) (lf 16443449557) (lf 16443449557)) (node (lf 69826975260727) (lf 1125990077131161626) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1026919682631073957) (lf 8043618169236979400728) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1515681) (lf 1157532865769537548) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 9076689871766028861448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056881) (lf 8781397866791225835556) (lf 1056881) (lf 1056881)))) (node (node (node (lf 24740957921293) (lf 3473729) (lf 9076689888258703278118) (lf 24740957921293)) (node (lf 846771849111306380) (lf 7379535391378320605224) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 1157540564095877158) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 9002902897670079692812) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 9076897056040585953322) (lf 7674638256168252833928)) (node (lf 16443154597) (lf 9372062977818008420398) (lf 16443154597) (lf 16443154597)) (node (lf 1712209) (lf 1044950573076250706) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 107761669537806) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537051025421) (lf 6346436645261274316816) (lf 9076743951245441122378) (lf 33537051025421)) (node (lf 4094074925) (lf 9372026971011221946454) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068499) (lf 9076491713382424199176) (lf 135804653068499) (lf 135804653068499)) (node (lf 1117028512710705334) (lf 8781415875692177211418) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 127005875364007) (lf 6420241642551826022428) (lf 127005875364007) (lf 127005875364007)) (node (lf 178126521466949) (lf 765700456868823054) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353243) (lf 1126027459319103496) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 7748515306650433257508) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 11074084997) (lf 3440925) (lf 9076707901557701165092) (lf 11074084997)) (node (lf 97318121824393) (lf 9150341752166807830558) (lf 97318121824393) (lf 97318121824393)) (node (lf 179226167328839) (lf 747686059164614682) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587355) (lf 7305604284502109274124) (lf 17114587355) (lf 17114587355))) (node (node (lf 43432789811215) (lf 3293515) (lf 9076897053841562697766) (lf 43432789811215)) (node (lf 131403384971407) (lf 9372062974519473537064) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 945849391041364010) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 16778362892) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14429708441) (lf 3539327) (lf 9076743947946906239044) (lf 14429708441)) (node (lf 12819292327) (lf 9150566945342316298294) (lf 12819292327) (lf 12819292327)) (node (lf 5839167571) (lf 2048161) (lf 5839167571) (lf 5839167571)) (node (lf 64329148440629) (lf 115458251046926) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8191210140627843104910) (lf 9150368766067990708240) (lf 134154512400466) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 1157516372826439688) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 91268592222216) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663447770) (lf 1126010967852400666) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 1630343) (lf 3227943) (lf 16778559524) (lf 1630343)) (node (lf 1400875) (lf 9371783745845017919518) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 1157559254988521498) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 1125990076191637516) (lf 2105565) (lf 2105565))) (node (node (lf 783713206245908614) (lf 3539287) (lf 8781541985277836836906) (lf 783713206245908614)) (node (lf 7583703081) (lf 9372080991117006307372) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534087) (lf 1044942876494856260) (lf 52232104534087) (lf 52232104534087)) (node (lf 16040943787) (lf 7231862345302922264590) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028833030774792) (lf 5756068777307456864272) (lf 7748542346939895201862) (lf 10330573028833030774792)) (node (lf 12416622761) (lf 8855365006862502707272) (lf 12416622761) (lf 12416622761)) (node (lf 12544308438262711230546) (lf 8559919828922833928200) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135043461982617780) (lf 1126034056791621646) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 160532187676709) (lf 9150512881256066826256) (lf 135256305746036) (lf 160532187676709)) (node (lf 466993) (lf 1157559253780561928) (lf 466993) (lf 466993)) (node (lf 138003542139035) (lf 7748515291257270468616) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889002892771967038) (lf 9076870025646728658970) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 110511187370117) (lf 3424565) (lf 1125993376471400486) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 7379481348182792060968) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107132035269) (lf 1157552658589745188) (lf 128107132035269) (lf 128107132035269)) (node (lf 128658297356482) (lf 1125993374726569996) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 79724190736521) (lf 3211625) (lf 1126015366972719146) (lf 79724190736521)) (node (lf 1523892) (lf 8855364992568851546158) (lf 1523892) (lf 1523892)) (node (lf 131406606491851) (lf 945866977925742625) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735727) (lf 9076545759876487626766) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6107160603) (lf 6346391609265000529936) (lf 134153707094086) (lf 6107160603)) (node (lf 12819325083) (lf 9371909873022863589454) (lf 12819325083) (lf 12819325083)) (node (lf 9003002018649834406084) (lf 9076437670186895654920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798732086666477846582) (lf 7748380193164053757978) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 1368103) (lf 6346391615862070296604) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 1157540562351046668) (lf 2105505) (lf 2105505)) (node (lf 9224371956382669815962) (lf 111059801817096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 7231889378995314442276) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1206988891270283277) (lf 3178821) (lf 8781559997477323096102) (lf 1206988891270283277)) (node (lf 34637770743847) (lf 7896107275837910876200) (lf 34637770743847) (lf 34637770743847)) (node (lf 1486237360290627659) (lf 17248337958) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577781927) (lf 8560199054298754662412) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147990681) (lf 3342709) (lf 108864805060676) (lf 12147990681)) (node (lf 16443220149) (lf 8855337974269622157364) (lf 16443220149) (lf 16443220149)) (node (lf 7583965261) (lf 1071972170840522834) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323209264) (lf 1126007668512161806) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12684861595) (lf 7527028265980833103888) (lf 9003056054142271029322) (lf 12684861595)) (node (lf 8389107741) (lf 9372081028500401651824) (lf 8389107741) (lf 8389107741)) (node (lf 16577650899) (lf 7231862342004387381256) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445950812216) (lf 7305793443383040573466) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1035923583082487942) (lf 7527055294175667142684) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117111478853765) (lf 1157533965415399438) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 9003083039456151584776) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 9002893903664964468772) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 13221601413) (lf 3408159) (lf 8781596025174830497828) (lf 13221601413)) (node (lf 128104447402121) (lf 6715398556030482104350) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 882794047985975322) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038111) (lf 8781343810401557757964) (lf 14967038111) (lf 14967038111))) (node (node (lf 1216014782356914191) (lf 3457359) (lf 7453367404769078444074) (lf 1216014782356914191)) (node (lf 7010555477762724118670) (lf 7895990184446622285868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849485) (lf 11408850977) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063176) (lf 6125012664882062114830) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12282224775) (lf 927848737299611694) (lf 9003056050843736145988) (lf 12282224775)) (node (lf 3825655833) (lf 9372080996614564446262) (lf 3825655833) (lf 3825655833)) (node (lf 6107619411) (lf 141304023335022) (lf 6107619411) (lf 6107619411)) (node (lf 13724936103172250681396) (lf 127552879132686) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 270361) (lf 9150404794865009737744) (lf 1126034061355024466) (lf 270361)) (node (lf 12819325111) (lf 882794046778015752) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 7231889363602151653384) (lf 16711885013) (lf 16711885013)) (node (lf 1144052309766652090) (lf 9076743924857162055706) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 40133852274697) (lf 3424553) (lf 9076897052742051069988) (lf 40133852274697)) (node (lf 1342130966965354539) (lf 7600977379558972555294) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 57729259986953) (lf 747687708901818404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 8560036924712169029644) (lf 1777825) (lf 1777825))) (node (node (lf 927837191354310790) (lf 3440993) (lf 7748542331546732412970) (lf 927837191354310790)) (node (lf 11879702673) (lf 7527091332868290822190) (lf 11879702673) (lf 11879702673)) (node (lf 61029271330887) (lf 1157560357318737988) (lf 61029271330887) (lf 61029271330887)) (node (lf 1957999) (lf 8560027918612425900046) (lf 1957999) (lf 1957999))) (node (node (lf 12416393353) (lf 6715299469142098378768) (lf 9002920943954426413126) (lf 12416393353)) (node (lf 16711622825) (lf 8855401035659521736776) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785989) (lf 9076428662987640897544) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 7231862351899992031258) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 9372080975723843518480) (lf 1126035162745716846) (lf 125905692598437)) (node (lf 1564849) (lf 725157614727577612) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 9076680864566774104072) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824383) (lf 1126035157108572186) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 107763280150566) (lf 110512261243017)) (node (lf 95119232770189) (lf 9150368779262130241576) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 1157518573862993958) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 8560172032700990390284) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3244399) (lf 9076843012845057409066) (lf 114908697059465)) (node (lf 11363716799950966136868) (lf 8855401021365870575662) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 131405532684431) (lf 1044946175029739594) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 7748398200965493506062) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120409073885339) (lf 7379409277394614468624) (lf 1126030762014785606) (lf 120409073885339)) (node (lf 12550758555) (lf 9298239990318203011150) (lf 12550758555) (lf 12550758555)) (node (lf 65426781003847) (lf 6272586614173472079880) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775440055) (lf 9002758790178584969242) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 161631296618535) (lf 7600770212876601507868) (lf 161631296618535) (lf 161631296618535)) (node (lf 1663171) (lf 17248124940) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1126010966644441096) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 8560054952304818077732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112709673787525) (lf 3293509) (lf 115459861659686) (lf 112709673787525)) (node (lf 34637770711055) (lf 9371846801737359360040) (lf 34637770711055) (lf 34637770711055)) (node (lf 120410416455883) (lf 1107976775717404705) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 115458116829196) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295670937) (lf 3277175) (lf 1126008771647684676) (lf 14295670937)) (node (lf 11437512784544570728486) (lf 9372026952319524274228) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 7583965201) (lf 1108000965712068690) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 8781541969884674048014) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12684861581) (lf 6420241635954756255760) (lf 134153975529546) (lf 12684861581)) (node (lf 16980091067) (lf 141303753916449) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 8781532969282489057306) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26940786663461) (lf 7600896313666168111132) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377182341) (lf 1157536164438687758) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826911) (lf 1126035155900612616) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 7748524313849688014884) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 9597689991) (lf 3178789) (lf 127554355527716) (lf 9597689991)) (node (lf 128104447385737) (lf 8855220868584682405918) (lf 128104447385737) (lf 128104447385737)) (node (lf 127007486173319) (lf 945844442769276954) (lf 127007486173319) (lf 127007486173319)) (node (lf 106390194915959185433296928) (lf 6272631652368769122316) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96216999387271) (lf 3293523) (lf 8781532978078582079530) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 7527172396562072010796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 1157559256062263338) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579047833768) (lf 7748326143371455447054) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 100066162573446) (lf 981891933633462330) (lf 134153572876356) (lf 100066162573446)) (node (lf 8120639541) (lf 8043735281518988918842) (lf 8120639541) (lf 8120639541)) (node (lf 120410953392339) (lf 5239505895649074839560) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 1126027459721756686) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1319065) (lf 7600959357463881646096) (lf 135255500439656) (lf 1319065)) (node (lf 12819292335) (lf 909815644542287880) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 8560054936911655288840) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 9003056027753991962650) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1188989886728896521) (lf 3244331) (lf 7305676356389798494246) (lf 1188989886728896521)) (node (lf 102266259734699) (lf 9371873817837565493278) (lf 102266259734699) (lf 102266259734699)) (node (lf 119310502125765) (lf 882795697723179044) (lf 119310502125765) (lf 119310502125765)) (node (lf 942187) (lf 7231889365801174908940) (lf 942187) (lf 942187))) (node (node (lf 44531361898509) (lf 3539297) (lf 9002920928561263624234) (lf 44531361898509)) (node (lf 16174686381) (lf 9371765740242601426990) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967755) (lf 1044943976006484038) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 1125990076325855246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 5829873768000938803216) (lf 115462009143366) (lf 1269787)) (node (lf 1414164371881811994) (lf 9298239987019668127816) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14295916741) (lf 7231763262812585050120) (lf 14295916741) (lf 14295916741)) (node (lf 69827109511255) (lf 90170288537626) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99517413499013) (lf 9371702677753190219800) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548465) (lf 747686058225090572) (lf 1548465) (lf 1548465)) (node (lf 120410684874907) (lf 8560181037701221892104) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881518900173848766) (lf 7453232293481722200100) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7379454317793297612932) (lf 3350935) (lf 1126007670122774566) (lf 7379454317793297612932)) (node (lf 6936768500368374268044) (lf 8043600163634562908200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 1157533967026012198) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 1126007668377944076) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559497) (lf 3375473) (lf 135251339690026) (lf 114910844559497)) (node (lf 12685058213) (lf 9150566940944269787182) (lf 12685058213) (lf 12685058213)) (node (lf 8781587041621250719886) (lf 1157555959674814538) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762366017710) (lf 1125993374860787726) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981886983952629915) (lf 8855148803294062952464) (lf 8560235117180634153034) (lf 981886983952629915)) (node (lf 9224227824150619963546) (lf 9298239993616737894484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804250415315) (lf 8559982879317617229832) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805189939383) (lf 7305676349792728727578) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96218610196615) (lf 6420223628153316507676) (lf 96218610196615) (lf 96218610196615)) (node (lf 1459212463857270853) (lf 725164211931660302) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 9076743914961557405704) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9076563786369625047076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552966797) (lf 3227975) (lf 9003056034351061729318) (lf 112711552966797)) (node (lf 131403519221931) (lf 8855364989270316662824) (lf 131403519221931) (lf 131403519221931)) (node (lf 981897982156300482) (lf 137450094862374) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1621361844068098120) (lf 1126015364959453196) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 14295670917) (lf 3187075) (lf 8781560013969997512772) (lf 14295670917)) (node (lf 16577405111) (lf 9150485880549023481910) (lf 16577405111) (lf 16577405111)) (node (lf 14027448465) (lf 1071984265468428392) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731607728) (lf 7748542316153569624078) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 52231030431771) (lf 7600833256674315042832) (lf 1126034060818153546) (lf 52231030431771)) (node (lf 12684992669) (lf 639585916092006408) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 9076536749378697986056) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 7748524308352129875994) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112224777) (lf 9371846795140289593372) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 10805690382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087583) (lf 7748272099076415275020) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 9002902910864219226148) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 13020217476) (lf 3522841) (lf 111061680865316) (lf 13020217476)) (node (lf 101716168335525) (lf 6346436652957855711262) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 1107974028549603342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 6125012663782550487052) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828892453707908) (lf 3162443) (lf 135251071254566) (lf 918828892453707908)) (node (lf 131403384971431) (lf 9298239969427482083368) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132458688581) (lf 1157533967294447658) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608430249) (lf 130851279847436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 116560313417860) (lf 3359103) (lf 115461874925636) (lf 116560313417860)) (node (lf 1499303) (lf 9371873831031705026614) (lf 1499303) (lf 1499303)) (node (lf 14027399313) (lf 17248927854) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 9076707889463073259534) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 7527055287578597376016) (lf 9076843034835289964626) (lf 122606218076303)) (node (lf 8523341883) (lf 738678858701897736) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 7453232278088559411208) (lf 5973286937) (lf 5973286937)) (node (lf 140204578791611) (lf 9076689881661633511450) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 130852890460196) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 9150404802561591132190) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 17248239642) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 8781388846397831544844) (lf 1826977) (lf 1826977))) (node (node (lf 113810124955783) (lf 3359063) (lf 7748524317148222898218) (lf 113810124955783)) (node (lf 3288702993) (lf 8855364991469339918380) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 1157533969039278148) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 9076491716680959082510) (lf 7181262891) (lf 7181262891))) (node (node (lf 1253401) (lf 1144027568137027662) (lf 9076897070334237114436) (lf 1253401)) (node (lf 12416639145) (lf 9372026955618059157562) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158341) (lf 7305541231908302716936) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 9076870019049658892302) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1315079681447624741) (lf 9371864802941729341456) (lf 134156391448686) (lf 1315079681447624741)) (node (lf 17114325151) (lf 17248092168) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439131) (lf 1125993374458134536) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 135250265948186) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92918464454789) (lf 3457325) (lf 8781415882289246978086) (lf 92918464454789)) (node (lf 1417261) (lf 8043555127638289121320) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 945846092506480676) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 8781415867995595816972) (lf 1925351) (lf 1925351))) (node (node (lf 82209907429036952849072140) (lf 3309923) (lf 8781596028473365381162) (lf 82209907429036952849072140)) (node (lf 12550856885) (lf 9371846805035894243374) (lf 12550856885) (lf 12550856885)) (node (lf 122609439695047) (lf 1157559257941311558) (lf 122609439695047) (lf 122609439695047)) (node (lf 13503584176538449985582) (lf 8560036925811680657422) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6107144219) (lf 7600761199080276983824) (lf 127556637229126) (lf 6107144219)) (node (lf 138001394393259) (lf 8043744299713359953998) (lf 138001394393259) (lf 138001394393259)) (node (lf 134705007206597) (lf 78074452492296) (lf 134705007206597) (lf 134705007206597)) (node (lf 65428660084791) (lf 6272640667264605274138) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1026915284316102788) (lf 9371846792941266337816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105529) (lf 891801246301208588) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675162) (lf 1126008767621152776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105599) (lf 9002758795676143108132) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42333143965709) (lf 3506497) (lf 1126008769634418726) (lf 42333143965709)) (node (lf 846773498580074636) (lf 8043618178033072422952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033081294923) (lf 1044926383820439590) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 9076689873965052117004) (lf 16040911047) (lf 16040911047))) (node (node (lf 679963) (lf 3506545) (lf 1126034058670669866) (lf 679963)) (node (lf 2007221) (lf 9372080992216517935150) (lf 2007221) (lf 2007221)) (node (lf 5436465229) (lf 1157552661676752978) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 8781532962685419290638) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020239958042) (lf 6420223621556246741008) (lf 1126015369120202826) (lf 10478164998020239958042)) (node (lf 4094074909) (lf 9372062999808240975958) (lf 4094074909) (lf 4094074909)) (node (lf 14967038163) (lf 1125984578364981256) (lf 14967038163) (lf 14967038163)) (node (lf 1144050110474928310) (lf 9002776804577094483994) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 127005338427527) (lf 7379472334386467536924) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747322053) (lf 1157518572252381198) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 130851011411976) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 8560172045895129923620) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 13221568645) (lf 3473693) (lf 1126010968523489316) (lf 13221568645)) (node (lf 128104984289447) (lf 6420241643651337650206) (lf 128104984289447) (lf 128104984289447)) (node (lf 118211393167559) (lf 1157516374034399258) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 7748326142271943819276) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863553039) (lf 3342667) (lf 1126034058402234406) (lf 43433863553039)) (node (lf 131404458746023) (lf 9372080988917983051816) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 1157540564364312618) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803241) (lf 1126030758122471436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12282175623) (lf 927848735823216664) (lf 1126015368717549636) (lf 12282175623)) (node (lf 16577454263) (lf 9150666024534118629430) (lf 16577454263) (lf 16577454263)) (node (lf 6107603027) (lf 2105594) (lf 6107603027) (lf 6107603027)) (node (lf 68727597867093) (lf 8781596013080202592270) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1318945) (lf 9371729694952907980816) (lf 135254024044626) (lf 1318945)) (node (lf 4228243487) (lf 765700456466169864) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 8781397851398063046664) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663447738) (lf 8560235090792355086362) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 13356032135) (lf 3260711) (lf 9003083054849314373668) (lf 13356032135)) (node (lf 58827026571307) (lf 7600959365160463040542) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 1107974029354909722) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 7231871351402665394188) (lf 1810593) (lf 1810593))) (node (node (lf 927828394321764486) (lf 3318163) (lf 9002902914162754109482) (lf 927828394321764486)) (node (lf 7583703057) (lf 7600869301964008489006) (lf 7583703057) (lf 7583703057)) (node (lf 61028197556295) (lf 1157552660737228868) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 7305649321597894688782) (lf 16846250187) (lf 16846250187))) (node (node (lf 1253513) (lf 5829855753602429288464) (lf 8560199086184591867974) (lf 1253513)) (node (lf 12416622745) (lf 9150512912042392404040) (lf 12416622745) (lf 12416622745)) (node (lf 12544308438262711230532) (lf 76974940848136) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1117027413064843444) (lf 1126035156303265806) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1315079681447624741) (lf 9371873810140984098832) (lf 16779214964) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 1107974028146950152) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066955) (lf 8560172030501967134728) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711701987074490430) (lf 1126030759061995546) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110512261111941) (lf 3473717) (lf 7305793449980110340134) (lf 110512261111941)) (node (lf 97318390292645) (lf 7600842277067709333544) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 17248321572) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 7305793435686459179020) (lf 16443580645) (lf 16443580645))) (node (node (lf 97316511015053) (lf 3309929) (lf 127554758180906) (lf 97316511015053)) (node (lf 1523894) (lf 9150512897748741242926) (lf 1523894) (lf 1523894)) (node (lf 122609439694991) (lf 945866983227408458) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191861423) (lf 7231889366900686536718) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 50031738740763) (lf 6420178585559972954128) (lf 135253218738246) (lf 50031738740763)) (node (lf 16845889723) (lf 8855419053356566134862) (lf 16845889723) (lf 16845889723)) (node (lf 1761367) (lf 1125977981295116296) (lf 1761367) (lf 1761367)) (node (lf 13798705064518622036022) (lf 8560036932408750424090) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 30239724216359) (lf 6420178592157042720796) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 9395511308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 8781559980984648679432) (lf 6241869901) (lf 6241869901)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1207006484530069517) (lf 3195205) (lf 9002920926362240368678) (lf 1207006484530069517)) (node (lf 25841409253391) (lf 8043681228427855724584) (lf 25841409253391) (lf 25841409253391)) (node (lf 1486246156383649867) (lf 1071947981584711718) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15503777959) (lf 111060070252556) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295474329) (lf 3162487) (lf 8781541999571487998020) (lf 14295474329)) (node (lf 16443154597) (lf 9371864822732938641460) (lf 16443154597) (lf 16443154597)) (node (lf 5436448785) (lf 1157555960211685458) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323012656) (lf 7453376396575170412558) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14832345243) (lf 8043537100045640073232) (lf 9076843030437243453514) (lf 14832345243)) (node (lf 12685107381) (lf 9372081032898448162936) (lf 12685107381) (lf 12685107381)) (node (lf 16577716439) (lf 7305649318299359805448) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955257345633878072) (lf 7748515301152875118618) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1035927981128999046) (lf 7600842270470639566876) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377247941) (lf 909805195020738574) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 9076870015751124008968) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 9076680879959936892964) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1351813) (lf 3440927) (lf 9002956954059747770404) (lf 1351813)) (node (lf 97318121808009) (lf 7379481342685233922078) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 891801247240732698) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587343) (lf 9002704739286475030540) (lf 17114587343) (lf 17114587343))) (node (node (lf 1216014783430656015) (lf 3162451) (lf 7748515309948968140842) (lf 1216014783430656015)) (node (lf 8781505959783715651750) (lf 9297942734051098345516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 17248370730) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 6272586617472006963214) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429708423) (lf 1135014320159031342) (lf 9076843027138708570180) (lf 14429708423)) (node (lf 8120639543) (lf 7896107285733515526202) (lf 8120639543) (lf 8120639543)) (node (lf 7718232147) (lf 1157560360539963508) (lf 7718232147) (lf 7718232147)) (node (lf 13724918087124272185396) (lf 8781695092272004923406) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 270353) (lf 9371765723749927010320) (lf 1126035160866668626) (lf 270353)) (node (lf 12819325103) (lf 1157532865501102088) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 7305676339897124077576) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498824769596) (lf 1126015365898977306) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 40134926016521) (lf 3522857) (lf 1126034058268016676) (lf 40134926016521)) (node (lf 1342130966965370923) (lf 7896134291938117009438) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 57729259970569) (lf 1157516374705487908) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 91268860657676) (lf 2105553) (lf 2105553))) (node (node (lf 1187857) (lf 3473761) (lf 8560199070791429079082) (lf 1187857)) (node (lf 16174686383) (lf 7600878309163263246382) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 141304022990916) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574827) (lf 90169483231246) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14563877001) (lf 6862873421732043227152) (lf 9076707920249398837318) (lf 14563877001)) (node (lf 16711622809) (lf 9150548940839411433544) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206611) (lf 1125976881783472136) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511283) (lf 7305649328194964455450) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 99517145063557) (lf 6198808653873847435288) (lf 1126035163148370036) (lf 99517145063557)) (node (lf 1564833) (lf 725164211797442572) (lf 1564833) (lf 1564833)) (node (lf 122610245001371) (lf 1126007668109508616) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310388927) (lf 6272640672762163413028) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 6198790635083801870468) (lf 3506487) (lf 8781532975879558823974) (lf 6198790635083801870468)) (node (lf 103915460059277) (lf 9371729708147047514152) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035209) (lf 882796797234806822) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 107761535320076) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 3285391) (lf 1126027461600804906) (lf 114910844559503)) (node (lf 12416622757) (lf 9150548926545760272430) (lf 12416622757) (lf 12416622757)) (node (lf 131406606491791) (lf 1157552661139882058) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773452463) (lf 93468018163726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073901723) (lf 7526983229984559317008) (lf 9076897071433748742214) (lf 120409073901723)) (node (lf 16845856939) (lf 9372026966613175435342) (lf 16845856939) (lf 16845856939)) (node (lf 12617996333166656897094) (lf 7231817306008113594376) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136905775308983) (lf 9076545766473557393434) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 161631833489447) (lf 8043492070646436053020) (lf 161631833489447) (lf 161631833489447)) (node (lf 1728707) (lf 1071945231396356108) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 8560235080896750436360) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 93469494558756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 95118293082253) (lf 3342661) (lf 8781596026274342125606) (lf 95118293082253)) (node (lf 61026049777679) (lf 9371864816135868874792) (lf 61026049777679) (lf 61026049777679)) (node (lf 129207314784459) (lf 1107976778603741222) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 8781596011980690964492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12147990661) (lf 3408249) (lf 7748542345840383574084) (lf 12147990661)) (node (lf 1396180759832092710) (lf 8043618185729653817398) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 14027448525) (lf 1157560358258262098) (lf 14027448525) (lf 14027448525)) (node (lf 132507192074417) (lf 9002902898769591320590) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8117414157133615939724) (lf 6715389541134645952528) (lf 16778870858) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 16778535041) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 90169080578056) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238745) (lf 9002893898167406329882) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 22542605918217) (lf 8043618171436002656284) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 945844441963970574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 5682236762817187397644) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 8560181053094384680996) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1122439) (lf 3195173) (lf 8781695104366632828964) (lf 1122439)) (node (lf 128104984289417) (lf 9150368773764572102686) (lf 128104984289417) (lf 128104984289417)) (node (lf 7896134315035445444742) (lf 1157540563290570778) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827037) (lf 7305649320498383061004) (lf 1827037) (lf 1827037))) (node (node (lf 113809185431687) (lf 3342675) (lf 9002893906963499352106) (lf 113809185431687)) (node (lf 8781505959233624260750) (lf 8855355984270085161004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 936861435992506508) (lf 1157560355573907498) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150666052578913616040) (lf 8559982882616152113166) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117658348617862) (lf 1135017070347386952) (lf 135253084520516) (lf 117658348617862)) (node (lf 3825541145) (lf 8855419042361449857082) (lf 3825541145) (lf 3825541145)) (node (lf 117661972979906) (lf 5682227753418909384712) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905641074869) (lf 130851414065166) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319057) (lf 7896107262643771342864) (lf 16779116648) (lf 1319057)) (node (lf 12819292319) (lf 945844441561317384) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 93467615510536) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 9076843004048964386842) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1188989886728962057) (lf 3309867) (lf 7453250308979743342630) (lf 1188989886728962057)) (node (lf 1053944579064430763) (lf 9371927861033094037534) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128106595147973) (lf 1157532867380150308) (lf 128106595147973) (lf 128106595147973)) (node (lf 23757471850) (lf 7305676342096147333132) (lf 23757471850) (lf 23757471850))) (node (node (lf 26939175854089) (lf 3162467) (lf 9076707904856236048426) (lf 26939175854089)) (node (lf 11879653521) (lf 8043618181331607306286) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 1157552660871446598) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 7231871352502177021966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080612379) (lf 6198808649475800924176) (lf 8781596043866528170054) (lf 2080612379)) (node (lf 12685107371) (lf 9372026963314640552008) (lf 12685107371) (lf 12685107371)) (node (lf 16443416787) (lf 7305550239107557474312) (lf 16443416787) (lf 16443416787)) (node (lf 69827109511223) (lf 8781388854094412939290) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125906229502117) (lf 6715398552731947221016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548449) (lf 765700456734605324) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 108860778528776) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 7748380198661611896868) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7379454317793767399558) (lf 3375425) (lf 7453376409769309945894) (lf 7379454317793767399558)) (node (lf 846773498580123812) (lf 8855256902879259574312) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560262138234951729288) (lf 909818394999078950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 7453376395475658784780) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674566190327676371080) (lf 3408241) (lf 16778608682) (lf 7674566190327676371080)) (node (lf 1548469) (lf 9298140893534214635566) (lf 1548469) (lf 1548469)) (node (lf 8781650092566125297806) (lf 1157559258209747018) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 7453367389375915655182) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119859250954395) (lf 9150296708473952649232) (lf 115462277578826) (lf 119859250954395)) (node (lf 4094124085) (lf 9372026969911710318676) (lf 4094124085) (lf 4094124085)) (node (lf 14564384979) (lf 84671522357256) (lf 14564384979) (lf 14564384979)) (node (lf 1144050661371723990) (lf 7748398207562563272730) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 127005338443943) (lf 7379454319987958022172) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459212463857270853) (lf 738678859104550926) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369885) (lf 1126015364691017736) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1125993376337182756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 774704907479523460) (lf 3260743) (lf 9076843010646034153510) (lf 774704907479523460)) (node (lf 97318524477583) (lf 9150512894450206359592) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053955576194228418) (lf 141304022745126) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1621361844068098088) (lf 127552744914956) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 98966516727940) (lf 3219847) (lf 9002920942854914785348) (lf 98966516727940)) (node (lf 12416639143) (lf 9371846809433940754486) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 1157555961688080488) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 8560199055398266290190) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10551960982613844549658) (lf 7895981161854204739600) (lf 1126035160329797706) (lf 10551960982613844549658)) (node (lf 16980091037) (lf 725157614459142152) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 1125990075923202056) (lf 5973385289) (lf 5973385289)) (node (lf 9445854496202495295672) (lf 8560181047596826542106) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57728185999369) (lf 9371864809538799108124) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 17248141326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054863) (lf 8559928838321111941132) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 9076689887159191650340) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p39564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc3e887d5105621ec44684731972323e20681d90a9e0bc409247d38fa6323a5e0c26f046d2ca6613878b0cca342c3c586a90f921f1c924926b0cba1e3c19d87cd0f9633ec65586e104d22ca45e0883b107a1f443e9882b10f6230c0ec81d5237e49dc33c8b6b0e8a49ba93bd26b0f161aa43e487c70f1e0cec92487cd19561b841348b29178220ec3e8887b1056076441e87d31186102c3a3926fa4de18fa8dfc7410cf6102a5e0d26d046d2ca63c586a90f921f1c3c78357077207341e587cd19561b8414a82690f1a190432e926b249218b431285c519f6199c32487cb16522f043b58c9d241e1cac61d91bf05a249d60ea9273835649c690c8828978307343e586370c660f2c1e380252442001c22c8c83002610b48df822314e52ca631b86330c5a0f341e08177242632743b58b29003249c429e846107f92ca65e08c8b0f9618dc319862d08b21274641842d09122ca2938c00f0a7a32ce097810099571e2c35487c90f8e1e3c1ab8c97249218943c586670c6e136c25386a90f921f1c3c6859f0cba49ac31685c519f6192465587d3111632cc937d24924db1a9c66d4cb388e6336a655c87d11861024206842d086a153c28f8cab196614ec6584cab8d4e14f46554cb3969e2eb49238cb2a493039c93648418f9a1f2c92447d78fae2102936c78b0d521f243e3878d0b7633aa935c78b0cce330a934c6a724cf11cc9028236a4cb47a4204526383b249863eb8832a4bf20cc206925d8fae220a92dc8ff0fd9496631b86250b76136c92bc56b005a049292ac00d038d494e3e687cb0d2a1a5c21381f308120754928c881115e20c265ac427085a10d465a8bb1001e0fea927c00f000d493600b8006a4970f5c2168435196a491c5d84b0f8f9a1f2c33c867b161d4916922840ca49319e433d8b62a48f003c609524590f623fc44c520da41a18fa8ddc8f311151e2e3e487c70f161e348dd9244904f1f5c413524599d6490e0738c26a4830f5400a849307fd48fe0d6923da43220e28ebc6a523ad48ee29383e4a47303f40035237803e001a91ac8af113948ce0348bd49137235c44d5231887e1a52917c271046548b631f922b905623fc460522983f206aa913c27703b146ee3c587c90f8e16ec3c783572375489668984af1991488e2168408a4430054003521f802e041a90ec6410f9a1f2c31b86330cc2116c34f521b8a761ca290cc8fd1039485e9008470a42b2b7444552138f961f2429f8728a37746ec6835211819a007405851f18cbe344a8ddd1f10676167c8dd51fd8e922b928f0c30b0ec546f63a08b58a37746ec46187d3107a471c64b51bba37647843358c97238e20fc3ea888d19b646f466151e18c8247f49078d0b23764782907c7cb0f920b9439551fda3fa325a906c8c72417480c23951fd99b6471c41f87d5111a46ec23984af1986198462791fd03f233ea904c8c3169d47c619d859f1a0e336c8dd91f1192d481e8f283e0a3e3471c8f89205907e480e457888ca3e30f5c8f88472987f30fc0fc8caea403223431f87d5118d47fe13891dd238d47f68dd81cd07720f2c14b87cd0f8e0f1c1118c9704e2471c5298a57107e1af43ea8cdb111a11ca8fdc27123f3473c8e351f78f9e21b41f14a858f9a1f2c3e38a8d150a1afc52a478b8f921f1c35786b10f161e4466d862d0c4a17142cf86a10c96191c64b8d0704e247c4239888923eb1f4441591f395620b3a8f8c4a7096612bc5ff8cc3005215ac21251ef8052001a8f6c4af08e647ae20691e9a3a222228f3c47107ca479644391e391fa21b28ecc7cb0f8e15a43af51c3805a15ac28f812301e6001a558c2f103b11e2e35886af0f161a8419d86470f8e1f2c558876123b2325c68391c3107a1f4c4618d0b0d4247865a78d08a3bf0b8c0e551dd90761f4441581d4a3b7009400351d98c8647163e587c905ce1caa616c0090c96304e00e8006969f1c0431f4acba39a08da558c6430f921f2c163872b05e20cec350864b15622b2c616830b1826148c678854f238a327c64d8c870e022d3c31f840d23a723048e8c8ff10f547161388d06991f20f411a4c139852323c1388c12985b0cec17886430f921f2c163872b15622b2c3508c2d061633c46478c31183e304c3828cdf8c7e2b7c11b4cd391e620f2647ccd30b42323a614cc2919ba16846774c2d87720b1c178833b039a0f2c14b86370c4a13645578b4f19362d468e78236969f0bc419d91d30676321c18591c3199220f438087d315a3230c31f4aaf8f961f245578acf0e222b42565c6a1193a47446884ab18c861f243e5872b039a0ee41e582970c6e189461684d9169e2ac45658cc719be12bc6884b4f8c4a18dc26c8d070f9a1f1c1388c87191612bc5a886bf169d30b632187c90f961cac61686a1061633c48e24c2d839a0ee41e58297185a30a46098271156133c6325856b0a45334e6788cd2a38b323c68487031a0e18fc46187d3107a4712558c7cb0f922ac2678cc8b19ba337c8e1870323a9323e6788cf719de323c38091d7a386475631f8adf907a2b7647988c295632b7456f87111561474e2578c8b23a309c48e191cf83b2473641d91cb91fe20aa8e4c7cd0f8e0a1c36e51c5a38a471e13886a5046d47160738c8ea38709c411b51c184e207628dfcc9303f230ea8dec4af08e546ee3528c96a3730f2c1e381db0445) (ReplayFast.packedGroup 6 0x2c543df87070dda193c39588f915320aa41b586f311be1f64480879b0bbe03ec4f948f98dda193c3e587c90f9a0f7c34a872b0cc61a7c38384130f8e0f2c1e383c125a606c401882672626018c3e387cd16221f2c58983df15fe19d42c284f10f7e0c8c3b788f90fb62c040ca87f313e601dc4cb82af01952c063e387cd16221f2c58983df15fe19d42c287c9162a1efc98b44138f921f1c58a87cb16262c2438784130ddb1f1c3e68b1107be2bfc3e58b130cea33ea245c3db19610f7e3e387cb16261f2458a891b0c6e18cc376803107be122c584870f1a12224498d8462912319543e8c01907fd122e3e387cd16220f7c58084ed0f922c542ed86ed00621f2c58987bf0c6e18cc97d83d90fa2118433992fd265a265c15786f311be1f64448848b00ce27cc07d854b15d21c44684532d8f8e1f3458886ed006218dc1e683cb01c6027404f8abd160e1b843608d06a5fb4bec1f692fc8fa34bec1f687d0a5f71f1c1ef8b010dda00c431b8633079a0f2c22d802d25f603945ea899700ce4bf407c89f2a5f7004437680310c6618dc22d87d1805a4bf21efc6ed00621f1c48d86370c6618b41ef83e7258212943e7c0110e6700b400343df8f921f1c58a87cb16262c2438787cd16220f7c531867719f6104e68483e98c9e104a1efc6ed00621f2c3e486370c660f2c1e392fb1a120f7c339846304560f9c1f482ef0e650f7e97d8d090c6e18b467d868d08260f9c1ef84a488271f2c3e4872887bf07cc24286ed0062109c319852507ce4b0465883df10da21bc3e787d110521f9420987c712364cae008800688271bb421387c7005200bc209803d17fe31b4583808f03a14bee37680310f8e1f2c58987c9162a246c31b86330c5a0f341e583c70e1e1c445848ae907ce4b0407d84a50022001c014802f01c64b4c03f4417882e001a376cba70f8e1f3458887cb16261bb433b8a63009e011497d532981964c9e3f9931f8fb64c76400812aa637193c3944b7180c601e44cb819726351bb63e387cb16261f3458887c9162a1efc5d38cfb0896115498e86ed11c21f6c47c931f16e22c2438785810edd2dc63e387cb16262e9c98f8cfb089611546588cc3084e14945b8857b264b102c991c3e32643478c43c531f86420c8c531805513852dc65d38cfb089611543e387cd16224c7437688e10fb623e44008b710f962c4c3e48b150f7e1dbc3888ae902564c4a376c7c70f9a2c443df86370c5a189437986ed09da13a427a86b516022c1c4cb84a5019a138298ec2ad055e298c0298996a63713d40655319855e13d4379531786da177c3b7879b11ee4c564818900a3ab475411a531381ea270a988c637079a0f2c988521da43a1a5a988c07901c94c3698683e4a61f1f3c40e81aca61b21dc41381aca61749c40eb5309904a4c1e4578874900f1f844035305808a013c00353038a961ca2980c63f10da4bfe47e88be8dc7325c5ea8249189d1b8637186470dc14bf63e392fb9236001a97cc359059d4bde64b8d0704e231b297acccb095e3452979c657241d4bc61858760a5df199436d52ed8f921f1c354878ea5d70d640ac52e98cce4b42973c18302b54b960048006a5c7006c00352e18c6e18cc00a800908c54b7e0ea92dd807a20a43f1c8fd0fc54b6e3e487c70f1a16fc054525d9066497420552d987960ee4017802905294b5e2b592d0a5ab0d5c3c752d3857206c411052d187a61092960c4ff258121164228168a55308a411382b925514abe31287c7255d4b3e1dc862503194b3630e87ab120e22c2965c19b06e60e541e752c98ca60722963c2b104c54b061f3845aa5670f4427c860b25824acc31d84750b260ffa37fc7cd0a0a1bfa962c1dd04412f165e18bc5079d4b0e3e686fea58317842f183fea57f11d426d52bd90c20eba56fc63f15be08ca959c4f9256618ea95dd2bb011e023450b52bb945e022c56052b9844208ac33181f0a56f0f441fe52b5836208aa959c43d09b54ac61e98413000d4abe26d84e10d561b72956c7e11179211630e880b120622ca2f8c903108901f60cd85f100fa05da45cc7df11721872955c62109b54aa632b81ca920f242448352a7845200bc23052a58b321df25ddc65107f92ee61a78301059d1a4e349877e909b2eec5dc83ce901b05a416a880d11f62132951c6b10c994a86331864ca53f196424d529d8bde1e9294dcc5318aa0f3a94cc2e9040e0722946c6a9251949de1e89276a52f1bdc36f529585c603fa949c46f240b481411a47ed8fda23fc444522b8c7e48ac0ea529181321fbc43e528fa3962222946c6670c9949ee1b6927aa5171ab4944c6650c994a1e04c9285905a1fbe47987eea5070f543598482a5031ec43328766a4ff1ac41ab8244a4fb1aa4326501f8cce198480f47af8f821eba93dc7c30bbe0ebc0b488611206202a93cc7c50de20ebc47188e510c949de29e8520a4df095403f526d85c60b9c71448a79212229a449c909112549ae3328764a49309c413b8be6965318dc316801f000e003c00484a48fab0f2c1e0801b002a099a3c5c637079a0f2c03c80e0815307343e687c90f8e0f2c1dc878b0d521e343c7859f06760d5c59486db0dba129c1348295015602a426a84d10faa49b464b51bfa4a21022647c8af11011f563ea8c8b190e11cc44487d1105621ec6474cab8a9e04923eac2371076)) (q (ReplayFast.packedGroup 6 0x65498e4ae7832a4ca2451cb5f01f62bd23efc7df114521163e387cd0c6e0f2c1e680e3136218cc31284eb09e613bc5ab8b3f11c2136c249845a8187018c3e487c70f9a2db43e58b6b0f7e18dc1e683cb15fe042400f810f022200945738a4101fa1d8c5b280e3140a064418b838b0af618043a089b10bbe0db493d884501862ec257fc0110f9a1f1c577c92b000d21663e487c70f9a2db43e58b6b0e1e1c445af80f515e91f863f08858921309cc63848539212214a573c7c90f8e1f345b687cb16d603bc0768b5f0e1e1f1c3e587cd16d6043c08880fd0ec62d943a08d16900b22ec4024aad8f9a1f1c33482910db92a3e2ef861c93ff32fc66b84af19fd26d6188876087bf26d41ef8ca7086a32ba4d9c695008a1a5a21cc7cd0f8e10e433a89b288731f343e38439167d27f61e583c72569278e40088fb1169272e292810091bb1f743fa481391ba1bb6484881282d304b4376816891e323fc4784043808619148e249c78f961f1c4e3469f85ce027618382ca80871a7c04e800b0086001a4e3c5710ebd26f609781228d3f0f4434f49b587be10dc4e343e9998633ac2aa8d0a813b27fc04e86370c66118c3e687cb0f8e0fa467d8b6b167e26ce33d8a888917195c0e4409d87960f1c3e587c9013a08aa1f4c6370c66118c3e587c719f632c45d3843708722d02021c7c70c6e18cc1e583c7000a1a7c00f83e908c6010c017822919f632c45d38c6d03f610dc53a4043800a1a7c00f83e9008603b41e583c7091600ac114448b8c6e18cc23187c7160226f44e58cfb087319dc53a40ed8f961f2407780ed0e590fa65778043803e0fa4002869f0f961f24021809d85de195c39540438002238402180810871010e3e487c70f962dbc3e68b6d0c6e18cc1e683cb0086038c5478029013a027c33b845b15ce1b845ad84130d8233fa21cc7c90f8e18dc1e683cb0782039413389b524662ab21f4c0050d3e000438388e10f961f1c31b8633079a0f2c1e384390202041c01582ef003e088401680250222043c22d80e301fa0fa44f18b4109162d8221cc0050d3e000421c80ff003e00ac00087cb0f9218dc1e683cb005a0094088810f01c603f44d9864f0e5526ce319863708b61c1c3e587c7078e4aa44f18b41151a26cc01b83de93c718cc31b845b0f9a1f1c18b89e307be272c54480371361278e3e687c70f7e2cfc53a89fd167619dc2bd93168873001434f870705de1c9c07a801f005610e24e5c67507be32bc4e3c42f197d26f63e687cb0c6618dc22d84130f8e2d044e58a8d00720f7a21cc7cd0f9618dc31983cb078e088421c921d08c510e61e383cb04421f343e587c708262c0421c8b4113962a3433c8afe88730f1c1e5822116021f343e584130f8e1efc4de8a7513fa271c1908677087126f61e383cb04421f1c3df85850cea31346348ba303ee278c4de8323262d2c063e687cb08261f1c5b589c915122cfc33d8aff80722e8a577c64f0f961f241f480fb0e5522463e687cb0c6e18cc1e583c70442116c33186948d3f152c44840438c6e0f341e583c700861a7c1104ae98056001a55ec7390c7d2a9622a83fa95330f9453bd309035527fe32791c492431f343e58663042a1a5a470c8e113fe1f1c490800691c3007c0158ba711c2313c3e383cb078e29da4d3c9ff0f8e2484003801f13fe23843e383cb1532269c490800717aa313c1e38ba701722ffc0138a77844231b40fb8a7695331f1c1e589ff124218dc1e680e5182603824ffc9ff00162e9a3fcc7e10ff127fe0088031078e0f2c47087c7153229dc11080010c6e18b41e683c104ce039455289a70dc62f5403280b913fe2ffc0bb8285047a054c0564a99806223843e38637079a0f2c1e0801104ce039455289a7189e2f540d1806515de03dc4ff4a63878e08ac111802125c927ce8e9863e9387009c0f6480d832620324cbc6ad2391246e31b863307960f1c02292a6920300bc11448f986b602a2470c7c711c20b8c57748e38ca61f343e5866304161a5a470c7cb0f8e2d0c3e48b450e224bcc68448df8d6222163e487c725a920de3c78d04901718fc90a846e8f37009c00346f387c24c240d446ed9016240c3ff46eb8fba238a34fc02701c510e62c4931688271a7c320869c87bf2e6c5cb842d1745080e1e583c7044608a40068c1281fb1f1c3e68b1107be2bfc27887cb162619d407e8a990f7e0aa437988e10fb620043cd89c3064606542c2812881fb1f1c3cd89c308261f3458887cb16260f7c57f86750f922c5448d8637079a0f2c1e383c10dda1c44574820319f61bac13380fd01f610e40038081006200e40718a63004e4b4a375c7cd0f9606fc0d8869e88731f1c3e68b11174e1f2c58983df15fe19d467d879b13860c8c2c284f10f7e0f2c1dc84390de61bac15282ad055e1ad455e8a63132e0854066829c8873065498f88e084071f1c3e58b130f36270c191819507be2bfc2c287cd1622237c1018079132e0abc9938b708407237c3e387cb16261f2458a86ed0e222ba43cd89c306461f3458883df15fe19d42c284f10c6e18b41e583c1094a099c1ec81a1036210e45318885055a080c3f088368ddb1bb468448df8f8e1e6c4e183df15fe00c401a9311132d1e6e37684130f8e1f2c58987c9162a342438880f515d11bb620987c70f9a2c443e58b1307be2bfc33a84f10f92) (q (ReplayFast.packedGroup 6 0x2d9601281830169234e47f88d296c3497c0ec4b5f8cea2a0a5a2c64916892d6e91681d896af232431f48c1918218fa5a2c2cd004a060c00380f702b12d0e2a7840c950f2da4543867b16792cfe32486370c66116492384609663091c5804b2783060582592c013038d2c56242921695eb2bd46834b11801248da584c6490c8200541fd4b018d4e4a4a4c5c6bd1316023450e4aff885a0f8257ac4af1985268e10481c68d871b0c360804292af261c4d1809112ad2bbe171921e95c718fc8e984089577191c31b86251512199c26d4aab95822a9659886bf16592a3e95d899c95131f343e383cb07721b8436d866905290186030800100bd04b60c9831f0259290601a82a700ca2b9a390c7210c9928fe15d80e0945b1a8c362846f24062362502c60d0f79280e55d91fd15ad27f609c810488bf0c0c16783990239117622e863108bd27e61bf87a293c713dc95f49d989fe178c31d49c98f8a1bc24dac50701c126c615286ee8f330db43cc49a7801e1944552492b8c3e188c25049058b1a184427c863a91ef009405648e7802e4b22451c1930f862a3a450c3d70a7e1482430c3230b1218744f1812890b349740eb484b850a0912422c2e30139077621f81dc902319ac8ec480d860e0492400c01102091ffe24980808fef023c60147dd91ce1f6e45d87f68257065409547d980320ff23b7c00b000d1db607880068c37193c32f864c8c030064003452f8ad6047a212c3d3001e11041fd43ad8caa1f6a1d5c905117620421d4c3d30c6e18cc212841f05ab198423140ed81da280c4fc814f13b103b60768a2d02862c920a4c2e7059903b60a48141147d030e32a864c8177199c36d4055839e31a2021c7c70f9a010c005892b000e007c021c3a90186010c05d8bd88087010c061862d0f921f2c31b80550e5a152c25240558f8e1f3402a8a0505aa24ac39987cd0f8e030c3168055140a03ec5af87dd05aa1f2c5b580ed13920c8c2c48043075224ac3df86370c6612941ec86550a5e0ff445084610fb219cc47b876e85ab1f2c3e480f701f21cb205dc0430f8e1f3431b83cb079a030c07289b1075218b45d680b9180a02ec00c84a481771f1c3e6892b23b5010e06183cd0f8e1f3402183a917b218dc1e580e513622eb405c8c0505aa02ea1d4c7c70f9a015450287c916da1f2c5b5870f0e22228a16ac0c307821f1c3e6892b0796099c060c01723b502ee47080c30f9a1f1c9198aaa80ab1f1c3e680c307820f2c02a8267155618dc05d892b079a2f5403289b11652039205dc05501861f343e383cb078223841338aab00d62f5202ac1a100aa1f6442587c90f8e1f345b6836d0f962dac05d82e315e902f62b691e081771c4418e82d480ab1f1c3e681930f962dac3ff805513921624191812880ab030c3e387cd0c6e0f341e58055136204bc07240558f8e1f2c3e68b6b07562d942bd88b3102a1f245b685df0326030c3df805507520c5c07e810b025e2904300861d0302030405e8b7a80ab23dc3e387cd00aa2bd43e58b6b07562d942bd80bb10c21f245b6836d03261efc1d788590eda1d0407e810b14820e141638b2681771f343e383ad05560a9c5448aab0f8e1f2c3e68b6b0f7e216409780bb0edd0eae3e387cd00aa2bd447b88610f922db41b6819301861f2c5b587bf0c6e0f341e5810d0226290407e831707160ebc42c812f01ea03945af89b10b020aac153876f15122aac05dc67313f9015643088150ffe1f243e387cd16da0db40c980c30f962dac3df8637079a0f2c18e88011392203430d857b16ca04340898a4101fa0e2c1d78181011203844d880bb00a902fe088800681771f343e383ab017606040868a4080ab1f1c3e687cb16d620342c28b3f0af62d9430d87ff1002272418e8861102a1f245b6836d0326030c3df810d0226290407e838b075e060415580bf151201545bd480d8f8e1f2c3e68b6b063a1f245b687110f7e23dc3b787ff1002272440686730f8e1f2c3e68b6b05a2058c061892b0c6e0f341e583c7025e03944d88067134e211421c8229045600ac92648458c6e18cc231801907ce041a406c6730f8e1f2c3e68b6b063a1f245b6871106da177c06183cb078e203409781a116f608ac0fe8a8890030c740c985890251030e3e387cd0022030c57747f58f961f1c33689b482d306540b447dd8f921f1c3e68b6d0bbe175c50280fb16bd1f6e3e587c92435176e47d8800814b18dc1e683cb014a038a25ac863075d077632886948187030c0128637079a0f2c00f80e28187007c06140c58f9a1f1c31b92af0dc1030e06287c70f9a26c406189c90c6e0f2c1e3802d0bb62cfc01a84f3004a1f6c3ee822907be07740f192af09691f763e687cb0f8e0f2c1e3865d0d2a190c32992c50db91f6e5c18b9b0f9a1f1c31b862509c22eac25b8b568bb700943e680c5005a18cc31b845b12361a1c000862507960f1c1dc8845096a136c957849303ba0a540418255044112d606287c70f9a26c43e58b6b018627242c4819500c61f245b687bf16ae1f6c57186e1011e0a8c6018bed018e12d425787f517ea1f7424988b711c2176c30e47db8f9a1f1c1e583b903ba0a5414e86ad0db503163e387cd1362000406189c9032a018c54480330556007c5808aff0fb61fcc06580c509d602245ab92b110892bfe01987c70f961f345b583230b12) (ReplayFast.packedGroup 6 0xb2c5c18b3314be472402a4b33992609bc6344b2b881a2be68e8883a855b18cc312857303be022432386370c5a0f2c1dc8a6d055a138414e824506aa171c9418d1509d20fa444644e9896612dc65c42ad855a197427483fd15f22c5e17182cc95f319041e583c704720b1c0e581c5001a08a2536c647110913a632e8647055a077c04486490c821f343e386370c5a18941e583c70482091493f86e104aa0d5426d85c70902129400d84e9058e48dc11481c889d30ab41fec2e305950ab631986250ae6077c04486470c5a0f2c1e383b916be09a414e865d0db2088c156824306ae0d542e3928307fa0bc45ec92c903be29b44208cbf18d213a466b4a6d8c4a18b42e3925d16650ff61e681df01124b3c312865d0c6615cc3248641024204945ec82cb0002007c07a83fd07be0fa43e587c715f24aa459d44e989622d82156c3cb03be02241dc8b5f053a197436c86b504d218cc31285730c92191c316824704724bb416782f117b20b3416892bf0b8611fc3c582ad25920f2c1e38223108231a4626836383b220ac47f881f03590ab61e583c704461f2c15684e90aaa317465f8363188513a61e583c704461f2c6738c6518920d8e21c81f918090ab63e687cb0f921f1c5958b3b166a2ce459b8a6d162e267c274867706420ab41c38363032e49e295fd283257d4b560af8161022a03dc00352bf87960f1c11192bf2592210468252bf83be4afc964cccb258b155467c52bf9656476666584b119c52d7e323824524fe4762540c01f246e012c08f48418f962a044208b5ea56b043c07f4ac594662b1404589a0a56312c466e51c98f9610e439f8749239101563e587c7255210e402a8a74a5531cfc3a48b36a54f2a0459b867714d94a4e0d6881d8c7e4bfc40e527b8016118a5a2c6670c8e18b431283cb0772171c1aa8245168a0a72586c355048a2c9c14e4b0b86aa2c9a52ec7cd0f962c34585867714b949766198cf90b42338a0efc1df2497191c919c7c90f8e4b54687521f86aa2bea90ec40d0d8a23cc43e521b8c9219043ea83faa3c31f2c3e391e095571f343e38aaaa42b46fc0ec51fd957221f2479c8f311a92d1e2d08b46a3b30d548e9ccf901ce30ca68bc025247132ee8e5886e98474c041f2487b91fe21ec2064c198cf62d4a607c0f50241301639e8a7296cf32ec0738c1896b331940738c0e967f1f343e58c04835f07e40d74afd804a2bf255cc8f311aa1b1a53ecb59159e1afc5a9488d8f9a1f1c55c8ac8907b15b43b141df992e1f1c32387c91a1e1e3c0ef866d06b202a45f186650cbe19b4335883d0f8e191c3e4878f06b202a4607866d111920f63e386470f921e3c1ac80a918e23174634878d0b3e0cec32487cd0f9618dc31285bb09b231841018b3f095e10e453e926883bf343c41e81df17fd230e3e587c700862d9c33a8b3a91172c0c39f8b4a83bf19bc3198625111615cc01386630f962cfc4618c231a2e07940ef843914be1d248e951c990822a0a68bc30718612a063e68a809863192400383cb078e0b2c0f481b71a2d308e3e386470f921e3c1ac8663154b339c0738c2291871f1c32387c90f1e0d64618888b01ce33da445c7c70c8e1f243c7866f0cd2198c3c6859f067618dc31285bb09b22cfc44588c30d4a2a9413481e503be27fc21c8a5f0e8a337a5a7c6a519bd27fe66b89ff24d12a963248027000e0f2c1e380b1060e0b2c0f481b7008e4ae2461c6691a0d222e31b86250f8e191c3e4878d0b7613642cf878f06761f346708d03244a344c664924b154a49a241ec7c70c8e1f24687878f07960ee48ec883d052e2d3c46183590152303c63d888d0f8e191c3e4878f06b202a43308c690d4a1e342cf86490c821f2c2dd8c61040647f425391c908e60b1c445872b11e6482463951fd8c9200a400386610c6e18cc058856b0a3e107c02483ed08c547263e386470f921e342cf878f06761f343e584a70822106c9348a5f08721afc3a491c89187191c3e387c90f1e1e342cf883d169e0cec1ac80a9181e31748fe88c318c147f625792f724d12d3e5a08c70907b1f1c32387c90f1a1e3c1ac80a9181e31ec41e88c38b7622360738c64907b19743e386470f921e3c1ac80a918d2199c3c6859f0676192432087cb18c21a9c59f8203087220f45a78c730e560b1c31f874514bd20f635387cd0f8e231c46188af11e6223441e8473046e129c13486e0a3b31f1c32387c91a1e1e3c5f18b4186b202a2543c7cd0f961f245434a8d991e1032540ca8110822cd221cc7cb0f8e010c21c8a8d0cf22d028e9c73f1506210459b51c98e7e2d8a68bc00b257129463e687cb14a132be33b8679158930165708a530cf62b0a587c5bd0a452bf60c1812481d7060c012800702b203ac08f4a5195ae294433b8ad495f70c2c1674a61860e0b3a462c8c50c7d297e3e687cb14be2c3c57d867715f9297e3e687cb14be298433a8a5a97b3199c32e8bb18c9218dc319845908c22e5e0079236970719a432e864907960f1c1118229036e48da5bdd22d03ad2dc6006923696df1924078c007059603c408e4b6d86760b3a5b5cb6517fd29f635f8a7d16a619ec5964a7f94fa29fc33a8a6a951b1f2c3e384391519280e3e587c714052b063e687cb159e2b3433a8ac095732d3435f8b489407280c5b5873f0e7a2ae25b5c7c70f96280c07e874115b5)))) (q (q (ReplayFast.packedGroup 6 0x34523ead2c1003e20ca02fca6d18fe0f340ef80890c8e09141aa92cf00aa017c33382410c9209dc67f87d5005a15ac1d4c11f000e107c28f804d07da0ea23eac1df04ee199c04486490f96104420e8b370872001c39e88f90faa07ec0fc8bab001a3142501c0550c8e25ce3e487c70b761e3202fc05f18d923d646b88f480bf33ec1e681df0112191c1228355259e01543e687c70e6a19c437082410c921f2c31b86250796017c2a7851f0a46278c5ec843924361cf4419801f01c60f7c5624833800e03cc08f482b8e92297a3eaca0d011625ca02fc1df01121cd433886490c821f2c3e4882b17b220cc1788113058e046c395800711f2017c3ea83df158a1dac6638bad03f6216247cc3cd0c6e0f2c03980e0906710e40ef80890f960f3431b83cb14be073c39f8a0d011625cc071801f16dd20ae5ec884080ab20ac02a866f0cc22cd2415c1df00aa19bc3338a7b121223e404483b907960a7433586610c92191c56a882b149e20cc68188c9096633842418a51140520ce02a86610cde19ac0ef808907720f2c333829d11f229ec4848ad5105620cc527c7cb0f8e31a463d88c9160620da501c82b15aa077c02a866f0cce29ec484808907720f2c14e866b0cc2192432386370c5a31fc4198d03055a106446484b319c211fc00392e107d61292464c7cd0f96293c5678677159920ce4158ad503be0154337866714f6242447c854f01120ee41e5829d0f961f1c50182f1244e20cc42e88c914ae2c0c0218ae50d722af2581c7cd0f961cf435e8ae094af1f2c3e38ad30e7a2b3a41bc04315ca19dc52b482b95aa077c02a866f0cce29ec48488f90a9e02241dc83cb053a19ac33086470f921f1c20882ad18d2340c6498a030d4a0bc40ec882b11fe20ec5e0833b106d2b560ef80550cde199c53d890901120ee41e5829d0cc2192431b863319fe0ab420c8007003249ea53dc1df0112015433783b90796199c14e86610c92191c1e3824115aa2d04581864703be022402a866f07720f2c333829d048a1984316862514da0d542e3928318fe09dc53d84b319c52c0e32381df0112015433783b90796199c14e82410cc219241e38411083a2c0c11181b3000d2c0e0ef808900aa19bc1dc83cb0cce0a743308b41168a09dc1568b02968b49fc63f48f980aa19bc1e586610c920f1c59988f894a3170405448f983be0154337866711f2242404483b907960a745288415055a2b6e330866f113b31a432387c90f8e2272528c1df011219bc1dc83cb0cce0a7433086470f921f1c5288c69113b227468248f983be022402a866f07720f2c333829d0cc2192432383c7048223e456ac223045206cc56448f991f2129c32381df0112015433783b90796199c14e86610c922b5420a8b410d8612cc1568cd7090601543378a6d16892b5647c81df0112015433783b90796199c14e87cd0f8e2d043618ad50d7a2b6a5a0c0550cce29b468a48f980aa19bc1e586610c920f1c47c8b33844608a40068ac98046001a47cc64703be022402a866f07720f2c333829d048a198459b8b41082a2ccc5648c6911f23412564caab0f9a1f2c5648438966719bc33386610c9231c467f8b3314fd2d063e687cb14f22d245a5888d0cee33fa59bc6610822106c4208b0394da341202ac0550cda0fa40ef80550cd2189404486330cda15cc1e583b924960a6c58181e303c230c2581c6470c92189431b81df011219a42708b0309d211fc3318b410c6621042308b37169b00840034b038cda19a433187cd0f961f1c5a48b4d169622346898cff0e7e19dc58181e114f12b2653f8ac915812d0665f84b719fd28de51b808b135129763e687cb16922d2c52e8a789117222c5a64b3f809608aa59bc6370c660fac22c495b811e02444ad4ad9911a3452156c7cb05592b2e04483b907960a74312863709c21f343e58c7118d22cec555843914fe2b2635f8c1894ff1f343e58a7e951317043c64a5599964b1468d475d966e31ea02ac1df00aa199432f8a5512122a243ae82cf166a0cec56c8b3b15920d645654b3b98ba12dc6384acb8c922cec6438cc5197e1a9456581d503f607e45cd8b7118852cee0ef8b39896e3452599c1fb03f22eac5b88c5095b3077c484808907720f2c14e86250c6e13843e687cb159a2b3c527867719f52b5e312863703be022427086490c8e120c2748aaf1a312b261e083b901520d7252ac1df01120ee41e580550cca0a74312863709c2197c323862d14da09141aa85c7250613a4544875d166a295453d4a89a3c20152274c4e92562331253dc7cd0f962b345678a4f14bb19dc6824a558c4a18b42e38c7f0c4a18dc04484e104ee331467f8c2919ba297425881cf14f5015632387c90f8e015463d8d1b113b2d043c742ad967e32bc52a86751499015631986250ae6077c04483cb07720ab414a805512120fa450182f10c4a18dc0ef808909c2192432386410f9a1f2c3e487c715922b5456d8ad915ae1af439b8c71198a33bc0ec84b1106233744578483113a167c28d85250e1e1ca46884909921209bc13b8c9a9213242462a4055855a077c04486330c4a15cc323865d1512129c5ec805505e22cd41f48b32966f31742aa8c64966721045994b358c920f2c1e3822316e208a2599c1df197e31a45998b6090831f2c42092a680ab2f6432e83cb0772077c04482951406) (q (ReplayFast.packedGroup 6 0xee41e5829d0c92191c1e683c114da09041228355259e012c02284e908fe1e2c03e81b303ce197c41e84b71991079e59a805e8367077c04483b907960a7402f87cd0f8e1cd433886730d0e06cc046898f131634520d9c7cb03661f343e487c70f7e253c5118a1d1442285c4e784f5055e180c4c5858511461bc437588b68367287c046898c808b012c0ef80890c8e03f41dc83cb053a090453686250c6e13840f38a7b03be022407e83b907960a7402f86490c820f1c1118229241e06c40d98aaf000e34040228ac083cf012c53681df011203f41dc83cb053a28ca025c3cd03be022432380fd07720f2c14e824506aa4b3c12086250c6e138402f86490c821f343e587c90f8e0f1c1e0804b09d22cec04780910d8611fc13a826b16e633143c5807d0956258449e895d12c6257c1b681e7107a088c90781b11a221c444a841e78e6a1cfc33889530ce60b1c93c831d12a1012e1e681df0112191c07e83b907960a741228355259e0904312863709c2017c32487cd0f960f1c02581e70cbe088c11482550366038400387d9008a2674634827719fd26764d6808b133a19d44d549ad947219d451741e798f609dc689404b879a077c044864701fa0ee41e5829d048a0d54967824114da189431b84e100aa19243e587c70c5a0f040f385c908fe1e2c03e804b058e1f6444e873d157a28da44eca3d011626ba3ecca3b011626b2025c1df011203f41dc83cb053a191c1208649048a0d541e692cf00be0f1c16592d3003e48dc025811c83cf03f432381df01120ee41e5829d0482015402f8649078e148c29081e70236001c0d98419801608820f3c3cd03be022432380fd07720f2c14e824506aa4b3c120805f0c920f1c16592d3003e48dc079811c81fb017c32e8669166902f63e587c7017a46f407e40bd8e7a1d24582405f817a19bc312863703be022433484e10cc6017c32387c90f8e1f640f3878f0f1a280c19d859f09d220ac6498cff04e627fa0f3c0bd0fb20f2c02f83b903be0224334829b0cc6079c1568d0483cf02f4334866300be077c0f38c9304e633fa0f3c0bd0fb219bc312863703be022433484e110561b0c68a40bd83ce2b6c0f3805f00aa077c04486490c8e1f243e386370c4a106427080bd0faa22742df878c913b077c04483cb07720a5448484e9113a197c68d8a338c4a18dc0ef808909c2294452b40bd83be017c20c89090c4a18dc04484e107960ee414a83c11466280c05e835d0cbe0b3c1788a5f14ae346a52fc1df1672332a52bca5718fe2d846654a3383be017c20c890900aa191c3e487c709d2343c3c7878d25b623e619d859f18aa49a4630441983ce197467d441585e22db20f3c67307960ee402f81df01120a5402a86490c6e18cc0f38667121210520f3c673017a017c0ef808903ce2aea20ac2ad08321054003851f07da49ea0f3ca0303cd20de07c800683cf19cc1e583b900be077c044829517620ab4651826f18fd03c61e686370796038c00480e080bf29b402f86631a0a017c02a87d90cde189431b81df011219a427086490c8e0f3441584e90faa4b3c41b81e503ce03c2464c76d023920de1e681df0112191c324805500be19bc31286370cd2138441584e90faa4b3c23f87cd04820ab43c5808f012225744aa867912951f6633786630c9218dc319845908c20084927405f98da077c04483b90796017c14e86651a16077c04483b90796017c14e865d19f601540ef808907720f2c02f829d0cce197436c86490c8e1f643ea8bb111f220aa3ecc8c90a9e077c04483b90796017c14e86d900aa191c96d8bd91056199c1e692cf04d2192447c847f09062ca428e87d905e2076441888af110220dc66549a18ed61d3a41bc40b086a2e9a3ecc7cb0c8218dc0ef8089079a0f2c07184390cce19743248a5f0e7e20dc3ec83de91f3015432392db23b2077a464c1df01120ee41e5805f053a1b6402a864725b62f6421c882b0cce0f3496786490c5a189442085230e7a172423f81df011219243e583cd0c6e0f2c59480e3106e100c6614837946602344d0482b8f9a29fc415867b0cee2cb2415c7cd0f962d4c33c8b2e875320ac420405f80aa077c04486490c8e1f343e587c7079a090402f83a90cce19843358c7b1a06344c13b82ad082223242598ce108fe1f543c592cf131620da1d4c05f03be022431b8625075223e463d86650cbe138459d88c918d123e602a864725b60ea402f88f9017a29ee32f8d1a817b01543e587c7017a19c247cc65d0cca23e468143a980be077c31b8633075231ec332865f15961164230800f0c9248da1d4c05f03be09dc1d4883d8cba47c21d4c83d07520c2c33843a980be0ea2527c1fb03ad20f602a805f0f961f1c1d4883d0ce10ea63328d0a80bf017c02a856b005a191c12281df011219241e68355259e0ea402a864908361074419851e80bf017c5368c7e8fab16f4241405f80aa191c96d81df00be090412280890c9219043e687cb0f920f3431b862d0c4a0f041aa92cf149e197420984e114f60b1c3958ad70b9211fc03e87d5157b044c28e81028fab015432486330faa147a53dc6250c6e077c04484e100aa191c96d8a7b157a12dc6654abd94a22ada53dc0550c8e4b6c68a4a518f961f1c569873f159d293e02f87350ce233ec47ccbd90559017e5368c7f03be29b402f865d04ee) (ReplayFast.packedGroup 6 0x9dc139903c853f138c31184dc85330a641da829e863b14941f1405591be015205ec6a319b5017e47180450f9a1f2c34b89211121015618e805f00aa1acc4b04055817a011402f83d70c9a194431686370a46189402a83ed09c211fc252831d0d3b0044574452380be258418e43ed93160c7666183ed0d660c721f6c0450f9602f43e6831d0c861a5c34a805f07ae0154316862507960ee41f6829d0a4617241aa82cd047a06c434e4523863a017c02287cb017a1f34321869703e61a5421383d70a46153c44682f110b231fa446c31d00be0f5c1e580450f9602f43e686430d2e1a541e382cb260a0b8c11043ed80be01143e580bd0f9a190c34b869507ae18b431283cb078e0fb42e48355059a00949828007036e08821f6c0450f9602f43e686430d2e1a5402f83d70c6e18cc2908025260a001c1f6845a863b017c1eb80bd008a0c7241ec01d0edd017e46f805e8de310240d9d1d1103d017e66187f10c4a18b402f86b30b860154325883d135d017e3f8805e81d70044252405f92a2017c02a83b907960a74312863709c218b407583d50906228c12240eb80be01541dc83cb053a189431b84e10c6615cc68a8a55133a223202fc04512c622fc1ea86330c4a15cc05e80450f9a1f2c316805f07aa0d54075405f8b8e1204012805f000e1bc40d986948de318dc31993050de122fe31686250b86015458589ae903b20740d4478b917e18fa05ec0bd19850f361aa8244817b1fc44d686b307aa1e2c02a8045079a18dc31283b911be31fc05e864d131613843ea818d060e26aa05ec78b11be31fc02a8d150c6e18944c584e1181212dc05e49ab805601141e583c71355273e1eb85228cef1a8c90640bd8c6618942b987cd0f96346c6828a55017a2d2c4468b490cee076c53c49af8c6e189426c8ce325ea27fa4d6c78b135a237c4b088df1a3626bc3c589ad0c6e015431284d90c6615cc4e7899d14aa2b6405e81db14b927fe312862d0b8a18cc2b98ce319f229545a38c32939f18cc31285730c6e015426c828524fe338c52a92f515b126be02a88df1a2926b646f8c7e9117167c90640bd817a1f2c3e3888a9357001c0f7811d03762cfa406c02b1019267627484af17e92636990840a931701144b1c30712a5258653083d70c5a18941aa85c90a4200ac18392390595257e8f4847292bb00ac0924953850a009c0f849518c6618942b98045079a00ac18381f1024a0a1496788f986aa0b3a451c3550b8d1e2e3c58643246522162168881a646102243ac42d07c521b699083e09083075c17882ca8fe301143e587c725e11e2e3c586b11a1d1e2e3c583d70eb91e2e31686250f16192c35886b30b861fc441ec355059e4b5416647f18f161ac48e9478b839a1d741ea80550c5a18941e583b9110a170c58691d28ebb011432646f187d6116a34ec3cb078e4c1411041a78f921f1c5444055834e487c02a4687885a12ae29383e28367194c0d941a78f8e01143e686ad0db61b7414689970c4a069c31b84db07aa0c721eec42d07b9069e02287c70f9a1ab436e828d132e069c02a86370db6189426d83d506aa12ac2de82cf0a4604640b044ab98d218dc319862507960f1c2b9875d03c608a42308840834f01143e387cd0d5a1b7414686370db6189426d83d5132e069c18ec31d0c99069e31b87c7008a1f3435686db0c4a1b7414684db00aa0d54121888504d2129c12383d5008a193416782cd05e20b440df84ab197e310c0fc81d924e2069a255c2cf05e20f545b0854f161e295221cd28703b10ea645787f080ab011431b87c70f9a1ab436d86250dba0a3426d83d50c9a265c02a831d8ca61944135c1e303cf01143e687cb0c6e18cc1e583c70442116c34e41b387960f1c02f8b2904410156022899718da18dc3e380450f9a1ab436d86250dba0a3426d83d50c9a06cc02a81e70e4e0b8c32d41e7998601143e387cd0d5a1b74146826905960bc40ec8831115e220436d86370c4a136c1ea8055094e10241ef81e3801648da02ac0550a7a06ce02287c70f9a1ab436e828d0c6e1b6c31284db07aa265c13480550c9a06cc28f854f03c6079c17182e70cb5079e02287c70f9a1ab436e86db04d2129c16582f116c2330a0f1c0190c6e18cc91b846107f106ce31b862509b60f54253848513c6148c290854f0a4a0fbc0d98c5d18d2316420681df885a21e48f183dc836714942a781b305960bc40ec8b611062329c457887507c906ce29282d124720b8c00f83df0366101c65f8c43194e07e454c41b390f2220447e88af10da20c41ee8c3f03a903f61e583c70372088a02ac0450f961f1c97886370f8e01143e686ad0db6189436e828d09b60f5431688850b8e12041e692cf132e18cc1e583c70ae6015402f8a81044201f6329864c80bf01143e687cb0c6e18cc34e86970ca22ca422d4055808a265c3e387cd0d5a1b6c25386dd079a0a3496788851a3618cc312857300be2d64178826903b220c4457888114aa015202fc6370c660f2c1e38125003e08a42308aa5075210e202ac40d16cd011602f864907960f1c022866303c6078400382cb036e002c115404b990e324c2168c82808b017c32483cb078e01143308b32808b03f40ef804509d2280c52f404583be03f402289091a1e015432387c90f8e1e3c3c692db140623e2022c0fd0c4a18dc0ef808909c2))) (q (ReplayFast.packedGroup 6 0x4c661b98176a62f17842e4401b80360fea989c37d04c54c4601781f0a6130a6414d802f056607ba982c3a303194bfe3b5867ea5fb109c34c51f9859a0b2c19d82f123f14bee05a80af25eb0ad4072474f8ed21d3a976c55508194b8618381e8a5af155459c52d58c8a001a969c4af08dd4b3e0f981c2a593109c2114d038a4a340a962c54f2583149428f4cf18b7e33c295fc5bf139d4ac6253840ca55f1e2416752ad87ae001a954c37705620f3a8dec6670841307e3ca878f0bca46f25e6cbcd17960f3a60ecc1f183a0f3a953c76b0d054a9639287928e2b1dac38a529d8a024b0a16ec2dd06a54a66001864ca50f2b4431f91bb191e154290dc663243549ee08e85910ae549e61ac8b26a4df091c11a525d896211ba929c12f00b1492e2178d5ca4671554205522189f6108290dc20b03d9483e8dd8470a40f0b9416551f381ce3a620b1c16300e147c60098006a3d71e0c3984b6796ce223a8f0c47323b3167c4e7854f16712cfe22a8b3ea3a715ac4d7842309f2108c4e7844718c947263c9878f0742280a8e1c7950f1a0dd43d251bd86f61e92688c32b0ef513062b5851e8887130422184209a07167c2904551896215423e9c7d31041287e1838a548aa3287c204442b885615442054d0184de2cd45e0414f829e026267fcad10c7e46ec983847119cf167c6734cf986761e52677c54f0815339e290852507c929b63a8826914d9338e2b589ce99bb16fc2904cd7894e26ba663c5390a41288e2138a22998b310c2064cbf8a9e273a65cc54f0a3d310e2a78c42994f0cd43bd4ca387ae324e3548c878cba1932632c5a50b6218ea630c5350a41317690c8b4698b314f428f4c558a76147a624c4731887167c4e74ad795a218fc8dd930715ad30fe28783e49867033c03f4c31884e1082109c663042530a631f84b11519084e10982ff03dd30660b88158981312bc4054c058a021bf25fac35914392f660738f36977713ec37e4a8995a246ec5444bb18d52030a5d6c20f03d92e6e0ad819b02e618ea5c1c64f0c992dce1d4883e96df00ac0f64b6d856a0a5a5b3c7d704652d7e0078441256d2d6621d842096a7198421f8420968f07dc0d44b4593e62ce25a0c27304652cfe0078996967713dc1fd4b2d8cc22cb259cc4af08192cde2578404966b0cec8f94b338b3e11ca42dc4a714d90cf619e817f1036216a597c26f03b122ce00c83fa912b22544594b2d887e108a594c9f308152c3e3548b0a961b163c3bd4b0b8cba2c161e886510c992c0e097800b00b92ba68f2846e95bb2b441378cd304652b6e0fb922a95b310b42054ad787ca143c2384ad584de08ca519ca330f592b4e21a840a959b10dc6ac4acb8ed61c5a562c4b123d611ba560c18311ed0d4e1a182cc86930d241a94abd8a06038a1a9c353079d2aee2ce8104955f0bac0e54aa5867608d2544c51508e52a0605c806e94ff0b443974a7b885e102a53cc2e7144129b63d386e49447288c2104a5f83fa06a252ec1f30351295e14881ec94ab07c40f7826903e608cc528d23d0351290613486e70dbd28fe19d8a60947b481c2374a3b860e4be2061c3d1018528e60738f50946f1dac46088f10e9d0ff617883fc946722e44854a2f85e24be2511c4a708dd28861ac82cc943f11bc213848507f528760b5815e93fb0f4c39949b1846a23ee19d88fa92070cec47fc2d1059923f690c88fb859a23ae16881ac91d312c420648e582d6004408348d78dde1bac45948cd87ae470a430c4f3148106560ca88609197011495748bb808a494a025c055009504b62c1812c915f1f144d848ab801627f23ccc7c30f311a4e3e5869282cf064c0b347ab8f821eaa3d6c7c10f591ea63e087a88197065c06540c7832e031a094c19502511e5e3e187968ddf1f14377485d917622aa40dc8bb10351fa642e87e88fd722bc3f547e7915e1f9a44ac8e51129211e4728846915323ec454485591f62152074c90301d1231e46b88ea917b23fc46647e591fe1f9245bc8fd11d122d647e88ca8c7f231c31f461d917a1872459c8b70c3922c645a861c90cf22cc30e4865916218721d7c867075d1fee43283ae81d31fec0744a178f9a01143e386da940b0f44910417f832205fa064c197019106060c8818093c7182c4f14a038f8e28124ffc7cb254927e63e489f8938f067c51f49b5833e26d23ffc0150ffd26f63e293188fa30f443e849af805a4b5a062c045018926b602289c69357164c96049a7865a4b4a4cec01324dd265e1e88bba93171f2494e4963802e4a62072c19f01c9037e0cf80de81c7067c07143fb87a20fea070c19f01c105de0cd817688ff0f5423f46fd8f9a1bf21fcc3d107f10ffe1e883fe8a3f0f5c28f49618d4e11c21fbc3d107ed108e1e98422883f0f4c20f442187a61082290c3d70a4111ee1ea847a89070f54241447d87aa11f2240c3d509011e963e487a48eff1f2c3bf47bd8f8e1ef23bec7cb0ef91dee3e5877a8ef31f2c3bc418d833206323ddc7c70f751ee63e387b88f471f243d147a18f921e823cfc7c90f3d25461e889a69243015464348638cd2265a41ac01f1379080610083af10c623ec41a48d5894e1b7a434c3af0c3a4ab4434485f90be0eba435c3af10d621a245fc183015d228e33384d5112300a4968488d819a020a291c1f903ad138e35290de89bb18fc56e88d487db) (q (ReplayFast.packedGroup 6 0x1d7c685876b0e02230432688bd1a1e1a0c3548af503e613644154585a38a336c00d8d090b0a153c62c83e98fe20fa22c2c3d11986015402287cb0f8e19342c287011a16343c3b087f50d520bc497b8c6d15ea48522c2c055192e1a9c5948cc289e7015464b86a7198633dc59444318f961f249814043a5b60eb200dc63700861894687804508620f5c32686a909b2015400d862d07960ee466184351a0e29f49b58ba7053630b425044319a1e010c00d84270f9a1f2c31b86330c4a1fc42b983ad0d5213641f48b6311862d2c35e8d06875b1f243e3862d0c4a4d5a021c0431a1d0dae12a8b24855b1fd464f40a59212300a021c427008a010c01784230ad60292101c6a70f921f1c5ab863f0fae480c11b8c3708e50296675804b81ce28ec61340438036109c46f83d30ce61f2c1e583b900860a5c68392f7009632bc5428203159d010e02287cd0f8e1aa402186da80971f343e583cb07720a5c97b8ae080371f243e38b150b3e012c00d80a51a1e1e444d68359015231ec979876b18e5029602583d3014a01149518d0e814b006c33983cb078e088c025867b0cea109c02287cd0f8e18dc0528421055a20ac014802325b2038c3708a530fee25c2052c675003619cc1e583c7044619ec3e68d0f00960ee4021829725ee294a021c0450f9a1f1c1e583b909aa1aa414a86dc8037012c33a8043162a17ec2c2867b084e19cc02287cd0f7e18dc31283cb078e0f04017842108621dbc00d822b04be19e40f68a490ba20dac05286e312e2018c0cb84f3054e219c30e88b9262a1fe44858797018e1dac04487a90d6a137a00dc04b084e0114017842107a618dc3128809075a343c66d87c9162a167c3e3879100960f4c022801b0d42193200dc33b1012012c2138045005e108426a843104d21dbc253867510c6326c543801b090a28b2431c2371076234c3628d0690134c9c025476f8862012c2138045005e10841e9867307960f1c1c881ed249a08aa218c04b07a600bc3b743ad89be1b4c32643918c6e1894431828509bd012e3f884270ce6012c5548d1b10121dac2a58d1880971f2458a859f0f8e1e3466186750086192c35483910e7a1dac31b862509b21a8402a86730f9a18cc218804b1916326c64e84af075a15cc5a44431886a19d402187370e7a18dc31284d90f922c542cf87c70f220cec5ab88c10c7e1f5c8e8920326d618dc31684850942336c474846f046e12bc1348c0324222eaa1c8c6370c4a136433a8043162a17ec2c287cd0f921efc5ba8ce11992344c9128431196a2d5424285d1145a22e41c8890b0f55268e00689a2993f011468d92a3193d2c5658a867500861cdc9b642ad8ce60114480842125b20ab29b6c63d008a1f2c3e38d0b0ec21d7c2b8854f19b6109c31b862d198610b421a936b19622e9c24284a1002a2b145ff801d019a044c02c4b15808a336c687936d0cf619d42138673008a1f343e38c970d4e2c5431f920308e6129c4808421005200bc96c8bff14a61b844844b1580aa330c64b936b0d4e2c52480c04507960f1c480536d80aa0f4c95149018842008c48048098c6e18b495b83f7002a1282376c8090dda05fa9b5c427085a10d46588ba7001e0fea9a5cceb1022342a563c045094e4d2c56348b7916e1e2a641c54b256d31ce63980a91a312a2e35387c90f8e2a2a5c9c1f903a92a2e3c6878f0b3e0cec9334a87990610dc5c94679884e1f2c3e48a870cf219d4545534ba69610829b4c87d08114d9e380863ea6cb129c5b04b678d4e2d9a9b1c1f903524d8693881d4a6bf49844685259955a06341839258a6bb06b49adc2f126b30b4416553578f1e1e341ac85c496cf2d9c2375355808a1f343e383cb07720a5c14a84d10db533de38087030fe233da9a9c42d15c51d2e3b5874a906f0f542de815b106e14829a8c6a504654d3e6478408a69b009c926534b87960ee4014802f05394d263528ae293431c044d0534784ee075299fc3d3267d4d1629284c0a6871c0c293851aa683008c211533f80461dba991c02926454cf61e992e580464b9299dc27103a91b0e66991bb046e1b0c2394a5194a208d299cc04901c94cde98a8866a6034c041f15249a66e1d42905d20b107d29f656387cd0f961f1c53e4acf958e1f2c31b862509be4924567533791ea231299ac35b04894cce23a85c2a66315c4968524987960f1c1e083b924922f8c94d532f815a137a35bc6b70c7d4cb60178220a65310dc9535327808a0c1c98852658d4e202a68ad30b0351341646088bd0d0531fe02a84e918fd332e25786a3196f49942374bed896612bc5f64c6980aa0f2c1e383c10772332c6348be7253631fe48488ba98d32f8c45d8c7e97c709cc1388be298a31fa44414c4d804e281256fc27115bd30ee02281ed18e202a468a4c378b3e0cec3c84ae584122b0a3f9c0c9064616243f985db02552b1e36187cd0f961f1c57086bd15c92aa66658cb7085a3412553c6c30f9a1f1c55386bf15511d761ea875c958700840f642ad855a1b0c4154aab8f9a1f1c55586c315861af4563481d84922072436c42d10d92e8e990840890db21b42044b8d986e31346288c3b04e20ab25c4c045019a027c0f68b8d171230dc0fd8c4c971b31a45d181f9171931a60fb81fd18d1298e1e58a62a647002c1e98006a63f0cac3be531d82ee0de4082531b8bda) (ReplayFast.packedGroup 6 0x16145f6840919851a36078868c8d8708b41e083cb0cfe097c078802f11c61a3600d8cfa8cff00ac34680f1008a1f343e5802d003619fc4d98cfa814b08b45f180a48d1b03c400091de8cff03c402287cd0f960f2c1e38cfb04421a5a2c2c1d518e1137e3589334836b2c8c0a08a0081e303c466d86430f8e01143e681b50db6129c36e82691a1e2a2c3e4878f06b21f1c3e486430f1a1f3402281b50db603c4316862507960f1c1e083b90152171446f92592535105e0a18a12837732c42448bd4836b06d420b868d09be246c0dd92d489bf06d41e3841707961a34115804f12364b521c8c307023906d607881b519b506e6004888c836b06d4329864f01e202f420b81f307960f046278d090372091c12f81a900aa48642c2878a8373105c0da86530c9e342431b80f1017a07cc32180450c4a06e402a87270842161426f824104d20a149158c6c8373105c0da8653037201142538af50e4e10820dcc0f11a0e325c20b81f3036a194c31b862d0ca2126c3278d09196206e4322839125ee09cc5ff8027265519d690c81aa8723325c32187be8373313c3e587c90dc62f540d48489104a2a8c55093070e1e0f920dac0f1017a105c02287cd0c6e18b41e583c7036a195432b849b0456088c01081b90722325c6838c4f196219d43718bd514aa12248dc88e115261afc54f467599f6341c31b862507960ee4004888d0e22137c14d8aaa8373105c1e083cb04ce191453141b599f6341c68487f1082e1b0c0dc863701e218b494f81bb036a196405e81f3196219fc3ea842d0cea1c446618bd5158e1fd6244880a8fab01143e587c71a0a1dac685875f0a9e18fc6478b37135a330a388c6370c4a10b421b8cc3174e240444684de8cff1c443ea867e8e231fdc65887cd0c6618b43b5870f0e22342c5768af1085a1fd23fbccb10f9a1f2c3e486330c5a2bcc5b48b3d0e261dac2168b5d1a161fd666188110a991fc632187f11a121c0c6878ceb25b631b23f8c7f11a111b0e684841707960f1c11186c30fe31c043fa8d0a8d87313c20b87f107960f1c111824707221b0c3714391882e03c4321805512020e4412046c380c6105c1e583c7044608ac01086c28fe303c405e878b2432297420b40bd817a341a361c64526562f5220bc0f11a0e190c66d841700aa2bd464b86c30f7f2a2c68746c3992e0114134827325ee270c5ff441781e2341c05e84170caa34242c286c2882f03c468380bd082e26b468587bf0fe21b0e5688d0f237603c466d80bd0c8601143e487c70c5a18943c6878f0b3e0cec3618c9706b6171466b84728fe303c466d8643008a1f243e3870519d6343c96d878d0f1e237c636859f0676325c01781ed25a209a425392668f7f342c0788cdb017a190c02287cb0f921f1c687878d0f1e167c19d87bf0e0a33ac28e92db0e5a31b416384c08f7f343c56886c30edf237c64b44c1805e07ba20bc4c11962341c3e687cb0cb6342420984270b0a03c466d80bd0c8a1e2c8f183e307c21494293848919d62f5428f8011082d130607886590cae194c6588d090ede1efc2928527098233aa3dfcd070cb2195c32980f10ede34242c280bd0f7e1e2c32c91f719611f5645a878a8f7f196400b865319f603c43b78cb10c8a10dc5648ba68f534c1c1f1476f99f6336c31b86330c4a136422c8af510551cce0b580868e4f0f2c1e3802326591af6322932a8cf7015464b46798022191439945fb82d6041a0d3c24711d503c60788ceb1a1e490c32181a687eb0074956426b83ee216207ec23716e60262078c26b0c8625cc1dc864501fa1f541e08045135e01541ae86370c5a03c41678025060e11fc0039355094a01d4058426b8c8625cc1dc864501fa1f541e08045135e01541ae862d03ce05dc16680f1004a006429e876d0201079e249847e81fb079c13580fc83cf191428f826b000e0fd40f383df8a7e147a0f3c645139e09ac00385bd0a3e18941dc8833002e002c079818d0cb6048c265830703cd09ae32187cd0c6e00b4012802b00aa4d5446540fd8cf217ec168856b00aa153c253864312e6191402287cd0f8e18dc31983c1077209ac32787270cae116429085bd000e0d74167830702324d5407e86dd1196330c5c688f707be1b8c0d6887b103d0f7e3e68637119618cc22c87c700122e241ef8c3b14e229d435f8a4c8bf715ac02a864312e60f041dc82cd05960d7408c883684d70b8c02a864312e6191431b862d07820ee432d826b060e0b3c1ae85bd26561294240426b8c8a09aa078c64312e61914022862507960f041dc8a170faa26bc2fd829b031a0d7416682cf0c3a0c1c08986790d7a09ac1e583b90c86285c14d86370c66116407e92d501e2018433d46bd8c86285c31b86330ca606e40e0845900ba19ee1ef8aab187519e632286008c3b147c07a811e8bf7190c4b983b9078219143ea835d059e0b3431b862d0796000400f811b08fe038c28f83ef094a03ec17185d184be01fa2c2c7010e064d2a279c485196d10161348a8a87d3153c202401ba38a336c00d8d0907d213cc02a8cc3008a1f2c3e383d70b0a342c3b082f10816220c9308d0f0fea193463686a925ee07622c2c05507ae325c3538cc3008a1c04460864d23a2343c20286a915e90fa631986370ce6161422c91c51a12336c02a8c970d4e006c02287cb0f8e18942a783e907ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0a473c2e311cd2fb6225802308410996165836f059d098613083bd04c92f9e1e183bb064a098c0e14be380ba015c2c68507079d2f5625b922297571a8c9694ba7800a0afc15980b097370f5c1e983d50c22136c3188572971b16342b94b8989de175445841db864e0acc0ed822896eb1c049244125803e04925b5cb6b059e2dce1cc818d16d3159c5b44b6b873e04640c68b698c1e273a584c49316112d8e32382e183e207bc16582cf072e0acc19682e101e12d762c9858b08452d5612c825b01e11d6e1d086130eb61ef25a5d307119d2d26265847e8f934b4436f86e10d521f2259ec6ff24424b0a231c66f005e20dc968858d08c5295e013866914ad2c9635584d108fd2c8e015830d03e12c5633181ee95f307bc1ce832500352bd604b87ef26d12bce3cf87a50c3e17943de879495e3118c2114aed8bca1e8a0dbc001036e07b2574c7a30e610dae12a824104861afc1b54ae184aa1292567c60d0f121ee2470c6b3073a2382564c6db056f1b9415b92c2958f1acc23f928308424b444d6c60913592a8e24483e0950f1854982436b802609541b58a871546072a561d3370f2d2ab6134824095470dbc5514aab8d5a0902554c48915d20f92553c6b3120209041cb8aa3856603c2550c1cb065a071a54fc00d04360722545c43707c12a1e12a801306d60cb40e54a858c2a063241bc02f106d29f605c803c94bb00341048a5c94ef009c334829103e129c62f483ce94c70bac3884a5d838e0ddc0e44a538ae2048a526c20b0cc6071c00081ee949300bc96844a39346082432081ee893f128c315849e945b1d843b3858f0efd285e3f48876942710bc1f04a01866604724f4c66f2621279e42b868293b3182c30889ce92430a1401386ad0cd2248442549c98b76273a4e1c24506e209024d9c215158526b62c6863692f312cc2394347868e090a4b9c6b312e319bc0178245124307b4120891b872a242619388e2920b091447182408fdb12cc23987ed013120ae35682870cd220ac1cc8241005607c40f682ff11c520ae356882a92031acc12148e385720dc407848e1872a091246fc40f09b5232e0cf819d004200344654391833206741c848cd8332066c1aa81589197082402b488d833e066444648c3802e066c0ce929491770d5c2e3488d850a02b2371c66b0dc521ee62e882890cf006408047a18336067408045ef8bde1e82431c42d0d02102442bcc8f119d20de337842090570a1c12248118b16203e30883ce901719943d8875e90130c2c95787628ff3049c17881228fef16ec24047f1a3964744205874103ad1f562c7877c8f9b1aa432e8b828f9715b428f4693866a1a4a3e4c61307421d6c3dc47c78d66091412083710576099a3dfc7bf00ce01ac4bc47bf93ce01a44a2476f83f61a0c9af81d68ebb16342cd81228e4f2e0c3d2471182ea1c3e00880fe8dc700b4998459d8b3a1dfa361c5bb0a411afe120839704851a5e2f185e90a411a3604380810576038a00dc01b255119fe00d91d28cf7006c5cd463b803631921a4c01b069118de00d89d88c67006c482462d80364aca312c01b25950f3e00d863a81e30f3c00dc01b1a1e1abc078458595f21022274c59f094e120a26ec4850863129c23f44179036215a202c6b30c990f2e355864c878f137436343c18fa606b21dcca7707c50eb62538408854b08240f742038996120a078c0f10eb906ee3038393259903161c987ac817b241c3d640a9882e27a2052c08d01162d9a02fc0cd00b10156358835b0485014e502849a80972374407401b80a6342c00d870519d603c438092131a11006e687801b009633ac02a8c6d015233c496d4055809633ac00d83071199012e687804b0a12343c02a86a9075901566878cdb0ede341c63680a907960ee41168271052e080c25384b316d5014e4d6801a809f07ec0ea40458a4a1f42021c0092559006e078801b19f6010c20280448087010c02f81cd00aa03c43e687c70c6e18941e583b909b60a54370868d086202946348c9a808b01541e083cb04be017c0e680f10036336c02287cd0f9618dc31683c70112013c34686970d2a014c110803108aa126c0dc81bb0dc62a4c4bd88e1153e0a9435f84f513921f74064404f80be03c400d8269009e33ec07884e8809f017c0e683cb00aa0ee414b80f10036031402287cd0f961f1c1e384a70db6192c0038cfb0d2e1a5402782208087017c05e86a9008502f605e805f0152073402a86370c4a0f2c1dc84d9052e2d92029c0f1008a1f343e583cb078e1a5c34a8053044102f602f81cd00aa03c431b862509b602f43468431014a248463f8be6814b073407880a509d322ec661443199b62fb42748c02880b031407880450f9a1f2c31b86330d2e1a5410e845b055b0f44971405f80aa336c02287cd0f8e18dc31283cb078e0f041dc805f094e136426d8d0f0d522ab436e84052535017e02f868c817b1aa450b405f98da017c50b86a91a1d017e66d8af51a0e03c43e680450f961a5421388e300be0ab405e805507820f2c12f80c51986102443e8cd3086228143714431954e08ca156ccdb017a0f4402a80f11242326c2578431081232748e888c10e020ab2062c0c5005a19ea062c02d004a1b0c33f824719b61a9c11680f1008a1f343e583cb07720a5406280a5046620ec8e891cb0d1a1a5c34a81f3084e) (ReplayFast.packedGroup 6 0x29262b8802d084528ae6479307196d27e60d587130d0527de65d83e293af14341f149c5885a4c024ccc42f03ee0ee21a3c257068d25ce24a83ce92e326b424149218b761fdc24a8908923b039c74d490d84a209f412041b584e247e20cbc197036919fe330867e91af065c5c447c98cce1f22245c657091522e64b889e88e2b1c0438a48b18e022b2a430c58710c1031e15780c690d70c9c5f348698d524a22429c97313d1017e004805e837713d40dd412d8cbe04b2113c6550032320a112c22707860892415c6a9192d1cce0088732900b248453b47f78d5e1fda251c02109451ff63298a4c8fe7066441547f18d4e11ba221c66708851f7635984808d1f0e6c34747c38b2a3462297c02d0a5d1eb63378a488b3b19845f64337866e16723cbc39b159d1e063598244842700ac10947538be627e2202c3d508091c9e3f886828e3f2ac4165471b886e0f8a38cc5eb0f451bbe1e9866f0c990d1e35883468d9f12dc13b8b608b9b0cfc66440c789ea031c3ee81ba8b97173430f85ca8d9723cc41646c986160b2a17ac2b1052904ae09582f510a61ff2349c6470c8212341fd84f908fd1a3e3c4860d0f7517660cc819d0002047a275c249252512d63528ade875f102421388b2855715b44e742a389a232d20ddc2af0ddd06d615784f511ad06c61b386ec832b14ec29040338332066c0ae80331849063e31c862f07aa0f4424d417d877e0f24461825e82f74c1c0b2c9cb07c904b632787710d2903b6134819f0332129c059808f17b900ce0768151006503b60198199033603b40a389d281db0534019c199033622c45158033163e04b41c9838f01da493455f412d833622c44fb81991456247431c83c900662c7c37e92c302ca06d41b685df0d6a06744e2812d1642162419182ab033e26640c7817b01da181c3d6890b121a22e443584eb05462c6c3678abe82f718e41e486fd033e26640cc8a2b031e49343658abf16360a8c30284eb10d1031630380c482cb0efc31787a30f9a1e92019c19d116227140968b210b120c8c155891d033627dc0cf8999033228ac1e2818f077e18bc1e482af09ea05f40da87a30f4a05ec0ca836706d205945758a9b15ce1c8c018803314ce06c44d3822b04be198c951417b923a06744e2819f13320664515819b072605ec1c7838b01da1fcc55f8af713ae00c401981db14cd065615784b482fb0abc2c4832306da06540be84b4832b177c27a8194825b0aac458891d033a27140cd89f7033e26640cc8a2b0c6a0f140c783bf0c5e46e4096831f062a0c6c5338af715d61a3c3a98b1f01da13d430383af0f4a1dec34981b50e6a2c642ef858703750ebe0ce89c5033627dc0cc8a2b031e1c1c38f871b163a06d42ec858315850aae458891d033228ac0cd83bf0c7218bc1e487c50f821f0c5bb8b1f01da06d43c086fd25861b24393412d916249248dc82ab033a27140cd89f7033e26640cc8a2b031e0efc31783af257a201498a879714ce00cc0968b1d0e321e940da87998bbe1e623cbc8b1249246e41558796a49324740cc8a2b03360e4c1c580ed0ea62bda8dcc19b116227dc0cc8a2b077e18bc1b3836d15d646e40da4797833a27140cd89f7033e26640cc8a2b0c6a063c1d792bd100a4c543cb8b190d261c6458e858302511e5e402858724911c663838719036a177c3cb42ab833e266415582af14ce1a3c58f51b98e361e923a9c6350c4e0f141db87530efa46e4688524d8c720f2436686fca49300d409548b1828a22c24ebc627076e1e0430d91b8916306640cd814b13ad22a645888a90ab1201e40381288d1f18e41e4868f2585490e249801503ce12045a4862d07f548965ae83ce8ba30f241df819b033e1742911c2b104cd48861a082cca4270cfc1665205849206a2578cd0b15e147de3248c12a3bf10b459441938326065c03651d38d5a1b7a8e2c2730d4a1b128dcc7b90f9a1ef268dc6b308fd3466198871f0efd151e15d80e48a8315042a383ce9a271ab414682449a1f4ba44d691bc9a17108c27c92d0878318f41e04d09890213dc2414d07801e0fe267dc8bd103d33de220934099e30d5458b4ceb86aa2402670c5271595336e352863e99af16f44e74cc9851209ec0784cc3859a0c9416742d58c42188c96882d5083d242635791c289170e540e589090915204627b8697139e20442904cb787c211a42044cb58d56120a182c34f060a0b3a658c009182532be32f8b04993f00a40574c9d8cc210fc3288698993749c40ec4c978f624bba645c2e5091531fe178812098f70474090802d0ae531ce01280ae98e3109c0f9869a98db18e43178b05094931a65cf843519c931960cf819918bb00a426580ae989f07dc9b08b46985b49c40d44bc3885e0742297c199033a14ba395c7710e55296e4b086a724091bb6376816683a300440e844b58252176c25a484d848e06b220cc19f033a07cc019806116f107460e880010721074600c8bc300020f140cf8199077e0f241db819d177a10640308b79002e21340fb896b1416296c6168c3b03a130b60cd819d106220a4983921907c606ac29282d10205296e000819f033230b24e0c19f033a296c4e08033132130ee178811c986f1e1c3dd4c2d84d2022c0568bb488330f141e480170831309e21b842d1731300e19481ee97ff0cb419281ee969710dc3b583e31696)) (q (ReplayFast.packedGroup 6 0x1f52214c6af08511a2e355868aa713109c20f53878d5e19329c2c57111454e0e32085710ec945ce3529172a7033c543278f20a6ff451c327914ca6fb134c26183cea6f72094511d3072406288c1f053798d4612cc90653778d461a9c86c47998d4618fa1d5c3ab0f314dd62e08480955b07e455647238e461e3a94bc0cd010110a621485b50b524a5a616c1f904e230b2214c483085212029b8cc6526e14dce2658c65158d4dc65a484cb106e25c43d6495f86561dfa449c4b112be23a225cc865112612e2888d1110caa19448cd536ba00e195c8ba5357a6ae194c9b55357a6e23cea8b6d3570ca6195c8b653718c9e3d029b5c6571f3947968f28afea03b4dac80e536fa0f2193c842536da19e193c86d536b8ca6195c8cd501da052193c80e5369a2d2194c8035337a66e46029b0d1690c9e45d29afc7eb10490eb61d69210a6af402c3279004a6ab389432c8e56a697463432b9012a68b195472b4b43894e2d0a9a0cf990c9e3e9299bc64f23190a863d8879484030a84100533583f24812998c58d00b930b66168b92a62b4c543c5437d86fa090a4dac057136a0172996c6571c494c9e15e92c2a5234a4420453218452070a98ad1e315fd4c462e08482974710bc5d14431890a10c4204530384e612dc90e52f78ed21a0a888d11d0c9e4442979d09b0d4a446a977c1f90c8620944188aad83522ab45c942a586120a92972c0cd00fd4b8e10d82e903854b6e16881aa97472e8c50952d9885a35d24fcc1fd13f14b4e21784088de710dc0fe86f2a59b114c68352cb8d4a4312365c6c50d962e4a964c1f903fa362295ac2b501e120ae8a586a521550ade32186410f620adc4154af395e64722959cee90e063b82957c60b262d083e33c820e818f031c34052a983f207dc6a2529f82d6040294bc48f079e12ec23f52958c8a4b92938c6430c824a5a933c64306960b3c1ce824486ef0cfc1bb8242957b120c23f86090bc6171a214c4c7091d0d1e03f8abd010d083e214820f068d4966198877ea49b1a8c5a243b9886e07f41dc52458336067c03f4efd8fce2092107c3d90cb6084c015864105be0c1c1c882cf03e207bc1cb820f01e12fbe0f981aa8d9b1b34209434788522fbc77e8ef3248a0d1a8fcc1f9085a06ac1edc1b308150d1e79283db1712190c1a38bfd1e021a8c78f890d23f10f6e2928eb71e4a14842cf851f0a9e0b443c5863f2432323c90181ad08160f6c926925912c23c0292cd2171da54936123864324930d5c12152458a4a14842dd8f24a3f30b641ab927f01e246e61ce82ce97df2fbc77ec4291d6e0b447798ec913323bf2788c30b25f13bf632281e31a8d3bd61ce801a92e71a945ab448f891e25ca687c4c70ac60b52684c3951a11320e3208c829a130e5c4f44c838ab62d7428f4a0194023c0c3528ed294031a8c3538ed8901f120c684880e85ff00ac17f8a0103dd2c7e3d8878c94cf00840f749d9804208440f74921895e3b62021c021008522560ce819b01fd038e15a80e28deb1bd427f84129117276426d4429813a10a2345c4c90906343c23f45fb8d161d92274c309059510a621484e9124217ec9a288951116320c78148958a4a299c44a863f191e147c2a788011672102c217812f1a81299e2928f031dea147c31f85210a9e323c901859f08160f6c23845fb9242149477e85fb0a4a149c7628b1f14cd3bf675c85271d6524865f7934512413bc61388b9297df3c342938f2089d33bc477e84e911171a8c3528ed308563c22274c4e917de222a77ec4291e3d320e3538f2908563b62445c4291de23c7c641842909d23bc478f8ef30c7e323c78084af1672153c44589ce9de313a43218bfd0fee3c92490cf250c8624842dd84831a12185c2704c97885e0f8a274c42909d2325c7864d1984e23b5264bc6791e3e320c31f8c8f1de63c042578a891671320e3518f0089d319e42744b75805a111c2b0842289d32dd478686c909d131262f085e9090117ee2fd8f10912b149477b8527112a3bc2214c4290cf23bca5f7c56b17dd2fce0fc92a697df190431f930707c600b49644bed8d4e11ca5f3c0e71d2d2e2678086a71dad2dde0738ea696eb3bc432280e71d362c861658b1d82d64cac00892b49633157c299851e88531b242148b1916392c7e77e8801024e04bc6a1842f03ee00fc3f287e310de230443c8cb6963b3c34292851f0c8a004405f4b1b897a123c23f40bf817e041258cc5250a4e17ee00880e70bf63a9244ac0110a3e041408982ca90b70f8c38fd321246510a67908ec90d6a10a444a8f230e3e3c9478086a708563b5a38fc63f260e480c1f18f011e1a1c7c2a7840318911c7e5ab92610c7e323c38f82cb04d20bc43218641081a216c5ba48959e1a22542a789c91e4922562fc8d4710e710bc99245f98c8a2c42214c4e91e4610a478086a71dae039c5268ea088570d5c16644298aaa231431f8c231136323c28d842b246610342e7842908ce17e425c8bf317de2252274c6431e46155458c848507ca21bc43991d111361034274851a9633120423f859f094e491428d4af783ee2d1c0ea8aad848e2ab2575c1e31a992b9e3cb89ce8fef16ec3fb88119022120a56fc5950a3d2b3e2f083ce90832d5c930884095972d5c178926103ad2b0e3b4880a957f00444fe4a9b8046112c2114a678cf23bc2526c3550599) (q (ReplayFast.packedGroup 6 0x1ef60cf819918e505ee31383b706ae49fc951878f059e1b5c3de407ba872330423a817d07aa0f6431c862f15c2121403d8007005a0f540038025287618e41ec863508b605ec54c943d13952a666208bdf085e284c547886f04d208e48fa49cb833606740fb89cb153105ee123819b033a2e1ca1f82d1035a05ec412543f859a0d5c5d9543b87aa001ca1d83d5000e091c0158c5b142621dc4138c35035a50f61688894a8730f6431c862f093533060be943900f633045d2543b80562e2a660c48507aa001c941802d094e2e8c660543982fa0f6431c862f15c20efc1e48266a86f189c31c86610cba1382a1ac52715311ef63ac87bc951f067c0cc8a8ea86719ac326543187aa304a95dc4d1052d32f613781d4984f309c5d0842f19792a3e95d8a8f130a02444aa4a8f833e0664547542f877e0f2412f542da47a2b52a15c0e71e6515262a18549079d294e0168a52a8530e6c1ae542785ae0b2aa12c62b08c107860f082caa847152c32a872ea5730b3c01583b5072e117c970812f25715086a0d81f1074603c2a0fc42d26492b7e24491e68f3f1e7c3d285a50bd614823eac77d0faa2b7aa0ec4b70d8d506e0f782b303e150661ba835c94071ef45018613139d49662c885970a3d3b2e2c792589d833b0c76584af1d81505e1cf8122a56b0634935c0250245484e3dd926b0f7122be00f811c90db44e48a285a11f11218e15a829a909f0ad43704847831a187c0bb47138566015a35dc39d2569122e15a824085cb0b942454581825e03fa0aec2c7139e148407d811902b914de29b852089db043c003431783f210b44368863081222042768879110647442ea9219116a49840d5868303ae07541b283170b021c4c169884f10a21bac3ef88af0a5a1aec154c5111181092e15488470dd6092c13888ae85c3192400282e09deb0c945ba8ef524fd0dde32183772425505617e82d905950a3e1478b228c4b0b2c16683270c49504e3f39307007e0f8c09394118a4a0412a07c0ff020a17b40bb52758cc2193248dc2cb059a072448d81ca88af07dc93a40dd81ba087c22b8060a81b1ac43ca427d851609f2a05cf7b221e16848815225a44a1382a04c6b306960a0c122540780560472a02c567139d4fae62493eaa8071acc120540185ae0bf416553ff86161d9a607c7cb0ada0c2c60786c8a7f34fe42e553fb85f200ac9fd82ca836f09e40db53fd805a1a2a1bec37d02b14fee17d832f02394fe62e385e31a354fde0ac839f059d06de10281b690bf0d7c42f53f3867e0b222f9c5f302ed06de12793f30c8e190c0db485f8632217a970c02b25c108f61aa823ca7eb0d2c1ab87b8a7e7093c13c82408917122c16653f18a3e000432a83fea7df020427e809f0d194fb6405886925020cac328877e9023191c4088480a7d7162c4074b1f8d522c7a1ffc3ff256d2aee55d872ea7d3122423853e782d602029f2c16b02b50ffe1ff89ad0a414f8e30583ce94e34adc1fd858b14e14f862168cb6a7bf427413b903aa0ef09bc1399076843b0874473526384e2498c4b940a7814e0582869c6570ca6434a135c42f04d5112e327844a934713e44d141978f8a065a670c70119c119fe016867ea2e74ddc8b94f8d88ca3e329c3c3d5270d232e01088ca888f198422342a58cda0a923fbc6af0fed1d2e380874aa797194c9e5472b8c9e1caa3e4c0270f91094e00b8252a5c70f5c9515249802e4b8a5bac6b12491017e00e805e963719845ba4a9b8d562c6a524c661153522363358a48900b2014013888c872300ac1c8405b8012033400e805aa7bb0f548f753db82d605629ecc0990b3e0cec0bc8160a7af0b4408253d587aa001a9e9c3d323dd4f46353913084fb09f40784b3d85822cf29e7ccbb0e3529f621b81fd14f94f3600b800b1add4ba60fc8d14838b132497441b7838a06dc0e34af98ca62be2533c663042a299a9cad00b0d4e3f6a225c65f0b3a112c9ca53cb8006001457c4971899600a44b853b587aa1e6a448c4cb11214dce0149372a5fb4ed497e44eb8d4a13aa9e4c42d166d4f1e35386a522654bf68e891cb08124bf40ea53758d5e4dd2988c6af26212fbe1688beea2f319a48bc53c58d4a452a558c27115614f0e21681f910b12c561058b148dfb140437e53c18d361bf616086fc955b3ca43518f088f5310b43d48aaca77f1aac9444af98cc62be2556c82510622ab29ded1550d4a42ca9ddd26115593e367c68faea773233c34153b78b4211ca97ec1f325f94ed637386c492c7094c4b180f0a76749849135173a2e642e29d8c4891c6d4ebe0f981d6a75b43343529192a75743343539166a75302e46cd51ab8d4a46aa9d3d3a321bd4e968bb86a323554e8e35391769f1b1a8c7c653a184e608da52dc4890492296a97bc2d125ee1cba9cfd31f0e5d4e76866870521d14e6e7da87051f2d4e66123826926c54e5e41881d68eef184c3dd4447888e1ddc34a4971884225c496853958ee204b434d82c117754e4e0bb810294ff1da453f425384a62aba9c8c27301f9268e315862309fe171c23e48cb9196268a45cc2870d5a22e29c7c7710e5d25c663284cb12e22d2290dc59f08f92b960b9868c94bb09540e5485d90ba21424d1ca5d15ca08244d181ef03920ac41ce8bff01e12be690d820b03922be40e347c989aa0a443e48a76a71b1cc4394938b8662) (ReplayFast.packedGroup 6 0x2f4405c803b084e082c21a861b192209bc0ea8039126500ee43e87ef10f21f8c0cf819b017200ec01e831f039e024c04b89410c0a0e2c09f817f082e0bca0b4cbe117ca2ed45bf8beb02d2102c43c921911862f7c124841983ee06920b4cb7f084e2fec217861b17d101ae1e483b707220a540298199033a1b4c1858a53115e0b3c19d8a9d00d62f845f28b7f17d605a4253832123f63002190c63907921aac332847f0dbe31b49614169881a220c93081d711861f62035c3c9076e0a5454e8635077e18e4035845b08c2197c65786d90d5611e4131816900ca50e45eb406b87920edc14a8a9d078a2524105861b045201ac1fd847708ea19940b49439193231ba0b4c19f03322602035c9490c6a0f140cd83bf0792067432a82630efe04041f78169064227ac4df8a4b156a2a44035841882d3067c0cd819d12ee264c4a18935132a25a403583690bba00e42c3832302d10c860cc819b033a022c4e88a09142226ec513832110c111de1ea864d08ee0fea30dc65f0ca21b641fd420b953a0f5449c820b08f2186a4a4c19f03322644559808b1449186e31a862f0c3615343d04939877e0f24547820b178a197c36c826300c91b6623b8c6c8da72a741e483bf0da6230c12e46d3833a18d4313819918f60f241db8391052a014c1ea819f03361b4c5f08bbd0db211d4003923702362e2c05c894912fe01ac4d246d987aa0e440cf8199000e48dc08d8b8b0db202e44ad89a88da7067431a8627033231ec02983d50da6001a44ecbcb01ce2eda032c19f0332066c0348957113a2a4c03289ec913b022c0478a348da70f241db8391052a014c0cf8199033600b400f811b0da62f945df8b8f0db202e44ad894912fe26a4035847513491b4e3698bfc8db3067c0cd89f11312019454a46d3833e06640cd826f13e2286c4c48a95011a01945b08bc68383039c61740538c4e06640cd862f00a6171497585c282cb230c623405399b214bc0be83910b3e0f140cf8199077e18e41e483b7033a014c642929b02ca222c14a8be50962070423691e91112153c8e891cb0242047c20482f1003e075c5c78037007224e20e0c19f033612140348085177d05961db83c5077e0e441e4929b0a5e32140cc819d12b1014e297817d033e066c31c862f02ca009444e81c1178e014c04241c1913a059401286a70a5e0f5c1c8859f033e06641e483b711ee02bc0038269052e129c36986d908e649a4326888f06761f5c166944503820924620489d913a06640ce816512b3009408e82f1023e153c4a3c025033e066447b928d015d22760b280250a5e0f5c0be839118b622745de8cb1140a49145c589fb18ad22761c8852f02ca00941eb859f07920edc44e82970f7a09a435384a70da61b642399269000e1934447833b0fae0b34a2281c1049230d244ec1990e7b00940cf80ac82cb1a9c297819902fa0e442cf819f033618e41e483b7033a222c14a873d02ca227462d8c0d0962224c2a785d9023e007c9228b8b177a02e44a3813f12b12276353852f0b3e067c0cd826f113a284c4b0848500d202145e34a139112223c8e5893d8fae340244ec59f096211cc63f888882cb14bc1eb817d0b3e2fac4338be902ca2ed42448961110e078c8f18a1316fd05960cf819b033a02142428961110e478c00881648e7b05f41e483b707220a5439e8bfc8fb307dc5ef473d8c4e0edc0cc8c0f287a1ee431c852f11161a9c1eb83910b3e18d41e2819f033618bc0ce815906762adc2ec812100fe48dc1788bc326ca12c4934826f113a31dc5c58bbd0e7a24f43ec849d18aa1dea9b2cc5b250b4d945e04bc38d4e067c4498c5b178e2e6413780b913112ade353852f0332066c31c819d0a9e224c62d8bc104de20ec41f91cb03b2480c1788961023a22bc242806900021a345e349fb8c6a18e420089fa953b05f492249fb88b62f0a4b5c19f033225ac0468a0a9337067c0ce8ab68f7f067c0cd87bf13f6266c0328a9c90cf066c0ce853d10cd47a625888e923d211b2672c53d0f9531a604b928503a929ae5fb8b9f18c6100431a8627078a067c0cc819b0c720f246728c6908c208a40fd896b141602e40468bcb14d61ffc26d544783ee302aa21c1f703a92fee5bf843517f532b621f8996994b067c0ce805700b207cc2138858984f007c08f4baf975e15b45cf49ef8c4e06640cd862f006605642e246d38c4e067c0cc863909b61b4c05649cd83320674a21493d833e066403480b912ad01a60cf819913de01a449e806b129a02444ba493d833e06640cd8941012224f2034c199033601a40468067139927be4be806713dd25f60cf819b12fa01ac4a34bc5878a0efc1e483b716f22f1c2178bc4841732b46138ca483d7082c33181eaa88b1a9c119544386160472a20c435287f1dac3b74cad984e32b421a8b94a87b0d642df8032993309bc64c543b95aa4d968e68b2ea51b09a49b24c7f833206748e891cb081a07642a78c7e93df06640cd89ef0116275255bc01f00b128561e9928c93032adc4c0808d1429327e0cf819909aa327aa1cc3c5077e0f241db827304ee4a6a5a0c6a51681482e9058232a3eb09bc9b14cc1981a31ce0738c62969b039c6234a99896e103203dc07b28722a64570c00b27a92a6600f807a93bf002c5a6407b82fa0f6431c862f15c20efc1e4807b04cd272e505813f13bd)))) (q (q (ReplayFast.packedGroup 6 0xcc19d819d00ce0c2c4e68a53000200949228bb5178e2ef45e4807d177d019e1c8806500a605f401d8033067618d43138199033a06940339245178e2ef45e48bbf00fa2ed4012811f000e0f5c2b94067834a014c0cc803b07220194019833b033a00042ec811d0a9e0bc40088066834b06640cd803b02b601941e9852f005a001c008889c80cf2f1c5de8bc9177e01f44a38bb480cb18d4313819f03320f241db819d00ca009408f8391139a019c47b8297193e02a62b980a587ae078a033c199033a014c0328025023a0bc401d80330676029413480a900ce2e745c580ed8d4e2d42033cc6b01520f241db80a5052e230c1e28221033206740298065004a0474178811f0a9e230c0be803b0336056c3de8c9f128e129c620824903ee019a054c3c9076e029414b8199033a0194012811d05e2047c2a783c5077e4a6c64f8947190902960cc873d00c9019e019833b033e06640cd8a47140e276c4b2806702862c0460d4065918605f401d803306760f140cc819b07920edc05480ed00ca2dfc5ef8be507220924353829504422f8411a81f71072291c50389db148648642fe814d0ba609b40d881a480cb03b4461817d00760f140cf819903360efc1e483b707220a54110806525362e3c61c81f7017225bc49f894b12ce25942e98369028617f413a86ec80cb0f2446183c501da0e4411083b7052a02a4032805302fa00ec019833b033e06740528c35170e01f413780b91882259c499803904ba10fc4c240a58d4e067c0cc819b049208d441f88390fd648641058b8b04de25d450789e500ce0292105c2490c4e067c0cc8639033a02e41058a8114be25344988965012209bc242897d18ce00e426d843f0f7d03b603288c3078a067c1e4819d003e003c4cd805708aa0e4411140a980ca230c029817d033e0f241db8c8917e231141c88249052a317c137820b26c62e7466a800f08aa266a032c0631186014c0be803b00660cec0cf86390c5e0f241db849d07220a5405480ed00ca129c1c5831f1912317c5ce832118890c7e244831e8717067c6408c57172a30f4190c26f04150c7e1e483c50442067c18f8c35170e30e413780b9130d0c7e1e2819f077e0f241db81c125362e3c0fb80b912d907061248b0081db0f241e282210c5e18e4031849d02fa2dfc5ef8be117ca2fc45f4824903ee122452240a987920edc1c882950c5e18e40298063093a230c0be803b00660cec0cf8199033607045ef8be517e22fa41248a5b091225ec54980a91602056c07641c1833a0664029801f023e0f241db8391052a18bc31c8063093a05f4313806509b6103c075c00b133501f635384b104de2f0463f883a80a7230c01d8033076e0efc0cc819b01d6056c1ae86af0c72014c0168627090613840e086d50f1a18bc0008481285e49142528635003e0f5403e84610c824adc4848725078a19943be9422838318e41ea80eb000200ec01983b7077e06640cd815b06ba1abc240862f285e4914252864d07de1e8203ed43700fa1744636407da86e01f2075c03b006606640ce811f139a0edc1ea86350c4e066c1df86390c5e056c003835d0d5e120424181c1099215cc29083f101d509760fb81fb1895070601d8033076e0efc0cc819b02b60d74357848109060f54003819d023e014c31386390c5e138420d864d07e603aa029c19f03320f241db802511ee02bc2688391052d00ee0cf819907920edc1c880530076009447b92bb015d03a6461886717be09ac5f4403b8076014c2dd8d0c80d3230c4338bdf13322fa201dc03b19d206740cc854f024217640cd806902b201ae163889480d306740cc854f023e00b4090830b038215540738c16807700ec005803b00220e44029806901d201ac5cf80e7170a17045d940e9991a039c60885c1194101ae0cc803b07920edc1c8829500a6067c0cd83bf00d60cec0ac80e901ce2f74461826f04ba302c5db820b817209244ba40e9878a067c0cc819b077e0f241db8bf7179a307413780b9128205044a7406b83320674000811d139a0f140cf819b077e0f241db806b17ee2f3413780b91282253c4c18797131e04fc0748607072620540bf406b85e2167c0cc819b063e082c07382c705ce230c00c8159176e30546058c2b00d64d0a18fc63d0e0a4a14603420b8b3e039c1058bb70b822f6a105c19b033a230c08185250a3622648e5806b165e2f7a035c897243209245a3406998c6039c60685c118f900ee1c880530b3e18d43138199033a01ac178812118f622bc2b886c905a20b3c54e833b0076318c6298bbd00d221fc44d87a11186149461a851b02d309241e0406998b60b441e483b7052a2a740b4806925620c82034ca9918dd00ee0ce86350c4e066403582f118f622bc090873500762ebc0cc819b01ce2ecc9758b8480770e44029819d0c6a189c0cc806b05e231ec45781210ae21b2416883c9076e0a5454e8169033e0efc31c803b190a2f1c13780b90416261422d84610cbe1b64657898708f2098c034420b833e0f241db8295033a24cc54e83c5084e082c01c861b0452259a01dc39100a6067431a8627033201ac1788c7b115e04842b886c905a20f241db8295153a05a401d840d0816129c25b8427041610d4190861b19f900ee178819d0c6a189c0cc8c7b00a60f241db8391052a04842b888af153a1cd40cf888324c2) (q (ReplayFast.packedGroup 6 0x63e07089c7091505ee019800f088215ac20f84230c8205ec95b8ce30d2e13dc29893e282fb4d7c540417b8c8210441fd4165801e50c20a1c53f05ce1cc20a0c82725b5046e005943081d709243e9920481530924475408b89624d3a03ec00b020101ee987888680db12244b0406ba47e2b52034c59f241d014e1438aaa80770cec1e04039827e01b201ac357059d00ce01a803b119a06640ce80330616303c457807c806701ac01d88cd00720d5c01982cf05e201ec034927f00a609a464d40698c4e18bc1ea83d70b89014e1c8806900760d5c1668b75134e091c93f82d10d6201ac01a83bf0c5e0f241db8007004a0a740298ba1035e2e1c0df8c8b0f4a05ea029c39100d200ec1ab82cd16ea269c93f86b100a6109c31a83c50f9a1dec3668c1e80f701ac01a803900d200ec1ab82cf05e20b341688b7524fe091c0de826906c62e1a034c053084e03aa01cc03500a6109c0758bb2806b0e4401d88cd006a3034034807b007101a61c8803b119a00d4606803100a60f141e488c300d101ee02983910a5e219c62d842f18ad00d60d8803100a601ec2978039006a0664016852f07a6014c21383910076233431383c5033e18e431783c9044208a4330865308424a8c2e38033080a193411d86ad265d00e6029803b119a189c0cf8199033618bc0ce8037007224b44978143028224ec45d893680f7014c01d88cd0c4e067c0cc819b0c5e067404580a9006e00e4496892f0286050449d893706ae171c03d88c3188101ee029842f00f502a61e48391078a00c405488c3044102a601a80528117014c0fb83c907220f1401881a100d3088401ac199033606740348035136e04fc4dc4069833e06640cd816480a70e4401d88cd078a067c0cc819b07920674034808b0062230c110805300220404040818f265600b460b8c5b188226ac0fb89ca80a70f241c883c5011600c4461822100d2067c0cc819b00a602a408d8bc718b6310405c81f702cb24fc09f894a823702a41e283bf07920edc297811b01ce2f3208dc053011602e40cc819d005a0474178852f0152230c1c8811b18e603a60fb80e8823714bc5a640e9a5ba075a054c08b00a6230c0348391007623340cc819d181a305c5db8c0b005a02e40fb811d007a0bc43f3939680a701a401d88cd00a6305c0548bdc80a70f241c883c5011600c4461822100d218d43138199033618e40ce8053004a273408f80a918b631042b981f710ce116c4e540a9804a0f4c054405380d22fac2978052815303a4003408b80d2022c5cc86350c4e007c4e6819d033202a408f408b8a5e4cfc045803a81d306640ce802d023e14bc1e9803b033e18e431787bd11ee103c20d81d118ca27bc11c823b0f7e19341f9849c8117233403ecb8501ce2e7a034c08b00fa06640ce806905e20474090854f081621e48f180010c6a189c63d88af10ce1e8418e8b948117067403e86350c4e066403482f118f60e4408e81210a9e102c43c91e324320b2c16880011186219c3d0852501160f8c1058c5681170f8c61e407b9186219c61e406980d201ae1c88c6a80d309740be8199033a022c2a785d9023e00940358bf70a3e149444a82d100d101ae0ce81990116153c08f802504ba00c40be839107920edc03588830812129c25884b700f603a414e811b10ce29aa08dc26d007503a60be803b119a189c317927f10ce171c6768cb5199d01ee12e839102fa022c2a7806b1106102425884a7033a066408f8025024217640188401007618d431c83c9076e116c547829d0d5a129c018839100760f141e488c3112a0884163896b048607dc6228c3d00f611fa035c19d033204842ec803b119a189c317926103b2075c13481f724fe05944e785c900d61e02045c25d006205f420086350c72102c42c888303ee49840ec811b01d2022c22d886702c9022e0cf8199133e022c51840e9834a03a45fb411b84ba069403e84010c6a189c2b980e90c6a1004313807d0ae6102c441926103b209a412e8859034a00c40d8819f0332066c31c82750236219c22d8a8f11164f540e880b9128a04fc4aa427583e6097401884010c6a18e44e0886708b509b63568b0a84bb05f403e8401072200ec31a81990c72067413683d704ea097409088af0a9e2e2c20586cf11062ea493086ad03b209a44a484611616116a13ac40100fa05f413683910332067413a8b7f12b22e2a13ac3d7001606740cc801f023e153c1c88c13194a2f82136c6350c4e06640ce8573184e2e7a12ec199033a09742a7811f003e2e9212ec3910076102c441926104ba000400f8b8b0d9e07645d482690d5a01ac122425da656100431a83bf0c7218bc1e481e316f2230c433826708b612943df41b18076233461241a5833206740128c3b128d05f603e8401072200ec46686350c4e06640ce85090ae631ec08f82f1003e039c6068b85185e15540d8885880fb00ec4668199033a1cd41858121115e01f45c280e7175d01f60cc8c0f00fa05f443c92190d92069416888c3188e082e0fb81aa834b0664607803b00fa05f443c92190fc6273401280010d920b4446680e717ba06945db80b9007a06c64619446834b00ec466819f033626749228c0b048e10620bec39100762334660407d83320c2c0ce8cef0241019e1ea81e280cb12cc35193b680a7039c5fb403b87220194029817d0076) (ReplayFast.packedGroup 6 0xb2c19d82f12509283e17186c894133734503c6a71b3d27fe30485c893f70e541cf815893e310b4919421996ca2d0c57e41c781e20f2410c81c693df46544f6c705236d27ae8948703221d27a617c942693c718c495549db8c1e276c2e385cb0156178c23f49798d4625e23f6c6a30fd9276e307930491ef05e46554275830623dc0788275183123de14080cf11ed1a2e16c868a93a30004453c66b0ad221964e7851f25a2342c30585e116ba0742368c66b25a21d9c30b839b0da230da094c3150251155e43288a70aad273630584f703a1272e6aa8f5d086a3d824e3c6110b891676328800f14922cfc212859d0b1617a4308844d03a111de3298477254127061e99274937f0e540e581c9064e0d8a4ddc27f03d126e61d883bd052924b6332892c936f12c420449ad848e49224d4c35711c30b3447082ce934f2cb45a9843f130718444c149a58a42147c2d1855d03a11a1619587550d09267e1e88019020a267627682ca8d0b1a144ff4585968212dc2c2499b856608841d9829493330acc14a83b30451265e380876b1a0926561249444932709c49a8490189661a8c244846e91c30c943c0890111c2006a4c8c2c72391263e181834b0591263600b82530392072c15c80f0898319bc2604989954209f455546f1886a1bc452f498789924c424c2c4891479260e00c83fb256e13dc2a44197885a20c46478bd5032d26062b689c892ff0bc49d7497d98a200fa4bdc42f1abd25de4bb842d249525de5668f7e92eb007c581496f803e002c097805d80ba015c283845892db16ec93b496b808201fa4b4c95b0c7d25962448e4292c710dc0fe81ab19f61a0a4b0d30b0355256e6479307081625662a792c107c5255e08b8160928733742df835b01f2057a401c35b1a251e66257934f0f311626647930709bb102426e83e0832f20c44148c8f0fce4c1c45a8409081600f401f83e107c61a0c34085ff0b1217540cb443191824c548e884308dd7129c988457b8002250a191c27319bd06ee0fe84350356207c8e887e5117a102c204803f007a1a04341857b064604a435c81bb0dd6200a2c3c5bd0b0e273a4aac63f191e331490640d181a202020dec56b0379253e2d38cc68e2f22dc38b41b18362273a4a6c56d0ad644da4a5c42d131a2bfa4a4d31d0201161e32185bd0b0d251e2c88100928b0754047803c928705ac9f749418c8a078a0dec1bd139d24fe40093928e47190c16387229277182c00089e307f213e426d851f0b4608ea49cc9cf0b0f161c29049378d762dac6074935860e27a2499c2cd1986006a498d2f9093a2932497c2c1064e03c246ec8dd019524b63d886a90db916a635785a892370e541654905869e1e541d082ce85370ec41de829a87e700b421f8b53165a2c6c30884bb07e6074424883f6874b0e943dc43358ca232b49188c9d00020cd45868b2c91d70e541b148e3800a22fa466c63d15890b9617292069187191432486990d2a0acc19a80f0909f488c26f826089a70b0c427445188a2265a16ac45b09a60b5245dc025265522e639e8f3c913b17a427f81d0833f140c0cf48999ff242ac44bc2491cc515962b289ce87233b1483b904086df0dbc1cb80f085c3198c01583070c9e0e44170864c912b00040d583e305a25042445c4af04e249a2433c70513e648ca430c1d9239a5112297c53b0a5d214e25b827718d120563808cde902341ec0fe8fc4901f060c08e47f78a3a1cc23f9cd6f25b235b230ac6150ae51f6630a88ae8fa713dc04147bfa82e06323ded0130f5b039c79e45a98b5212023d0c2491c6d1e5e0c181588e7b384c1248f628ddb42e4244909a87570eac0b343ff803214f41ff415d8b7e4be40ae8a208db323e45268355079a0b64121839d00350bfe14387f30cd2091455581ed16460bfc1b146d58c160b52369c66f0f5a342c30581d08d9f182c2f085310836074411c8b3a8d9b00940c1811e8d77303c2b68afb02ae273a345c3550f02006c675467f849206b231dc5250a9e507a31cc661005a26bc671856b063e2c6c30586351a16169c0e8437d8d621ab43dd4345868a0df231bc12f023d0846106821101e10a8635482a0889b13dc22683fa8c6b147c95789ce8c6714ec1ff462f87760cb4a07462d8b1615ca313c26f01f9186e7ae80e7214d181638188e910f221fc8e891e3113623041f2846b26851776357897087ff0ffc28f45d9a4be07522e8c1fb16950fa61f4851e806700cc48d42e580660b92170c03305c10ffe01983fe8b9b00cc35d427d806609f22e2c03314e1152601985488b0f00cc9f545418066203a297c03327e113860198810893b00cc77a448f80664ff2245c033244911e6019942088ef00cc9e544758066258a22ac03315f110a601988b886d700cc1b5441b80664df220cc0330851105e01987f6881f00cc247440580661a2a1f9c0330a810fc60199242879f00cc2e643c980662d521e2c03317c50efe0198cc8876f00cc4d6439180662d8a1c5c03312090da60198aa686c700cc471434980662b1a190c03310a5006e019801a863f00cc33f431d806618ea13ac033069109760198636847700cc3194239806618b20e8c033079d03c601980f0837f307c16641bd805a06c6019864125a2182c685851f19062b3a0d2c48d08fd067e03c8546833b061c97d419b8aaa2b120ccc63d1551))) (q (ReplayFast.packedGroup 6 0x2e523abc027156d0cae28f82cb0e5a0cac3ab87d49857191432086c906161c72613c015092e0fe2612c641159930762c88ac69837009405a4c19865a0dba2bcc32f0035155e2ff84030af2155a60bcf2522a212c48bb4c15864e0cb416540df8a06037a029c25500a53046194832f059515ee2bd932a981b48b45974c0b896609cc9344c07869650540784c038c8609044e182bd264e2a6c1334c018c86470a15bc6550ca20adc3188b7897ff19bc220471d8f624a04434871d0ec12ff61a982cb05f203c25fdcab301e20b645fbc2fb05952fc6624859317d7133c0e84be989262c925f2c4cd03a12f8e1998c0297c312641fc4bdf876608aa5eec5a126f12f6e32b911c8d8b234c36246fd904e4eea03bc2bb00ee4c4a34ac69b0dfa1a525dad3c10d2926ae4d58bb51d7d26ae9ef826f04e6415a4aec5a303a124ae0fd843728251c9e21a81fb117a1c9a473c1f712c1237e2f1892b0b9115fe30888de87cf37f41248eb285ab15fc1f389ab00520b52188c31112b91b4e2f08b5d0da51c5600b865305c62c5c47382cb0e2a072a3bfc02d0cae1904185888d059615c43b2875d05ae1dfa5ebc1fd03551c7638e8eca8c0b149c30242d58c460b52095c31502552de61e893ec95770c0c95c45458a8a2aea51bc701146d067e356819e96771a8c8f64a4b885a0aa23e0c1a10f81201e2c18806833b188c0ce4983802e292a220c44113050fce32883f2933f152c4cf46d3805e1b4a576c34d27ed06de00b81b694671a949814181872606024f6cb3b0bad028e30c80a2939b16f493b47ab8c0e1eaa3b9c0110ee504a62be812893771c0c4f649b3804e26ea4d3c6a52741243632889a68c6f007c31b48eb87aa4efa465c2e7284522c600688ca913b193c9c742a580420a9238ac32711d51ae626a8b788c070dd457645d78bc627322bfc593113913c633189b2851f19a414744758d5a24320dbc1b708e90e3638089a111621dac97f87150e961a0c27885d7071a15fc206878b0d72180c5194bd18eca184c3b04bcd92e61f5c5a0497d886a07ec4be8ad2979700ac183812297930f443004bc7859603d408e444d8cc211325e2c6b303cd2f0e3539072977f0a6415a86bf0539128628184a1093601d495b4bbd87460e7408e40e181c2016227dc4fb0dc906063038180976f13f49294bb5976a3b9a4a3c58b128d2ed61388ece923f1a9c90543c5815e135c48f40e183a2164407080df057e0f125d9c527283d2ebe0fc8ba4975307dc5d2c249088d2e860d981a8973f3c0477284891c012e76085870e961b0acc14b49299eba15547af4925863a273a48fc4c503a10e669168522831b183c1cc81570319245e1cb801a9227039c6ae44ff87a20f4c27f845a8d83001432481ed123e24a4492891712261b045864ac78bc618240e847c3960636bc0fc8d8284430c2c57d856d0d1e0882274c4e9061219b456342218596273c28f82210ece197c3e14b99806a127624e842a972b0d541e6893304851b4601683d306162bec33586d10c9905b6183802b03064fec0ac82cf069a03c44dd827f057e02b20acc16d068205621fac00b07e92e3e00493d2860b2e3c8098b9520521c04816902b02ba0c143e5856d06161b2460789cf01ea183c95a4b95971e404c554c3df05ce0b2c089880185ce0b341ef853f1142040c4008aa90bce4c625c7c7050e0640ac5189028829f12cc0a78978880b00a42024b8b8fa222cc27c8548886310b42184b8781e20f245c2c21703852dfe1aa88e0833f0a34120819f01612de601491bc96eb0d541644b6390ee209c43791cb16ab075c5a6d35b03552b5613791dd15a92296017866f03d9115601584548ee705ac03f4447a67647344c943358cc210fc3288695088e1dcc2ca8334912b1f8c90c91e3007e049c44a444d887e1132154c4091102474415446338caa18ca403c31b0a5a201c4524b3b8c4218a499940a387a60f5405184da961b0f441e987c116192cb61608222961b2c0c3f98437085e3fda581cd6d1fce07ec7dc4b018f7e047a57cc39f01e1217e7dc8fc1085a3eea408c1f703f236723e0c7c11022363a3e0c1f703f2378a1c3cfd31fb6149c7e640bd8f820e1c05e885e95db1e1457647ab87261eaa2e2c3b70c12005424b85c4959f00ac1838acc93a322248e88b388987130c014843b083d1b8e24681d08d9f07e44b04221859e1d943b186650d1d04b63b886430c8e04b434d82c10441122e37185710cd627443e581bd19c61b3c2454acd85962b1e55b82ce834b12ec0d24ac58a4e4c923bbc7650ec20e6c3bb4ab7a83607c45ff836e956b19441ff4ab385be0d4a387c16b0e1d2aa628e815502052a9e4e785210ac62a8629a81d0916f1c0445b88b0937f006432c82e3137e0b2a54ec65507fd1fde3c287f6952b0c2497c4a9394061e32397c6410e5d2a4627c8507015d2a3e32087650e3a0b2a4e3c7011b452566216895915b126be25f847e889b19442118421089a19444e3448b805a2d745788d0b135e18e467181c51122343c2d1848a82f7008c0bd4a71825e017a535c54f106915062a089ce94b704bc4574a4b85c600ca524c58d0a3d291e2a78c58948b15ec23f4a43804a281251ec2d10d91260e0118cf71306108251ac5e903a128c617386c8944f17b42a64a2585ce0b2a1e5c65d0795286e1738a11859a) (q (ReplayFast.packedGroup 6 0xb2c01a871d067639147438ef1239a471a10cc2f103f213242348e630a9e0b2c1bf82d1191e06ac40f91cb03aa086470980e718b239d210cc269156e0864722826f1c0113260fc8e4f05960b440d592190f1619140dd849f83c63492234c1f90c8a398c1bf8c8f15a62e5c69743db8c820f6a211ce7f0ca2395a02aca8100aa3a221edc10501fe2d74513437f904a20c45aa41b1836239d40aa85f90c8a078c69780e71c260c6c1bf43b985e234521bfc8e705e24be4746431b85a2288474641b18f3e06c44a08d2e836305542fc81f70362149428f854f14f6092e61b8882836310bc0aa85f903ee2d9a0aac1551a5e007c02a83d90ce6196c0aa8d2f001a4b520aac0551d1207ec21b8155106220a46479307116a1c6c25586830a4a39d43b5851f12b23a2c2b48e6282ab01541ec86730cb60ff4527410394a60cdc9c140558c861904383864f265a195c2038bcf17a60f6c69781fd02aa0b446128e3700aa0c6c12581b11cde25c47008103009e4d1c134826f1d0e39142648c030dbd040e21b81fd106220a43f39307116a00fc38d8a8b0d06049c29284850ed2040c396837f0ea64dd42f9431b87720152125c43703fa48ac5ab88c10c7e1fa44139261117a4c1c01e803f168e293c3408a8b054e13bc18d836504960e243fd41b187b634bc0aa82d10d4e39142158e8c80ab015438383db1a5e309471b864f0cae08942038437265a07f41ec8e6308ba06c440081c523be39bc24f846914d101563838407184a38dc1ed864f0cae08946978437265a07f41ec80551cc6117440081c5036239bc24f8a6908d2271431f850d12b639d20d8d32d0e0e101c1ed8d2f184a38dc73181c5094e200421b864308fe16240d88485106218fc72286f3045e013a0e2c3170de106c66128e3710021c1c20383db1a5e10dc996864325de1bf464793070b122d5c65b8e6e80ab153c0d88e45005a0f6c697815505a2193c1ec864115e2108c314859916ba166c39683db1a5e055416886571d1a1e7449f884f00a906c62a78707080e309471b83db1a5e4cb40fe86430c8208b40e28e01005225c445181b11d0e45cc73a82710a2e48aa0e2c707080e309471b83db1a5e05541688437265a07f413781d51052284435386a51cde3a1c44a81c487b70f6c99f8e6287b71c1c203842d187a39d41ed854f0a3e14941f1886f23a22d421edc707080e10b41ed8c458a4a4c921edcc3d1cea0f6c168832b8a42193c166860306550f6e1ed932d035607cc61e8e750a3e100432783d90abe25ba1edc707080e10b41ed4c3d8e0e101c216932d184a38dc0fc8c3d283e102c29288792432002c09793d7035530f66128e370a1a1c1c203932d186b07e4617c42d16cf2d8c1f14801a65a1c1c2038801164239d25a8c707080e2b642a783de964307e461b8b6314b3220c4ac48018e0e101c99681f90eff10b461b8b6311060f8c2858ad8877310041dc879f1ce90ee632783d90e0a1dfc7454155a65a1c1c203843707721c1c996840717ae207c29288011cea1f940fe80310cae193c01f812701ce143c7098c2505ce0894166810302aa2962400d32d17ae207c3f281fd007e049c4004a81a68a3a223cfc1bd1cc50d4e3cf837b06a5267e173899e81ef0d6451085c101ee057a106c20d1365212e1c5834b1095274e16f922091fb12dc59589a6913f31540ca854f0b3e224a235c877113e4d0c3818c3f08d62d5a3f8cb1912dd1dfe2b8877f06162a3c32d46bd85e20cec5a845f99cfe194c7124407828e30bc203937f203a30942fc936f164230d2203c02d028e1af4617414798724e04203936122224074244814713a64db412487f126fe008c61a8a810fd6316a3f8d01d13a64db4124840726c244442448c39270212c40e087f1067623f444349d3828e101c9b09111091230e49c08c4526fe12c400f8ba31869051e0a3937f18a630949b78c39270209bc5b3414798724e0420393612222122403184b1174630d461e87f108da4db42cf8ab7268205442d08147029a4cdc5b58521188e03ec5e382c713a530f6203936118724e0425891111112221c8e891e3081a0f942a78525187930ee0bc8a5a96cf101c9b09111091230e49c0901d0c821a9c124899516ce20fc2588a2326fd30e661c8c3a98bf09a44ca4c399872312461a4c5b907e20942039361203a315e35389b1849226c2624c645107930e661c937f1892314e9b68c45988a039c55b934098a320944188af6989330e49bf802927a64074888840726c207dc62486a70c82312e244937b240931260088c2e98734074590c1f7186e4444217840726c2220c43b8cb714f60f8c5ab854f0a4a142c28f9336880f2c849b68ab72682250461a80e7080e4cda590cb211871311e166800b025e041498d80fe988b06f499b4c4180124f5201cc24901722d1c137881f104a496c3f5803901252c866209381203a2c8440f91cb184a4dbc0fb8cbc9643101c99b80e726822c8461dcc2526dd2c8680e8645168e07dc12481ab185e0b445904407987621dc44191110c8606f42034c41987621dc44191110c8619044b88407a6fe10bc1f083e3090a149423f84a7080e153c61ec51f0a1a4cda61dd01d184a4dbc61b81f71873019c61a4c37a4c2209c5aa4c359bd2193c6f04c2f9d12193c73f4c2580560c1c6124b9585a2027255bc64324ce) (ReplayFast.packedGroup 6 0x1f5c16582cf05a20cec68091d504163a8445c8cb11abd00ee16582cf05a200ea642c8651f21320e01a8f6299030c7c7c848e785a2239a543c11d150e048a63fc43510cd2436017890c98fb2d5c3c59301104e22d429292f7035531ee2aa8a7a98ef0cec57d49bf937e2c5a5e8c1f716ae2dec41382f126b22f5a21fc43f11190df65e8837c820715c408186d090af215c919438d8356207c411921923a222f447888c70719263e2aa843515a6215e42b92a6931b0b8c4c7898c889b00b42264c73896e09dc2ec4c71805a2432637c265003e04bc41a845f0a9e03c45628601843e1802636c0d9043e015a635c5551765227600682e48e33227438c872a98d310bc2774c6783ee23043c591cb2432303e0eb935b04151d7e32089828443273c28f82210616303c940875e94ff11a453f81b28ffb4a9c67d81aa8947082401084a3122e07a20f5c1eb122e1ff2632c663159d15a68e891cb081631c40eb439b8abe03762fe8bfb025e03721bec76107361e1c1be94288ac719041ff43f78ad2158c2ad86550a7629a41fb81d098c74f3c5274c618e3632ec0274c5b8836107a432c56b005a2192629c307240d270632789c0954f0c745534a9f85d22a7a623c527116d30f659c84af23f928de2aa8a368c771c0c31d8f3507a223048e887990812219c2058f3f094e3d0c2a782b710d1306e61588688c7718fc983868688a7273c31d8520889f114c227486190c22a82601c221139d202e33287b11016165425d4b13895e09c45da4ae78e6a153c5738b128e77220c9308879116a07ec527873b0d052c4e3a387430e722c4a5f5c8fd01fa2f962a781791019081616886690cc63eb47b48f9f05b203c4352878b15a2486466989a71d4e26cc10682051aca2f5c7a14be186ae2bea5e9d1b1210e28ec7d349f783ae10b44fb4a3589ee28d248dc91b05992f3e05c81f725bd2f060c380ae840f092410341819216206c0c04557a4be075a243c4870aad2ed621a91bf009d2e16184866d00562b3256ac24915a92db601283d326552da607a812296cf3f4c6718fce96b3060c9ed495f96ca2db445f475f96d24c5a25dc75f12be1d9a0d2c43b097606942108b5896bb36246eb81f91ae50dd61ba839506b926964d285af0a411eee1cd87ba88f71aac23d84bd17c91c661ba87188477006411d4087802a021a11dcc590a7a08ec1fc4b598c860fea25fc4bf17d52d562b58c5896a31ad45a84421800211fc323842096a30e4413b8d189493164c5244b4d8b4631825a5cd1b04721f72574c53125992b1e355847f090212f437347a3958e2d223bec7a30efa0eec1988ae88f471cbc3d18728917f009445f4047857e140c03a804701c92cf601280b0960700a420f40e38a06038a578c02901612b261018ac78c8e22423d1c37b0f452a9600c81069543162c5504a81871609044e183b504cd0da673a824920250d8e4708c15067e0d2c1b1836894d319549c685e50329294e00a853517c12906078827d0df21b7a1fbc43b256e0fdc00084f716b1289e330843f0ca22ed2227c44f03a127be3308b828dc7124437149d1a3b62d9405782b52671261e5a485e30405257632c83fe90c3113c1fd45fd83a20c74a02443993a22eaa19ec6a704de2184597928508720d84418838524062fb42fe833c8da719bc28f86d3139d24f6930893c928316f4270484f81ce3d6a3e1c7c31606213c0fe90528f73039c7bd46918d222cf23a5c6ab07aa2e0a340c04f14821a02373c5af12b90e9656483a50f721b7c1da929c8cfb23c445e876b0e9619f43d386e70175216e9a1851b0e0a46b2429d2c90355213e0fb8b028d0307ec3404263a58e098c15e86de840f09c48e78992840b081410380f0905f10b42c448018172214a2efc3e5261a21c41688cd3154a0b3201bc83f10721fac983921900de0f8401b81a88757177c1d547fb964a0a8c26885e316ca306c0c585c68e47190c39182ce8743190c1a782cf059a0e84391c723183d1fa62aa88e8878f1a8c1e3479f8e021c14885479d8e0227ba36ecab71352171a1b7c27b0512006c1b782428c2f190c32086dd23a6185c3dc478d801a093c5c2476f84f217e619f80f08be710b4433415580aa17e49aa81550be51cb676587608da700bc369471d8d4e2f02378cb4d0a451806213897487b7002c09783da82831dbc34182f111a20504165407d825e01f22aec78b16ae48649308b54884707f45a541038616040a02ac0551c26108c0738e7488470864200879e80ab06c433981a100aa1c1c32d82190c8a108c70080290c01108e2ae8ab71c8a06c42118e6f0d4e16642f9cc251c6d16660fc826f2455157602a87031d1a057473a4423956e391402a81b10432161c73a8703184a38dc0fc826f24561a9474689871d0d06c62118c25036238da0d9cbd703662b4a277c52710b50866612821888d307f421a89e715a5086671b82191cc50c6e097940e843311a410c85231062323c983831b12b20c6c23482190a4620bc47a8831191e068454087070ce6191432d801924ee14f428f854f15a6103420589a11a5e109c7458d070aba2b1c2468e6f0962304c700431b9cea11a410c86cf01ce0c6c70944c98c860d4c3c64219843211a671b8e7f0ca206c472b42199c6e055410c437f85b203c210cc2f11502086438086730c8a19047458e8d059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384253bc30714ed295e3b581fd0d051f26013827f17591a4601786b90f921a4452b4ccf8022504a64fc24914d90c2618480349687169466344798e023dda195c2e70a7e0caa14dc29b08f2296a599c4b125a52a3e4b98cdf104e0cec0d582d105910df6567837c93ff12bc31f920d191e476248dc42d0d4e1e1e204888110fa14948dd8b330a410df61be8f5088970f4432a92888883472c8e887b10d52075c0ea82f104d24a045a186e486fb327c1be844b08823e2c66a8a8f1f520f443c38afb18560d5c79e8f991992246c7b1478787a21e1c326491b999e07e401888c116ae20748e587d713fd1e1e57d87870e591cc632a854b05ce052448d94190e61336632a854b05ce47ac0a44cd5993e0df42258f8b1e7a3e647d4899f1abe32845738bd1199f1c0c7d24cc98d463e8a662c52f07a2493a405c80b0a3d33062588a1308e5239e17888e69937310c474437d993e112c32883d1088219341be8a8f1e7a1a8465d83d118ce326a65dc7031f652a3e4cf844a86fb3cf44cf843f156619441e888692546193435086c915f60c2c168833b0f0e0df43b387690a9e3d8c547870302d23e147d58e1711fa290c7524a8f98ce3e9438b8cdf0a4a09c459f8d608eef1ddc167444b88963ea2446c63f0a2a119c54644038c7e4c1c91a84ab241a100c9a146d19d3232c470545fb951e35722b8c30b0ae222342fd86d0994f073c0d549ff9ec6357c7098d0113fd31be90c92288eff07e43bf4a8f99623a7a3c1c1f91eba3d943bfc42d095e102418b8ba088973dcc2208c9f1e7a3e2c225878317c23e6457381f90aba1dfc7c048d38a220f8a3c1c44b08821dc6081857106162a3c368472b8d461a9c7b2444b8882327c79e8f8b08962f84573872b1f023e943818c670f06357a395c7710e561ec4978472b8c9e234a225c4411f162e6422587031f4a1cac4e0444b95ce319c56888c119a6472c2258f631a023e942938c231abe3a842448b8f1c25112e1e987cd0896357a3c1c30b282a31ba395c2e702921e0c3954c9f993e3e42396c6c906161cb49ff4c9f888208862b68220993b07e4642cef1105247fc90c833b11fe48a263bcf991f463e047b184af04e20c5c9b14c719de247349174bb1895e2e8a534c1f7085e319c61b895b10ee209464b870d035527fe6588ea091a72b9c7c08fa31ec612bc13888d3107631dc11b48d391a64bf2220c4411ea11a5e5aa8696888311047d448ef890a2542420c70518cd1a5e00c853d24ee147c2af85670b9218ac34b85e707f232cc230433583f62dea0eecc9d03ba0cd465347a78a7631540ca8a6913fd11062208fa68e9b0bc464f4739a5d211ae178803a888331c479e846b1f161ce422087050e9a2b9c7d28f9903f2265c2138c8503f23d8c2cc881d025e3a8402f8e128e9b1ac401a835705e20b341688c1f0f4e3e640fc8fa50ed61d3433a88ee88831c141e8865517624a8c6428441108132163828cc08e7331c479e846b1f1632ec6428739191a3312650cca100690ee61dc803a998b2e645738fa51f3207e44cb842703f22b9c1e88f631082166440e927d025e3a8402f82188e7333143808f9d1f0a358c0fc84350e76050439c8ad2998b330401a8ca11f3133065738cc0997731c42358f8b1976003c3198f90997732ec1e8865525462ec47cc8fa31ec6357c5898f8099770fdc7c84c719f4e11ac7c58cbb0e0a31c432883d12546324c4204cc198ce357a65dcab51f2132de91e922e996b148428f8c998b3e153c59d4841a6ee23048e88f811f463d8c59c84af04e232643a483c687ef0fdc62a456991e215a22c0d22905a221021b9c35d06e61602656cf611c2234045c78e9e99570f5c6588a711c0d11ae2358fa8994b12246114c9b83c6357a45cc48915fd1d3e6588d52893b358470a8cb11d4511ae7b98fa70e9e11ac45c8f3d093a326a650c2f106ae0b3464fc2d10d9d326e38282f11f163e647a88ae707311d3e45c846b0e9e3cf2538c48919fd29b674d8d591962383242dc1f90ab91d3e24e8f8b1ea21d3c7c88f99164206f47c0474f85e22b9c7c88f991ec61d3c1eb927d105220b47d1921919a609c49148903046d1d3e2918f9888d722e45368f731f4e3e2c3a7849d0e0a0bc464d8a7108d61a9c7d28f8111822314293855523a2226c611885b08ce1032538c7051e963d547a385550a4e13bc63486a70c0a308c2138d531d2a12245388e0688d714247ae89291ece31a42358ac51aaa49842138c8303ad326e38283d31f4a2b9c2938c23091200b49958e128e9f0bc47c58f51093a193c3828f6315ce23044788c9b1f0215542b4c74f0ad1326e46091cb07a61f348e08fa29903109c6414a6d9f4e3dcc7a88f911f1622e464082f1193612745738f631f0232647d286a90e024d9c4ad88c1239623c44aa81d9094e100c5364c9b85e23e443278ca325c64ddc7b18c999f023e8c257926304e22ae60ec8b61105a1d0c55c4c898676052245ccfa711723d42641c1f312e922e66448f3d1ee61c147c5803505960b4457388c116ae1e2c8e588270fae478c10581ab035a07cc45c8a2519063e9468084ab1abe32447504ae78d4e3d8a3eac2cb059e0b4416d87d515ce3e048fc8f9899133e2c6448f3c9923109c02d4c8999120f5c7c84c89806a28947b18c89191b1c047d24c898d4e23045ab91cb104e) (ReplayFast.packedGroup 6 0x17ec90c88f519a64744708840d103a09244ca84ad03ea08d40d681cf017a1d4225acf3d168a0df43248f8b0d6a1a8c25a81f917a2230456591cb268e3bc43c18d551d2e491c7ad44b5878e2d141be81cd0d6a19c45f08f8b0d463cf41e3837d1ec212d42fd8bac968b0df43338f8b19922d12565cacb00692d1679e885b0da12b4e1ab8148957310b43c34aa784d24b82515c26913ff02745f792e092c70fa47d448ff895e4d4a3eac1f325c11e6621a879887d32e641f4472b8ad60f7a368c3c71f3118ce1ab8a608ac719a43338f4a8a5f129c23cd38926010fa611083e8884b100463b43e9884a3cf41e3837d0c823e2c1f4872b0a5e18cc23c8563191a3e9a2b1c6330ac61a9c06386491e9219a47ba8a61013a0cec168832309d61b4223cc1f913fe1f5423c8d0d0e7209245218cfe8fab07e4353855c8c6719041ff8f5a8a5f190439587d511fe14bc51589630cd22a9c319800f1abd2a9e4778f74945719047b9853b18aa153c53f46d18da2355a4ffc6a709623304137859f197e1762297c73904923dcc2978a051c2523fe320872b0faa1a9c42d80c711fe258c3348fa292c73d246628d5291ff12bc906859f032a3dca063c6a70c7e323c3c588b50fc607f421a803d0f3220744db80c68fab19047ad853b0c663154007854f14fe3552395c3ff1ee10fa62128f3d078e0df47c587d512c60fa4353872b13fe28ac33488ff19f528ae7ab87011ea927fe21686490c7e29c44e28c8f0a4a26dc28f854f15a62cdc24e86691aa632ac74a472b8d4e07e448d855d096234343248739049222ec67f43e9885a3da47b38cf70ed627fc7a386690e563d949b389c5095e323c29283e893ff10b40fc855d0d0628ac46749639ec22d143538a711c2217ec7a7866913fe3e6a2fdcb570c92319c49e85fa8fab3cf421283c706fa3e2c7cc8f630d4e1f547a886691f4623fe257891a8fab10b420081f90aba2d8c7d387d507c60bc42928cb92785177e35382490912177a212cf3d078e0df4212866d0cd619947a58f5d1efe32747c14425884a3e02384cbf7172510961be866f1ea23e2c1be86670e563cf41e3864115721c244b1847919ee2d1467d864118e223fc1248ced19fe2d7c2128531092e2a9a5a2cf9f0e023e724b1c963168a3dcc29d8b5e968b2d147b28f750c661ce400a873c968b3d8c47f8d5e92c73dc47b08f9b0a7618cc5af80151aba2ea470847099f160df41e38f3d1572199c3958b450e0e1c0467b8fad1f3e09c463881f9049238643848ced171e30f4753470998c21c243868962968b3e2c1be83c71e7a2ae4333872b168a2f8c67b8f9d1f5631c40fc824919fe2e3c6868c3d94224d1c1688bf798de20a25f1c6671f323e8c0fc86670e56191c7b18c710e7a2e3c7508a11142625e48ff859f06764a942904b45968a33dc6768f9d1f5623fe13881f7009e20a48ff9219067623fc1054b459abe07dc7d18f63191247fa55cc6670e56190455c83ff16892ae6333872b15712d167ad8f7103f2319c2cc881d1aae3a645c78e0a957329c46338ad11182334c8e5885b195a35724bdc5310bf91d262aa870524990f1e1be865f0e920f1c7c58b991f4e19747d7865d0cbe25ec9cd8f8d1c1e3e5a00dc01b04891d261be87490c820ffc55c4199895e066255cc65d1f5e3e2c4bd8f730cba3e34257864919de078c6b3492985b62fda477c8a119320f7a3a4cb99078d1d1635189fe8d6f323c90191e0878f1d247c5837d0cba1cac330865f0cc60f1c7ab8f531c9e3d2a1e3cf8b06fa197c32e86610e923cf435b872b078e3da47d68f871f2a12bc2a58fb10e06319c93288ef1ac90f1e7c5837d0cba19843a4872b157224a47d18f8b095e09c43a283c692531cac7b28f5f12521c145a24ab999d20df23a4c37d0ac61ada1e3c271095e498c31f83c7191e1d2459c497b8cc23e2235bcf8b06fa1974330865f0cc625ec79e8ab90e563d247bc8f751eda3d6c7b784af04e21c142aa8b39243a30f464786b695733e2c32e872b0cbe198c55c8c9f17c63a247a94be38cba1cac64f865f17c63da47d68ea71f2a24f4441888f16ae2ce4289897897c719743958c9f0cc6363c7b28f9317c63a8a6c7c4af1d161c147af8e9d16a2363a745c63f16ae323c96b8f5f127a3a7264fc6610cbe198c7a58f871eba3df474d8be38e0a342a55ccf8b0cba1cac32f86490112327c55c8f651f5a3e4c382886717c61e2c2138cb124323854641920495733e2c0448c9f0cba1cac32f866315723a267ab8e4f9e9a390e3828e0f93e64b5a55ccf8b0cbe3e9c0448c9f095e19743958e0f0e0a3d7c13887458e8a2ae2707c4af0c92319c31f87f5191e4b5c6ad8de99962383a64fc65d0e56198432f86630c923d2c7c38f5d1efa3e0c3828c67193e12d26c7c33d0e8b1d1c3a28c3c9a331c046064d11927a1c045ab4d0f8e0227fa686cea70e023a92685c93d16ad06660cc85251969341e12484b499ff385c3808e1899fb081c12482f1007612d24bdc0a512f533ee7d687011f5533de7b487011ecd11e623c8f7899df10bc3c34ced9aca1c046b1497b9f160df432e8ce91f4619743958f73095e25ec3c34ce98cc23e025f1c65d0cc63d4c6338d608fa300648ed422b97c608aa198c77b1a220cc4165454b8caa152c11387d1084e13ca66ac53d0a3e326493b4bad8492)) (q (ReplayFast.packedGroup 6 0x3b945858caf032a1c246fe41958d5e16ec0ca874e8e13350c5d48f0e88f73b3c55a8ed48737039c01b86af073611ec3848651161632bc3ae88c587fe39d23aec039082e2312384c8db0e12105c729475585a2115a384c6af049200e46d685bb12cd1bd625b8b2b132511ee1cd80e711b600dc357847b1616105c309cd9b03ee23d223dc1cd0d5e0f5484b8d951c7a16ec4e486c303ee20044508533198e24dc4828567213a0cc42fe847b17f628d464986f5133649c21cdc0e7006e1abc484839b12a22cfc5858caf0bd21234309875d23150e6e46d839b0d5e1c24729439b8d5e0f541248cfd07361f3488385bb0ea90e6e1cd91088c2716ec0ca89c90c262a82484c0e711b6242432883ff218924263578709212d184e3098908932b10bc2c48c50930f1f9c3a093b892cf22843aa49459bae34ac33b8d9a91b700dc35788db09bb07dc2178c37110621dc26e48ff903e082a47ace411002431a46dc06701ce105c6ec48c59b361d746ed485b83ee4b4c2178944888319942204853a87611ac56e483b8d922bec168833b035a48f4118475d84de12dc35281b5127a0b4444188db16ae1e0c20686c70e8639ea1cdc5bb0d5e0e6c4e7474f86a6241454947098b7627241cdccc7120a0e6a20ec00b083900de0738036887b0054249843d0a860fe2349cbbf0481177638190e48ac31a94680441d95660b9c18d43f180224f5211cc0150926079c240865104720fea1f3c2710d4a48aa06fcb8d00c101d651e8782809f013c3208b09002a124c0f382390901013e3208b092482079c3498bf0806f177420b874f0cc2199c0e686af027a01d44d4803703f2013c5a485a908fe0a6447a83e7094e2d449a388310752026409f8ab3267e05dc11289dc809f07e41ea848501be39dc86388f5240a092401484cb103e20948e587eb00de02dc0f180b11bb609a402740df81be0fc486282710d4a31c41248d2b0823216c22b43f18d5e080c2da8987099600a40e688c503a211242b0841e81bf07e40e6829916a20f9c9a38829243206ac99f82d1044a037c0da8967275239021f3ced507ce30b201bc6610cce07341ea8e732306430c124899304e21a9441d925b005a00dc2428b4908fe3c2c253841115aa025c05c81f312ea2d7201bc1e31792375c01b910480eb19044d488ff0d5e0fc420c866707aa01d423f841d265501d68c5848503f21c2401484cb27a601d457882690ac2107c213875d05e2074c418930707c2441a384cf0d259607e40e6934710521c2490c885305a2284486248ff8cc2460247ace77218e19dc78748c58046132c222850316063174058810d03122c34030444783ee111a42dc2d103691dfe352827115b51d462dd8ce28e13008c62045dd882e1c243a8913d0bba216c3bf8b1b08311dfe35283690efe0b445088f0c8eff1a943bf47098ea2105c89e93870e12216e4d490c48e13177478686a50e121e4e1688a108e1309c43c18793252a115c3848dd68f271e4c73947838d4a1e0a3c9c67702a91e0e124877f996e06b23acc93721611d5613783530f260cec118883b1072472c90c935d165d1d463a7848f10ca462a3a7c417227914d61f7853508f519de12491f48c7707e421a81b326b621622fdc2470ac70a3455544b59f12199c7d74425895e19da191cfa9017b258c1e3837d1f1602f419184b51f221c142b18425093b12747d686691ead109638185fb0cca3eac0a48a2506ae1d5421288cb1ee917ee38187051f3e3ec40fc899f144a3de417893c30a1627da2b1cf3f0cca3d0a25ac4b50e0a158c33586651f05158e7d686671f0d0c8e05e8963078e0df47c585631f2217ec25787050e060c8c7aa866d1f610c8e382863b0c7a267c52583228c773d3c3368f9e8bf702f47c5837d078e258c2b18f911e7a1ad420081cd0ce217ec3238357006a1d643ca859f0a2e2cea2fdc703095e18f42fd877f03f218ec1388ef10bb220c428986bda4062fb231dcf5b0a963d9a2fdcf9d1ec2052451282710d79158e05e837d0ac61c143818fa70cd628c47c2456392c63e4225acf930cce3df2256c5631ea619bc7c143239e9219b47bc420585e229aa05ecb990179073e7a786691f3502f605e837d1f16073c35186a70409073e25a8f8b06fa0f1c4b180bd095a3e6456888c10f16334c8e89219039e08144d88323093b19b43328f528647192419186691f263e0c7d687e9018e1272191cf571e9a3d2c70387e9018e1d3c74a42059e8e19a47b241cf896a3e2c1be83c7017a12b47cc8649039e19b47a58f470f32354c57d86c906760b4419184eb1d2a32c470341cf8d6a0df41e384ad0ce22ee40e78a61060e027419d83430409073e7c5837d0c92258c25684b5078e3e6435a86710c76073c46091d125ae1e2c90c8ad119a619242fd8a60839f3df43cc8a61013a0cec168832309d6073a31dc8c123a23d747af92d71ed117ee04e833b05a2269c2758bd714d912d67c5837d017a3cc43348f3f095a3cdc4b1866d1e860f1c79d84b517721a8c79c8f410c7628dc213843505e23544132821112e912d67c5837d017a3cc41e38f3b095a3cdc3348f3f0d4623fc4cf8f34895b02f41be866f1ea102f65a28963078e0df47c58f3d096a02f465080bd15ce216a0e7cd5b1bd23a7205ecf8f1efe2e647cd86651f3e15546108f610d4e1e2c4628ad11182) (q (ReplayFast.packedGroup 6 0x15ac09786f30b621efa379c56b0c6d1bc605280388d0b1a9c2da42278e460b32061c8cb19b22894113868501851af69018534889709dc351922a856f1aa41e8886908962de44f182b68bcb2894396443d8d7a10f2150c7b10d520a843c785e50f4900e607380391e191a4e1e88b968b8307e43784039807200dc073915f1732170233bc14b027e27d22e0c4b1218a040e13786a701d20ea49018099029a11ca01cc0e71e1a00dc07380390b822e6401b915f227a431435385b51436040a2dac26f0b6917065cc915f218a1a9c2ce85a91bb116d60fc85b4820709bc8c28103230e1c043498c0c8b6b28445c982d124e516a613787928b3b0024097801f08be31b45fd459b942a45aa21ec6a701d100e60738f0d01ce00e489e843d1cea460433b8ca1218910f61e886510b3a198464992a31cea37648c58ba92189107613b86a315b510660e681f716b90e6e38287031e5505063538ed0807300e404fc0e7220d00e604f80e71cea039c786803701ce457c2448141173200e20a0c39b0cc215c48c6933f231e1c040a090c51bb20d5c01a81f7059a0f6e17882d112c10e6e24483d302920d5c01c866113de1a840168a23104a20fc4d890c4835f00b41ed416592021a8c90041418d4e092456e4039a67e251401c90c314fa285c545409f81ce44f201bc417006e027c38481611e7100de20b8037013e05847c840a799ea22a204fc1610736029c46d86af087a124c00a81e7090216a425385b5083210740a081651716150c502865107f24fbc04f84270b3605d40418409127e091c43c82d124322d1c0d78d5c883b1abc053843d0472236c20c81e7094e019c20e8d5f1d423e641378bb4883310647c0443d814e236c7b9843d00ce1bca21ec3d50f9e3e02053c161014e0e6e46d8f3c86db1c0c685419f804a2f22053c0a70b160db207bc025033d029e1b6839b0b824c441ea80f706b2029c00344059442239c97c439b86da236c35783d5087a382c2028e0d107a0e6c68f440587aa2314202875d1692386470a8e11090a1c140fc883d1a3e2a2c1f388770dfa382221ec36d11b610f41ea883d1ee61bce1cd8d5e887b0db446d86af083a10f412483d5107a1bd40fb8ba50e7a4cd4974881f05e222f451286f31f06231440046f3964a101424286f31ed920067d68f7526523eaa39ecf7f080a3e6a37acd591aba10146168d60887b092435783d50eba3db441e8d5903ee2d1c5d288251f064c1c59287cd090a48ec7c2441d91b623da1b6c161083a0db448488db0d5e37dc4b389a9087a32bc5858e191c2a18062aa8561896e2a342b0441d82c20db448488db1bee259c70589a9083a10f6708873d23e91076137841d0e7a20ea20ece190aaa107468f81f714f6494465e441d9c32107400f812f1c2e117c277860117f50eae10f897486db05844d488531212236c1ea836d0756092421e8e9f03f230b400c899f1d463a9460d92371d4e263c69c443d8cee21ec5cb8d5c87570db442989090802236c1ea8e971ec2267c0fc8f670756215c7b48c1b1eca200421e8d5487572e5c4e5436d90a6242446d86af195e2c2c4bb836d1d462e9403381f71a710db646d890910a61abc6578b0b12ee09240e6829904de267c559887b0dea2cfc4a885e9131605dc1308a9713ca0db41d5487b849207dc43d8cbc8deb358437a8d6492ef3a5c7b48f650aaa31cc0fb80671aa9214e4d48161130e242446d83d510a63a84200826f0cee3dc40f18977179e3572429c8db1d4219cc4c382491212236c1ea826f1ee620ec4298fa70d4a3e8c649840703c631a46af46f58aaa1bd24c3c16111b63d8a4b8c02d1791259e4d48e089213019c46d890902c23e0424789671bee34e45d48ea292cf09bc4b38e151a3e1a943c9c79308ad259e12488530d4a3e8a484c8db11ee05862e083d501ee4be41ac8007022a058247bc9a91ec523d6352893d12e5236e2848708833f13440cf8b24918b19ac4b8444988920972313c6a5096e23f447b8626887b12dc13b921525220bc461d4419887a1062404c42f0b111d7633089708ac320fc41885608e13039c01b90128d27105466f40e9906220fc680403781d200dc241c3d511750506357814108fe120c2da840e8283133c25f840f0b5101e603c8692806f26a407488c501ce00dc46d84170d5e0504786826f220e079c253875d176a46020a0c41700221abc84b90c30e12124c02780c303f210d431d8481219205042a7876b0ed2202486546f1904a20c437848c581ce03a4357823911b6105c88347d183c636b23aec0671bb11d3e0f18dda8e13019c6cd461395861a0a26ec1e31b5d03a607484dd0b170f543e84535907e20c41388b35238d1376074803701ce105c883811b082e37641cdc6af09b906564128831181d03a64d488db01d2039c0ca896d1e19065607384171dc103a601b8401073603a40738219118903a61cd819501d200e4073847b12da25121cdc0e9032a236c72b867701ce105c88240e9873603a4073896d1c8103a61cd8195006e0f5407380e90a6a24dc0f18c2b0c2514d686286550b760e8426489c90d86280c2c5853481d300dc0ca839b01ce0f540748869126e078c30940e988f6105c40890c32196251405c84350c7603a44c3803c88f70f545cb439b91b61abc07390970b7624e20cac8db0d5e039c1cd847b00ce) (ReplayFast.packedGroup 6 0x181624580388bbf177c68184068b631a9c538441184e210422cec03707b616722d6c8a3129a4e148b2459da2be0c7c89844e587a2491a135c2f104d5122e012821f801604bc22f8bfb043e034c02b44078d4e4fa4443888f24321f5c4d843db806e0cf607380bc8543429499f8d98841f0ffc8614197825e1c3a0bec4010d6a12dc14c829f122903be1ad83d70b7e03bc95f41418dae503207dc97512fe20d2062c48902fa06a201cc0c5006e00e405e8a2125f20b4417880fb0d9e3c5207dc037007202f497c82f114420b440ae86cf230200dc01c80bd14420b4497c82f10d9e45a40a086a7067a03ec8a381972331050601b8039017a24c451082d125f20bc436790ce81df250c07740c5818a00dc01c80bd02ba0504788820f1e1a00dc01c80bd12622e2497c82f114420b447918867080a25842138c831a8d083e1508141006e00e405e815d1e1a00dc01c80bd1e2200dc01c80bd12622e243548b0b0ce63bcc7728f23142a27043828407041e149c5cf8c22854300dc01c80bd126205045c4815d05420f6c7868037007202f497c82f106b23c7c257827116c2155457d8f2287b70d644988ed51db2390c57d8eda854305041508037007202f478f8a2105a210143c18e011de64cf46a342a1806e00e405e89311dad050601b8039017a4be4178815d06b224c41ed833d02821aa458590c502922acc15090db21364374243c5550c0911a63f4870513e505061ac893122e6431457d8140867b12c419e43db806e00e405e92f905e228840ae8359126219cc1ed86a908d24314353913d142a27042038c1f0f6234648c74469807200dc05e92f906b20f6c178867308d21a9c0a48487032f28540cb8406890f065c8a64469806e00e423480bc888700b458d844303a216b40b7815e88d324c48558405267e367a1edc037017a0d6457d8037017a24c48b992f905e205741ed90c501f6462a1edd2f905e20d640a4814101f6469c0cbc7031819050697c82f11262436486e92270e0a48b207dc4b3067903be4ab8006818b00dc7808037007202f497c82f114420b44498840521722cbc4149219035a0924737859d1b99022e89d8a15230500e601b81cd0072022c0778141006203ec11280c483031dac23440c5832e031409e809103ee088458c8779030214f428f854f0c763c520c0c03108023b8c22e8ee91dd610d43ae40c583ee00c4200813d07b210bc22e824b018a2dac50540c5829605345328a6f0f1229d40c080c4832f3bfc5908edf148e18ea07dc14101de022c01c8037032e2ad40fb813d0122121c77483db1d9e1a9c633822101f5121e0fb83db171229a4790424b895e1a8c3c341978282022c01c803703ee04f404883db1e0a088478387011712319a0a0c039011602946a3413f986a4b1456c40ef811600e401b80ef0282065c0fb802d0ad6147c09e8ce30b622c0409380f510ca199c2cf8b6b059610ac1788a0103ae20c43f39307240600fc213841f094e11cc09f8f02832f00e401b808b01de18e40a0c13d1dde07dc04882211dee3be438083db0282319a07dc7011dd503be0458039006e07343788d411a7e18e411292a91a8a2d0c5be8b810a122c6424581bd19c615ac43285fd1a9a0ffc2cf851f07be199c2728d3d0a4a352c3bc8d490e021dac3518c231a0a2a0c243920c812322841ef832b02920b9c3fb408d8e023be2045c6f1007200dc077808d01f607dc1ed808b0962040c04890ce811710d40454091896207dc1ed8ab5213607dc12592d2811b00dc01c86f101de03ec0fb813d039a2dac30e822507b6023429e851f0a9e18ec8b4408d83ee100422e809104de32f44188c8f21f610bc9698a0b011a4b7a048c1f7212a42dc2178197038a282c0488b928c3b07dc1ed8ab503ee42e465e883121f60c5e217895a81f703ec6e684b1020604f45cc84b11b3a0c5c6ca899f0c3903ee6e684b102060f5c09e80fb0f9a2e6430eca071b4608844aa87011b4903ee09e8b6b08020a7c07d8b991b4103ee09e88ef196a1874215835701f619da30ec6a31b4608846878da481df1bc401c8037039a1cf411280ef03ee1874396871d03ee04f45b58865005a338c2b592570cce16c428f8b0105e2049c07a81d7085620c43f3803f084e107c253810321b11d763b58a728e3b1cf4077871d0c391a163808c6687b710ac1ed80348c3b44c439181f7027a2dac0de856b24ae0ffc28f82f10a4a075c4189307027e45ac63190fc827f00b40de856b07fe147c08f852501ea06d421590950e3642da077c73d0eba03bc3918dbd19421a146cb40ef8eba1cf409e81cd0f4a18746f187c116d6088458c802d0ad6495c6f7851f07be047c98f8ded01de1dac4f0813f1419187609e84b30e5a040c408842b16d600b42b5861c8f4b37046de81f90e591d7609e8db916d62194016856b0cce147c08f8dcf01ea06d42158d988e7b1cf43ae86390e391e3e16582cf05a20cec0d5923d046d1c760fb878f105220b490c8cd303560b44166842b06761c7485547938d4e08da3c7c1f703aa075c13782f1006a42aa396c27709661cb49a3475d8c7244c239ec6391b7d1cb641883a9240602640a689788e47199c43244fb8d521ec433284fb125919de33b89d5028a28a218bc1f9096210b418b8ba1136d022e04585c08deb008c37a4709a44e4a3c4bc46f599c6)))) (q (q (ReplayFast.packedGroup 6 0x1044124872316da39c2208c02925d20bc4165856b16d2147a203c059007200dc89691610b5a00e4451854f0d72109c26a86a900b200dc5b68e6b266a092440f92e90cfa0bc45129162880b42d4852872321750a8613a8059006e00e415080bd1442057420282d10f062e6485a440580b200e401b840502ba44b47358b8f1b910a865cc813d03f20a8464290b5044242fa150c1f9190a0a821edc829243247fc48181aa854342d4852856b0a3e149467185a5005206f41ff853f1632425485e89250836108c20f84451b3109d602c8037017600e4897915d17320f4c0de90b70b3622ec67e8e6c844720c4467868081d7117421a8910810704bc005896f12ea18a42c685930d9a252202ccb990bca016203ac86f11a6230202cc07501d60164111827480bf03346588025025e017c22f8057084e2fec15c8ba70106129c2794223806e088a13ac037007202ec07380bd25f2101415082f11a5a367435e82751bc50a86012840114424be41ac8cc303060b441788303164e4bac4b085b906f207cc00580f11cfe476c069827500b6238c54884d880b300dc02c822381ce02f4510874d25f1016607580bb006e016484c84070d4e1efc88b405980ea02ec01b848907b601641508d9c80b300e401280bb039a10e4005812f21a2117c5fd83c301a60a0402b8059165a109c49683e10e3e4352075c0750f4a03ac01b82230f9e0a846d542238b82323c05d8039006e1f3c7288cb10446101c8804223839a1554919840d084e129c02f805b026a2e9c11140eb817600dc73680eb080e45ba075c411017600dc85b803901d645ac13a833c81d71c1435283e701d6219a3d2c0370f9a1e943e790948f4b00dc3d247cf8b82323c56c850d18691f3605d803722d101d65cc8074898b18f426247c1851a137c19e473983f21a9c124873910391efe38287b595a21e2c669921913611e9612480e725d228bc05e407580ea17960cf8038882302ec01b82a11b95058e2cf85a124f202f20a8c5a1017901d6208816300ea00e42f286a70f4a1ed45b681511082396a3dac84121e51e9601c90ed07a62db43d2883d1a491e9635387a5049207e4528881d06761c0c3828149224d1e9605d8039107a36ba2f2c03721264cfc1508d9482c7058c208c037080f3c4419e43db891210442039307187d058e2f28075017600e40b183db14420d6416882e70f4a1a9c5ac87b5267e34d46998c471a591ed67308e67188e39923d2c7a516da4cfc69147a596b238fa0b1c0bb09120f6c510816305a20b9c855933f102250d46d14075817600e401b807521f243ac84a81f916da39449028249103e30b48e588bd21fa1aa450a866709aa1ae42138681189236aa03ac0750bcb00dc150c405067901d605d8039006e1ed403a82a10bca2db43df45e5a25e17940fc830b0d4a09c43c7407580ea17941e9933f1836373a2f2d133061619943d885e480eb1e9499f807521491ed605d8039006e039c05e87b506b22d6472f87bfa67e34a23dac2a10492288416882e7035a208c46387b5267e372c6e98ce11ba11ed689b912f19c244d22cdc59b225d1e966e58baf1b31181635386a3213902ee05d89310c091e1e257859c8ebb1c0c2ce4605817600e430283d70b7e337407cd1db01f24b9a2ecc271095e1762302c039033e181235ec6a70d7a12bc28b8a888e5b1a9c62546058c0a1cb405d84051b611cb630280bb0e5a10146ec472d8e5a101405d473d83062742396c03901761cb439e8d9f0d4e28841ac816305ce13143ae8703111a100a3aecb591a651cf605d80391b3e058c6df8b6d1a5d1cb601b8dcc8e3b153c17886bc8daf002c0b592968d7b12bc1388b608d1316e40c3815a8b3b230490691d10a2a1032262cad7064b144428c91e682c709241ac8489080e10442cf87eb02c6057a13ad2f914420c9418182748917472c1d7d21915ed02ee01c819f017505461248150843f12bc29a821f191e12141d7421f8d7a2eaa05dcb990d12167405d80370072087c24586d7098905460fb81508daf1a8c35b8d95044202448508685213d1316262911a882320fc4128c56843f4254012821f098a36ac20890fc8d132e64344859d07ae02ec01c848b0dae177c35b84c50de322ec74346d78d9e131486c46cf849610bc6cf46b78d4e12bc35b85348d13167405d80370072181434486cf098b2d0c65183a10cba1aa458c8bfb0bfa0a0437b84c50dbd1b3e1eb86cf0cee373a367c41119fa22ec69446899b3219de18b819583ee065230ec54f14f516765cc859c88732eac665843901f72224213854f239603ea2cec60501760f6c88383db006e457c86286a70b3a462c354865d1bb218740fb918d0d0a463c364844105a223fa30ec42f03ee193c94c8a2505ce504c17893968b3b10446ec446b85e20b3c165833b05a2329c66f41519a2a11ac63340eb83e6324205dc61d063e2e6430e86050b3a0f6c883866100720f6c01b80bd01d61aa426a86b9142a1a2405d86df0f6a0542075cdd9218a03ac2088b6d1ced187630280370b3a00e430e8b990cee36a484986a707ae104487787cd21e21a1411090f28cef19dc651867321561a9c6df8c390d0a08848a746778122452c1eb86a30d9e22ec33b46cf9b2e42bc3428221216119de2ef84111a4d18761ed913c82a30a045fd40eb8d4e07dc0758151080d) (q (ReplayFast.packedGroup 6 0x191c1fb8b6b023e147c2cf80f508560b3419d90451d92302c84143f78b7e4afc1ac92f90eb61e52080c273169d022e49b841908ca139c080845d20ba11e41fb86550116315429d855b0ef9040620c84650ad600b44328ce30a3e199c2cf8525020212e434b841a8973338c27385b30971139e20c84e706561172279c2730fd9139e4328667020213662b5851f0a4a338c2cf802d093d0cae29f83df0ab60caa261c6ad0db10cae1958a2505ce4e7a25cc8650cce04042b5851f19c617842cf802d241a129c20f8a4903a210ec82e449f8a5e483223cc45d0f4e417222ed08f0e02424220dc78b241a478c253841f084e0f8c20d8ebe88831a9c82644338d4e369a20dd37920ad10663308864880b004c172400f801e21821fdc6ad1481030e061873087cf2d2c1fd438d867e301a16ac3330c5d0ace4228aba854332ec7cb428385061dba13acbb917f908862c982d48433182436a420f80024fba0eec66f0d21013e00a804e83a719842b841b98d7608820d8c7350f3906963598938832713e42bf41438656050a0a3c48d034904fe1598c18814713f4051405583420152024c6ad0091044e33081dd144e2eec1e1877a82031a8c84540eb8cde2b3a05dc701206d022e2d38536810724c419e40738e0640d202fcb991c39012633383d323de135435c828d0052474c05882410a0a0124039854680b3404c02ac03700b2057401c80550802017c5908083011603ac05d86a7006e057402f8b2104420f5c01c80911176396472d8685093d03ae1eb80bb11763942045cb2103f2088403182490772170497486a70fd60bc40c982cb04ca0b440dd808b168614f400c817719663732045c2cb05a244046548dab012220d40a390fe8107015402c805f164200e45cc83d708023254041808b0177290c10c83fe81172e6445d8e3c8107017c0fc803702ba088401c802517320f5c03185c1191e1f9c09f8ab301222d0c0bb80830a7a006428f8aa51966153c168863b1b462e441c68da48107428484f808303c63652041c1f90c7610d4a1f854f0ff200fa02fc03702ba08841eb80bb0072017c0419169011622ec72a81b107fd022e353806304922acc0488b4302ee022c29e80190a3e04043da81130075022e88b91150e021ed2041c03702ba017c11083d7080202ec01c83d901161a9c2ef809111763a0474186850e0234b42ae81f30105022e01b83d7017600e404588bb1cd9022e05d803702ba08848b783d900be0f5c20081cd0492024458c877903c608946e5845d03ee06542178d15191e29cc3a0840a80bf2e6405d90ce80b3015402c808b03a6083c0fc82a10d4e0ee48c581b903f2100402c80bb0072073413a8a431176004402f822501d636b213ac0590176394c1e88c1b1cf6267c73c868503c634aa0dcc03900b2074c10782a10d4e07e41dc8401017607341ec842d0b82323c983840915fe129c2428e750372089422e8404837348449cc81b8841f00e45cc840100b202ec0e690c323061a9c1078e73148644141f38275044a375c22e842f080b244445d42759732430c353827487cf00e402c80bb0809083e02c80bb1732430c353820f077309241dc87b4841f016405d8039080207cc20c820f220a0f4460d91871732430c35387b50e02267c8c2420f80c60f6404141d380b21a8c25781d303f20a841388ef10bb20f9c3658831105a1f143748c8f2406334c479840917562fb411b86c70866173c2fb833b0e862bec67988a883a71a8c5cc80590176430c0e98059017600e41078e730d46101620c82758012017a107c05901762e6486186a30492081c178803b0f69022e02a8059017600e4044803722ba3344666808b22c2083c7358a4321ee30d421685c1191e4c1c56c840915fe15dc2ff84e70baa12e2107c059017600dc8ae81f9173242d46668cd1266a092440f92e908820bc48b282cb0e4e0b446e482e7106a458c0a3c54f0719022e02c80bb006e45740fc8b99216a1a940e9405584ea083c02a808b10ca199c01c856b0a3e101c0a3840508230f5c37844058bbe446a0a3c56b0a3e101c29288650cce338c5cc909d028e2db472341478b3e4ddc56f408b82ba0f5c01c803704421014353808b0e72024445d8e651cce1a140f18d26811702ec8a3405584ea083c150841100b202ec01c808b0e722db473b80551429022e3b8808b230e051c5b68e72828f1a9c3da8701028d104602c913c87b72a4439e420f84ea1a8c10781f903a60f6a203cce30b4a15ac261897a87b70f6c1078275017600e42028029173207e4351809116862db42038e490ee215ac58c8e4b08364e244cb440783f21a8c5a1809100522e643b8856b037a338c58c851f07fe167c20d8525083e2b7c21390a1132e427a202cb9921550f6e10781f904ea1a8c15081d384e21e3c17883db03a50a865cc80592189083e13a86a300b202ec01c8b99041e0a8420286a3017600e42038ce30b4a167c2b58039005209c405d81cd0bbe092448f84a7083e29242fe843b088a1f0c5d244078ad6147c2928ce30b4a06f43b8802901222db458c83ff1d063a0472a841b0e0211e2202c3d7117633f473042a1807202ec02c82750d462e64107913b16da33f4739420fa18642a42b581bd19c6147c2cf85252152083c84c8b6d12ca479a13ac059006e09d41508b99080a101c01c80372262) (ReplayFast.packedGroup 6 0x1c8e66a8fd08e3f09cc05c80970fde496c43e88890aa11c5e00c93b48e131c0c81b46f588ca1ba42da46f3896e4bb2378d0151fa64064759901724124d9c25b82730fde323c2068be501311ba60158bc88af700641ea849302d615ec3ff868d03ce141c32188b28dab12dc8e246d384d21f52365cc2507fd1a2e4a08ace8d03039c34041fb83f6263a298c53112490a2e1e68ceb0516488c3458159022a2dd235ed2590a660b6449f4691a0661a947ef468587aa24dc3e58d170d911a062618f3c8b9f1c042e7467d9a36252492c86e28cc32ba456346558dce193629989a48b4f10b42d391de8c73039c7c5463581ce3cfa317c43515c518a60738f448bef162431f441984e22d5c93081d905e2106416745e5a5ea22fa07cc5bd0a420f5c07c45b58b6a401a2ecc1b9201a265c2e7caa9201517062bf8ffe8b7f00dc80045b987aa48da2dac5a51f8516b6338864c8b4f4b1498045a5806e40b22cdc7271181163625b827717690b6e17e82da8aff15b46014499802a1264572457180223a4a2b5c0e70645156e4bc84b304e64f644d3454789122b5a0c6c4890cde1a9c0c644fd89121a9c31f9265260e129c6188aa289b3092411a44239f86195c842417b96ae20743eb81f302f503862c8862901c1107e93088ec880f0bc452d431f9fae088602a90de831b1cb451181f3107e05ee62f88a4826f178c2f3929680bf1a9c862404d8d46464a000c001005215ac28f804d09961e8c2038221083d01362b5851f000200a41e9818d009a2194330856b0a3e273c02f8001005204da026c56b139e147c2f0805f000205ec026831e880f15ac000802909962b2421187a2826f1a5c10c9316809b15ac000802907a6476c3668137009a316a18fd317031613f20c6c1831065017e5cc80010ad6228c18f87510a3e1494395805f0052229c2a3840700aa0634804900d200a15c480544078ad61d442a3805f063e1cac00088a30052229c369851f0a4a101c26c906920e241b483787010d4a336c983871b1b0e2e3c0c68e330f6a3ef22a3c56b0ea21b4c02f903f00aa06347e844d9a20243f482890ff21f215c484a405f831a151c395856b0a3e14944e7859f063e000401488a711460f4c02f84d900aa22ec3538adf1c4e388c71482711c5622dc380855a89b31a9c2b580010a3e14944e7859f0da600a445383d309b22b7c2bf8701117638ea2bfc56b0da600041e988bb1c71017e2a3872b0ad6147c292831f000200a445388a30afe01547ea8fd91fba3f6c35187010ba229c46b58b8f00bd15fe2a3872b0ad61b4c0008029114e228c825904720921c0435184d88a8f15ac000802907a6228c453831f0da6147c29284070e5606342a380551fce3fac7f68fcd1fde15c63b586a504e21c0438b855b92062d3a2a3cfb920ae416c82c903b0d4a1c043da88bb1c5d0b6e16d82ca8a774e8c24791aa8a5f20c45274505802629721bdc37b201d1126353917e842f085c92a4001831a0002211c41f0b5e112201cd0c10d4a45ea000cb55000100b60338d38800300e4016886512820002045c5bd1271000600093d480731c8c045803920123f8c807808b0ad61b4c7de8639200a147c2928eb104ee31846b8815d0de900e62b586d3011600e4836805522f500e62b586d30116108c01c8f08884715ac43286470da6022c31c842302ba1b64839917121821a942da44238ad61b4c49b808b16d6108c838805509f9108e5b5925705e215ac28f85250da600b40458505084618d420f842707c621bc8e5922720e5108e04586390ad61b4c282851f0a4a015483486f500aa15ac0458d8707be108c8374505a0a2015488144e185a22932113c70122f903ce9718357044d000643284e10b5e00042b5851f01e62c0225cc02d27a9127e0fe8437112900e676180391d6111e6a0d84c117be4c22222c6a7213510ee7ea83351ad50fa60f98b7a837b12e4797408b811606360de898282070954a07408b8116063402a810302ba2dac2b5831f16aa495c28f8eb51d5a0bc42928c630dea34ea081c7230116063402a815d16d6040c222843a820706340ae8b6b08ca022c1f480550a121004259810317322d9c92b859f05e21c22222c0550ad6219492b851f203e0bc42928c630de635e221dcb551fd5063649b818c86571a9c851418d831a3af40c6832b1e5d106619d91d6865711e40c6872306561064045846509722b4463391bb0ad600b4671851f0b3e14942f085050b6611cc24f84a7083e29240e8843b088a34f2282cb6b0d2e13f225cc7011e5906360c684790655063623c808b0e460634282853b0ab640e429784b88a77119434b45058e460634297808b08f2141425c90388a5f1a8c8da418d811611e4391852f0a8e14dc0c6853a8ab71b6432388648a8f119443286470db21a5a297c08b0e4614bc1bd85050a7740dc3808b57127a3f7a297c08b08f21c8c2828537031b14bc17882cf19c6063492b45378d4e1a8c871452f8a5e1c044608c0d16f6472c0fc922721a114be87385b52345141623288650c8e1b645b584fd8ad600b4671851f262e1bcc10c44e78d4e3f7a25cd1a50b6a43a223cc4650c71106e8d78701236110662328aac86f71a8c819408b81d6022a180c2f9060209d4078837b13210fde46788d90d061cdc363411f857207b2045c08b0e4615ac432802d19c6))) (q (ReplayFast.packedGroup 6 0x3f5c20080e108ca117c14f84af00ea087c0be815d12c62dac35b816305323aa4139814d9432052e0a6814b1815058e0ae8b6b08ca06e43528acf02c620343318ead0a9e3ad42168b37191e2aa4313424b885a092a0bec0e108be01d423e8fcb02fa310c20a447d88be038403a8cb5060e027416780f506762f2c2a788fd1d79117e03a83f500ea117c07086b708fa14546b4447d959e198c278847c8a2b10bc12544f187ae22ea23ec4af08fa246c711447d895e12240cc926488bf038403a821f08ca06e47f786a5196a149435b8fb911de2b3c04e8fed0cc60b4445b8fe686230f942068485094e11f20b1c307101a0b3c2a7872a81c30384052807481c303841888d71085e1a9403a845f1f7a06e48068535191e29ec2a78aa90a3e402c292816288bf03841888d71085e1a9403a81b9159e0c1c8068663059e401419d85cf0bb21b4c5a744398a9e3112188c0e100ea15fc21c82b3062200dc35785bb13922414754854f140633e447e431180ea15fc21c82b30d4a3f2c75e9039143602ec18842b3959e00ac183809d12822dac08e80f50d860aca21cc025082e03e415983d71f9635fc0da85352472323c30e851e85670c1c04e82cf04ca0b64159835c875716f41eb932b02d6056c08b8cd6862335fc75e842f096e4d22070c21f01c23f8a154c0911fd9038610f807501c23ee401b8ff081c32b3c183809d12820b3c13282d90566105c1ae407581c2087c7ec8075202a0aa43818705205e28c481842a981ce3cfc3538feb055240bc20185470b3e40cc5fa8e268553039c1548f3e80eb01d400f80e115c24022186ccb11c41066e01b81611e6105f639b8fca81c303840be854b1f7d05f60708fd30d4a01d41838b852032406c167826517720cec10892e104d2337c3808a25202d058e380930081c30c44070942b0e821a8c39c40e1862211942b5821f00ea0c4407084af08ca007c2008163061a0a7c28a829902fa09c421c891509124cac71586011bf105f635184651d523f24139817d03364cac2448e1a861b04bc257801f0802060c18687310d9a056452d887d0a9e117c17d8b3701e2109c1d5885e82c7058c75685150ac10386232856b060e2e1400f8401025e002c0b6883514b61f6430a862d171a18c494f80e0861b04bc0c186cd0e3a296a10ac00b025e007c533821509e20c344318056862301d410f83111fc63f442da86a5060e2e14533900d0be64012188c06700e90b86382903880eb087c03a8feb202a18d46bc82e120623c4481942e198d240bc154c2e7144240ca03ac21f00ea3f346b5842f1fa60aa425786a301ce4b4c799887910fa478c8dd84ab08e6332c2cf84890e9a3f7a154c0751fa650ac03a8fd102c23f7a03ac07508ca1a9418882e10646156c154830701ce2894378455b88ca0c8c2ad8465064612bc96980e7191e14d47df42a98d4a156c07382a88ab7039c6b942e1862201d439e82e10ab635cc69d8d69095e1a9450d875d1af5156e39e82e1095e4b4c43e87ef19a646ec3ad855b1d651d6e25792d310fa46ec5f6859f10f2478c2178ccb09121a94255874d1f9640dc50d8ebc8e9b28845fa926c85c328ec6bf84af0d4a10bc969887923c6406c52584ab204a0b8481b473d895e05b4398887d105a2ce4969854f1ad22ac457e473199a646ec5f6859f164e0cec1ac879304e23f2a188c07508ca087c7f2856b043e01d41888fb902c63ab47f284af0d4a286c3ae8fec8ac33ee439885608623087c51d8ff082c7058c7888ff082c73f942328ff10e62058c59d407580ea1ef2154c42f060e2e145129019202e4d9c64787e70816153c183880d17960624093803f03e602744d9832f04ca03c203ac21f00ea3f8c8018d71085e0aa41888eb085531a9425b82a88623087c03a8fe31ae210bc8018311081621e48f184ab201605b41738a2514420bc43b743118306153c2aa831115fa40347de82f1061e09c490a84a712bd0c462a785550622403205ad31126ea129c2428ba280eb087c05a80750b6a0ad61ea869c80eb05847f8874d0d4a3af425b80751afd02d601283d5030605b40b0821f080202d425384cf0eb63fc415a82f10ede1034969873c8edf220c93091c11f951d6e364830b11910ad6012818324f62bf205ac025030602d445f82b5052e1d461a691b88e9b35cc7108eb3085e02e425b827315e901d621792d323a201d23a1c9f325a51cf66b985551af91cc67f285551fdd1c8e25889548b371c042cd46f58a06175c45f421fa04e087c3988fd30dea1c8a398c6f50ad6087c37a8fd10e623edc0cf8eab04ee1cf47ee87419e223f7a39ec4af0aaa2d845178fde8e73390c7ee473181ce3f7c51d8f328e570cec47e46279d764d9c75c421f843e3354313471f954e337a313c6cb0b6910562578bed1112472c44584152381087e349821e8a97016480d451586162bec788833b1f96189c75e421f8e5614546b9854b1f7e2c4c8088651043d152e6b984af0d4a2e1480c854b202e1c0456786630f324042378cb850de1145639586f50e3e15ac1e8801923b61cc48158afb1e220cec7e5888b0a2a1cde2b08ebc8e3f1c7c39547318d4a390a38fc6f50e5a15ac00c8c2500560f4451d932b095e1a9475e8d7f0e3e38b2396c16d0ad51cae37a90030dea267c80587030dd2006437a8fbd0d4a0f448ed8d0b1d61) (q (ReplayFast.packedGroup 6 0x3dd2336c9f30de518be89286a52145186e3528273096e298419d8bea898f4b2c8c544c1860e00ac141832f150d112622490e888fb1c1479741fda362467c8d781fd1bd510fe38190e68867438485f84b7087d0d2651d803884f309e4190c61d00710bb61398a33012e026436389bd0c0e0e4c14dc81302fd09e6614863f191e1b3210cc4b70c5d084e2198dd4809f013c0758ef283df058448e404f8a6e013a0a3c307028e11f2089d15522724de41f5886c809f013c37490ec81bf039c6ac404f805e13a4109804f121a443c02781130426243410c912b01be1c14017866f224a07bc8514219a21e0fac07383c684270864089804f042608ac887423d84d2091c11e422b87d615aa109c02f0cde24d41f58307184a09e454384c117fe08aa089c04f0536044c017866f0426028484d8a1f005e09241f88e5684270c8418381478426051a14dc211043300bc3378219126a0c1c4ec829a842300bc33783eb06420d242639305060e4fec0a3c283059d013e29b804f01d6051c89e8acf0cda298451d833b017a08442d08c0b229508461768705226d051e30e8633214d013e027848f02c244f4061c0e71f01013e632861b009e030c07590ec818708b40b080c2809f186c0a386af009e196c37790ec809f1abc0758acf0cda013c44b8211227e45048a18701179908461088b952525186e0b089a901d6186a0a3c1610e3a1a94116814701ce462a38ec1611352051c38bc0e7218917ae3d885eb0a411bc643b8a5883db14f493b893b24b216bc0f646d383823f5a273c4e7201d1b3685d90bf0de642d2362d41107c51ade79486a51db9119e43b8883085a275c20540df88ce037a02fc05f22bd111622290fa8cfb0f544ef400f8ace003a32ac369218913ae35184ea887f10fc351859c8c6b12c42ce46278d3a38122f5cb1f0bd63002302c4b7151a336a300c6551271177653e8efd14bd138e21a8a5688731b0c21c89c887831a84070437f8c860ffa1a1c0e112d210b46a243019bca10bc88c42398d5608e217fc02b0d5a0bfa176c10122650a462448e24850b0bb4388427f877a503a13ac4390a41087e1eb8b82841b4cac737417b882e011a050c4e30521011e07580a1050a49fc02340a18a6e0834862820d227a083401384e9231e02848b9820d043e2984567809d0676192416881ab078222ec1b440a1841a011c38b869f0d5e2ee4530809d068602840bd870123190846382870322ad083629b827483171c142ee40df8c0a4252050c307004e13a4106821101e207a419793fb0246062c05080de84eb011c30e802709d2189c300804721ba058431687050d5e009c2748bb90f16486413f8275060209941bf427f84fe27fa313c601008e189c8b986350e0a06ae5ab882714c2027419d82d10355189e3138635804e13a40e680e717a5189e0b08a61013a0cec16886270c5b039c0a346278e0a2d5c41381ab835607cc38f461d94760cf2300cff90bef156c29bc669159d01ce382807288cf1a9c35290fc88074d9c20193070b3a119c61f44eb8f0e10fe28b85191675077687f90f903ba440217cc2491cfd07762aa89a083831a9c803417ba20e462c6ec880919b5051e7d186a51ec504666ef8a6723110396382912a808f009c17c804716da0774072811903c24334274804d22ce18748cb8e7d221e267c0d8817a82330be480d40e5808e19bc5b682f902da009c9b893dd26e6132c44886a10032002c41b8147134610fc0728c5d0232404c29b90c4808f07842fb82f9008e29dc01384e9228a43348c99167232e07049958649159d07062578e7d09d6267c0a4910f067612240e044eb83622e5427545f785f229dc10f404785f24ed4023821f03c218049da800b0032009c1ea932b228a43346ef910f1cfa10bc12484e9232e0c1c5128a550362191c2fb42f981d61cb4313816d03c2009c27493b5008e002c0738f6b1ace3e247d782f91f69189e0b6856b02da4ed400c87b88c3b433473e818d22cd18069d693ab0be7011c9da45e598d2439a17cc6a5085e219a0fec43503fa215a08fc027265600440b5864915da2b344e982f901e209fc08f8c32809b01348b3453786d2295210fc21f1fe900e629b8038833b182c0ce41e1850a0c1c970895303c2191c196884a8bb3039c1be41f1819a002402b41ef860e07c40f7826903e62a3a2e3c0e72735133e0738f8688ff1b1446044798e0a456a231c1b1232d10fe33187c8852346ac86c40478cd213441488047164907b6371847e808f009c058804703d90fce2e38623099e4bea1f5c35514c1074e0e98770843300bc337830708f224d2010c0211881080e01486b30996080c5a48abd27f22c0c10c83eb27b9051e41b89a308c5044e0178b53028e0fcc21f8b1b0225173e2f28b648ac30f5c995835511f204549ed455b80ea152e5cc902c8a6b4b849fd8282882b10b435193011a0610921dfc0190a7a2f245a69277127616bc5e2867c843f409c80980750a6a10541bd80e706460d5420a8afb05c2087c2ce900e843f0d54253821f03062d946618159077d14d603a80e716fe3cf223ec2130cc61acc591838b16dd117e359835503060f341a28cc3077d10564d4808287630f349118cea853b1acc1d883bd053a270a10fc4af096e3ac203ac075204d05f649e843d1106326a0b1c7011fb50386217896880eb) (ReplayFast.packedGroup 6 0x7a476e40998a6e00b401c814716d604040a58157013205a478f8f2318ca309404e8a61101a03cc78a938b0c06147420a87290e023c820b4cf071e063194612809d14c22034079938b067614743c282110e521c0478240999dbe3bac7738c65184a0274530880d01e64e2c28e859f0f0a1094394809882af0004779414b882e00b2080c0390c663b5a04cc7011dd100e629b8038809b188c2524039809a00b4080813d02ba00e41168acf029625042a7834901320c1c167833b22f623a443c887d2432334c5158236813309cc25b8a3311fa2a6419d887d059a1fbc66988f305a2025c04c8b410d8e13d41578607072605fc12482ed103206cc46e4039805a04040ae83eb0072438a0a5c307059e273c0ab880c8073013425b802d0202057434583eb007231940a390a321822ae486b4119872e0a0c1ae4101805a2dac1eb802b060e02743b6940681e700ac07940fd8e021c8a027c22d009d013629b804d005a000407e915500020f5c6328307013a0b3c168833b020245240a58b1117ae371a080c82119a6269c85940fd87d600b45b58acf060e4fec32382cf05060d2c1c58534809b00b4080815d16d605a40268119126e000423293c702ba258c5dc9153140603f2026c309009905a6000914b0056298419d81691816167c079c0f30a4105a639a804d000242aa026cbb9140600041ab804d281a20942cf920312f2452a0a5d0b31cd209cc0b48b4e828f1b2c01640fd829603f2089c4b3272103f6259827309e603f42cf833b0a420b343c8872506a5040601680010226040489c411980021d62089c02d0002105c89840f3860e2f1a026c035085603cc1ab86b103ca0132080c1e90565013e159802d82023c345c28101009e00b48cb404f8a6e051a026c1a7047d00b629b8113009e00b4080814722ce01341838119144a06c208cc4b10e864d4c08c41478226040431990c50c36462a089c147020306342608113005a06ac08085370e0a2ab47078f288357044c0168f09022600b41838b85159e298401a8f070cd20cec769870504223c0a0c6c11309823bec027802d022613040d581ef005e06341e9862683df14dc016811309822ab4027802f09d211f41e981ab01ce0c8c1f5932b0a8e37ea0d5c0eb1ddd044e5c281ab005a0854027821901ce0c8c25886a71496044c51d81ee84332e140d5821509d6044c016821904560bfc874422b8456438210cc1ab022600b423f8537086508565c282150356044c0168acf0c3645e210acb85022600b411590be83572e140898219056a013c08981ab042a0864017818d0ae227f210cc02d04322a542b54219805a044c0d582150a6e03ac8a98a6114760cec19185a11815085629b82188357044c01680eb0535044e01681ab0226085423485370641085629b81130aaa06ac3828735005a013c13c8605098200e443391df085e45ac10a8dd4822714dc3828113098203ac1439154898300b430e447f805a020a10cc113035608645c290b0843300bc2748218856b2e148ad429b970a44da089c02d0e0a2b3c3378113214a42b45ee8323147642ca089c66f0e0a00b43198112835708ac016c537005a06ac78642118d4a1a7c4b941ab805a013c0d5821107aa2b3c30d866323060ad473b874f04921772108c1ab005a013c10890cd03d31acc5bf81e8842326a48638acf013a198c16890c317aa21e490c81ad056a19520d5c02d028f03ac89e4101970a3cba016c537170a051c027802d0422040423e822d0d6e06aa080cb85020246d4183867d144a37c463491b2820312dc352810101ce292c14d870503dd0a6e13986a5096e336c302847f0752154c04b8099137a0e1414d41e980560c1c470809d09821b3419681e884232e140278147005a0f54073821121d20c1c4ef8da7144a1792108cb7f1f5107be63291a4805b2e14016410191fa145c080402d828e013c1ea81ef042200b47938555159e027433182d11e2e06cc4ef8d48805b05845bb81610aaa1c1466d8c8f14f6039c0164211935205845f341ef82c207bc30d80e71f5a0c1c5678555144a198c7d58bb31f3507be4d48161060e2b3c33180e71ed23d842168a2509de3d9a0a3cb85028e08440f78efa842319bc108862e828f051c07584790cda454c18384cf0dd30b3c19d8100899f42c41f584ce8cdb051c07584790cda08b49de81aa8d3f1ba466f466d8d3e19b2374c82714551b361f5830700565024260838b03d119b60a380eb009e0c1c0738acf0cc60b2c1688f8916fe4ef48578c47215118be49a830726123424167432b926a0c1c9848d09177a1db41644147828e0cac075914e8657058438280e701d63e0c143ca3f0201051e4d486af02c2039c0a3421981d642c20a3cf5d184a1bba027c537009e1ba40a38ee1221e4424183861b006a425a0a3c6e9028e039c7768a3b1d31051e5c2804f028e1ba410c856b0c5e0a1c072910309620cac2ce4287850e1ab41e6462f809e1ba40a382190ad603941f580390c5e18d4880462f807219b489242198a6e18cc51d86cc828f1ba402781471dc2443c10c8537221108664d4861b212d051e37481471dda05848f94147970a14dc374804f0e3a03940a3862f224a19b48954147828e19f4072871f0c5e1cac88b8db50432448a395c66d222631fc6d9471f96fe1ee238ec9a902c21b360738f5b0c36))))) (q (q (q (ReplayFast.packedGroup 6 0xf341aa82690486091c627420396ae49841d7878a83fb26fc86f820300ce464410889710446267c143919f1bd645440fe8a3d03750a1e4cf82110406088c1138019050e05441154287933e089c5ab9261050e37842cc8ef11a8e2fa46f34287933e089c6334223840608448c8847b133e00641138223014237ac0c68e8d10f60544792422382a2088a101d0df0d26080a141cef31962398a127c0e71f3108e60738fa08407080c4b882112322267c9d383d1044e1e2c90c8239049e45a45e88dcc849f089c1274279917634ba127d19f018e37aa11cd1470472166445d8ef2846f1c0c8ac420392e200644cf82372172080c12293a7215618fc90188c123a219442a88ed6848b10fc86642378d2608da11fc8991de650b411c42378032080c11b423991322d1c6df4237a74e084411b8211044e4e9c11142379e2616a46ef422b84564aa440e8e0084572b742cc82f8844f1c0c8d742239a16319c6a34219894e088a10ac0e71ec108460cf804284070f448ed41f184fa1b820f7c9bf008507a613e86ad13120914127835101e1044e353811283cb000410141bf87761af20d9c22722fd06c623286d2835f18c437a41ab8c5612620c6cbe9047105f64dd846282cb00740f8415187aa476a09bc685037102f600481368133004494f402d834200b2023c0470055020e00081ae8087010c75b406588ca06e2021c0650086404a032c02b1f8602640328083200205241ac8bd880cb05940a8808315a600dc0a48a2505ce0d6417880bd204e06d40328fd082cb020c0b2814906aa18a2032d227251e01920b2c08302a21a440d541518d02123c04181a701060544247818c82a3020c24784e70292289419d82f1133e2afc0e982e1250a3f342a38e1c8107054404c8083205a24c45ec41518132020c7fe902d006e3fcc7e786a706d9020e8168083205a00dc0a88fd120161c0c0b288f520110596816803702a23f444b88fe301ce02f40e992f905e228841688037201640340df9005165e107c6704151a05a020c0a881c1205905464b881b100562afc0be81510366342c0b28e1c836325c401581e5036205f6381817d1fb63fb4714888f0a3201b20d8d33f205a00dc19e902d036206fe1ac86a9037e1ecc221407383a601ca0f2d02d0cf228520e0c0370da506c697c82f11a1610ea0b4c359037d05467f585471c4d03ce0e9900c8133010c809809902a203cc23281a702d10506232859f0b4202f41ad814109bd05a6232816909ce06ae50d8fde834f039c53c80bc833719743a5418d89ce286c7e841518086404c0c6902d005605447dc8fc70336069c0738f111e61069e2438fc883373ef4073819a82a30634816802b034e06c40d584b102a218f43818fdb02fa10f4441851311d105462ad86a90f6212c401b815083673f343538d0a82a31b4c0df920d06b205420d5d02b1fd2121c81441a7a05a00dc805870303563f440e08d0a831b40b40c68043005601647df418d87a2156c81686a90056063458585b5034e3edc353846918363f220d3c465034d06360d8802b205a00dc2da818d00e61b4c31a418d805640b401b85b50ab6100415b818d0a9e18f438188e902fa220a041c037010506c681681ab806e069e2ad86a901ce1b6405e418d806e156c20082b70a9e1b4c614417d9f8e24f47ed41698d02156a0b1c6d90f59055e258920c829f006424684910a9211440e8414b8d5a0a2a077c2f10591010e0218a9d000200ac0778fbb00863ff40a5814f1f9e055c6728ffe82af000401b8ff30d4e34420a7cb99029703bc0009000828f27341df4119899a4a0a077c0ef08ca03ce01585b481df152c0158043126e03bc36985b5006a3f74391889f02c503be7db8fbd0d4e227c07940bb80023fe2021c0011ff240b420b89370086152c3694043a05a010c7f78fe30e461c041544043a05a010c0158fd701de0c143918fbd16d602ea080d2610de102ee0708d7114b60bc44b48c8116f502660158fc280870004015822d0086156c7fd8fbb07da17042ad80011ff6000480080371fe61a940ae8091142603a479b8ffd0752053c40a404f87ae21a435486650b761b0c2f58721163d010e015893700023fe411683d700861aa404c865d170603cc05d804f0da600dc7e140bb820200dc05d4101a01a1c0480540f38d4e00d439180bb9f921c047e340998b6a12c435380351f722ae47e0404f96ae24f47e140438b6a3f2c01ac6a7096205f2015c02b170a010a015c6cb005500be05d9038805700b4027802b1d6600042fb8eae80572e14027802d013200ac18380351fea00bc3338acc806b00b404c830700562e141eb8001159e3f847ff86691ff628947fe87010dd23f3c0f4932b006a3fcc70f837b14e1026601685f6809f2e1428480438a6e00be021802d0ab63abc017802d17323af2021c02d0ab603ac7fa8fff01ce3cdc016855b1ff61c141f582871f9d00e60a48ffc805f00bc33783d3065500b601689370a6e00b4027815d028e00e404c868b01e63bb47948f090bbe14546a780431c0903ce0008efa813300b401c804f02ba0fac76e404f828e00e40168099009e14dc5b580011dda3194183880d27f60b3c132854f023227fc40f91d11e123bec79493c91e39013e0278537005a00e404c8b6b01e62ab418393fb059e099408c89ff24321e2c55481bc81e7) (q (ReplayFast.packedGroup 6 0x10b4080873b0e8e29ea0f3ccb11e09017e02f841703cd077e0ef8ad883cf017c000801700fa260c1718b171566194c21582cb069e0bc410a823103ce111411f86a7219e040411d8a06847f00040f382cb05e206849b4810104762822080c101149d08ee17d8b868463085446091cb05c60b2c1788b17069e005c0eb81f3038609645fd421580be2c5c1a782e3059610ac4c186530c8619040ae8ab3002e2d0c00081a100fa503c0bb886b24b22bbc0788525042a079c8b984450462433c3539368846310b42298881063a1e2425386f90db5085602f89830c7e4c1c5ab87d71182472c5a1815d156605dc5778525002e0b8c21582cb05e22c5c19d81d703e6070c12382352172085410783e4842b0b8c16582f10856260c329807d21320cd410a8d94810745bc58c856d055612ec405868e80db1224673806c80bf005c58b898305c60b2c510834f0ca6017c041833b02a208ec11f8ab323020bc400b8f0d04de2cbc418882d1256334c6ec8231045626b45c3423f80fa441a11dcb1706ae431210ac2e314422acc115405f802e020c1718b1706760d5c165805f16ae1f5c178823b218907763518c088107020c061c357162d020e06181dd002e0b8c58b89830596288419d82f101060854353823f091e18b211fc01705ca06849b4917504fa149c631421585962d5c3eb823f05e20fa2041c2e305960bc44c186531442005c172807d219e08540418d9e84fb4cfc50442158a5e24ac10a40c385c6288413e80c2852750545c3427d9306194c1718a21002e077417280e71f323e942168ac50aaa283c7d3423fa4de070a101c1f3040508e60738f7283bb077400b807d05c62c5c19d8238847708d412383e9038508e6232844516ae1f5c93082cb05e2426c11a8247259e075a0eec1dd0472005c03e93dd21f508e60ee807d05c608e4979848f088908e616582f100fa07345ab92610422123c4d581d88423425449e8ede83bb0844507801700fa260c32b865305c60b2c17881dd02a211120eec07d118223c40a881dc8423283c03e898304221114033807d21da447c2aa82e305960bc458b834f156611140b092f30ca6190c3208017039a08e45fd8259038607cc4cc892f11aa155a11cc653002e01f4a0780e7024e3de47b88d570aaa25f2108c2e3162e288419d821083bb0774875422b802e0c6a108c2e305960bc45ab801700fa2dec0f981c3048e1f5c11a884e841f12240aa4203885a19943d8820305e24a043b0854f0ed2279c56c420383ae2164414854f116a184a0fec92d09f64c9a0f7c645117507b614981890159079e9e890aa80fb067c03e414b89ca35aa068c49701a1051e80686a71fb901f603e805503dd01f64df819f03ce052c1ff86510a7a147c2908609000200640a381ed14920edc03e84610c56141c9f385c880fb052c29e85210a3e079c0a381ed0c12113c2f3807c83db182429e801907f2309c5298c1d013217220a3c1e7029614f428f854f07fe1944290859f028e2a74000869304061aec02193a703da06cc0de8893047e42ca0f6cc670456367a0f3c14b0a7a147c290860906fe00645a689cd03ce25240f6925903fa1b9a0f3cb4d06fe079a0f6c14b139a00045a6853d06fe00644a481ed1791080e62c853d000200642b3855f24ee237c2e4942507f1079e249823b03cd051e00c83d123b6052c1ff8ab70ca200040a3869683fb1b8c4d7414b937e267c0fe820302961acc36c82a101ce46420a5d191133e00641e892370032080c0a8820303fa052c00c93d5039a0a7410886b309262f1424083e7041e182c2f386dc8423053c0ddc0e71f51053e35983b0829700641e89237040607f4108814f047206ec15980f700324f542bd814a83771acc0fb822318ce06ec0738f991f4e263c7d241bb8d920b440dd824e8473123c6df86b30446030a0c6c0e71f11053e00c93d501ee1acc1e886510cba32bc0c683e7029612440a784cd2506167c30686e504d208e42928949026213b413e82df27e508e611c829b0567039c6af42af81ce359214dc1f703aa20c491a851b01ce15547d34239891e030a101c99f0406459c101823904db1c0c8be423984060f4400c81fd0472084491b826c851714942a7807d108e18da136c3d10032476c8bd8f091baa09dc56d86a104d9080e10183d10032476c11c8211051605f48c98f130d261b2413b87551bbd0a2e11c820307a200648ed8211246e464c789841d1bbd080e10183d10032476c11c8211053605f438181d30d260a2c8d98f2d0b1a37ca14dc3d103c6080c108823903f20f4400c91db053637c42258d4e85370f4400c91db05361e6479484b1274a167214dc3d10032476c4b8828a84070f4400c91db04720844101923705361c0c8d1429ba3423c7420e8de484070f4400c81fd23b608e410886930536080c0be87030d9246cc7968df305a209dc22b42038ca2080c350928718ce353a101c2030d4637c40738223078d0a6e3498019089a0f448ed828ba2aa3bec8ac8dc70e061072136c2230c7108e64cf919104da084414d81fd07a2078c356823905160aba11ccde5044608e2157d1b1235e07ec6f542a981ce359a14dd1910d2607f414d86ad01ce1b646ac866706f90a6e10881fd0d5a1ad411180e7096a0df2145c6ad0cca0a1e36c85d884db09b40fe42038ca2080c9438d4e8447) (ReplayFast.packedGroup 6 0x454211fc527194908ee8b2916322ba51046e4423195e60b3a115c16f035d08a61aa824284370d5447c8cc315f1057e1aa815e842b1c0c7964211801a50c2101c5272602308c213848508410406355810105462c943fd85e313b60fca08bc117139d07f63808e9283df1ab464341df84e203b20edc397035d071e009865300660b5c0e341c38e0244aa0b7c34f02dd06fe3808df4835f03c41e4821682ef1c048ad416f86060b3a09cc34d059d04062688b25054606bc2e74085830600a41e986b909aa0f6a041c275139d017e0df863e80a3173c28188be806b10b40284023962e0b8c1658395006a008c678878d010617e2011c035162e0b8c165839500be005c1b9802305c600d44c1805f07ea161c9d390df14223c9201ac023162e0b8c16583d7002e00d4678813902dd00d658b82e305960e544c1865300be073401a8085020100d6011800100fa05dc87681770046260c58b805f05c60b2c1ca81cd002e194c43581ef06ba161c05f83d700fa0c2c8ed81c3037a06cc01a90a2838705dc03e805f0046260c58b82e305960e540e680170ca621ac0f7835d0b0e4e9c17886430c822d5c5bd9261042207cc0ec8955038626ac253826282ef017c0118983162e0b8c1658395039a005c329886b03de0d7405f8587274e0b2c178800107ae0c2c8ed81db02ee284477941779b2e05dc85441db83b628440de834283b7076c0ef81bd218212c467741ef877a0dc499041e79776301468d41db8c7e4c1c46091d101c225646ce41bf878220220dac489174502fe1eb80170a7e0bbc05f83de822f045c0ad419d896212cc8774023802e008c171813919e2040c32282cd059605be19f84ed281d040e00b82e3020604e6282825506ee190c32981c30d7e09041658327170e076a081ccf1131a005c17482d50391020e00b83bb0272040c924402380be005c01182e5141e05f2011c02301050406061835c8047008c02f91908047008c080801709710406011810100be4544507801705ca017c8d78deb18d246c2080c3d516e1021600b83bd07760bac12d932080a310bc6ce4023802e0b9402f801700fa073401189830ca60b8c16582cd072a030c1ae83bd0776096c0ba8a6303862bbc2cb82290a9a01442f4808481870b8c1658645002e13b4387408d802e0bac12d81ca8047017c4c193a721be020c04681550ca619042a3863f260e2a8c8c0842d086e44f46ec802309f902368af81a10c7e4c1c9b58017034212ac9b4842d22624f4c78082e31421020e02f807780fa4482034cb27004a060c3cb816f0b86182431b819c80bf017c20b823a80bf030c03489830cae191402f863d002e01dc000810105c62acc1d08083037e28440da8cb1170e3bdca00808c836b0b8c02f89830c7a28445598657002e07bc69f87011b8a50540da80f1079237041408230837f00046cb90af170e1c04a0090b0820301dc034801705c62acc0ae940f010604bc0008dbe8107260c3298069010601dc17182cb05e2005c0008177228d01de03489830cae017c31e801700fa04041718ab3162e0d3c0f381bf03fa2e1c9248c11043622ac07f85ed00ee15342c9806083fb366c6dd8a1127a6350a0dfc05f13060b8c16582f1162e0d3c55986570c8a18f400b870303de32c45c39249282a091c0df41ef9b46370c50893d31a95079e00b805f1306194c034808305c60b2c1788a210c7a06840bb81e7218644ec50893d31e15079e38180e726ad06fe0c5943b07350406041898300be005c17182cb05e204040bb8983002e0b8c559805f1442503c32b812f1bb21c0c0738d6282ef293c49588308203194c32b91810e06466a041c0691306195c02f807d03fa00048788701037243ca034c0c31306195c02f863d002e01f40e6823b168608fc041806902ee10b41718b17156605741d082cb06760bc408081bf006a080c0f781e7170e09f492441ef83de260a0f3cd4b0e0235320dfc2e30802194c32b86450c86190400b81b903be32c45c383c3182a492460881bf11560a5407f852500ee018437f845909f21b7c44284b11241077e4e38da482ef01a4041823b1306194c32b864500be05dc01a820303be1c0445d8f1883bf191445d8f1a82ef194c869870103cd01a6041823f04762d0c4c1805f0c7a083c10a8ab302ba05dc577852503be0f742a7887100d2273a10ac9830ca6195c02f82150e02466a10ac9830ca64674101c1b90475079e0dc90d4810708fc11d89830cae191402f863d0456020c1018701042a42f41718dd11422079a101c083045608fc11d89830c8a017c31e82e315660e8416582f10202096450881b50406374c6588f0684072acc1718017282a2e1c1e48dcf0406070a12cc2e3002e42fc1498d98810708ec4c186530cae1904041805e845708fc11d89830cae017c12c829b0e0208541718ab302ba08ac6e8429b847e017c4c1823b04b20b8c559815d05960bc408081b90456374a13ec247046a256c41f42598ca6195c3208083834245b43808083162d08fe03e898317b6017c380823b00fa06e488f423b8476260c32b81a105c628847d280e7269508ee02f87030e02283c8c741fd9306195c02f807d0f3e07f43818a0f224d07f603e805f1306195c58b834f05c62acc3cf86530c7a005c8869097282a28440da80f12566442414081fd046324b416081c2842b))) (q (ReplayFast.packedGroup 6 0x3a40b38d0b157e065c0b3848f037a4cfc0d941bd83ee1dfc40e8e02836734746838d48832f059c6858abf02ce06cc99f81968367059c63341979a82151c68e416780aa059c50d822682cf01540e9847c819301b41e98029265601b403980f3264601540cb80e702ce032424784cb27ba080c633805504ea347c699818316ca22fc1518a24819301540cb816701ce319c5ab87d7011200046b38d370a8e136419d80c882cf14443828167028a0bac98383e503660f8c24284cb27ba109c21041b383a645fa0b3c00103a6059a0cbc0011bb200040fb83b91ce903ce0368abf00e601b499f80f28203209c47d40f380fa03cc0fb83b900fa0ad2079c0551b6d03a603680e900e503b60e980e481d30154000919080e701cc042c0230b4901ce011804300da03a40428b6d01da01cc0a4833b23ae0402076c023200e008c07680730832389c11f902e80e71c1401180f300e6052419d8a2505e2077c080c023204d01ce011807281db008c076807d08323faa076c70301da1c14011807d14623fba076c02300fa3fb2042c06d01d202140118b6d00850216011804301ce021479e40e980da0004037c023202501b6037804b00aa4542031c271009601b40378063020203b402a822d00462d5c41380e7056e28941738149072a0cec07491d50a4a091c61184850e660f1c7bf4175819a2b02074c01111ca03a408341018a120402031c04b00da01bc0ba8063227905d6138804b00da05d403740ed80aa45640768175227a039c2938c23090a342c6338ef31b7e1b5c7c0417581da040602a91391cc6151c8a240ed8202018e03183d718ce342c076410180aa398c538913881db0a0c6df40e982ea0d72037c02300963fe2036c04b00da01bc02a80e9228a28c423c40e9846e4512037c0231fea1c143818fff14623ff2036c04b00da2aa402a8137050101b60258aa9004640047fe80370e0206e47ff406b89e2010a025c271045a008c02583d5006e01b40358ad10f1623046699219239601bc50d8a2505ce052463382b705e20cec1ca91c109b203a408083f100222c741ae83bd02ea0a141b880ec82030f546ff827d1c0503a65688cd302920cec26c83d5107a2aa445d81011a6101be07483d511760f5441e806f004600dc63381970202377c13a80e71a3d065e633878b24320adc1ea883d12d2157421381f3026e2c64198819712721b9c4d78501082637820cbcc67004600dc32386430d561a6c13a8d2c80df01bc074c023006e0f546338d0b03c6353a037c3d511760f5441e863f032e23048e58023006e319c080806f05aa4702037c2751a6101ae036804b04e201ac074806e81db25ac1a340e98366289417883d501d901be0358023006e01bc074826f14220b4422b8067058901be1ea88bb00dd06ce50d8023006e3c92076c83d1176008c01b83d501da20c40a291c10a4606cc74740ed804600dc0de80ed0d5620bc0fa41bda60e323c01181f714f6325c68a850b06d103b66f882071a6d03a610a8f1280df008c01b83d5107a0b140fb80ed00de323c9838a7b192e142c1b48447231501ae0118037045a01ac1d580e9144a05241ba814281d301ac2418023006e07f407481bc83fb008c01b83d5062e04dc0dfc1e3037d01ae0fe8aa9004600dc0de8023006e2844168806b04923a320fec023006e2aa41748145026e07f2174caa907aa20f40118037062e04dc0df41f587aa0f64355827d060216220d9c27d1d09065e9838c8f0b7a273c290854f0a4a0c420b3ce7d0e0a3a4a0a2c83f104a26c2076c1f7004600dc3558809104a4814746406f904a20c4902933b1d1d01b601185a5009701b4025806e819301a46a0406f80aa45da02dc1b90365012e138806d00b628941788149067603b413482e714362aa40378c67009601c4073859d094e03246a38e01032e3a82064c0c924222d946af40c996ca384a037c05b14360154792805b144a0bc40a4833b01da09a41738055004603241758e8d002201bc6f5801d1962033490892d50c9202b42a2861901ce0df436b8a3511c9032602d8aa900e301548c8406f83ee10bca09939680971e2c90c8ad119a618fc90187eb049220743fa848900de01c49f484d9168e06b40fa84a9019205142e983670096059a02dc2e900b601546858f2480b70ba4176805518ce0bbc16a805b1bd50bbe8c885471d190bb61eb85df01c225a42ae842703e622ec4ba8d2e85d7122419242e980aa089c02a919100aa06e420d42d58f16486423542c59bbe1c0c6f9416980860f6421687f31962388a036c06d1552008c80980e71e7a29e4816406d858a008c138806d200e008c2ad90132052039c2018f3d205605a4816406d858a09c4011863f24064c1c070900707ae010c0368d7719623892162c02306090396072910e8583124c33042b783f216020dec93703790ad602a8e5c8567015488742ab8306101a151c1591252173205ec5cb017a09642e1405b91822dec8e891cb03e6076402d8269084e0eb2150c7051be90a6e01187ac8203009408041698d521ec40b442938e12406a06ac01d03a203541e2427180fa09c402a91208387070c894428182ee45620fec1fd1d2106fe0df8df284fb193c1e5427598ce341c6f8427180463fa2131c2810df2035c162425b8792085c14b4259819a007426b8bc0823316bc08c42558a76) (q (ReplayFast.packedGroup 6 0x73c0d985f303d2105c023800d276907a66cf86a51bcd078625182ce83bf36946ce8d971b46366c6358d94839f06cc0dec53722e506ce82286a7032e41aa0d8c5310a3d065e1ea80f2830307cc168827f136905f67a3816981ce41020b1c1e1005505060238fb68207364c10980731b4d016603e8db6808b016403e86690cce011483040a7933e051a022c059008a058c334865d014e199484390790aaa00642dc899f1b1a06048424045820619a405380590cce1994320816920c241ac8438ec90e0a155425884690fd24224353887d10fe41148dd889b028211b428d8485008905a60cf805882c7040c3348fc2828f1c14381908c820726fc02c40a78cd241d403e8059814e01641384071804605f47f7406d8046051a02cc0a700b201c402c806f014d016603680a700461994334864700b2040c7ee802302c5040e01180730d4e16d202cc10300da029c02c86650cba190402a8169032e4694323842d144a0bc429185891061012e31e804a832f015422491a5085a07e463e804b80964e720b4c0a700aa040c03686650cba191c8d286fd08cd040e03680a70046199c3328fff00aa456a036c0a700b2199c32e816900da2e6433380a702d2197402c806d0d6a191c36c80e7096901b6074864900da015408181f9144a0b9c17881e325d2075c6e38249106224ac0088e6880db008c7e7806d00461a9c2df8ff282d3029c01180590cd215540b48197085a27c499288790a4a486445a81bd036606c42da41bda45207e416886830ed21cba0d9c0a70046152a0cbc6490cba01640538169032e130c32e824e832f065c0118055006e3f543539004832f008c812855503c628941358de482d31924334865d0cce029c011816900aa1554382886723be065a0b4c867085e1c140b485470b69040e01181bc81d3008c7e780552165031e8348ec70236362a053c10300b2199c332865d0cd2191c35a80e7014e031c07481b31e8e2b4c7ac41b38db240ec81f904b208610b453c844110cd03a632384ad0db240f2063c0e703be039c0e780e70c9207a40d9905b20a21c143af8fb9018e03a20f4c6a7178629e47c541b3885a039c43381b2814f040c07380590cd2029c7a48a7920b9029e08180e700b2199c33486b5014e077e2568a7920cd029e08180e700b2197433486b5014e073e0e78a792101029e08180e700b2199433486b5014e06ce24e8a792121029e216810300b219a432486410aaa252c99284850a4a2c940798a7f0ebe010a02cc059014e040e3349074814f016405381030cd24152081c6650cba19a432486470c821ad40d981f5020607ec1b581fd20fe3f24216868710de21dc0f188bb23a2209c6c88ecd14be26dc073824720e233ac24e41038cd2197433281b303ea149c08181df0cca1974334864920fe10b4343886f10ee47443f2882703d236440058c13003e3b349ea89b720e107a6332865d0cd241fc53e8a5f0bf63b32081c6410cd219940d981f503d210bc255886f23a231ec0818fc883d319043348665036607d41018fc91b22005c1298a9f03d2039c7ab42038cd2197433281fd8a4e077e63581de83f738d46358e3a83eb19a432380e70db23d520d9c6650cba19a40d9907d211a412421688670d4e039c847906f02c23d520d9c6650cba19a429381b303bf41fc2aa8649264a10bc0f18d8a83671c0c29386650cd21ad42168c6b20964c0435380e7212241c444086eb0939029e33480590cce418202cc6670046016405381479fc2015487a40a780b2008c0538fed00aa44a2053c0590cba008c0538fe700aa4462053c6490cca01640538023028e010c7f781fb107a35b20a3c059028e19940bec0552255051e02a864900b2029c0fd81e31b6d029e01182b31fc901660118059014e405c02a9194814f0164333914d0046199432e8649014e10b40a38043206a40dc43380370f824e520a3c0a700aa46dc2aa863b03c637ca053c023204201548d140598366016429380a703f230bc33386650c920154293915b0ba2078c6e340a78a4e008c33386650086029c7ff85d11ade4f348fb40a78046010c29387030cca19a42168ac50aaa4c04053846501ce051c81c88031e85029e01185b480b3197401181b30cce199433486490c8e0164053817d0b6a191c02a81f903be465c21692a70b12233a0efc1f9085a459411d935b0ff905f6005842d004605f48b290030ed607e434187fd119e04bc16893070d8905f60118037232e008c0059431008607e421692a7119e2344647926115b2081429140a78cce44f202cc02300b205f48a2802300b210b40ef81f50a5614a40fe8c8f260e2a8c053830d0085029e216840909522b642ff81f927c2265c67980a683fb008c467901b17e6465a0fac465004621d4983863f27561ea480d41df885a008c02c81f5260e0f8c011805903be07d6467901b1bbe138c8cb41df885a323c98393e1136e2a8c3c588c1243222d40ef8d2b1176350a0efc0230e4e27e480c41b3836619748c041b38046199c32e81b3037b3fdc02a91488367008c32e86650366408c02a91a48367197463481bd0c92149c2aa81b3264906f601180431aea002c8fb41b380aa065e0f1830082cf2694326853903a21b9c2b240f383c63632074c1e31b05032647588e1067e499c3568665282a180425e83fa80e701cc079806d0192) (ReplayFast.packedGroup 6 0xf4c998805c829f0034594413b801a48aa08ec64b06de0f3c16640bd801a2d6a00dc0bd0036047417d814f0595006e325813b059e0b3418181530036090a0a9c3d50c9202f41be80e702e2054a09dc15302ca04ec0b8c00d00e60f5c8624165800a192c004834b067e03c406c8251048204bc389415387aa192405e837d01ce0f5c09a9074829f0cbc1968164827f0de4972413b87aa192405e85d881ab00141ce839f015902f606a80bd07ae04d41ea906a817b0f5c09a80d507a6418400680d507ae04d405e8ec9027611a48438f11211104ee1eb813520ea035600680bd0c961b6403c80731dba192c36c813b01aa00341eb864b0db201cc86240d5801a192c36c80d500e60f5c31a824514624e7206ac00d00e6035209dc00d00e60f4c855407b801a01e403980d502760f4c03d84b1216501ee006807300f201ec06a413b80f23b7206ac3d5218101ee006824700f611ba05ec1750c961b641eb813507aa1d440a783c319860a5414b8359017a4b9c3a883d7026a192c36c83c3052a0a5c12c8cc302e6054c06a813b02ca04fc312414f8ea2192c36c83d7026a00240a7829501e20d040b8893325c9053e06c82b10ee504d632286491162011a091c9e9060e078404e4119801a18fa075c00d118103161f888e50e1e165c2a6861f0c5616ac084867a816b197c327814905ce4e1c38c409f801a10c2047c08f1e49024e00681ad261a4864385878a811f012403c8ec8810b00342d34079804601540214077808e13c401540538bfa157c0d84049908a00aa00ac017008d003600680491352014a006c00d00a621140b1400da1120124029800d0d42021462880151012008c01b8076802b012400a8001004600dc8a840158092024c00a848f227a024c0248015091e014c04280e7011e3e0200ac049004600dc8c881bb0046012401b809300a6073400a9121013e0a740a78053039a012414e800d0d420214628930707aa00c49958a45090a01e41f287730a4a094404c88e505a20cbc22b80f104d20d443c0409f8046012401b8053001a00c404f40158046012401b8093001a014c0188015013f07948a840158046012402981cd053a053c024800d00a600c42498015178a06ac3ee83e70c161b72049c07d0126014c024800d0d4202146288809013d024e006804900a61a840428c511012023c03e8f72811f0034350822280a7012400686a100a6023c0628093004600dc04281f7224220244128831168e08bc0ea4093818a024c006808f0092422482a842f016a10e483a40b58126023c00690890092031482a80b514710316049804900fa42244b690750143039c0b08f50810b021402440938a6e014c02491ab082e014c35280492356070484184c7008e024c4df92f28127014c02491ab001a023c05a862c811f014c352804904aa070404793c501d6420a047c04900a609540e0848f0a6e4182029c049011e123c049805301d240f2029c0930142014c03b904480a702840498053011e197402486a103822c1481d40a1801a10bc0498053011e197402483d50d422e0c050904521b6008c81681f70cee46445b184aa814300342178093009210e400681c1016a05f2049c053011e012435085f30125023e0298c65011d024e23b802a811f012404780a080a7014c062882b01d60124029808f0125031602480530126123c0e085372079024e02480a1091e42ca029c053219e024c8228023205a003421a80a100921a84062804500fa44844048219038903160499045004640b403e8b212241024e29b80a080a7014c04980b9908a011a049c049011f07048224053882e0122016c1a102f600b2024c08f0092014c04986a72089024e029906a811f06f4024cb990091014e024802300aa2e643694049a74a4e9c0299151009210a48444049811e008c9d2805322a2012408c800101ce457a024c08f004640b400693a5274e014c8a880491e4a1a8455f83cd04523144737826924460ea405c809302f20d12047c00d004640b40fb807d22424e949d3805322a2012479280010d4246440738119157e08a474682470189014e047908900a644849d293a702c6196414781b680a7023c9d293a72112014c4028f2480a702249d393a5011e42240b18053080200348bb8c17036a3a32047c07d2242048c0478f24824700342178023205a07dc9d293a70d42158c6288247191e1f9c68a8a7b007e0bc42a7812724d5023e006807d224210bc011902d03ee048c59992d3011e115c96f81d505a202e44188ccf1cdd048e0068023205a323c0ca408f801a10bc011902d03ee023c01e87e7032900360d9800d0d42048c8c880e70db23ea2091c1b3014a37aa08ec3b3003e0bec09a8123150a04720f8c0a521ed063e03e8daa8233258c022837c80c30464470893906c60cfc0c78631097a2b1c12e85030a02018449b813527ea07c20c7c939031e1b9c1b18a4924b20182103c07d1b5908162af82fb0241080e03e8da883fb078c6df41fb83c601620fac55b200107965bf81e48163007414684d10f8e02c20f4c1e31a410706011803683672e64006c00d0366008c02a81c0839f01f46ca41b3a74e019c6f5400d8366073c00680a10cd217cc01581e9184a22c20f4cdeb001b06cc29b81b303ea07a4350802b041200344f482a519162ee416e8231184a072416384a283eb)))) (q (q (ReplayFast.packedGroup 6 0x1c472823b0bd228840498bc9035e4f942e186230935024e00380798596043c387400782d60b6416f8aed01e208ec03c813302d602540ad8183023e001c16c82e700f203d4068846502be02545fa816b02b62874163817905be17bc19d83b5210a004c008810d000a27f4084818526561924325864509fe024c31584db01aa036c37b88c30dbd036e3dd869527fe1dea06ac46509b63b2419b8765209a0e940899082812713fc322864b0c92010c1da848505a2074425084f70a0201fc123857905721b7c34c817101261b0204ac48508ca034403c859f0bae036c2fa860f0c1a4f6c16380e308ca03440af811f000e0b9c84282d1002605ac008813d148627f402180d51112221c92d9219012a02de426807e812b3b2423280b709a605cc04a8097071e05fc0ba8391102e206c0f0870310aa242c21282f70f5e2c1a071c46500f2034406d86230bc6126a06dc5e30b86042c97c40d180f203d40088111255901e616f82d902d601e457680f10476121400880990a7214f41eb8525023e001c16884650026126c06d807f048e22ec021807ba61a415203cc09908ca01ec002807880f7057c16f80130bd2038c39940798132119403c807b05be0b640b58011140a150c06881d10d12061c0be815b069a182c07880cf18660ac4059407b85ce0b7c16c816b0a9a2bb431880f1093608ea03cc46502be026417382df002605ac03c854d00f6021e04380e38476097a03dc09902d60fbc24b81d1030a4f6c0ad82c70b8a048203cc465013205ac00886310a86126c346400788ca05ac03e811702be04c44e98aed04360b6417380f10476001c04c85e90a9a18c424d4007822e0034232815f0262086c173801102d6274c57682d901e201ec6198079048a08ec24280070b3e04fa003c07b000e01f44e9816b15da0b64078877301b604cc00889fd08b600340af82e7186601e4122801300860b0c15f823b01c628740ad82c7030a042426d932b0c92192c32286df0d321eec51681c903bd01ee4e9816b15da0b64078823b090a0b440af801302164be411f85e300f508fe242816b00fa057c009849b0c46170c03dc15b03060424021807b2655042e163810b27b508ee0b580110475086e0b58aed13a60044165870f065203c410d823b81020aec399421b82d601f40af81af02b6288447285e10e1e165c2a68525001a1214518939d02a506be5ce82ca82fb28749ed860f0b861784084809882bf05ac498835502be4f6c30785c30bc2178c472873305be094410d413180fa00340098fcd00aa428a08bc07d001a05742b090a300224ab408b80990223044428f411780224ab40b585250a66045c0b58aed13a6253c55480110b3e16cc0be81d1090a020406d813701e20cc416c82fb182a04c419c40638756158408f800120d6018c0d7411f8026047c01541af82ba430206ec23b02d241341ec840101222d0c8428701035e006c8218d81163205bc06e423ba09604dc0b441afa07a1c04339903b18d610b482081af003607cc3f88d80846f4104118908480831d5c01540078ee601040034235955242143808101826a04040d842338a4e054a118c5270e06054a117c42d035503060d08423130501ce1ea80c0801b00340394063801a018a0a2c00d0289055e0068156845b00342cd405f801a017a115c00d283903f600680fc844700343914219801a100a10ac00d09b1084e0068968841300342a34205801a0e620f6c00d07ed0786006846883b7003498041d5801a29c20e5c00d146d07260068c66838b00342ae41bd801a20720ddc00d24b906de00693e8836b00349b341b3801a26120d8c00d23a906be006899683570034433419d801a48220c9c00d13890626006889282fb00348f3417b801a477a0a9c00d184504fe0069216826b00345ab412b801a1e2a092c00d15a10386006846e81ab003423840cd801a11ca061c00d046902be00682328117238419f834b0d6624e404583d503c62a6c23a80f70dce03c45b59259040902b6006874281571e8482240a38c9e07ba002c005162102360069292803700340704013802605ac17180c303921c3c0e5833307920d344fd82c88013001465840078012001c002c64500362a7c322801b0012064c002801b00460f5c09a80310702023405183a3073e0e9c41a8ec907ae0f4c32583d50c922e6c08686150dca15d42c781731246249c48c890f0e7e04aa051c30314b50236066818901aa04940a98591115d001600280ab019a02340f6801b0c8a00241e481af027e072a046c0ab019a006c0028645014602b40c4808c814702ac05780cd0c8a192c00d836b07ae04d400480a302f6035452d417b8c8a192c00d836b07ae04d412d40af819a191400d8005242202bc1d1808d811a06ba055c6450c96006c1b5802307ae04d41e983d51d9205f4055829f053205cc48a904d04e6422a055c17b0036191400480ab03270f2455781ae8157192c324830f0f6e1d9c05586e482f705ec57d417d8036191416e822a82f71914325801b06d60f5c09a89b903b502ae00283d307aa00242b78193176e136a051c3d307aa0e8c05180ab0c320bd43e984da82eb0fb4831417382e6417c259906282e712dc258906c82e30a641e983d5053e3b241e890511356067448a41658ab63eea0a9c3d7000a0f4c05781250c2215ca02ec00507a2) (q (ReplayFast.packedGroup 6 0x24367407b815202cc03d802b01c203e48cc8e7f0a2a00246f040f984961042070c3d7041902ce006906b2106092c83c40a9813a02a4059802b01c205b419140e1882e03e47d440b3908a02a2058c701010902a6058809d0152057484440b1805e008c006855b1642433a054c02f1ec600347a8409d8162027400687350152422408780b320f2328c554908506a61c042d8906b02de16ec3578a92816702a404e80b1001a038438080b2821f02a404e80b1001a4224087842d01c210e4380906b0bbe108a087c0a9013a02c400690790ca63f0c124823481c302c40069089085a10e42d8906a815302c401dc307059e0cec5678669108a156c124803b0361027605880e1170a043c41c9219022240ac054809c82232114070410f81c22e14058810f04922114815410f947e030a070c0b1001a03840dc908681c302c400690891302421a058c107016204341ec802f18ca433c216843921721bb407084af0a6e4362086c02f21bd041e011802f063d038e169852d0fbe2142067c0cf1b21037633f89030429035e626802a817700bc8238b8521c102de00b93b4816300bc00080dd207902be062906a814b009c8f84093849202ba032c00d01c6016e00685df1c6d00be02d80a501b200bc02a807d155244a202dc0d900ca00bc052805b07ae024c0e4822303aa023c554883d117634ca049caa90125029601780b101b20724052805507ae07ea058c0a500b60364232802f0e0e01540dc80d6814b0294383809380ca00bc06c86770125029606c8065005e016c1eb81c90446075404783f504f1024e06c802f00aa016c23283d7037206fa045caeb107a22ec69a406b8002398a032c06501b200bc02a800100d62aa4140406b81b200bc00081c900d6398c0028dbe80d7016c06c800103aa0294101406580ca016a030c8f905a20bc40d6823d017900be06c802300022e640fa800101b2008c0178b99200100be02d80d9004611940218d1306961ab414689c30ac62e64030802f00d606e430b406b857a099a017c0d90046032402183d7107a2aa494581ef005e3fb46b68fef045a3f9a017c0d900462e64017801b010a35d2030c0d9004601aa02dc0d9004602ec02d8061008602c42ad406180b61acc049810b01b2008c05b808b00c207046f540b780b62c64554857f06621acc49c85a3016e0f5c0f1836301b201f404981c10176000408c810b020e36dc2c4842708261bec0f3409380b6024c06c8023021a02c449b410d8afe024e554805b01760364086809303820f5c0df410d81b2016c0e08aa901af01f40e1405b81b2008c803805b01ae03640c7805b01b2142403e81f080b702ec06c805b0426109c0e281f301ae25d46e6405b81b22aa402a805a81af2aa406c805500b60722064c07d01b102ee00080bb01b2008c7f98055227102ee55480bb0d6603640e0800101ae03240868177021600041eb81fc821b00048ac40d781b20704000915901b2238435986d90382035c0478b73126e0364000817701d6042c8e5810d00020f5c0f18dc0821b489c1788a5b1b8d035e06c81c100020f5c41e80d702ee07246e340d791c20e3406b81668177036401180ba8217042c06c40cd8962220c44788e918860332085c12b091603aa083c023039a196c2d640d78c6206942d180d7020d042632f82fd0eea1dda083c27b097e2cf206cc107108a0362083c16301b103de244823081eb000483040e1a3ca0382071c0091b19036e003832281b32e6484440d583321d12058c0f7001202c2067c0091c75018635980b100c1031620b9088816f2c64373854081672aa4842404b8a12012a034c00700d101760b98ec08007000c02e40a780fa029a04fc0231e79026e0448042813307b408c40958e060862049c6b31329024633a812a810f008c02a855a81031acc04f4037804600dc3599145132a377a022c0450ce101fe048853f02860b9c3a98106809b346c9fc85e3009901ee013802a80f30f4ca19405392ba2c3c2728b99044a0ffc1d08b4312ba0f5c5fd88bb00a6098413140639d9214f493b851f0a9e167c0c44013a0d600348524007800e018c009835502be4f6c675878104a2095c1d18cc301e1004e0098a05010e0b7c0ac81090e21004e003811f012601e4062816100f60034122801307e205ac00882d10132025404d807f0102091c24281350232209c98381ad070e0f947e6409985a2058403d800d048a004c1f8804301664f6c09a8827213606b412387330212121404c852502a502ce16f82d905a2058403d800d048a05ac008834d01e208ec24280b3039204d46d1882701b202da059d09b0466431203dc16b002201ec9ed815902b60d342db8079018a0b6416380f10476103c4a38133024101e61f882e700f102569ed834d02d6056c0ac801105b203c411d8c33019e27b448b80b280f701ec03c83f080f70fc416c82df022a01ec09c80f080f70fc403d8773012a02641738733092a153431081150b2616540b58011128e149408f8161076a0afc16184130972484c3b1845d20aa41840c9907880f7025404c8525023e0b7c16880070026091c12f823b090a01ec2da40d1a7a6010a04ac10907e1024e835800d2171021e003811f002605ac03e906b0926021a003c093000e1c3c0b582cb13a62bb419480f08127001c387801101260f5c4ce409388ca) (ReplayFast.packedGroup 6 0xdc00a8041009a00ec0398001008e15543828011210a06d41188c8f246a12142069343094e486a008c001008e03641ea819b02ca049408d8cd31b02476c0a4801103d20cec10a403b8002046c01d8d88809b000408d8d850077011c183803a808301041ea81c1107a371a020c001006e01040e083d5107a377a020c00103820f641ea87050aaa010441e8119191e103425392831a3622ec028804c8083046c0068d9e806f00dc03e8037008200041ea883d1b5901061ea8041107a039c22f8d56808300341ea883d1b2900de1ea883d00020f542c58d83269a011a00ac015008201cc08d803700ba36d403e8d9080bb11942da8d8d001a07e41018001040e1c1408c8c8f026a209c2aa813b081a09a425381a9048e500c0738b651aa900de000811b002a010402e80371b0a08bc6c4403780020054020811b00ba003401b8d971b3600d40d5403780020054020811b08ca01cc2da805d006e07041178dc680bb00046e28ddd1b2200340e08da50542020202dd3070289014e832800d2161013e2aa817a809301c482d4041800202dc02340158002005408d8d9d1bae117c4894015801a11940448151018e000400a4033907e2094902867f042a024c18c835f07060802016d30724060f9428781b6801f00b4015800f000e29e41048e4c805b00bc015800f000e426c011802d004603dc70e80551c9900b67ed8e4900aa1224016402f800200bc05c903a805f003c000802f008e4112017c007002e0b8c017820f006500be00b82e5108a000411b402d8462439a015c0012189006e01080e70035008600080b880373d1c00cc0230645003e000800f0032050400d8001108a410200dc0010282039c4228f46803300040d0804702d20c8a007c00100461c5c1914001809200645549085026e0064007906b00423b24000906101fa421a007c1370032006c007865d0d56087c842802b00020f5c8309055210e1c0402f80f280572ad400dc01b00560064010800f0002418482a9089009e018c835401b8056006c00c80211d92003c0178001208a418482a9079210e2a748428701026a04ac45a84e3005a363411180ab058241aa016c01b104e1f5c0d68903018500ae00c800120c2006c00c8021005e411483c80850de2209c3eb80dd1c6e004403f90850e0224dc843401b8042010c4df81370032008c05f908500423b24000906120aa421c380822320d6006c0cb40218042008c017802b001a3f5a015c021005e015486f800d004313c400c800f2112057402980190002418471b9055013a3d4200cc537001f003c01082cf05960064331802a8033003c55a801900ba021c03590850afe016c835802d0082156c841908720aa145407e8065011d010602d801900ba021c8358021059e0d3c19d82650596003c32982d7038e03c484190552762010410b84af166100b600c805d010e00b2035c0211449010602d801900ba021c835804120a90176024908880b70314024c00d020d00ee0138b14804300ec0178021001a0064110855a80430084033805a804300846c680210032012402d842f010616ec84440498092008482a405b8092008402e905500420174835805b0032420c28a8d8c80bb016c02480190076156c006805500d601540068019005e19dc6d3405b805e016c00690b9003200ec2ad805b00aa0034024802f2146006402d800d005e0bc486c800d005e01d406a808f0012391202dc021005a00840249055004241ac01880190076156c017800100ca016c047829900ba0a7c841800704e60c8c5b5814c80eb4ecc066406b805e428a024cab5001d0106841801927622ec46c6403b8e2a003a016c02f208900ae02082d703d5006600c802198ca003a00cc02f000242ac00680f4801f003c4df8020801f00640068001001e008454e914b229a41847fc8b8501ae453c7318701033a25cc669882701b90086010802b07ae1a72015c00f000243b40108019001e0004035802b005a105c8a8402d801e0004898402b8bbe00044228ff880430064006800f01e900660078001005e42aa007c00f009200aa007c02b001e0f5c00c879a801f00ac0078021007601dc016403b908a00aa016c03b1cad00ae015802d00ea41ac0108cd520a901d6062802d801a003a015c02b005a01f4841402d8d9600ae010911a801f00bc007807512ba00bc010909a801f00bc010909b004200bc03d8097170a003c38090dc801f0084017802d00f6068404b802b1552073409588b5001e02ec27184e51b41003e09588b5170a043420b8bb9140600bc86e90b909c610940ee8d9f0b3e121429089cf0992003a04bcaa9005e436a03dc02f213600bc03e9044805b00bc8674021815200bc01081a1004600b404b8e372106411403d808f0012363428a80ae812f0f5c04b808f014a05544c14097970a0684017809717aa01ec6478e4521ba06d420290da812f2e1474391a9080a02c48d3407b885a2f5425b858504e621f464792910fde334c4798191012e269c36a822b054e0d841c287c509ea093442188490be2241c3ed92bd0f56032c0ff8098805b008401180a907ae39fc83c8405014a2e148cd808f233a03f48cf841722d10086054807b0042105c8cf40218ab6008459080c4804300b474680211bd61bc44138b9517ad01ee2ad80a9005e01ec72290d9219e42e459090450056))) (q (ReplayFast.packedGroup 6 0xa2409a926103b20bc41648579101d00d606c829b002900ce000802b1732005436c85c703920362015c02701b20054012800f004619ac143402781b22e6400a8025001e00c4011848f0d660794021810b18a21c0c36c802b00f23c943f380e71f663ebc05a80271f4100ae00085c6804f07dc9a3882914fa127c1f88154804b000406c8023004e00948094027804e009421780d903ee00ac96980ad174621e444185d50fc64864930803f041606a40eb8583062a1c341b280e2805703640138025006a10bc01983e10baa03ac40f820b0e1a07dc403803f0fce1f8c41888792886075c205838906261d1c2bb85ff005500d621780d9004a009c01983e103ee47443f291cb0816216c01f803d03ae153c2bb85ff024e0bc401a88d70bb604a201ac00124d62fe2019c1f7085e21bc43b930723a21f948e588270232102c01f81d7041606a438685770bfe0c543a383650ab221741694027804a10bc06c802710e607dc0ed8c97110221bc2ff87e5239600fca2181d70afa0c541c487470057156417987e11159009e000802500de0362012c42f004a076c012842f0a2e4c92012c511085e14340a740178066005c1728033004600ac012870300724212012c0330046009c020800f002e00940228035085e11546c040458066008c020800f005600940229085170a06ac87240458a4e076a019c001004e0104007802b004a0f640198d6b085e01141c38fdb0e06076a022c041001e009401380331ad610bc0158a3103563f72013c01700560094019802700860024a188e1d1fa2122402582311fba28c47ed40278046048c00b802507b216e401340418042010400b803301a1005e01980171fad00e65c2802b18a6062a012c033004a3f340118021207500960128039004601240228ec88093211401cc001006600e2012c00100fa00cc0128140808b00cc04d80418046411201cc07d028100ce00081a1008e0884009402f85a2068c08280ff03ae4c6c077402d801606b40c081a8804f41ac06c802e8037042409640138036009c83580132111009e00d80a12111006e00090748027068423280e70646004c003804c80271c0c8428a792111004624484c50411003e0008011001e011c830401180462114830400f801a03a406c807d000244f406c800f03821acc36c818c801f003c06c802301ce036a007c00f0022398c0098b7f00260364011801b1fe60d5424482310071006e00980d9004e07241048db90036078a013c0d900aa487c23c401381b2008c2b580d903820632008c0012279003e03680d88007000400780d9002600b4023800320ca361481e8fbb0e0a002471882490201000e0008027005a011c008800f20d6004c06c80030e0a412c7e480cf0066029c82d403380b622e2001c0010066009c01680470022003c83580130006033c08c93071172139482d400389ca000402380d9001219cc0738323009e38bc0c1903b1f7204bc31b81bd107a07cc00140338002003c0168047004e004c6c8819f045e360a016c0270026003c008884520d600b4022889d028e421408c93070066139434380488067227484283fd039500b6008800f108a41ac0098d85001213940284027804e010401384e50022003c835802d004e0024009805100a6033c019905a80a722748428095043a414a028ce31209e00ce44e80f7210900b601384e500020044007804720d60364009805120963f2463c8c75019e416c244802d00650146008801301ce0c8c00080130e0a011c0078027001200440288e1b0002011c7dc820920d50146009800f004e00243829089009b036451082d101560232013c0010026003c0088027008e36448358d85033e360c04a9089034e4212013c013001e0044013906b1b0a01160228d83004b009415640459b22025406040278026009c073816d060e2c546ae40138002003c00980211b1101060008123008d004e00080130002011c83a4013824641d2007c0010022008c00680130082366c7e98055273a003c2729096801f000485a83d9001d01060098014806f00046ef4015973200048c84013802200540098037008a01f40208daa808b00dc00880150026013402880e7008901465cc83551a26014c272805080a71d246f840518e924492022c001004607341be83c70089013601b804d09ca01b2026c203006f004400a80370012013400380de809b1c14011855502f6039c00386d0806f0004008801500261c140118037009a36e46b8855500aa05ec07386d106aa01a2026c013009a2e646e3404d8e0a008c2aa80e702f61b445cc83551a2649346f8403780220054009870500460104026855501ce05ec01b86d0809b2e64000803710da04948dd81b71cc501060738f8b006f20f400dc64b0db1004e382800d039a00dc020804d002615540bd80eb216e006c0058c4923ee0aac2b4404d801a012e1ec8705001d01060068023039a35ac02a8102806f0034011803700aa052c7e64037801a073c00684e5214500560088015107a13940068023039a00dc85080531fba42fc0078055009500ee5cc917e806f192c3248023050d00560068023002202246d28dd317320a8400a86490c960a1a00ac07d1b6a082404540118022005400680370236369422f82ae806f00041ea883d1bb900561ea801504224d346c840158002011c41e8d908023) (q (ReplayFast.packedGroup 5 0x8c8448b1706b228e2000c001004641d2002c0010006011c7e14003801a0004001801700222e6400280ed002e004400180d917320014011933f1fe2072402c4003802e036403e80171732001400580030e3e440a001c001002e2e64002800b000600640724003800e002c00b80d90046000c021801b0011001e0058017000600145bf91f3000e005c06c80230006010c0078a2505e200140e480bd04ee019c6d9400f802e0364011800707aa028c00180430392001451282f1040a1372003c001002e2e640028011221e000400b8b99000a00444f5800f000e000c00a8eec8033119490f8008802b00042328017173200140ab81e12816487c895400780020014008800721ee00240008007000a00440018edf21ee005c5cc89eb001e0464647921f22021bcc26190fc800f000400b80d90046000c0218b99000a00444f586b302160f54003801501ce1f42003c135104e0364011804319d6091c0034015800a078c6ab40118192005a001c0170192000c00a801701b20014011801900223fa200cc001000a441c00b814906aa002200ac017000a002c5bf82388023000400b80d9173200144f581c88017000400291068013039c00840038006002c00480168023005c00c80d88017005c06c800500fa36c2003c4e10359001600b8015000e036401180050086002c00180d900460024021400b81b2008c9918042800b001c002933f001d0016008800708020014001800995f6007400480d9004620f4005812f282a0e34325811d01a62a0402b400580022e6400f802522ce3c4c00084b101b2001473e8489036606ec07d88cc804b0364011870501ce0c8c2618b99004a13ac90f91b4804b487c01d401f826a4984095921902324c1c00d80d9000a007c005812f005a00bc04881f312ea26d421383b5077a0f8c145814e8023019c003cb99004a001c6ea8b7f0551001e5cc8025002234dc07380071acd00965cc8036803704ac90c80d900c2293200ac01701b2008c013801b200e009400d8029004e03645cc80150062008c0e6819503924c1c382826d07c61c6c01d842722e20b6c09640258036009c06c8015004a003c01581c90e0a074c01d402b802a149c00d802701b2008c80582e7149a00d200dc00101b22e6400a8025001e008c00d85270066010c5b6802a8067005400d80d90a22072200dc0290d5a03645cc80150062008c0e68033032a0724983870507c61c6c8cf84272362006c1134033800203645cc8015004a003c011804316da0a44118802b81ce027c1aa8a4d029249b41498208805300ac06c8b99002a009400780230066010c01482e1006a0d5411483cd04d2) (ReplayFast.packedGroup 0 0x180210026001442280050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39564 : (runProg 6 (evenMask 217) (s39564,get4 s39564 0) p39564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h69 h74 h75 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s39564 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z7538 u61 61),(R u65 Z19 65)⟩,⟨Z1014,Z5185,Z1014,Z1014⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨(R u48 Z2408 48),(R (R Z6896 u54 54) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3649,(R Z7622 u61 61),(R Z295 u69 69)⟩,⟨Z1184,Z5404,Z1184,Z1184⟩,⟨(R Z1922 u69 69),Z6454,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7024,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3874,Z7746,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1397 89),Z5679,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2070 112),Z6664,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2895 49),(R (R Z7147 u54 54) u118 118),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z749 u11 11),Z4814,(R (R Z7818 u54 54) u118 118),(R Z749 u11 11)⟩,⟨Z1572,Z5959,Z1572,Z1572⟩,⟨(R u48 Z2254 48),Z6806,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3133,(R (R Z7456 u54 54) u118 118),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z7554,(R u65 Z117 65)⟩,⟨Z1036,Z5233,Z1036,Z1036⟩,⟨Z1814,Z6325,Z1814,Z1814⟩,⟨(R u112 Z2473 112),Z6952,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z334,Z3708,Z7650,Z334⟩,⟨(R u32 Z1206 32),Z5478,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1974 u118 118),(R Z6490 u61 61),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2681,(R (R Z7077 u54 54) u118 118),Z2681,Z2681⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4620,(R (R (R Z7762 u54 54) u61 61) u118 118),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5744,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6718,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2989,(R (R Z7164 u54 54) u118 118),Z2989,Z2989⟩⟩,⟨⟨Z883,Z4865,(R Z7839 u61 61),Z883⟩,⟨(R u96 Z1605 96),Z6006,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2313,Z6825,Z2313,Z2313⟩,⟨Z3207,(R Z7478 u61 61),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z172,Z3525,Z7571,Z172⟩,⟨(R (R Z1091 u69 69) u81 81),Z5309,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1848,Z6366,Z1848,Z1848⟩,⟨(R u113 Z2506 113),Z6975,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3767,(R Z7666 u61 61),Z360⟩,⟨(R u96 Z1245 96),Z5543,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2009,(R (R Z6582 u54 54) u118 118),Z2009,Z2009⟩,⟨Z2797,Z7098,Z2797,Z2797⟩⟩,⟨⟨Z621,Z4754,Z7779,Z621⟩,⟨(R u89 Z1498 89),Z5787,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2176,Z6740,Z2176,Z2176⟩,⟨Z3009,Z7408,Z3009,Z3009⟩⟩,⟨⟨Z929,Z4992,Z929,Z929⟩,⟨(R u96 Z1651 96),Z6056,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2341,Z6852,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7495,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z193,Z3615,(R (R Z7600 u54 54) u118 118),Z193⟩,⟨(R Z1144 u118 118),Z5360,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1869,Z6420,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z7003,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z403,Z3828,Z7683,Z403⟩,⟨(R u89 Z1340 89),Z5581,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2028,Z6624,Z2028,Z2028⟩,⟨Z2837,Z7130,Z2837,Z2837⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4782,Z7799,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z5851,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2224 75),Z6789,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3047 u121 121),Z7428,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z971,Z5085,Z971,Z971⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6118,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,Z7522,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3451,Z7542,(R u65 Z62 65)⟩,⟨Z1018,Z5196,Z1018,Z1018⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6168 u61 61),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6934,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z300,Z3663,(R (R (R Z7626 u54 54) u61 61) u118 118),Z300⟩,⟨Z1188,Z5414,Z1188,Z1188⟩,⟨Z1931,Z6462,Z1931,Z1931⟩,⟨Z2666,(R (R Z7028 u54 54) u118 118),Z2666,Z2666⟩⟩,⟨⟨(R u75 Z543 75),Z3881,Z7750,(R u75 Z543 75)⟩,⟨(R u89 Z1401 89),Z5692,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2083,(R (R Z6680 u54 54) u118 118),Z2083,Z2083⟩,⟨Z2949,(R Z7151 u61 61),Z2949,Z2949⟩⟩,⟨⟨(R u75 Z767 75),Z4820,(R Z7822 u61 61),(R u75 Z767 75)⟩,⟨(R u32 Z1577 32),Z5976,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),Z6811,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R Z7460 u61 61),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R (R Z7558 u54 54) u118 118),(R u65 Z127 65)⟩,⟨Z1040,Z5260,Z1040,Z1040⟩,⟨Z1819,Z6336,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z6956,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z345,Z3719,Z7654,Z345⟩,⟨(R u32 Z1216 32),Z5487,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1978,Z6539,Z1978,Z1978⟩,⟨(R u113 Z2718 113),Z7082,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4716,(R Z7767 u61 61),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1445 96),Z5758,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2150,Z6723,Z2150,Z2150⟩,⟨(R Z2993 u121 121),(R Z7169 u61 61),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4877,(R (R Z7844 u54 54) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z6014,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2329,Z6839,Z2329,Z2329⟩,⟨(R Z3232 u61 61),(R (R (R Z7482 u54 54) u61 61) u118 118),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩⟩,⟨⟨⟨Z180,Z3533,Z7575,Z180⟩,⟨Z1101,Z5323,Z1101,Z1101⟩,⟨Z1853,Z6376,Z1853,Z1853⟩,⟨(R u113 Z2513 113),Z6979,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z378,Z3774,Z7670,Z378⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5560,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2015,Z6596,Z2015,Z2015⟩,⟨Z2818,(R (R Z7102 u54 54) u118 118),Z2818,Z2818⟩⟩,⟨⟨Z628,Z4762,(R Z7786 u61 61),Z628⟩,⟨Z1502,Z5824,Z1502,Z1502⟩,⟨(R u74 Z2180 74),Z6744,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3018,Z7413,Z3018,Z3018⟩⟩,⟨⟨(R Z933 u81 81),Z5053,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1655 96),Z6070,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2345,Z6856,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7499,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z263,Z3619,Z7606,Z263⟩,⟨Z1148,Z5373,Z1148,Z1148⟩,⟨Z1874,Z6428,Z1874,Z1874⟩,⟨(R u113 Z2614 113),(R Z7008 u61 61),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z3842,(R Z7687 u61 61),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u74 Z1347 74),Z5597,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2038 48),(R (R Z6634 u54 54) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2846,Z7134,Z2846,Z2846⟩⟩,⟨⟨(R Z697 u10 10),Z4787,(R (R Z7803 u54 54) u118 118),(R Z697 u10 10)⟩,⟨(R u32 Z1533 32),Z5869,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2229,Z6793,Z2229,Z2229⟩,⟨Z3052,Z7432,Z3052,Z3052⟩⟩,⟨⟨(R Z983 u81 81),Z5093,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1750,Z6130,Z1750,Z1750⟩,⟨(R u112 Z2385 112),(R (R Z6875 u54 54) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,(R (R Z7526 u54 54) u118 118),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3456,Z7546,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1023,Z5210,Z1023,Z1023⟩,⟨Z1797,Z6302,Z1797,Z1797⟩,⟨(R u112 Z2432 112),Z6940,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z320,Z3672,(R Z7632 u61 61),Z320⟩,⟨Z1193,Z5419,Z1193,Z1193⟩,⟨Z1955,Z6470,Z1955,Z1955⟩,⟨Z2673,(R Z7035 u61 61),Z2673,Z2673⟩⟩,⟨⟨(R u75 Z547 75),Z4276,(R (R Z7754 u54 54) u118 118),(R u75 Z547 75)⟩,⟨(R u75 Z1406 75),Z5704,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u9 Z2093 9),Z6692,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2959,Z7155,Z2959,Z2959⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4839,(R (R (R Z7826 u54 54) u61 61) u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5983,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),Z6816,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3154 u121 121),(R (R Z7469 u54 54) u118 118),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z7562,Z141⟩,⟨(R (R Z1063 u5 5) u17 17),Z5271,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1824,Z6344,Z1824,Z1824⟩,⟨(R u112 Z2481 112),Z6962,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3758,Z7658,(R Z349 u69 69)⟩,⟨(R u96 Z1229 96),Z5516,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,(R (R Z6552 u54 54) u118 118),Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z7087,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4736,(R (R Z7771 u54 54) u118 118),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1452 96),Z5767,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2164,Z6727,Z2164,Z2164⟩,⟨(R Z2997 u121 121),Z7398,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z920,Z4900,(R (R (R Z7848 u54 54) u61 61) u118 118),Z920⟩,⟨(R u96 Z1643 96),Z6024,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,(R (R Z6843 u54 54) u118 118),Z2333,Z2333⟩,⟨Z3248,Z7486,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z184,Z3569,Z7589,Z184⟩,⟨Z1124,Z5334,Z1124,Z1124⟩,⟨Z1858,Z6388,Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6993,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z383,Z3800,Z7674,Z383⟩,⟨Z1307,Z5564,Z1307,Z1307⟩,⟨Z2019,Z6603,Z2019,Z2019⟩,⟨Z2827,Z7109,Z2827,Z2827⟩⟩,⟨⟨(R u9 Z637 9),Z4771,(R (R (R Z7790 u54 54) u61 61) u118 118),(R u9 Z637 9)⟩,⟨Z1506,Z5831,Z1506,Z1506⟩,⟨Z2197,Z6779,Z2197,Z2197⟩,⟨(R Z3025 u51 51),(R (R Z7418 u54 54) u118 118),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5061,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6082 u54 54) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),Z6860,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z7504,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3635,Z7610,(R (R Z272 u2 2) u5 5)⟩,⟨Z1161,Z5378,Z1161,Z1161⟩,⟨(R (R Z1896 u5 5) u33 33),Z6436,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2626,Z7012,Z2626,Z2626⟩⟩,⟨⟨(R u74 Z499 74),Z3852,Z7738,(R u74 Z499 74)⟩,⟨Z1360,Z5634,Z1360,Z1360⟩,⟨(R u48 Z2047 48),Z6644,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2865,Z7138,Z2865,Z2865⟩⟩,⟨⟨Z705,Z4795,(R Z7807 u61 61),Z705⟩,⟨(R u96 Z1547 96),(R (R Z5934 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2235 75),Z6798,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3080,Z7447,Z3080,Z3080⟩⟩,⟨⟨(R Z988 u81 81),Z5109,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1756,Z6138,Z1756,Z1756⟩,⟨(R u112 Z2389 112),(R Z6880 u61 61),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z7530 u61 61),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3464,Z7550,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1028,Z5227,Z1028,Z1028⟩,⟨Z1801,Z6316,Z1801,Z1801⟩,⟨(R u112 Z2436 112),Z6944,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3699,Z7646,(R (R Z326 u3 3) u5 5)⟩,⟨Z1197,Z5453,Z1197,Z1197⟩,⟨Z1968,Z6478,Z1968,Z1968⟩,⟨Z2677,Z7072,Z2677,Z2677⟩⟩,⟨⟨(R u75 Z557 75),Z4484,(R Z7758 u61 61),(R u75 Z557 75)⟩,⟨(R u32 Z1424 32),Z5712,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u9 Z2102 9),(R Z6708 u61 61),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2984,Z7160,Z2984,Z2984⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4854,(R (R Z7833 u54 54) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5994,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z6821,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R Z7474 u54 54) u118 118),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩⟩,⟨⟨⟨Z161,Z3517,(R Z7566 u61 61),Z161⟩,⟨Z1070,Z5288,Z1070,Z1070⟩,⟨Z1844,Z6354,Z1844,Z1844⟩,⟨(R u112 Z2485 112),Z6968,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z354,Z3762,(R (R Z7662 u54 54) u118 118),Z354⟩,⟨(R u96 Z1238 96),Z5526,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2001,Z6572,Z2001,Z2001⟩,⟨Z2790,Z7092,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z605 74),Z4743,(R Z7775 u61 61),(R u74 Z605 74)⟩,⟨Z1463,Z5777,Z1463,Z1463⟩,⟨(R u74 Z2169 74),Z6733,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3002,Z7404,Z3002,Z3002⟩⟩,⟨⟨Z924,Z4921,Z924,Z924⟩,⟨(R u96 Z1647 96),Z6046,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2337,Z6848,Z2337,Z2337⟩,⟨Z3260,Z7491,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z189,Z3579,Z7594,Z189⟩,⟨Z1133,Z5347,Z1133,Z1133⟩,⟨Z1865,Z6412,Z1865,Z1865⟩,⟨(R u113 Z2558 113),Z6998,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,Z3824,(R (R Z7678 u54 54) u118 118),Z391⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5575,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2024,(R (R Z6610 u54 54) u118 118),Z2024,Z2024⟩,⟨Z2832,Z7114,Z2832,Z2832⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4776,(R Z7795 u61 61),(R (R Z665 u69 69) u73 73)⟩,⟨(R u89 Z1511 89),Z5836,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R Z2212 u11 11),Z6784,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3043,(R Z7422 u61 61),Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5072,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨(R u48 Z2361 48),(R (R Z6864 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7508,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z289,Z3642,(R (R Z7618 u54 54) u118 118),Z289⟩,⟨Z1175,Z5391,Z1175,Z1175⟩,⟨Z1911,Z6443,Z1911,Z1911⟩,⟨Z2647,Z7019,Z2647,Z2647⟩⟩,⟨⟨(R u74 Z503 74),Z3860,Z7742,(R u74 Z503 74)⟩,⟨(R u89 Z1388 89),Z5666,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2061 112),(R Z6652 u61 61),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2876,Z7143,Z2876,Z2876⟩⟩,⟨⟨Z724,Z4803,Z7813,Z724⟩,⟨(R u96 Z1557 96),Z5954,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z6802,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3099,Z7451,Z3099,Z3099⟩⟩,⟨⟨Z993,Z5147,Z993,Z993⟩,⟨Z1760,Z6143,Z1760,Z1760⟩,⟨(R u48 Z2403 48),Z6887,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3399,(R (R Z7534 u54 54) u118 118),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3436,Z7539,(R u65 Z23 65)⟩,⟨Z1015,Z5186,Z1015,Z1015⟩,⟨Z1770,Z6156,Z1770,Z1770⟩,⟨(R u48 Z2409 48),Z6897,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3651,(R (R Z7623 u54 54) u118 118),(R Z296 u69 69)⟩,⟨Z1185,Z5405,Z1185,Z1185⟩,⟨(R Z1923 u69 69),Z6456,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7025,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3875,(R Z7747 u61 61),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5681,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2071 112),Z6668,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2901 49),Z7148,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 Z761 75),Z4815,Z7819,(R u75 Z761 75)⟩,⟨(R u32 Z1574 32),Z5960,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),Z6808,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3140,Z7457,Z3140,Z3140⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,Z7555,(R u65 Z118 65)⟩,⟨Z1037,Z5234,Z1037,Z1037⟩,⟨Z1815,Z6328,Z1815,Z1815⟩,⟨(R u112 Z2474 112),Z6953,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z335,Z3713,(R Z7651 u61 61),Z335⟩,⟨(R u32 Z1209 32),Z5479,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1975 u118 118),(R Z6492 u61 61),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2693 49),Z7078,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4640,Z7764,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5745,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6719,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2990,(R (R Z7165 u54 54) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z894,Z4868,(R Z7841 u61 61),Z894⟩,⟨(R u96 Z1606 96),Z6008,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,Z6826,Z2326,Z2326⟩,⟨(R Z3208 u118 118),(R (R Z7479 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z173,Z3527,Z7572,Z173⟩,⟨(R (R Z1093 u69 69) u81 81),Z5313,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1850,Z6368,Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z6976,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3769,Z7667,Z372⟩,⟨(R u96 Z1247 96),Z5547,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,(R (R Z6584 u54 54) u118 118),Z2010,Z2010⟩,⟨Z2807,Z7099,Z2807,Z2807⟩⟩,⟨⟨Z622,Z4756,Z7780,Z622⟩,⟨(R u89 Z1499 89),Z5815,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u74 Z2177 74),Z6741,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3011,Z7409,Z3011,Z3011⟩⟩,⟨⟨(R Z930 u81 81),Z5001,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1652 96),Z6062,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,Z6853,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7496 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3616,Z7601,Z247⟩,⟨(R Z1145 u118 118),Z5362,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1870,Z6422,Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R (R Z7004 u54 54) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z404,Z3829,(R Z7684 u61 61),Z404⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5583,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z2029,(R Z6628 u61 61),Z2029,Z2029⟩,⟨Z2838,Z7131,Z2838,Z2838⟩⟩,⟨⟨Z671,Z4783,Z7800,Z671⟩,⟨(R u32 Z1523 32),Z5857,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2226,Z6790,Z2226,Z2226⟩,⟨(R Z3048 u121 121),(R (R Z7429 u54 54) u118 118),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z972,Z5087,Z972,Z972⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6120,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6870,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,Z7523,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3452,Z7543,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1019,Z5198,Z1019,Z1019⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6294,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z6936,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z308,Z3665,(R Z7629 u61 61),Z308⟩,⟨Z1189,Z5415,Z1189,Z1189⟩,⟨(R Z1950 u54 54),Z6464,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2668,(R (R Z7029 u54 54) u118 118),Z2668,Z2668⟩⟩,⟨⟨(R u75 Z544 75),Z3885,Z7751,(R u75 Z544 75)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5698,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2086,(R (R Z6684 u54 54) u118 118),Z2086,Z2086⟩,⟨Z2952,Z7152,Z2952,Z2952⟩⟩,⟨⟨(R u75 Z768 75),Z4822,(R (R Z7823 u54 54) u118 118),(R u75 Z768 75)⟩,⟨(R u32 Z1578 32),Z5978,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z6812,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,(R (R Z7463 u54 54) u118 118),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3500,(R (R Z7559 u54 54) u118 118),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1041,Z5263,Z1041,Z1041⟩,⟨Z1820,Z6338,Z1820,Z1820⟩,⟨(R u112 Z2478 112),Z6957,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z346,Z3722,(R (R Z7655 u54 54) u118 118),Z346⟩,⟨(R u32 Z1218 32),Z5505,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1984,Z6540,Z1984,Z1984⟩,⟨(R u113 Z2719 113),Z7083,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z590 u11 11),Z4720,(R Z7768 u61 61),(R Z590 u11 11)⟩,⟨(R u96 Z1446 96),Z5762,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2153,Z6724,Z2153,Z2153⟩,⟨(R Z2994 u121 121),Z7170,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4879,(R (R (R Z7845 u54 54) u61 61) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1629 32),Z6016,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2330,Z6840,Z2330,Z2330⟩,⟨(R Z3234 u61 61),Z7483,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨Z181,Z3564,Z7576,Z181⟩,⟨(R Z1119 u54 54),Z5328,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1854,Z6378,Z1854,Z1854⟩,⟨(R u113 Z2516 113),Z6980,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z379,Z3793,Z7671,Z379⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5561,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2016,(R Z6600 u61 61),Z2016,Z2016⟩,⟨Z2821,Z7103,Z2821,Z2821⟩⟩,⟨⟨(R u9 Z630 9),Z4768,(R (R Z7787 u54 54) u118 118),(R u9 Z630 9)⟩,⟨(R u89 Z1503 89),Z5825,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u74 Z2182 74),Z6745,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3020 u51 51),Z7414,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z934 u81 81),Z5055,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1656 96),Z6074,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2346,Z6857,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7500 u61 61),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z267,Z3620,(R (R Z7607 u54 54) u118 118),Z267⟩,⟨Z1154,Z5374,Z1154,Z1154⟩,⟨Z1879,(R (R Z6430 u54 54) u118 118),Z1879,Z1879⟩,⟨(R u113 Z2615 113),Z7009,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u74 Z496 74),Z3847,Z7733,(R u74 Z496 74)⟩,⟨(R u74 Z1350 74),Z5603,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2039 48),(R (R Z6636 u54 54) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2861 u54 54),Z7135,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R u74 Z702 74),Z4789,Z7804,(R u74 Z702 74)⟩,⟨(R u32 Z1534 32),Z5870,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2230 75),Z6794,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3054,(R Z7433 u61 61),Z3054,Z3054⟩⟩,⟨⟨(R Z984 u81 81),Z5103,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1751,Z6134,Z1751,Z1751⟩,⟨(R u112 Z2386 112),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,Z7527,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3460,(R (R Z7547 u54 54) u118 118),(R u65 Z67 65)⟩,⟨Z1024,Z5213,Z1024,Z1024⟩,⟨Z1798,Z6304,Z1798,Z1798⟩,⟨(R u112 Z2433 112),(R (R Z6941 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3680,Z7643,(R (R Z321 u3 3) u5 5)⟩,⟨Z1194,Z5422,Z1194,Z1194⟩,⟨Z1957,Z6472,Z1957,Z1957⟩,⟨Z2674,(R Z7036 u61 61),Z2674,Z2674⟩⟩,⟨⟨(R u75 Z548 75),Z4308,Z7755,(R u75 Z548 75)⟩,⟨(R u32 Z1414 32),Z5706,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2095,Z6696,Z2095,Z2095⟩,⟨Z2962,(R Z7157 u61 61),Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4840,(R Z7829 u61 61),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5984,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),(R Z6817 u61 61),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u121 121),Z7470,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z158,Z3506,(R Z7563 u61 61),Z158⟩,⟨(R (R Z1065 u5 5) u17 17),Z5274,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1826,(R Z6348 u61 61),Z1826,Z1826⟩,⟨(R u112 Z2482 112),Z6963,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3759,(R Z7659 u61 61),(R Z350 u69 69)⟩,⟨(R u96 Z1232 96),Z5522,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1993,Z6560,Z1993,Z1993⟩,⟨(R u113 Z2726 113),Z7088,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4737,Z7772,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1456 96),Z5774,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2166 74),Z6728,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2998,Z7399,Z2998,Z2998⟩⟩,⟨⟨Z921,Z4902,(R Z7850 u61 61),Z921⟩,⟨(R u96 Z1644 96),(R Z6026 u61 61),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z6844,Z2334,Z2334⟩,⟨Z3251,(R Z7487 u61 61),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z186,Z3572,Z7591,Z186⟩,⟨Z1126,Z5336,Z1126,Z1126⟩,⟨Z1859,Z6402,Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z6994,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z385,Z3820,Z7675,Z385⟩,⟨(R (R Z1330 u10 10) u25 25),Z5565,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2021,Z6604,Z2021,Z2021⟩,⟨Z2829,Z7110,Z2829,Z2829⟩⟩,⟨⟨Z647,Z4772,Z7792,Z647⟩,⟨Z1508,Z5832,Z1508,Z1508⟩,⟨Z2200,Z6780,Z2200,Z2200⟩,⟨Z3032,Z7419,Z3032,Z3032⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5062,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6083 u54 54) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),Z6861,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,Z7505,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z285,Z3637,(R Z7611 u61 61),Z285⟩,⟨Z1164,Z5379,Z1164,Z1164⟩,⟨(R (R Z1897 u5 5) u33 33),Z6440,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2628,Z7016,Z2628,Z2628⟩⟩,⟨⟨(R u74 Z500 74),Z3854,Z7739,(R u74 Z500 74)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5648,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u48 Z2048 48),Z6645,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2866 u54 54),(R (R Z7140 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z706,Z4796,(R (R Z7808 u54 54) u118 118),Z706⟩,⟨(R u96 Z1548 96),Z5938,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2236,Z6799,Z2236,Z2236⟩,⟨Z3086,(R (R Z7448 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z989,Z5137,Z989,Z989⟩,⟨Z1757,Z6139,Z1757,Z1757⟩,⟨(R u112 Z2390 112),(R Z6882 u61 61),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7531,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3465,(R Z7551 u61 61),(R u65 Z71 65)⟩,⟨Z1029,Z5229,Z1029,Z1029⟩,⟨Z1808,Z6318,Z1808,Z1808⟩,⟨(R u48 Z2457 48),Z6946,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z331,Z3703,(R (R Z7647 u54 54) u118 118),Z331⟩,⟨Z1198,Z5459,Z1198,Z1198⟩,⟨(R Z1971 u118 118),Z6480,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2678,Z7073,Z2678,Z2678⟩⟩,⟨⟨(R u75 Z558 75),Z4512,(R (R Z7759 u54 54) u118 118),(R u75 Z558 75)⟩,⟨(R u32 Z1425 32),Z5727,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2104 u33 33),(R Z6712 u61 61),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2985,Z7161,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4859,(R (R Z7834 u54 54) u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5996,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z6822,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u54 54),Z7475,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3519,Z7568,(R (R Z163 u2 2) u3 3)⟩,⟨Z1083,Z5289,Z1083,Z1083⟩,⟨Z1845,Z6356,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z6969,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z356,Z3763,Z7663,Z356⟩,⟨(R u96 Z1241 96),Z5529,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,Z6576,Z2004,Z2004⟩,⟨Z2791,Z7093,Z2791,Z2791⟩⟩,⟨⟨Z611,Z4746,Z7776,Z611⟩,⟨Z1466,Z5778,Z1466,Z1466⟩,⟨Z2170,Z6734,Z2170,Z2170⟩,⟨Z3003,Z7405,Z3003,Z3003⟩⟩,⟨⟨Z925,Z4925,Z925,Z925⟩,⟨(R u96 Z1648 96),Z6048,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,Z6849,Z2338,Z2338⟩,⟨Z3261,Z7492,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z190,Z3595,Z7595,Z190⟩,⟨Z1138,Z5353,Z1138,Z1138⟩,⟨Z1866,Z6414,Z1866,Z1866⟩,⟨(R Z2574 u118 118),Z6999,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z395,Z3825,(R (R Z7679 u54 54) u118 118),Z395⟩,⟨(R u89 Z1337 89),Z5576,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2025,(R (R Z6612 u54 54) u118 118),Z2025,Z2025⟩,⟨Z2834,Z7116,Z2834,Z2834⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4778,(R Z7796 u61 61),(R (R Z666 u69 69) u73 73)⟩,⟨Z1512,Z5837,Z1512,Z1512⟩,⟨Z2217,Z6786,Z2217,Z2217⟩,⟨Z3044,Z7424,Z3044,Z3044⟩⟩,⟨⟨Z967,Z5073,Z967,Z967⟩,⟨Z1723,(R Z6098 u61 61),Z1723,Z1723⟩,⟨(R u48 Z2362 48),Z6865,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7509,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z292,Z3644,Z7619,Z292⟩,⟨Z1177,Z5392,Z1177,Z1177⟩,⟨Z1918,Z6444,Z1918,Z1918⟩,⟨Z2648,Z7020,Z2648,Z2648⟩⟩,⟨⟨(R u74 Z504 74),Z3861,(R (R Z7743 u54 54) u118 118),(R u74 Z504 74)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5668,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2064 112),(R (R Z6656 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2885,(R Z7144 u61 61),Z2885,Z2885⟩⟩,⟨⟨Z738,Z4804,(R Z7814 u61 61),Z738⟩,⟨(R u96 Z1558 96),Z5956,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),Z6803,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R Z7452 u61 61),Z3101,Z3101⟩⟩,⟨⟨Z999,Z5148,Z999,Z999⟩,⟨Z1761,Z6146,Z1761,Z1761⟩,⟨(R u48 Z2404 48),Z6889,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3403,Z7535,Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3437,Z7540,(R u65 Z27 65)⟩,⟨Z1016,Z5189,Z1016,Z1016⟩,⟨(R (R Z1786 u33 33) u51 51),Z6160,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),(R Z6900 u61 61),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3660,(R (R Z7624 u54 54) u118 118),(R Z297 u69 69)⟩,⟨Z1186,Z5412,Z1186,Z1186⟩,⟨Z1924,Z6458,Z1924,Z1924⟩,⟨Z2662,(R Z7026 u61 61),Z2662,Z2662⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3878,Z7748,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u89 Z1399 89),Z5684,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2073 112),(R Z6672 u61 61),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2907 49),Z7149,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u75 Z763 75),Z4816,Z7820,(R u75 Z763 75)⟩,⟨(R u32 Z1575 32),Z5970,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z6809,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,Z7458,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3495,(R Z7556 u61 61),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1038,Z5248,Z1038,Z1038⟩,⟨Z1817,(R (R Z6330 u54 54) u118 118),Z1817,Z1817⟩,⟨(R u112 Z2475 112),(R (R Z6954 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z336,Z3715,Z7652,Z336⟩,⟨(R u32 Z1210 32),Z5480,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1976 u118 118),Z6534,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 Z2694 49),Z7079,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4644,(R Z7765 u61 61),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5746,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2136,Z6721,Z2136,Z2136⟩,⟨Z2991,(R (R (R Z7166 u54 54) u61 61) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4870,(R Z7842 u61 61),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1607 96),(R (R Z6010 u54 54) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,Z6827,Z2327,Z2327⟩,⟨(R Z3210 u118 118),(R (R Z7480 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z177,Z3528,(R (R Z7573 u54 54) u118 118),Z177⟩,⟨(R (R Z1094 u69 69) u81 81),Z5318,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1851,Z6370,Z1851,Z1851⟩,⟨(R u113 Z2509 113),(R (R Z6977 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z374,Z3771,(R (R Z7668 u54 54) u118 118),Z374⟩,⟨Z1250,Z5548,Z1250,Z1250⟩,⟨Z2013,Z6588,Z2013,Z2013⟩,⟨(R Z2810 u51 51),Z7100,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u9 Z624 9),Z4758,(R Z7781 u61 61),(R u9 Z624 9)⟩,⟨Z1500,Z5816,Z1500,Z1500⟩,⟨(R u74 Z2178 74),Z6742,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3012,(R Z7410 u61 61),Z3012,Z3012⟩⟩,⟨⟨(R Z931 u81 81),Z5007,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1653 96),Z6064,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,Z6854,Z2343,Z2343⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7497,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3617,Z7603,Z261⟩,⟨(R Z1146 u118 118),Z5363,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1871,Z6424,Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z7006,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z405,Z3830,Z7685,Z405⟩,⟨(R u89 Z1342 89),Z5585,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2030,Z6630,Z2030,Z2030⟩,⟨Z2839,(R (R Z7132 u54 54) u118 118),Z2839,Z2839⟩⟩,⟨⟨Z679,Z4784,Z7801,Z679⟩,⟨(R u32 Z1530 32),Z5859,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2227,Z6791,Z2227,Z2227⟩,⟨(R Z3049 u121 121),Z7430,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z980,Z5088,Z980,Z980⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6122,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),(R Z6873 u61 61),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7524,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3454,Z7544,(R u65 Z64 65)⟩,⟨Z1021,Z5205,Z1021,Z1021⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6298,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6937,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z309,Z3668,Z7630,Z309⟩,⟨Z1190,Z5416,Z1190,Z1190⟩,⟨Z1951,Z6466,Z1951,Z1951⟩,⟨Z2670,(R (R (R Z7030 u54 54) u61 61) u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u75 Z545 75),Z3886,Z7752,(R u75 Z545 75)⟩,⟨(R u75 Z1403 75),Z5699,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u9 Z2087 9),(R (R (R Z6686 u54 54) u61 61) u118 118),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2956,(R (R Z7153 u54 54) u118 118),Z2956,Z2956⟩⟩,⟨⟨Z774,Z4823,(R (R Z7824 u54 54) u118 118),Z774⟩,⟨(R u32 Z1579 32),Z5980,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),(R (R Z6813 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u121 121),(R Z7467 u61 61),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3501,(R (R (R Z7560 u54 54) u61 61) u118 118),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1042,Z5267,Z1042,Z1042⟩,⟨Z1821,Z6340,Z1821,Z1821⟩,⟨(R u112 Z2479 112),(R Z6958 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3724,Z7656,(R Z347 u69 69)⟩,⟨(R u32 Z1219 32),Z5508,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1988,Z6546,Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z7085,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4733,Z7769,(R Z591 u10 10)⟩,⟨(R u96 Z1450 96),Z5764,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2159 u10 10),Z6725,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2995 u121 121),(R Z7171 u61 61),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4880,(R (R Z7846 u54 54) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1636 32),Z6020,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2331,Z6841,Z2331,Z2331⟩,⟨(R Z3235 u61 61),Z7484,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨Z182,Z3566,(R Z7577 u61 61),Z182⟩,⟨(R Z1121 u54 54),Z5330,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1856,Z6380,Z1856,Z1856⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6981 u61 61),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z380,Z3794,(R Z7672 u61 61),Z380⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5562,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2017,Z6601,Z2017,Z2017⟩,⟨Z2822,Z7105,Z2822,Z2822⟩⟩,⟨⟨(R u9 Z631 9),Z4769,(R (R Z7788 u54 54) u118 118),(R u9 Z631 9)⟩,⟨(R u89 Z1504 89),Z5827,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2183,Z6746,Z2183,Z2183⟩,⟨(R Z3021 u51 51),Z7416,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z936,Z5058,Z936,Z936⟩,⟨(R u96 Z1657 96),Z6076,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2347,(R (R Z6858 u54 54) u118 118),Z2347,Z2347⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7502,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3632,Z7608,(R (R Z268 u2 2) u5 5)⟩,⟨Z1159,Z5376,Z1159,Z1159⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6432 u54 54) u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2616 113),Z7010,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3849,(R (R Z7736 u54 54) u118 118),(R u74 Z497 74)⟩,⟨(R u74 Z1352 74),Z5613,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2044 48),Z6638,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2862 u54 54),(R Z7136 u61 61),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R u74 Z703 74),Z4790,Z7805,(R u74 Z703 74)⟩,⟨(R u32 Z1535 32),Z5871,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2231 75),Z6796,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3075,Z7444,Z3075,Z3075⟩⟩,⟨⟨(R Z985 u81 81),Z5106,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1753,Z6136,Z1753,Z1753⟩,⟨(R u112 Z2387 112),Z6878,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,Z7528,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3462,Z7548,(R u65 Z68 65)⟩,⟨Z1025,Z5223,Z1025,Z1025⟩,⟨Z1799,Z6310,Z1799,Z1799⟩,⟨(R u112 Z2434 112),Z6942,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3684,Z7644,(R (R Z322 u3 3) u5 5)⟩,⟨Z1195,Z5425,Z1195,Z1195⟩,⟨Z1959,(R (R Z6473 u54 54) u118 118),Z1959,Z1959⟩,⟨Z2675,Z7069,Z2675,Z2675⟩⟩,⟨⟨(R u75 Z555 75),Z4392,Z7756,(R u75 Z555 75)⟩,⟨(R u32 Z1419 32),Z5707,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2096 9),(R Z6700 u61 61),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2968 u50 50),(R (R Z7158 u54 54) u118 118),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4846,(R Z7831 u61 61),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5990,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z6819,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u121 121),Z7472,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z159,Z3510,Z7564,Z159⟩,⟨(R (R Z1067 u5 5) u17 17),Z5277,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1828,Z6350,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z6965,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3760,Z7660,(R Z352 u69 69)⟩,⟨(R u96 Z1235 96),Z5523,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1994,Z6564,Z1994,Z1994⟩,⟨Z2787,Z7089,Z2787,Z2787⟩⟩,⟨⟨(R u75 Z599 75),Z4739,Z7773,(R u75 Z599 75)⟩,⟨(R u96 Z1457 96),Z5775,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2167,Z6729,Z2167,Z2167⟩,⟨Z2999,Z7401,Z2999,Z2999⟩⟩,⟨⟨Z922,Z4903,(R Z7851 u61 61),Z922⟩,⟨(R u96 Z1645 96),Z6030,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,Z6846,Z2335,Z2335⟩,⟨Z3252,(R Z7488 u61 61),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z187,Z3575,(R (R Z7592 u54 54) u118 118),Z187⟩,⟨Z1127,Z5337,Z1127,Z1127⟩,⟨Z1860,Z6404,Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6995,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3821,Z7676,Z386⟩,⟨(R Z1333 u10 10),Z5573,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2022,Z6606,Z2022,Z2022⟩,⟨Z2830,Z7111,Z2830,Z2830⟩⟩,⟨⟨Z654,Z4774,(R Z7793 u61 61),Z654⟩,⟨(R u89 Z1509 89),Z5833,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2203,Z6781,Z2203,Z2203⟩,⟨Z3034,Z7420,Z3034,Z3034⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5065,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6084 u54 54) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),(R Z6862 u61 61),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3326,Z7506,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z286,Z3639,(R (R Z7613 u54 54) u118 118),Z286⟩,⟨Z1165,Z5381,Z1165,Z1165⟩,⟨Z1899,Z6441,Z1899,Z1899⟩,⟨Z2645,(R (R Z7017 u54 54) u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u74 Z501 74),Z3855,(R Z7740 u61 61),(R u74 Z501 74)⟩,⟨(R Z1385 u11 11),Z5649,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2050 48),Z6647,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2872,Z7141,Z2872,Z2872⟩⟩,⟨⟨(R u74 Z714 74),Z4799,(R (R Z7809 u54 54) u118 118),(R u74 Z714 74)⟩,⟨(R u96 Z1549 96),Z5946,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2242,Z6800,Z2242,Z2242⟩,⟨Z3087,Z7449,Z3087,Z3087⟩⟩,⟨⟨Z990,Z5140,Z990,Z990⟩,⟨Z1758,Z6140,Z1758,Z1758⟩,⟨Z2401,(R Z6883 u61 61),Z2401,Z2401⟩,⟨Z3395,Z7532,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3488,(R (R Z7552 u54 54) u118 118),(R u65 Z115 65)⟩,⟨Z1031,Z5231,Z1031,Z1031⟩,⟨Z1810,Z6322,Z1810,Z1810⟩,⟨(R u48 Z2471 48),Z6947,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z332,Z3704,Z7648,Z332⟩,⟨Z1199,Z5464,Z1199,Z1199⟩,⟨Z1972,Z6484,Z1972,Z1972⟩,⟨Z2679,Z7075,Z2679,Z2679⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4536,(R (R Z7760 u54 54) u118 118),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5733,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2110,Z6713,Z2110,Z2110⟩,⟨Z2987,(R Z7162 u61 61),Z2987,Z2987⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4860,(R (R Z7835 u54 54) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5998,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z6823,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,Z7476,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3521,Z7569,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5291,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1846,Z6362,Z1846,Z1846⟩,⟨(R u49 Z2499 49),Z6972,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z357,Z3764,Z7664,Z357⟩,⟨(R u96 Z1242 96),Z5531,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2006,Z6578,Z2006,Z2006⟩,⟨Z2795,(R Z7094 u61 61),Z2795,Z2795⟩⟩,⟨⟨Z618,Z4751,(R (R Z7777 u54 54) u118 118),Z618⟩,⟨(R (R Z1489 u25 25) u61 61),Z5784,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u74 Z2171 74),Z6738,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3005,(R (R Z7406 u54 54) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z926,Z4951,Z926,Z926⟩,⟨(R u96 Z1649 96),Z6050,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2339,Z6850,Z2339,Z2339⟩,⟨Z3262,Z7493,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z191,Z3613,(R Z7596 u61 61),Z191⟩,⟨Z1142,Z5358,Z1142,Z1142⟩,⟨Z1867,Z6416,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z7000 u61 61),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z398,Z3826,(R (R Z7680 u54 54) u118 118),Z398⟩,⟨(R u89 Z1338 89),Z5578,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2026,Z6616,Z2026,Z2026⟩,⟨Z2835,(R Z7117 u61 61),Z2835,Z2835⟩⟩,⟨⟨(R Z667 u73 73),Z4780,Z7797,(R Z667 u73 73)⟩,⟨Z1516,Z5848,Z1516,Z1516⟩,⟨Z2218,Z6787,Z2218,Z2218⟩,⟨Z3045,Z7425,Z3045,Z3045⟩⟩,⟨⟨Z968,Z5074,Z968,Z968⟩,⟨(R (R Z1733 u33 33) u50 50),Z6110,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6867,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,Z7510,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z293,Z3645,Z7620,Z293⟩,⟨Z1178,Z5393,Z1178,Z1178⟩,⟨(R Z1919 u69 69),(R Z6446 u61 61),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7021 u61 61),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z505 74),Z3866,Z7744,(R u74 Z505 74)⟩,⟨(R u89 Z1390 89),Z5669,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2065 112),Z6658,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2890 u118 118),Z7145,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z740,Z4805,(R Z7816 u61 61),Z740⟩,⟨(R u96 Z1559 96),Z5957,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6804,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3103,Z7454,Z3103,Z3103⟩⟩,⟨⟨Z1005,Z5156,Z1005,Z1005⟩,⟨Z1762,(R (R Z6150 u54 54) u118 118),Z1762,Z1762⟩,⟨(R u48 Z2405 48),Z6894,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,Z7536,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3439,(R (R Z7541 u54 54) u118 118),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1017,Z5193,Z1017,Z1017⟩,⟨(R (R Z1787 u3 3) u33 33),Z6162,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6933,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3661,(R (R Z7625 u54 54) u118 118),(R Z298 u69 69)⟩,⟨Z1187,Z5413,Z1187,Z1187⟩,⟨Z1929,Z6460,Z1929,Z1929⟩,⟨Z2664,(R (R Z7027 u54 54) u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3880,(R (R Z7749 u54 54) u118 118),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5686,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2074 112),(R (R Z6676 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z7150,Z2946,Z2946⟩⟩,⟨⟨Z765,Z4817,Z7821,Z765⟩,⟨(R u32 Z1576 32),Z5974,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),Z6810,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3146,Z7459,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R (R Z7557 u54 54) u118 118),(R u65 Z126 65)⟩,⟨Z1039,Z5255,Z1039,Z1039⟩,⟨Z1818,(R (R Z6332 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6955,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z344,Z3716,Z7653,Z344⟩,⟨(R u32 Z1215 32),Z5484,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,Z6536,Z1977,Z1977⟩,⟨(R u49 Z2700 49),Z7080,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z565,Z4648,Z7766,Z565⟩,⟨(R u96 Z1444 96),Z5749,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2144,Z6722,Z2144,Z2144⟩,⟨Z2992,Z7168,Z2992,Z2992⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4875,(R (R Z7843 u54 54) u118 118),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),(R (R Z6012 u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2328,(R Z6828 u61 61),Z2328,Z2328⟩,⟨Z3211,(R (R Z7481 u54 54) u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z179,Z3531,Z7574,Z179⟩,⟨Z1095,Z5322,Z1095,Z1095⟩,⟨Z1852,Z6374,Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z6978,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z377,Z3773,Z7669,Z377⟩,⟨(R u89 Z1281 89),Z5550,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2014,Z6592,Z2014,Z2014⟩,⟨(R Z2813 u51 51),Z7101,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u9 Z625 9),Z4760,(R (R Z7782 u54 54) u118 118),(R u9 Z625 9)⟩,⟨Z1501,Z5823,Z1501,Z1501⟩,⟨Z2179,(R (R Z6743 u54 54) u118 118),Z2179,Z2179⟩,⟨Z3015,Z7411,Z3015,Z3015⟩⟩,⟨⟨(R Z932 u81 81),Z5020,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1654 96),Z6066,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2344,(R Z6855 u61 61),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7498,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z3618,(R Z7604 u61 61),Z262⟩,⟨(R Z1147 u118 118),Z5368,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1873,Z6426,Z1873,Z1873⟩,⟨(R u113 Z2613 113),Z7007,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3831,(R Z7686 u61 61),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5586,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2032 48),Z6632,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z7133,Z2840,Z2840⟩⟩,⟨⟨(R Z694 u10 10),Z4785,(R Z7802 u61 61),(R Z694 u10 10)⟩,⟨(R u32 Z1531 32),Z5861,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2228 75),(R Z6792 u61 61),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3051 u121 121),Z7431,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z981,Z5092,Z981,Z981⟩,⟨Z1749,Z6124,Z1749,Z1749⟩,⟨(R u112 Z2378 112),(R (R Z6874 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z7525,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3455,(R Z7545 u61 61),(R u65 Z65 65)⟩,⟨Z1022,Z5208,Z1022,Z1022⟩,⟨Z1796,Z6300,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z6939,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z310,Z3670,(R Z7631 u61 61),Z310⟩,⟨Z1192,Z5417,Z1192,Z1192⟩,⟨Z1954,Z6468,Z1954,Z1954⟩,⟨Z2672,(R Z7033 u61 61),Z2672,Z2672⟩⟩,⟨⟨(R u75 Z546 75),Z4092,(R Z7753 u61 61),(R u75 Z546 75)⟩,⟨(R u75 Z1405 75),Z5702,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u9 Z2090 9),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2958,Z7154,Z2958,Z2958⟩⟩,⟨⟨Z777,Z4825,(R (R Z7825 u54 54) u118 118),Z777⟩,⟨(R u32 Z1580 32),Z5982,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z6814,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u121 121),Z7468,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,Z7561,(R u65 Z130 65)⟩,⟨Z1046,Z5269,Z1046,Z1046⟩,⟨Z1822,Z6342,Z1822,Z1822⟩,⟨(R u112 Z2480 112),Z6961,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3756,Z7657,(R Z348 u69 69)⟩,⟨(R u32 Z1221 32),Z5513,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1989,Z6548,Z1989,Z1989⟩,⟨(R u113 Z2724 113),Z7086,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4734,Z7770,(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1451 96),Z5765,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2162 u10 10),(R (R Z6726 u54 54) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2996 u121 121),(R Z7172 u61 61),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4882,(R (R (R Z7847 u54 54) u61 61) u118 118),(R (R Z909 u2 2) u50 50)⟩,⟨(R u32 Z1642 32),Z6022,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2332,Z6842,Z2332,Z2332⟩,⟨Z3236,(R Z7485 u61 61),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z183,Z3568,Z7588,Z183⟩,⟨Z1122,Z5332,Z1122,Z1122⟩,⟨Z1857,(R (R Z6384 u54 54) u118 118),Z1857,Z1857⟩,⟨(R u113 Z2550 113),Z6992,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z382,Z3799,(R (R Z7673 u54 54) u118 118),Z382⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5563,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2018,Z6602,Z2018,Z2018⟩,⟨Z2823,Z7108,Z2823,Z2823⟩⟩,⟨⟨Z634,Z4770,(R (R Z7789 u54 54) u118 118),Z634⟩,⟨(R u89 Z1505 89),Z5828,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2189,(R Z6747 u61 61),Z2189,Z2189⟩,⟨(R Z3023 u51 51),Z7417,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z941,Z5059,Z941,Z941⟩,⟨(R u96 Z1658 96),(R (R Z6081 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),Z6859,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3318,Z7503,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3633,Z7609,(R (R Z270 u2 2) u5 5)⟩,⟨Z1160,Z5377,Z1160,Z1160⟩,⟨(R (R Z1894 u5 5) u33 33),Z6434,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),(R (R Z7011 u54 54) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3850,Z7737,(R u74 Z498 74)⟩,⟨(R u74 Z1353 74),Z5624,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2045 48),Z6640,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2864 u54 54),Z7137,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u74 Z704 74),Z4794,Z7806,(R u74 Z704 74)⟩,⟨(R u96 Z1546 96),Z5872,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2234 75),Z6797,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3078,Z7446,Z3078,Z3078⟩⟩,⟨⟨(R Z986 u81 81),Z5107,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1755,Z6137,Z1755,Z1755⟩,⟨(R u112 Z2388 112),Z6879,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,Z7529,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3463,Z7549,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1027,Z5225,Z1027,Z1027⟩,⟨Z1800,Z6314,Z1800,Z1800⟩,⟨(R u112 Z2435 112),Z6943,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3697,Z7645,(R (R Z323 u3 3) u5 5)⟩,⟨Z1196,Z5429,Z1196,Z1196⟩,⟨Z1963,(R (R Z6476 u54 54) u118 118),Z1963,Z1963⟩,⟨Z2676,Z7070,Z2676,Z2676⟩⟩,⟨⟨(R u75 Z556 75),Z4416,Z7757,(R u75 Z556 75)⟩,⟨(R u32 Z1420 32),Z5711,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u9 Z2099 9),Z6704,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2970 u50 50),Z7159,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4848,(R Z7832 u61 61),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5992,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z6820,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3181 u61 61),(R Z7473 u61 61),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩⟩,⟨⟨⟨Z160,Z3515,(R Z7565 u61 61),Z160⟩,⟨(R (R Z1068 u5 5) u17 17),Z5286,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1834,Z6352,Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R (R Z6966 u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z353,Z3761,Z7661,Z353⟩,⟨(R u96 Z1236 96),Z5524,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,(R Z6568 u61 61),Z1996,Z1996⟩,⟨Z2789,(R (R Z7090 u54 54) u118 118),Z2789,Z2789⟩⟩,⟨⟨(R u75 Z600 75),Z4740,Z7774,(R u75 Z600 75)⟩,⟨(R u96 Z1458 96),Z5776,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2168,(R Z6730 u61 61),Z2168,Z2168⟩,⟨Z3000,Z7402,Z3000,Z3000⟩⟩,⟨⟨Z923,Z4905,(R Z7852 u61 61),Z923⟩,⟨(R u96 Z1646 96),Z6042,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2336,(R Z6847 u61 61),Z2336,Z2336⟩,⟨Z3255,Z7489,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z188,Z3578,Z7593,Z188⟩,⟨Z1129,Z5339,Z1129,Z1129⟩,⟨Z1863,Z6410,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R (R Z6996 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,Z3823,(R Z7677 u61 61),Z389⟩,⟨(R u89 Z1335 89),Z5574,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2023,Z6608,Z2023,Z2023⟩,⟨Z2831,(R (R Z7113 u54 54) u118 118),Z2831,Z2831⟩⟩,⟨⟨Z660,Z4775,Z7794,Z660⟩,⟨(R u89 Z1510 89),Z5834,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R Z2211 u11 11),Z6783,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3035,Z7421,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5068,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6086,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),Z6863,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R (R Z7507 u54 54) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z287,Z3641,Z7614,Z287⟩,⟨Z1167,Z5389,Z1167,Z1167⟩,⟨Z1905,Z6442,Z1905,Z1905⟩,⟨Z2646,Z7018,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z502 74),Z3859,Z7741,(R u74 Z502 74)⟩,⟨(R (R Z1386 u11 11) u25 25),Z5658,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨(R u112 Z2058 112),Z6648,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2873,Z7142,Z2873,Z2873⟩⟩,⟨⟨Z721,Z4801,(R (R (R Z7811 u54 54) u61 61) u118 118),Z721⟩,⟨(R u96 Z1556 96),(R Z5951 u61 61),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),(R (R Z6801 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3092,Z7450,Z3092,Z3092⟩⟩,⟨⟨Z992,Z5143,Z992,Z992⟩,⟨Z1759,Z6142,Z1759,Z1759⟩,⟨(R u48 Z2402 48),Z6886,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,Z7533,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3489,Z7553,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1034,Z5232,Z1034,Z1034⟩,⟨Z1813,Z6324,Z1813,Z1813⟩,⟨(R u112 Z2472 112),Z6950,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z333,Z3706,Z7649,Z333⟩,⟨Z1200,Z5477,Z1200,Z1200⟩,⟨(R Z1973 u118 118),Z6488,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2680,Z7076,Z2680,Z2680⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4584,(R (R Z7761 u54 54) u118 118),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5743,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6716,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2988,(R (R Z7163 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4862,(R (R (R Z7836 u54 54) u61 61) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z6002,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,(R (R Z6824 u54 54) u118 118),Z2295,Z2295⟩,⟨(R Z3206 u118 118),Z7477,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3524,Z7570,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1090 u81 81),Z5306,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1847,Z6364,Z1847,Z1847⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6973,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3765,Z7665,Z359⟩,⟨(R u96 Z1244 96),Z5537,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2007,Z6580,Z2007,Z2007⟩,⟨Z2796,Z7097,Z2796,Z2796⟩⟩,⟨⟨(R u9 Z619 9),Z4752,Z7778,(R u9 Z619 9)⟩,⟨(R u89 Z1497 89),Z5785,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u74 Z2172 74),Z6739,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3006,Z7407,Z3006,Z3006⟩⟩,⟨⟨Z927,Z4967,Z927,Z927⟩,⟨(R u96 Z1650 96),Z6054,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,(R (R Z6851 u54 54) u118 118),Z2340,Z2340⟩,⟨Z3264,Z7494,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z192,Z3614,Z7597,Z192⟩,⟨(R Z1143 u118 118),Z5359,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1868,Z6418,Z1868,Z1868⟩,⟨(R u113 Z2603 113),Z7001,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z401,Z3827,(R (R (R Z7681 u54 54) u61 61) u118 118),Z401⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5579,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2027,Z6620,Z2027,Z2027⟩,⟨Z2836,Z7129,Z2836,Z2836⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4781,(R (R Z7798 u54 54) u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z5849,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2219 75),(R (R Z6788 u54 54) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3046 u121 121),Z7427,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z969,Z5078,Z969,Z969⟩,⟨(R (R Z1734 u2 2) u33 33),Z6114,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2364 48),(R Z6868 u61 61),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7511 u61 61),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3647,Z7621,(R Z294 u69 69)⟩,⟨Z1180,Z5394,Z1180,Z1180⟩,⟨(R Z1920 u69 69),(R Z6448 u61 61),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7022 u54 54) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3868,Z7745,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u75 Z1394 75),Z5671,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2067 112),Z6660,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),Z7146,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z747 u11 11),Z4807,(R Z7817 u61 61),(R Z747 u11 11)⟩,⟨(R u96 Z1561 96),Z5958,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),(R Z6805 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3104,Z7455,Z3104,Z3104⟩⟩,⟨⟨Z1009,Z5164,Z1009,Z1009⟩,⟨Z1763,(R (R Z6152 u54 54) u118 118),Z1763,Z1763⟩,⟨(R u48 Z2406 48),Z6895,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,Z7537,Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39564 ok39564)
