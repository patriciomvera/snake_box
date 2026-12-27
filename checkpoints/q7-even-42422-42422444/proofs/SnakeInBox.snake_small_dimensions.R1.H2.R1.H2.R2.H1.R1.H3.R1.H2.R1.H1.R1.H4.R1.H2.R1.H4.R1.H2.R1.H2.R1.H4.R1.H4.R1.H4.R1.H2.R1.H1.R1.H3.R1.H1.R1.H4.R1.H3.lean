import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s32596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 108859436351538) (lf 57349)) (node (lf 131403519221927) (lf 7600977388355065577518) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 108856349179937) (lf 5436416017) (lf 5436416017)) (node (lf 1007735) (lf 7784841230) (lf 1007735) (lf 1007735))) (node (node (lf 44531361898505) (lf 6198817661073102192664) (lf 127551134302282) (lf 44531361898505)) (node (lf 1107989974287310998) (lf 9372062994310682837068) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711884953) (lf 1157555961956515948) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084845) (lf 747678905359712276) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50029859676187) (lf 8043591149838238384156) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 107762944606220) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 7231871349203642138632) (lf 1810641) (lf 1810641)) (node (lf 3211535) (lf 8781532967083465801750) (lf 3211535) (lf 3211535))) (node (node (lf 1324083581899038726) (lf 8043618172535514284062) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 57729259970569) (lf 88520752775190) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 90167738400780) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506497) (lf 90167738515492) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1108015258624950322) (lf 1543626759)) (node (lf 16174686383) (lf 9298077846437966217268) (lf 16174686383) (lf 16174686383)) (node (lf 1786068) (lf 141303753916466) (lf 1786068) (lf 1786068)) (node (lf 66528440148023) (lf 130849266089998) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801155093) (lf 7895990173451506008088) (lf 1126027458379677800) (lf 46732801155093)) (node (lf 12416622761) (lf 9372026973210245202010) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 74767730311176) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 8560181044298291658772) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736230924) (lf 8043681221830785957916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564849) (lf 137449758998540) (lf 1564849) (lf 1564849)) (node (lf 15906676933) (lf 8560181037701221892104) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 8781713111068560949270) (lf 3408153) (lf 3408153))) (node (node (lf 57727112224777) (lf 9371909846634584522782) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 141300532297754) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368016167116) (lf 107757106135052) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3490121) (lf 8781695104366632828964) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760605864921497911300) (lf 8043492064049366286352) (lf 107759924756548) (lf 79791760605864921497911300)) (node (lf 33538661720085) (lf 8855401025763917086774) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426780905495) (lf 1157552660871446598) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 1126008766681628686) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30238650343447) (lf 9372080980121890029592) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124077) (lf 1157506477221642248) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 891787497707782152) (lf 6376087583) (lf 6376087583)) (node (lf 1056895) (lf 9076870022348193775636) (lf 1056895) (lf 1056895))) (node (node (lf 86441664234464075638292494) (lf 6862945487022662680606) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1459212463857270853) (lf 17247584270) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66528037642281) (lf 1125974681821544456) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 4966465562) (lf 3178789) (lf 3178789))) (node (node (lf 8560081976655523119240) (lf 7896026211044618059816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710733) (lf 1044925284308811812) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735759) (lf 129750157590540) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539287) (lf 1107976775717503014) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9887797112474236461060) (lf 7600896307069098344464) (lf 1107994367903744070) (lf 9887797112474236461060)) (node (lf 34638307680295) (lf 9298140900131284402234) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901719) (lf 141303216980042) (lf 8120901719) (lf 8120901719)) (node (lf 1153058409375531192) (lf 137447141703694) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 141296371925000) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 9076464691784659927048) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 747680006481952790) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 6715425577628246376478) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195910) (lf 88520618557460) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9150666052579048063176) (lf 891794094777597964) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391789) (lf 129750157590554) (lf 3391789) (lf 3391789))) (node (node (lf 59927477723149) (lf 9371765739143089799212) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197523471) (lf 1157533967026012198) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991998988336) (lf 738672804676943886) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3244399) (lf 1071947978564812838) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 129749620441138) (lf 2483101701)) (node (lf 131404458746023) (lf 9150512897748741242926) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 10805133362) (lf 16174948559) (lf 16174948559)) (node (lf 8121131061) (lf 90167738400782) (lf 8121131061) (lf 8121131061))) (node (node (lf 82209907429036952849072140) (lf 7379409281792660979736) (lf 1126029657402867786) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 9371909873022863589454) (lf 3825655861) (lf 3825655861)) (node (lf 67626206978075) (lf 1126029660020228204) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732019261) (lf 81368826920980) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1270064574955225115) (lf 8043600157037493141532) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9371806279240076607646) (lf 10805133324) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105561) (lf 74771757154312) (lf 2105561) (lf 2105561)) (node (lf 3457297) (lf 8560181045397803286550) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 9371783745845017919518) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 1062938032812687382) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 91267250044940) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195205) (lf 8781532974780047196196) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 7895891089861657165840) (lf 1126030756914511922) (lf 4764917767)) (node (lf 11879653521) (lf 9298086853637220974644) (lf 11879653521) (lf 11879653521)) (node (lf 64327135043605) (lf 1157554859760517188) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672215) (lf 891820483057057806) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10182981059645553156100) (lf 7379517368183718068248) (lf 9224444023316650246252) (lf 10182981059645553156100)) (node (lf 16711622825) (lf 88519813898248) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 74770146230280) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634747966) (lf 9076689878363098628116) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120958896832669) (lf 8043708243428550230044) (lf 120958896832669) (lf 120958896832669)) (node (lf 1548465) (lf 141297310679054) (lf 1548465) (lf 1548465)) (node (lf 16040927463) (lf 9224263824355973709832) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 9076870023447705403414) (lf 3522841) (lf 3522841))) (node (node (lf 101716168335525) (lf 9371927861033094037534) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 141303082745882) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298226494919463764140) (lf 108856617779212) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244363) (lf 9076861023945032040484) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261177481) (lf 8043555114444149587984) (lf 1044942873474957380) (lf 110512261177481)) (node (lf 93091568025198314593222676) (lf 9372062982216054931510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577667287) (lf 1157555959406379078) (lf 16577667287) (lf 16577667287)) (node (lf 66528440393785) (lf 135247849668622) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10256632915856673923078) (lf 6641539521041959993372) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8389107765) (lf 738678858701897736) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 1071931485486956552) (lf 6375989279) (lf 6375989279)) (node (lf 2105599) (lf 1044917583901573142) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609750) (lf 8043537107742221467678) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111747322053) (lf 141303082745870) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598065704) (lf 107756703039500) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309861) (lf 7785037850) (lf 3309861) (lf 3309861))) (node (node (lf 12550791341) (lf 7600959370658021179432) (lf 12550791341) (lf 12550791341)) (node (lf 100344827939109294114897932) (lf 1071946882073083940) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 137447141703692) (lf 140203773485231) (lf 140203773485231)) (node (lf 3440993) (lf 882796794214907942) (lf 3440993) (lf 3440993)))) (node (node (node (lf 25840603766799) (lf 7600977371862391160848) (lf 9224416980828165046342) (lf 25840603766799)) (node (lf 65425170161703) (lf 8855365006862502707272) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901705) (lf 135250735710282) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 675621312932266004) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84626873552489231146975240) (lf 8043537106642709839900) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8523341883) (lf 10804641804) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 7231799291609604079624) (lf 761937) (lf 761937)) (node (lf 3416479) (lf 9224119716864478986262) (lf 3416479) (lf 3416479))) (node (node (lf 1315079681447600132) (lf 8043591150937750011934) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127008023060679) (lf 141297176887316) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 81371645247500) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506479) (lf 747687701452734500) (lf 3506479) (lf 3506479))) (node (node (lf 12684992677) (lf 9371864818334892130348) (lf 12684992677) (lf 12684992677)) (node (lf 131406606491847) (lf 1157552658723962918) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192107217) (lf 891795194289242126) (lf 132507192107217) (lf 132507192107217)) (node (lf 3375473) (lf 891820483057057842) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 4630618117) (lf 3441021) (lf 137447141359666) (lf 4630618117)) (node (lf 3288702993) (lf 9298239972726016966702) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 129753177489458) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 91267250044942) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96767761850504) (lf 8855148807692109463576) (lf 135247850012746) (lf 96767761850504)) (node (lf 8120639541) (lf 9150666037728258162766) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 1108016361022341230) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 81371645493268) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 7600896313666168111132) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056831) (lf 129753177489420) (lf 1056831) (lf 1056831)) (node (lf 9445732885817342951584) (lf 74774575726600) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277077) (lf 9076689879462610255894) (lf 3277077) (lf 3277077))) (node (node (lf 126456052383911) (lf 8043699237328807100446) (lf 126456052383911) (lf 126456052383911)) (node (lf 128107668906183) (lf 1157560354231730198) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091621) (lf 4966465548) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 8707755005684329529380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271621) (lf 8043483056850111528976) (lf 891820483325509700) (lf 13745036271621)) (node (lf 3959857203) (lf 8043618185729653817398) (lf 3959857203) (lf 3959857203)) (node (lf 14564368533) (lf 107760797515844) (lf 14564368533) (lf 14564368533)) (node (lf 140204310323415) (lf 1071964470836232206) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 9150404799263056248856) (lf 1108016358136643694) (lf 117110136348821)) (node (lf 67624059232283) (lf 141303082745889) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832804045) (lf 1071931485486940168) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889919) (lf 1071938082557214740) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 34636696870935) (lf 8855419025868775440412) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 141298250317838) (lf 1515681) (lf 1515681)) (node (lf 16577847527) (lf 74774575923208) (lf 16577847527) (lf 16577847527)) (node (lf 3326235) (lf 9224480004834669281302) (lf 3326235) (lf 3326235))) (node (node (lf 128104984289447) (lf 7600842277067709333544) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486237360290627659) (lf 135250735710234) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574767) (lf 108859436351500) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391821) (lf 1125990074984333348) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109962438246537) (lf 7600842263873569800208) (lf 9224444001326417690692) (lf 109962438246537)) (node (lf 103366442524836) (lf 8043699252721969889338) (lf 103366442524836) (lf 103366442524836)) (node (lf 16577716439) (lf 1126008769299300422) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445950812216) (lf 1108013059601661966) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118208171548823) (lf 7526983236581629083676) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 1157533965012746248) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 5534689829625983565832) (lf 17114587355) (lf 17114587355)) (node (lf 3162371) (lf 738672805616582678) (lf 3162371) (lf 3162371))) (node (node (lf 270367) (lf 6715398556030482104350) (lf 270367) (lf 270367)) (node (lf 116561924391109) (lf 135250735710222) (lf 116561924391109) (lf 116561924391109)) (node (lf 132506789388457) (lf 129749619949580) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227943) (lf 1044943972181000218) (lf 3227943) (lf 3227943))) (node (node (lf 1532079) (lf 9150512894450206359592) (lf 1532079) (lf 1532079)) (node (lf 129757137731789) (lf 1157560355171254308) (lf 129757137731789) (lf 129757137731789)) (node (lf 9372026984762366017742) (lf 891794094777597966) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3539297) (lf 91267250339878) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9961448981879765196806) (lf 8855364976076177129488) (lf 9224434995226674561094) (lf 9961448981879765196806)) (node (lf 135802102669479) (lf 9372081006510169096264) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1157554862176436328) (lf 14564384969) (lf 14564384969)) (node (lf 140204578791643) (lf 9076473705580984451092) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 84122774184073) (lf 8043555121041219354652) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 141297310679052) (lf 8523341871) (lf 8523341871)) (node (lf 663585) (lf 8781325793804024987656) (lf 663585) (lf 663585)) (node (lf 3547567) (lf 1044917583901769750) (lf 3547567) (lf 3547567))) (node (node (lf 98967590600869) (lf 8855256897381701435422) (lf 98967590600869) (lf 98967590600869)) (node (lf 126458200129735) (lf 1157554856539291668) (lf 126458200129735) (lf 126458200129735)) (node (lf 1941739) (lf 82466727706636) (lf 1941739) (lf 1941739)) (node (lf 3391797) (lf 8781397866791225835556) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 130856783577295) (lf 141298385190950) (lf 130856783577295) (lf 130856783577295)) (node (lf 9445818464107210014928) (lf 82471156891662) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3482023) (lf 1071964470836232242) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1006706695) (lf 3359103) (lf 1108013059601662002) (lf 1006706695)) (node (lf 7583703057) (lf 7896026217641687826484) (lf 7583703057) (lf 7583703057)) (node (lf 8855378520966094717072) (lf 10805477426) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523817079) (lf 108856349179918) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 7895963151853741735960) (lf 9076861061328427384936) (lf 1220629)) (node (lf 12416639157) (lf 9372026969911710318676) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 135250735710324) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606910172) (lf 882786895791685652) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237069837) (lf 8855274910680699322396) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056817) (lf 10805477388) (lf 1056817) (lf 1056817)) (node (lf 15705358564) (lf 882780298721918984) (lf 15705358564) (lf 15705358564)) (node (lf 3277079) (lf 1107967979624677398) (lf 3277079) (lf 3277079))) (node (node (lf 31338833174565) (lf 9371873817837565493278) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 91270269943834) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057627309) (lf 7785037836) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293511) (lf 1071946878650236964) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 7379409277394614468624) (lf 9076689904751377694788) (lf 40133852274697)) (node (lf 33538661834789) (lf 7896134305132256542774) (lf 33538661834789) (lf 33538661834789)) (node (lf 990910679573102740) (lf 1157562556342026308) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1144050661371723990) (lf 108856617779214) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 116560313417877) (lf 7896134288639582126104) (lf 116560313417877) (lf 116560313417877)) (node (lf 16845889723) (lf 141296371073032) (lf 16845889723) (lf 16845889723)) (node (lf 16980353181) (lf 675614712372772872) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 9076843000750429503508) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431771) (lf 9372026939125384740892) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 141300398063630) (lf 2105505) (lf 2105505)) (node (lf 16577781927) (lf 9076861008551869251592) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 882796790993436698) (lf 3490077) (lf 3490077))) (node (node (lf 101716168319113) (lf 8855247895680004816936) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 90170758414372) (lf 1679437) (lf 1679437)) (node (lf 1648379043718479918) (lf 130849266286604) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3391829) (lf 1044926379994791974) (lf 3391829) (lf 3391829)))) (node (node (node (lf 24740957921293) (lf 7600869285471334072336) (lf 1044943972181033030) (lf 24740957921293)) (node (lf 846777897163456660) (lf 8043735281518988918842) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16577650839) (lf 129753177489482) (lf 16577650839) (lf 16577650839)) (node (lf 1153058410315186392) (lf 1126029657402867726) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 117658348617879) (lf 8043492070646436053020) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685058205) (lf 1157554855733985288) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 7305577260705321746440) (lf 14967038111) (lf 14967038111)) (node (lf 3227907) (lf 738672810045767702) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 7895990176750040891422) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 141297176494100) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 738671705165299724) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 7785234458) (lf 3424553) (lf 3424553))) (node (node (lf 1417261) (lf 9372080988917983051816) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 141298384650278) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762097385646) (lf 1071938082556772366) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3342697) (lf 1044926380800540710) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9346855575561) (lf 5829873772398985314328) (lf 1107994367904088134) (lf 9346855575561)) (node (lf 135802505322647) (lf 9371900864724097204300) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 141302814376040) (lf 16711885013) (lf 16711885013)) (node (lf 1144052860663316666) (lf 738671706104954900) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7969822190145161576596) (lf 7600842270470639566876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325087) (lf 91270269943820) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 74774575529992) (lf 1827025) (lf 1827025)) (node (lf 3178765) (lf 1107967979624480790) (lf 3178765) (lf 3178765))) (node (node (lf 125356406571173) (lf 7527109338470707314718) (lf 125356406571173) (lf 125356406571173)) (node (lf 40136939708425) (lf 141297177231380) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7784841228) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 90164919943204) (lf 3375425) (lf 3375425))) (node (node (lf 61026049777679) (lf 9371765740242601426990) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 1157562554328760358) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 4966268942) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3375481) (lf 108856617779250) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 17314136068) (lf 3506553) (lf 1107994367903711282) (lf 17314136068)) (node (lf 12819226791) (lf 7896134300734210031662) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 108862456250418) (lf 7583965201) (lf 7583965201)) (node (lf 974899) (lf 747687700647411726) (lf 974899) (lf 974899))) (node (node (lf 26939175837705) (lf 6420178589958019465240) (lf 1108013059601662026) (lf 26939175837705)) (node (lf 1107986675685179542) (lf 9372081008709192351820) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9150562459341049888920) (lf 129753177555052) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732084829) (lf 747678909788897300) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 50031738724379) (lf 8855247889082935050268) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 141300398063628) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 8781397851398063046664) (lf 2105565) (lf 2105565)) (node (lf 3244303) (lf 882787998121885718) (lf 3244303) (lf 3244303))) (node (node (lf 1324087979945549830) (lf 8855274911780210950174) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 99135754527527676485877768) (lf 1157533965952270358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639378441600868428) (lf 91262820859916) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3522881) (lf 1107975676205875236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 1126029657402867762) (lf 2617368583)) (node (lf 11879686313) (lf 9371864822732938641460) (lf 11879686313) (lf 11879686313)) (node (lf 1786070) (lf 141304022384690) (lf 1786070) (lf 1786070)) (node (lf 8523800631) (lf 7785037838) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801187861) (lf 6715425574329711493144) (lf 9224480049914646020200) (lf 46732801187861)) (node (lf 12416622745) (lf 9372063014101892137072) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 666607512983797768) (lf 8389369933) (lf 8389369933)) (node (lf 69827243729007) (lf 8707754996888236507156) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 121508719730837) (lf 7600977378459460927516) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564833) (lf 141304022384652) (lf 1564833) (lf 1564833)) (node (lf 15906676901) (lf 8707754990291166740488) (lf 15906676901) (lf 15906676901)) (node (lf 3424537) (lf 1062931983217033238) (lf 3424537) (lf 3424537))) (node (node (lf 89464347826477860678582280) (lf 8855419026968287068190) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 10805133338) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9298240007368016167084) (lf 1071964470836232204) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539273) (lf 1044925281288912932) (lf 3539273) (lf 3539273)))) (node (node (node (lf 79791760605869319544422404) (lf 9371657637358869921808) (lf 1107993268392116292) (lf 79791760605869319544422404)) (node (lf 64325524299813) (lf 9150548930943806783542) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856315822102) (lf 1062958374515998790) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2039929) (lf 127550328750094) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 6198817663272125448220) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 725162012505718792) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 74771756859400) (lf 8523604055) (lf 8523604055)) (node (lf 1056893) (lf 1107966880113393684) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550765582) (lf 7379454321087469649950) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459208065542299652) (lf 127554154201102) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 62129453998121) (lf 9224479997138087886856) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 127550328553498) (lf 3195173) (lf 3195173))) (node (node (lf 8560118005452542083208) (lf 9150404808059149271080) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 1157552658589745188) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 130849669234700) (lf 140203907735727) (lf 140203907735727)) (node (lf 3318163) (lf 1125991174495420454) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797121270329483268) (lf 8043618164838932889616) (lf 8707908146763358076998) (lf 9887797121270329483268)) (node (lf 30239992635415) (lf 9371927876426256826426) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 10805477450) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 1126035154961088526) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 6641584557038233780252) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 1107974028146950152) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 9224038644374604775432) (lf 778329) (lf 778329)) (node (lf 3318163) (lf 8560036930209727168534) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 6862999530218191224862) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757849094) (lf 141297176690708) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9150666052579048063144) (lf 81368826675212) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457325) (lf 130849669234714) (lf 3457325) (lf 3457325))) (node (node (lf 11068532865974057410572) (lf 8043618180232095678508) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61029271330831) (lf 91270270238758) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991730552880) (lf 747680004065902606) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3285391) (lf 1107976775718043686) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 130849266286642) (lf 4630585349)) (node (lf 1071961176731410598) (lf 9298086850338686091310) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448465) (lf 17247584306) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 1107975676205760526) (lf 8389566517) (lf 8389566517))) (node (node (lf 82209907429036952849072136) (lf 7600770210677578252312) (lf 130849669234762) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 8855419053356566134862) (lf 3825655833) (lf 3825655833)) (node (lf 52232909840411) (lf 1157562559026380908) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727329366109) (lf 1044916484390141972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1270064576834273307) (lf 9371765730346996776988) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 516157) (lf 17247584268) (lf 516157) (lf 516157)) (node (lf 1777825) (lf 1044909887320375304) (lf 1777825) (lf 1777825)) (node (lf 3490065) (lf 8707754997987748134934) (lf 3490065) (lf 3490065))) (node (node (lf 127005875314855) (lf 7600959365160463040542) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 1157555956185153558) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 1107976775717404684) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227973) (lf 882795694703280164) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 5829873768000938803216) (lf 135247850012722) (lf 4765048839)) (node (lf 16174686377) (lf 9371873829932193398836) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230484) (lf 1157555959272161348) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204444672183) (lf 107757106135054) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516339658901) (lf 7600878297068635340824) (lf 1108015258625015916) (lf 99516339658901)) (node (lf 16711622809) (lf 10805583884) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 882780298318807048) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 9224263830953043476500) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224596) (lf 8855364982673246896156) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1548449) (lf 10804740110) (lf 1548449) (lf 1548449)) (node (lf 16577798375) (lf 1044909887320571912) (lf 16577798375) (lf 16577798375)) (node (lf 3195163) (lf 9224443976037650251798) (lf 3195163) (lf 3195163))) (node (node (lf 92919941079177) (lf 9372026940224896368670) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 141303216979994) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9298240007367613317292) (lf 1044943972181000204) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3260747) (lf 1071946879053185060) (lf 3260747) (lf 3260747)))) (node (node (node (lf 110512261243017) (lf 6715398548333900709904) (lf 1062957271984472132) (lf 110512261243017)) (node (lf 101716973625493) (lf 9372080996614564446262) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384919) (lf 108862456627270) (lf 14564384919) (lf 14564384919)) (node (lf 66528306077785) (lf 1062977062656868366) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10256777031044749778950) (lf 6715326497336932417564) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094009373) (lf 747686057956655112) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 74774575431688) (lf 8523603999) (lf 8523603999)) (node (lf 2105597) (lf 82471156924438) (lf 2105597) (lf 2105597))) (node (node (lf 122058542678175) (lf 6862963501421172195358) (lf 122058542678175) (lf 122058542678175)) (node (lf 125907840344261) (lf 141303216979982) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404841) (lf 108856348885004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 135247849472026) (lf 3326245) (lf 3326245))) (node (node (lf 1433773) (lf 9371846801737359360040) (lf 1433773) (lf 1433773)) (node (lf 1062970472298815684) (lf 1157555957124677668) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203773452495) (lf 675621309442588686) (lf 140203773452495) (lf 140203773452495)) (node (lf 3473761) (lf 9076680881059448520742) (lf 3473761) (lf 3473761)))) (node (node (node (lf 43432789811215) (lf 8043699229632225706000) (lf 8781713137456840015942) (lf 43432789811215)) (node (lf 65424633159703) (lf 9150512912042392404040) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 141303753916490) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 8559964871516177481748) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210772) (lf 8855193845887406506012) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 17247092748) (lf 4228309023) (lf 4228309023)) (node (lf 729169) (lf 7305586267904576503816) (lf 729169) (lf 729169)) (node (lf 3449251) (lf 882787994900512790) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 6863008537417445982238) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865450695) (lf 1044923634168954900) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052578913616040) (lf 1107966880112607244) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195187) (lf 7231871364596804927524) (lf 3195187) (lf 3195187))) (node (node (lf 15906218149) (lf 8043708252224643252268) (lf 15906218149) (lf 15906218149)) (node (lf 1071978771065200838) (lf 1157554857747251238) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507192074449) (lf 82468338319374) (lf 132507192074449) (lf 132507192074449)) (node (lf 3408241) (lf 107757106135090) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 2483200005) (lf 3473789) (lf 1062977062656868402) (lf 2483200005)) (node (lf 7583703085) (lf 9372026949020989390894) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 141303082745906) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 1107976775717404686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114361021759633) (lf 6641584554839210524696) (lf 137447141703754) (lf 114361021759633)) (node (lf 3825541145) (lf 9298239990318203011150) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 1157560360137310318) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672121417788) (lf 1107966880112853012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025429) (lf 7822257242551085383708) (lf 33537051025429) (lf 33537051025429)) (node (lf 499769) (lf 141303082745868) (lf 499769) (lf 499769)) (node (lf 1892581) (lf 1107960283043086344) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 1044917583901966358) (lf 3326229) (lf 3326229))) (node (node (lf 126456052433063) (lf 7896134291938117009438) (lf 126456052433063) (lf 126456052433063)) (node (lf 119310502125705) (lf 1125988427595989014) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823917) (lf 127550328553484) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211591) (lf 891802893958037540) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133315338245) (lf 6346391609265000529936) (lf 8707755023276515573828) (lf 40133315338245)) (node (lf 3959873587) (lf 9371783759039157452854) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 141300398456900) (lf 14832804037) (lf 14832804037)) (node (lf 140204310323383) (lf 107759924707342) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 98966516727957) (lf 9371765728147973521432) (lf 1126030756914561134) (lf 98966516727957)) (node (lf 67624193450011) (lf 10805583988) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980353237) (lf 74774575415304) (lf 16980353237) (lf 16980353237)) (node (lf 140204578824383) (lf 81371645689876) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 52228882915351) (lf 9150566931048665137180) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 91270269943822) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 1107960283043282952) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 90163309215770) (lf 3391773) (lf 3391773))) (node (node (lf 101716168335497) (lf 6715425583125804515368) (lf 101716168335497) (lf 101716168335497)) (node (lf 181424653697099) (lf 137449758998554) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129856700463) (lf 1107994367903711244) (lf 62129856700463) (lf 62129856700463)) (node (lf 3457357) (lf 882796790993535014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109962438312073) (lf 8043564121643404345360) (lf 1107993268392460356) (lf 109962438312073)) (node (lf 103366442524820) (lf 8043708259921224646714) (lf 103366442524820) (lf 103366442524820)) (node (lf 14967038103) (lf 1157562556476244038) (lf 14967038103) (lf 14967038103)) (node (lf 113643749955258445145505848) (lf 1071986461069115406) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782161559) (lf 7600770212876601507868) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 88519813447688) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 6051198663690790535176) (lf 14967070879) (lf 14967070879)) (node (lf 3187075) (lf 738672807227195414) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 6862972508620426952734) (lf 270365) (lf 270365)) (node (lf 125358017413317) (lf 141303753916430) (lf 125358017413317) (lf 125358017413317)) (node (lf 136904835899593) (lf 130849265795084) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260711) (lf 1062958370958917658) (lf 3260711) (lf 3260711))) (node (node (lf 1925295) (lf 9150666016837537234984) (lf 1925295) (lf 1925295)) (node (lf 129757137707204) (lf 1125990077601628196) (lf 129757137707204) (lf 129757137707204)) (node (lf 9372026984762366017710) (lf 81368826675214) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3178857) (lf 1107976775717699622) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9961593105863934074886) (lf 9371873810140984098832) (lf 1071965570750857286) (lf 9961593105863934074886)) (node (lf 135802102669463) (lf 8043708269816829296716) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885015) (lf 1071984265468428392) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 81367216111636) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101715094462613) (lf 9297933718055750565916) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341855) (lf 17247191052) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 9076473698983914684424) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178761) (lf 1062931982679687190) (lf 3178761) (lf 3178761))) (node (node (lf 1026919682631073957) (lf 9150404802561591132190) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 126458200178887) (lf 1071945231933227028) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846282987) (lf 891795194289242124) (lf 16846282987) (lf 16846282987)) (node (lf 3424565) (lf 747687705881919524) (lf 3424565) (lf 3424565))) (node (node (lf 26941189316623) (lf 7600869301964008489006) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065200838) (lf 1107976778603741222) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9445818464107210014896) (lf 1107967979624251406) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3506545) (lf 107759924707378) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1543577607) (lf 3383707) (lf 1126027458379579442) (lf 1543577607)) (node (lf 11879702701) (lf 9371765743541136310324) (lf 11879702701) (lf 11879702701)) (node (lf 14698602709) (lf 17247928370) (lf 14698602709) (lf 14698602709)) (node (lf 8121147447) (lf 4966465550) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496389) (lf 8855193843688383250456) (lf 1071984262448529512) (lf 15944596496389)) (node (lf 12416639145) (lf 9372081013107238862932) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 141303753916532) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606779068) (lf 882786898610257940) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569877) (lf 9150422815860589019164) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788214909369626001440) (lf 17247928332) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15906709733) (lf 882780301540491272) (lf 15906709733) (lf 15906709733)) (node (lf 3293463) (lf 1125982378402594838) (lf 3293463) (lf 3293463))) (node (node (lf 22542605918217) (lf 8043735266125826129950) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 10804936730) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590605) (lf 135247849472012) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342663) (lf 90167738712100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926016521) (lf 7526983229984559317008) (lf 1044942872669405252) (lf 40134926016521)) (node (lf 29140480991253) (lf 8855364996966898057270) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 108862456283206) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723958) (lf 1044943972181000206) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 954862087519273109) (lf 8855401009271242670104) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 137451705696443) (lf 88519812956168) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087639) (lf 747672307484442632) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099197104318) (lf 1062930883705405460) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 34636696838159) (lf 9298275991627431346204) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 108862456250382) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 1071931485890396168) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 91267250044954) (lf 3359007) (lf 3359007))) (node (node (lf 128104447385737) (lf 9150395800859894513704) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458688581) (lf 141298250432548) (lf 51132458688581) (lf 51132458688581)) (node (lf 1648386740299874350) (lf 7785234444) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3424597) (lf 1062940778772709414) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42333143965709) (lf 7379517363785671557136) (lf 1062958370958950470) (lf 42333143965709)) (node (lf 1499191) (lf 8043744288718243676218) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 141303082745930) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186360) (lf 130849669234702) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117659959230615) (lf 8855148809891132719132) (lf 117659959230615) (lf 117659959230615)) (node (lf 16980091061) (lf 1071945231127920648) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 666607516607741960) (lf 17114587343) (lf 17114587343)) (node (lf 3252619) (lf 9076536757075279380502) (lf 3252619) (lf 3252619))) (node (node (lf 1319069) (lf 8043564129339985739806) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 738678859507204116) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136905372803241) (lf 747678904554258444) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457321) (lf 1062977062656868378) (lf 3457321) (lf 3457321))) (node (node (lf 33538124849165) (lf 8855220876281263800364) (lf 33538124849165) (lf 33538124849165)) (node (lf 43435743043599) (lf 882796797234806822) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372022478413690945710) (lf 81371645247502) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3178861) (lf 1062940779310055462) (lf 3178861) (lf 3178861)))) (node (node (node (lf 26939175854093) (lf 6862891440528599253016) (lf 1126008766682005574) (lf 26939175854093)) (node (lf 135801968320663) (lf 8855419052257054507084) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 1108013062487457896) (lf 14564368537) (lf 14564368537)) (node (lf 1135045110511911098) (lf 7305649324896429572116) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 7969822190145161576584) (lf 8043564128240474112028) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 141298384551948) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 7231862342004387381256) (lf 2105567) (lf 2105567)) (node (lf 3244301) (lf 1125982378402398230) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 7600896314765679738910) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1107974028952256532) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 90163309215756) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408193) (lf 1044925280483164196) (lf 3408193) (lf 3408193))) (node (node (lf 91277957943850287122137102) (lf 8043618181331607306286) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 107756703334433) (lf 7583965261) (lf 7583965261)) (node (lf 974965) (lf 127550328356878) (lf 974965) (lf 974965)) (node (lf 3408249) (lf 1044943972181000242) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 872488965) (lf 3539321) (lf 1126008766681628722) (lf 872488965)) (node (lf 16040452263) (lf 8043708253324154880046) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 108860308766770) (lf 14027448525) (lf 14027448525)) (node (lf 1007667) (lf 90163309215758) (lf 1007667) (lf 1007667))) (node (node (lf 44533509398537) (lf 6641539518842936737816) (lf 129750157590602) (lf 44533509398537)) (node (lf 9076653869361651826838) (lf 8855401038958056620110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 141303082811500) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 882786895388885012) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50031738740763) (lf 6863008536317934354460) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 108862456250380) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 882780298319118344) (lf 1810593) (lf 1810593)) (node (lf 3375377) (lf 9076680872263355498518) (lf 3375377) (lf 3375377))) (node (node (lf 1324087980348203014) (lf 9150422816960100646942) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 99135754527527676485861384) (lf 88520752971798) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639371844329504812) (lf 882796790993436684) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3547567) (lf 1125990074983792676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 5829855753602429288464) (lf 130849669234738) (lf 4764852231)) (node (lf 11879686289) (lf 8043708256622689763380) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1157533969039278148) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 135247849472014) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182836931263069331460) (lf 7600869289869380583448) (lf 1071986461471785068) (lf 10182836931263069331460)) (node (lf 16711622837) (lf 9372081028500401651824) (lf 16711622837) (lf 16711622837)) (node (lf 6241755165) (lf 675614712372756488) (lf 6241755165) (lf 6241755165)) (node (lf 69827243663423) (lf 8781541973183208931348) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 103364831715476) (lf 8043699236229295472668) (lf 103364831715476) (lf 103364831715476)) (node (lf 2105535) (lf 88520618311694) (lf 2105535) (lf 2105535)) (node (lf 15369543845) (lf 8781541966586139164680) (lf 15369543845) (lf 15369543845)) (node (lf 3473689) (lf 9076861016248450646038) (lf 3473689) (lf 3473689))) (node (node (lf 89464347826477860678565896) (lf 9150566932148176764958) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7969930299079227113608) (lf 17247584282) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855504637150434525356) (lf 107759924707340) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3162443) (lf 8781713118765142343716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 92919001391241) (lf 6715371526736136437776) (lf 1126007667170033732) (lf 92919001391241)) (node (lf 64324987297813) (lf 9371909859828724056118) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 1157554859894734918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 129749620441102) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832447000599) (lf 6346391615862070296604) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 1157507576733286408) (lf 8389107771) (lf 8389107771)) (node (lf 6376054815) (lf 1044909887320080392) (lf 6376054815) (lf 6376054815)) (node (lf 1056889) (lf 1125981278891311124) (lf 1056889) (lf 1056889))) (node (node (lf 104464343359638) (lf 7600815249972386922526) (lf 104464343359638) (lf 104464343359638)) (node (lf 1459212463588810756) (lf 141302814277646) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 66527500509225) (lf 81365202747404) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 129749620244506) (lf 3227941) (lf 3227941))) (node (node (lf 8560118009301034123400) (lf 9371765736944066543656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344237589254090412032012) (lf 1062939682818326564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507191861423) (lf 1108016358136594444) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375457) (lf 8560172046994641551398) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9887797121271134789636) (lf 7600959357463881646096) (lf 1044943972986585158) (lf 9887797121271134789636)) (node (lf 65424633258023) (lf 9372026955618059157562) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 8657993802) (lf 8120901717) (lf 8120901717)) (node (lf 8523849851) (lf 675621311321653268) (lf 8523849851) (lf 8523849851))) (node (node (lf 31337759301641) (lf 6715371533333206204444) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228341807) (lf 1157560353292206088) (lf 4228341807) (lf 4228341807)) (node (lf 778321) (lf 6124994647185017716744) (lf 778321) (lf 778321)) (node (lf 3326211) (lf 8707610882799672016918) (lf 3326211) (lf 3326211))) (node (node (lf 1315075283132653572) (lf 7600869293167915466782) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 118211393167559) (lf 891801246838079508) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855486620552901755048) (lf 1062930883167813644) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506477) (lf 135247850012698) (lf 3506477) (lf 3506477))) (node (node (lf 90673421238059478307602444) (lf 7600977387255553949740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 141298384846886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279994892218925104) (lf 82466727706638) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3309935) (lf 1125991174495961126) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1409392645) (lf 3391869) (lf 7785234482) (lf 1409392645)) (node (lf 3288719377) (lf 9371873826633658515502) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 127554154201138) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 91262820859918) (lf 7852433461) (lf 7852433461))) (node (node (lf 82209907429036952849055752) (lf 7895918115857467949080) (lf 1108016358136594506) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9298140911126400680014) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195803) (lf 130852689182830) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329366077) (lf 1062930883168059412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1270064576834289691) (lf 7379535384781250838556) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 516153) (lf 127554154201100) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 1062924286098292744) (lf 2105553) (lf 2105553)) (node (lf 3522833) (lf 8781541974282720559126) (lf 3522833) (lf 3522833))) (node (node (lf 100067236446375) (lf 8043681222930297585694) (lf 100067236446375) (lf 100067236446375)) (node (lf 110514274869385) (lf 88520753315862) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127639725) (lf 107756703334412) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 9076680879959936892964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 6862891436130552741904) (lf 137447141703730) (lf 1122313)) (node (lf 16174686353) (lf 9372026952319524274228) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 107759924707361) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775440055) (lf 1044942872669356046) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117108525703317) (lf 7896026202248525037592) (lf 1126029657402933356) (lf 117108525703317)) (node (lf 1531963) (lf 10805583886) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 891787497707765768) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186097745982) (lf 1044916484390338580) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 17247191054) (lf 2105533) (lf 2105533)) (node (lf 15638257863) (lf 1062924286098489352) (lf 15638257863) (lf 15638257863)) (node (lf 3244315) (lf 1107967979625021462) (lf 3244315) (lf 3244315))) (node (node (lf 128104447402149) (lf 9372062969021915398174) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 10805477402) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 1062958370958917644) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 9076870031144286797860) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92369178460297) (lf 7379481334988652527632) (lf 1071964471239229508) (lf 92369178460297)) (node (lf 103915996881045) (lf 8043681238323460374586) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 141300532674630) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 1071984262045827086) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10256777044239291965446) (lf 6862900449926877265948) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 88519813251080) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 1107960283042791432) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 1125982378402201622) (lf 2105593) (lf 2105593))) (node (node (lf 999903581619609750) (lf 7527046288075924013086) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 125908377215173) (lf 10805477390) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 4966170636) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 137447141163034) (lf 3162407) (lf 3162407))) (node (node (lf 1532077) (lf 9371864816135868874792) (lf 1532077) (lf 1532077)) (node (lf 120960239378628) (lf 90170758955044) (lf 120960239378628) (lf 120960239378628)) (node (lf 140203773452463) (lf 81367216062478) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490145) (lf 9224254833649393369126) (lf 3490145) (lf 3490145)))) (node (node (node (lf 43433863553039) (lf 9371864802941729341456) (lf 1062958371496099910) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 9371873840927309676616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 137449758998602) (lf 8120901657) (lf 8120901657)) (node (lf 8523833435) (lf 8781325800401094754324) (lf 8523833435) (lf 8523833435))) (node (node (lf 84628054252200188107210760) (lf 6641602571436743295004) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 88520618311692) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 675614715862499336) (lf 1056857) (lf 1056857)) (node (lf 3482023) (lf 891795194289471510) (lf 3482023) (lf 3482023))) (node (node (lf 125905692598437) (lf 7600878300367170224158) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661570236615) (lf 1157552657516003348) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040960235) (lf 1125981278890524684) (lf 16040960235) (lf 16040960235)) (node (lf 3277107) (lf 747687703063347236) (lf 3277107) (lf 3277107))) (node (node (lf 15906349229) (lf 8855364991469339918380) (lf 15906349229) (lf 15906349229)) (node (lf 122059751022790) (lf 1157555957258895398) (lf 122059751022790) (lf 122059751022790)) (node (lf 132507191877809) (lf 1062931982679457806) (lf 132507191877809) (lf 132507191877809)) (node (lf 3441009) (lf 1044942872669356082) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 4630683653) (lf 3506557) (lf 1071984262045827122) (lf 4630683653)) (node (lf 3288670225) (lf 9372080992216517935150) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 130852689133618) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1125991174495322126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936845490254913672) (lf 6715371531134182948888) (lf 1126035154961088586) (lf 936845490254913672)) (node (lf 8120639529) (lf 9372062995410194464846) (lf 8120639529) (lf 8120639529)) (node (lf 137453853442267) (lf 1126030759531855982) (lf 137453853442267) (lf 137453853442267)) (node (lf 114852675792886373586534460) (lf 1125981278890770452) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069845) (lf 7896044218846057807900) (lf 51129237069845) (lf 51129237069845)) (node (lf 499761) (lf 130852689133580) (lf 499761) (lf 499761)) (node (lf 1925349) (lf 1125974681821003784) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 1071939182068842518) (lf 3211543) (lf 3211543))) (node (node (lf 1384489) (lf 8043708244528061857822) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 90170758299674) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091597) (lf 129749620244492) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227975) (lf 1044925280483360804) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852209157) (lf 6715326490739862650896) (lf 8781541999571487998020) (lf 40133852209157)) (node (lf 1378133375436881971) (lf 9371846809433940754486) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832803989) (lf 1157560357318737988) (lf 14832803989) (lf 14832803989)) (node (lf 140204310192311) (lf 1107993268392067086) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116558702772373) (lf 8043618169236979400728) (lf 9224480053213180903534) (lf 116558702772373)) (node (lf 67623924949019) (lf 137449759055994) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832803997) (lf 1107960283042775048) (lf 14832803997) (lf 14832803997)) (node (lf 140204578693311) (lf 1107966880113049620) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 34636696870927) (lf 9298140883638609985564) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 141298384551950) (lf 1450145) (lf 1450145)) (node (lf 16040911015) (lf 8781695088973470040072) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 90167738400794) (lf 3440925) (lf 3440925))) (node (node (lf 128104447402121) (lf 6862999535715749363752) (lf 128104447402121) (lf 128104447402121)) (node (lf 181425459003467) (lf 141304022384666) (lf 181425459003467) (lf 181425459003467)) (node (lf 69826438094895) (lf 127550328750092) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490125) (lf 891803990382493734) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900812294652559497) (lf 8855220860888101011472) (lf 1126007667170377796) (lf 900812294652559497)) (node (lf 101167217803412) (lf 9298086856935755857978) (lf 101167217803412) (lf 101167217803412)) (node (lf 16577650887) (lf 127554154201162) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955257345633878072) (lf 129750157590542) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118209782210711) (lf 7822131141761518780444) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091067) (lf 1044923633363648520) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 666607514997129224) (lf 14967038159) (lf 14967038159)) (node (lf 3195139) (lf 8707601875600417259542) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 7379481342685233922078) (lf 270361) (lf 270361)) (node (lf 125358554284229) (lf 137449758998542) (lf 125358554284229) (lf 125358554284229)) (node (lf 136904835899561) (lf 7784742924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 1071965570347876378) (lf 3309863) (lf 3309863))) (node (node (lf 1925307) (lf 9298239969427482083368) (lf 1925307) (lf 1925307)) (node (lf 1062970472298815684) (lf 1157562554194542628) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8855513644349823500462) (lf 1044916484389896206) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211625) (lf 8707908129171172032550) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9961593105864873598982) (lf 9372026932528314974224) (lf 9076870049835984470086) (lf 9961593105864873598982)) (node (lf 105015642742935) (lf 8855365009061525962828) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 1157555961688080488) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663447770) (lf 81371645296660) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 101715094446217) (lf 6715398554930970476572) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325111) (lf 90170758299660) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 74770146344968) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 1071939182068645910) (lf 3211529) (lf 3211529))) (node (node (lf 125355869667493) (lf 9371765731446508404766) (lf 125355869667493) (lf 125355869667493)) (node (lf 1646665) (lf 1157555956050935828) (lf 1646665) (lf 1646665)) (node (lf 1958123) (lf 82468338319372) (lf 1958123) (lf 1958123)) (node (lf 3359031) (lf 882795691481907236) (lf 3359031) (lf 3359031))) (node (node (lf 34637770711055) (lf 7600878309163263246382) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783569094) (lf 1157560355305472038) (lf 130856783569094) (lf 130856783569094)) (node (lf 9445818464107209818288) (lf 3355656206) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3539313) (lf 1107993268392067122) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 2617319431) (lf 3441023) (lf 1071986461069115442) (lf 2617319431)) (node (lf 11879702697) (lf 8043618184630142189620) (lf 11879702697) (lf 11879702697)) (node (lf 14631485652) (lf 135250735710258) (lf 14631485652) (lf 14631485652)) (node (lf 69827109511255) (lf 127550328553486) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29139004497941) (lf 6641602569237720039448) (lf 9076870068527682142312) (lf 29139004497941)) (node (lf 12416639129) (lf 9372026971011221946454) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 141304022384756) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513899808129212) (lf 9076680871163843870740) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564861) (lf 135250735710220) (lf 1564861) (lf 1564861)) (node (lf 15638241477) (lf 9076680864566774104072) (lf 15638241477) (lf 15638241477)) (node (lf 3326231) (lf 1044917584707518486) (lf 3326231) (lf 3326231))) (node (node (lf 57727112241189) (lf 8043744273325080887326) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 141300398063642) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590573) (lf 137447141163020) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424585) (lf 1107975676206071844) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926082057) (lf 7600770206279531741200) (lf 1062957271447322692) (lf 40134926082057)) (node (lf 64324987412517) (lf 9150512902146787754038) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 141300532330566) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371592886) (lf 108859436351502) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1237015) (lf 9371909843336049639448) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 141296371089416) (lf 1548349) (lf 1548349)) (node (lf 6376087631) (lf 74770146246664) (lf 6376087631) (lf 6376087631)) (node (lf 9445881518900173848766) (lf 9076861015148939018260) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52228882882575) (lf 9372080982320913285148) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 141300532297742) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9076870015751124008968) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 107756703334426) (lf 3408159) (lf 3408159))) (node (node (lf 6789194545579406164104) (lf 7379517376979811090472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 1157533966891794468) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 135247849668620) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359063) (lf 1071947978161668134) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217707533) (lf 7896026197850478526480) (lf 1071965570347909190) (lf 42334217707533)) (node (lf 31339772796967) (lf 8855419042361449857082) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 130849266286625) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315055288) (lf 1108016358136594446) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870386419859607) (lf 9150296715071022415900) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992669) (lf 1157555955245629448) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 8781316786604770230280) (lf 14966972575) (lf 14966972575)) (node (lf 3260675) (lf 747680004871340054) (lf 3260675) (lf 3260675))) (node (node (lf 1319065) (lf 8855220868584682405918) (lf 1319065) (lf 1319065)) (node (lf 12027664488512367419398) (lf 1157515274120101908) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132506789159081) (lf 81367216062476) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506473) (lf 127551134302234) (lf 3506473) (lf 3506473))) (node (node (lf 59927477723173) (lf 9297942734051098345516) (lf 59927477723173) (lf 59927477723173)) (node (lf 52232104534031) (lf 1157532867514368038) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974385) (lf 1107966880112607246) (lf 1974385) (lf 1974385)) (node (lf 3244397) (lf 9076861025044543668262) (lf 3244397) (lf 3244397)))) (node (node (node (lf 44531361898509) (lf 7895909108658213191704) (lf 1062977062656868426) (lf 44531361898509)) (node (lf 855785096552431766) (lf 9298140910026889052236) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711885001) (lf 1126027460996972648) (lf 16711885001) (lf 16711885001)) (node (lf 1144052309766652090) (lf 738671707715567636) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 7969822190145161560200) (lf 6862999529118679597084) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819292335) (lf 10804936716) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 8781388844198808289288) (lf 1826977) (lf 1826977)) (node (lf 3293453) (lf 7305793441184017317910) (lf 3293453) (lf 3293453))) (node (node (lf 30239724216359) (lf 7822257243650597011486) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 1157560354097512468) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 882795691481792524) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 1062939679261081636) (lf 3440961) (lf 3440961))) (node (node (lf 11879702695) (lf 7600959373956556062766) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 107762944606258) (lf 5436448785) (lf 5436448785)) (node (lf 1007733) (lf 129749620047886) (lf 1007733) (lf 1007733)) (node (lf 3424633) (lf 1062958370958917682) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 1409359877) (lf 3187075) (lf 127550328750130) (lf 1409359877)) (node (lf 16040583343) (lf 8855364992568851546158) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 141300532297778) (lf 14027448521) (lf 14027448521)) (node (lf 8389599349) (lf 90164919828494) (lf 8389599349) (lf 8389599349))) (node (node (lf 82208726765350394861289480) (lf 6862900447727854010392) (lf 1108015258624950346) (lf 82208726765350394861289480)) (node (lf 1107989974220062870) (lf 9150548944137946316878) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398212635) (lf 1157560360003092588) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019293) (lf 891794094777843732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1270046982769180699) (lf 7896026204447548293148) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325151) (lf 141300532297740) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 891787497708077064) (lf 1777873) (lf 1777873)) (node (lf 3440913) (lf 891795194558070806) (lf 3440913) (lf 3440913))) (node (node (lf 100617059377319) (lf 9297996769550045495326) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 1157552657650221078) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873101) (lf 1044926379994693644) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178821) (lf 882795691884707876) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 7600743184681767469072) (lf 1108016358136594482) (lf 2617434119)) (node (lf 16174686381) (lf 8855364995867386429492) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045589) (lf 1157552660737228868) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672231) (lf 137447141163022) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10182981059645284720644) (lf 7896017195049270280216) (lf 9076870070726705397868) (lf 10182981059645284720644)) (node (lf 12416524441) (lf 9372081032898448162936) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 738665108095467528) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634747998) (lf 891794097865015316) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 120957017759892) (lf 9371864809538799108124) (lf 120957017759892) (lf 120957017759892)) (node (lf 1548473) (lf 141297176444942) (lf 1548473) (lf 1548473)) (node (lf 1062977070777794724) (lf 9076689871766028861448) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490073) (lf 1071939182471790614) (lf 3490073) (lf 3490073))) (node (node (lf 97318121824421) (lf 9298140884738121613342) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 141302814277658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007368015970476) (lf 1126007667169984524) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195211) (lf 1062939679798427684) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110511187435657) (lf 7600815242275805528080) (lf 8781695121958818873412) (lf 110511187435657)) (node (lf 93091568025198314593337380) (lf 9372026953419035902006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384967) (lf 1071965573770756166) (lf 14564384967) (lf 14564384967)) (node (lf 66528440393817) (lf 7785234446) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47832447049751) (lf 6420178592157042720796) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 88519813054472) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 1062924286097997832) (lf 8523604047) (lf 8523604047)) (node (lf 1056881) (lf 891795194289274902) (lf 1056881) (lf 1056881))) (node (node (lf 122056529404054) (lf 7895963155152276619294) (lf 122056529404054) (lf 122056529404054)) (node (lf 1459212463857246212) (lf 129753177489422) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1621357445551554600) (lf 3355557900) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260709) (lf 130849266090010) (lf 3260709) (lf 3260709))) (node (node (lf 8560118009301034107016) (lf 8043618178033072422952) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947084) (lf 1157554857613033508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485263) (lf 135247850012684) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408225) (lf 8707745999584586399782) (lf 3408225) (lf 3408225)))) (node (node (node (lf 17043571204103) (lf 8043681215233716191248) (lf 9076843028238220197958) (lf 17043571204103)) (node (lf 65424633258007) (lf 9371864833728054919240) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385241) (lf 17247928394) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 7305586274501646270484) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 48929945346057) (lf 6862945485923151052828) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341791) (lf 1125988426656464904) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 675614714251886600) (lf 761945) (lf 761945)) (node (lf 3350935) (lf 747680009300525078) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681179164676) (lf 7896017198347805163550) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 127007486189767) (lf 88520618754068) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150634525732254580904) (lf 1071938082556772364) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522861) (lf 137447141703706) (lf 3522861) (lf 3522861))) (node (node (lf 11879686309) (lf 8043699245025388494892) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967751) (lf 1044926383820439590) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 882787994900283406) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342703) (lf 9224480013630762303526) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 2483134469) (lf 3416479) (lf 135247849668658) (lf 2483134469)) (node (lf 7583703087) (lf 9371927869829187059758) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 141302814277682) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 882796790993436686) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114910844559497) (lf 8043492068447412797464) (lf 1126030756914511946) (lf 114910844559497)) (node (lf 3825639449) (lf 9371927887421373104206) (lf 3825639449) (lf 3825639449)) (node (lf 67626072629275) (lf 141303217029230) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 1071938082557018132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 7527109337371195686940) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 141302814277644) (lf 516145) (lf 516145)) (node (lf 1712289) (lf 1071931485487251464) (lf 1712289) (lf 1712289)) (node (lf 3178773) (lf 891795197376643094) (lf 3178773) (lf 3178773))) (node (node (lf 126455515512999) (lf 7600977379558972555294) (lf 126455515512999) (lf 126455515512999)) (node (lf 114912455614601) (lf 141297311449110) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 108856349179916) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342661) (lf 8560181053094384680996) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271623) (lf 7600761199080276983824) (lf 1126035154961088562) (lf 13745036271623)) (node (lf 3691421747) (lf 9372080995515052818484) (lf 3691421747) (lf 3691421747)) (node (lf 14564368581) (lf 107762944999492) (lf 14564368581) (lf 14564368581)) (node (lf 136905775308983) (lf 1062957271447273486) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136316053) (lf 8855256894083166552088) (lf 9224480052113669275756) (lf 117110136316053)) (node (lf 33539064487963) (lf 141302814277665) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853149) (lf 74771756843016) (lf 14832853149) (lf 14832853149)) (node (lf 140204578889967) (lf 1062930883168256020) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 17044242358287) (lf 8043744272225569259548) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 90170758299662) (lf 1515697) (lf 1515697)) (node (lf 15638257831) (lf 1071931485487448072) (lf 15638257831) (lf 15638257831)) (node (lf 3277083) (lf 1125982378402938902) (lf 3277083) (lf 3277083))) (node (node (lf 97318121824393) (lf 9372080983420424912926) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 17247928346) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574799) (lf 1071965570347876364) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342667) (lf 1107975676206415908) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109961364504713) (lf 7527055287578597376016) (lf 9076870048736472842308) (lf 109961364504713)) (node (lf 846777897163456660) (lf 7600977394952135344186) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967038151) (lf 1157560357452955718) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445950943288) (lf 127551134302222) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 100615985504407) (lf 7379409283991684235292) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 1157532865501102088) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 1125974681820708872) (lf 14967070927) (lf 14967070927)) (node (lf 2105585) (lf 6125057705276382412822) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 8043555122140730982430) (lf 1318945) (lf 1318945)) (node (lf 1026937276964864197) (lf 17247928334) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136905372803301) (lf 127550328258572) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 107759924707354) (lf 3211559) (lf 3211559))) (node (node (lf 1925293) (lf 8855364989270316662824) (lf 1925293) (lf 1925293)) (node (lf 129756332400836) (lf 141298250973220) (lf 129756332400836) (lf 129756332400836)) (node (lf 140203773255855) (lf 882786895388639246) (lf 140203773255855) (lf 140203773255855)) (node (lf 3514795) (lf 891803993469665318) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43433863667727) (lf 8043708236831480463376) (lf 9076861042636729712710) (lf 43433863667727)) (node (lf 101717107859607) (lf 9372026963314640552008) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 141304022384714) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 675621315750838292) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107194376) (lf 6862963500321660567580) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243487) (lf 141297176444940) (lf 4228243487) (lf 4228243487)) (node (lf 1056849) (lf 8707538817509052563464) (lf 1056849) (lf 1056849)) (node (lf 3514795) (lf 82468338548758) (lf 3514795) (lf 3514795))) (node (node (lf 125906229502117) (lf 8043600158137004769310) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457663258823) (lf 1062938032678469652) (lf 126457663258823) (lf 126457663258823)) (node (lf 16846266603) (lf 747680004065902604) (lf 16846266603) (lf 16846266603)) (node (lf 3309875) (lf 8707610890496253411364) (lf 3309875) (lf 3309875))) (node (node (lf 1062952877965025444) (lf 9372026947921477763116) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130855844044998) (lf 91270270582822) (lf 130855844044998) (lf 130855844044998)) (node (lf 132507057856721) (lf 1071939182068416526) (lf 132507057856721) (lf 132507057856721)) (node (lf 3457393) (lf 1062957271447273522) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 4630814725) (lf 3539325) (lf 127551134302258) (lf 4630814725)) (node (lf 7583703081) (lf 7527091336166825705524) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 141303216980018) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 107756703334414) (lf 2023543) (lf 2023543))) (node (node (lf 936845490254913672) (lf 7379454317788934766616) (lf 1062977063193772136) (lf 936845490254913672)) (node (lf 8120639513) (lf 9372081009808703979598) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 1157562559160598638) (lf 6241869909) (lf 6241869909)) (node (lf 139105067180253) (lf 7305793440084505690132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537051025421) (lf 8043618171436002656284) (lf 33537051025421) (lf 33537051025421)) (node (lf 466993) (lf 141303216979980) (lf 466993) (lf 466993)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351)) (node (lf 3227927) (lf 82471157317654) (lf 3227927) (lf 3227927))) (node (node (lf 26940786663461) (lf 8855364983772758523934) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 141298250317850) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091565) (lf 130849266089996) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260743) (lf 1062939679261278244) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541666230281) (lf 6862900443329807499280) (lf 891820486144081988) (lf 22541666230281)) (node (lf 1482805) (lf 9371864823832450269238) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 1126007669787672644) (lf 14295802005) (lf 14295802005)) (node (lf 135805189939383) (lf 1126007667169984526) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 116560313385109) (lf 9371864807339775852568) (lf 1126035154961088628) (lf 116560313385109)) (node (lf 16845873339) (lf 88519812939784) (lf 16845873339) (lf 16845873339)) (node (lf 16980353229) (lf 1125974681820692488) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388959) (lf 1044916485195890708) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 52228882915343) (lf 9371927859933582409756) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 10804936718) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 9076842994153359736840) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 91262820859930) (lf 3473693) (lf 3473693))) (node (node (lf 97318121808009) (lf 7822230227550390878248) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459019851) (lf 747687708901818404) (lf 181425459019851) (lf 181425459019851)) (node (lf 1648386740367253582) (lf 129749620441100) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3359055) (lf 91264431570982) (lf 3359055) (lf 3359055)))) (node (node (node (lf 15944059559941) (lf 9371729694952907980816) (lf 9224480030123436720196) (lf 15944059559941)) (node (lf 103366241058964) (lf 9371873833230728282170) (lf 103366241058964) (lf 103366241058964)) (node (lf 14430036119) (lf 141302814277706) (lf 14430036119) (lf 14430036119)) (node (lf 136905775456473) (lf 1108015258624950286) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100066162573463) (lf 7895918118056491204636) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685058221) (lf 1157552656710696968) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 7231790284410349322248) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 8781388851895389683734) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 7600842271570151194654) (lf 270353) (lf 270353)) (node (lf 125358554316997) (lf 141304022384654) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108474212521) (lf 675621309442588684) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326247) (lf 108859436351514) (lf 3326247) (lf 3326247))) (node (node (lf 128655344124076) (lf 9372026945722454507560) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695823) (lf 91270270042150) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 1062930883167813646) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3309929) (lf 8781695105466144456742) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1187857) (lf 9372080975723843518480) (lf 9224444002425929318470) (lf 1187857)) (node (lf 135802505322663) (lf 9298086866831360507980) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 127554154299496) (lf 14564368585) (lf 14564368585)) (node (lf 1144052860663447738) (lf 6125057704176870785044) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 7969714099905612644488) (lf 6862972507520915324956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325103) (lf 141298250317836) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1044909887320178696) (lf 1827033) (lf 1827033)) (node (lf 3326217) (lf 82471157121046) (lf 3326217) (lf 3326217))) (node (node (lf 125356406538405) (lf 7379535385880762466334) (lf 125356406538405) (lf 125356406538405)) (node (lf 57729259987013) (lf 88520619098132) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056427) (lf 3355656204) (lf 2056427) (lf 2056427)) (node (lf 3350935) (lf 891802890870865956) (lf 3350935) (lf 3350935))) (node (node (lf 61027123585063) (lf 7896026214343152943150) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436465169) (lf 1125991177113255974) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464106941382832) (lf 108856348983310) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3252619) (lf 1126007667169984562) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 4764803079) (lf 3473791) (lf 129750157590578) (lf 4764803079)) (node (lf 11879702673) (lf 7600977391653600460852) (lf 11879702673) (lf 11879702673)) (node (lf 1753300) (lf 135248588226610) (lf 1753300) (lf 1753300)) (node (lf 69827109511223) (lf 129749620244494) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46731190542357) (lf 7600842268271616311320) (lf 1108013059601760360) (lf 46731190542357)) (node (lf 16711622839) (lf 9372081014206750490710) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 1157562559697469558) (lf 8389369941) (lf 8389369941)) (node (lf 1153060608667254972) (lf 891794095046443028) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 85837127663781805736280076) (lf 9371783744745506291740) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564857) (lf 141303753916428) (lf 1564857) (lf 1564857)) (node (lf 15638241445) (lf 891787497976676360) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 9076843001849941131286) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241161) (lf 8855401012569777553438) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 108862456250394) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 891820483057057804) (lf 139104127393965) (lf 139104127393965)) (node (lf 3457353) (lf 1125990074983989284) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79790579942186610048679940) (lf 7895918111459421437968) (lf 1071964470836281412) (lf 79790579942186610048679940)) (node (lf 64324987412501) (lf 9371900852629469298742) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907527) (lf 1044943976006484038) (lf 65427317907527) (lf 65427317907527)) (node (lf 1117028512710705334) (lf 1107994367903711246) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 17044108140551) (lf 9372026936926361485336) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094124085) (lf 725160912994074632) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 882780298318823432) (lf 8523604059) (lf 8523604059)) (node (lf 2105473) (lf 1071938082960162836) (lf 2105473) (lf 2105473))) (node (node (lf 86440483642843358226989070) (lf 6715371534432717832222) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 42336097181701) (lf 10805133326) (lf 42336097181701) (lf 42336097181701)) (node (lf 66528037642313) (lf 1107960283043627016) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 108856349179930) (lf 3490079) (lf 3490079))) (node (node (lf 8560118009301034123428) (lf 7600878305864728363048) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 90170758610980) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 127551134302220) (lf 132507192058031) (lf 132507192058031)) (node (lf 3424599) (lf 91267250143270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 108859436384326) (lf 42334217805837)) (node (lf 65424767508519) (lf 9150566947541339553850) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 130852689133642) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 135247850012686) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 117659959279767) (lf 9297870667660967264284) (lf 117659959279767) (lf 117659959279767)) (node (lf 16980091053) (lf 88519813791752) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 666607519426314248) (lf 17114587295) (lf 17114587295)) (node (lf 3285391) (lf 7231871356900223533078) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 9371729702649489375262) (lf 1319057) (lf 1319057)) (node (lf 1468216364308684806) (lf 747686058761961492) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 136904835670185) (lf 882786895388639244) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522857) (lf 1126027458379579418) (lf 3522857) (lf 3522857))) (node (node (lf 59926403915789) (lf 7822230229749414133804) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 891803996489564198) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 82465117093902) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309933) (lf 9224434977634488516646) (lf 3309933) (lf 3309933)))) (node (node (node (lf 26939175854089) (lf 8043483061248158040088) (lf 1071984262045827146) (lf 26939175854089)) (node (lf 1107989974287311014) (lf 9372026965513663807564) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 1157562558757945448) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 738671710534139924) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 7600869292068403839004) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 17247387660) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 747672308289945608) (lf 1810649) (lf 1810649)) (node (lf 3326221) (lf 882787995303313430) (lf 3326221) (lf 3326221))) (node (node (lf 10846928735012546469894) (lf 7896044219945569435678) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 57729259986953) (lf 738678859641421846) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 90164919828492) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473729) (lf 1071946878650040356) (lf 3473729) (lf 3473729))) (node (node (lf 16040468655) (lf 9150485876150976970798) (lf 16040468655) (lf 16040468655)) (node (lf 7583965257) (lf 107760797122610) (lf 7583965257) (lf 7583965257)) (node (lf 958515) (lf 130849265893390) (lf 958515) (lf 958515)) (node (lf 3449251) (lf 1071965570347876402) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p32596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac4854b7d96fa19145b651b7865a0ccc12951b586660cb412851b38c0232722ecc61104a2286a2ebc5d90a2e175a519cb1b0d9214342818339066e0cb45d7812912162d3c8ce809312ea217c07f805900d228cc4f081c913f146c662983d9192d46be29885d08de7201c37951078eae441c1b051ad88ae0dca8d5d1ab192d434612290d0a357181460b51a98d9e1b2c2b885a0a34f1b2426d8510a34b12bc09451a385f2052a8d0c55b0cc123ce8d082c5058223ca8d0c8ef059a24728cfd1770ef9463e206918ea2eb45d4090519d864a13ec0a5459b8b3614628cdc4f30d5620643e2515f8d9a457a8ccc15b05a60bd419d51978a420d528cac52502ed464e28f8176a32301b40358882a31f0d241d2518b82d6093a4c5c4cf2316262a580cb0116060cea8c6c34909620f322a6c54d0aae14622fcc6cf0bf1462e25484ab06ad46265ae8b5b0675461e4458069113d46163bd831aa2fb177c2dc498b880e45f42884955931601b403589549317262c03489fca30744dc8c0c47508f6107a8b4d169063545fe0b581c6a2fb0e241f6517b8de21f428bcc18704f945de37587fca2eb13cc399880f0f8d1d864078760a2e7203c3dc47cd8dde1f342795171859a45aa8b7c4f707d945b61a48438a2d7128c2c081e507921d943dac7cf0f6945a63bc88199036206238ac8090e29459e407877085ef0bd417b913e8e5b1fdc39651658a3a0d528b1c31d04a5458629d8518a2bf157c330515d8ade16928adc22305ae05ac5eacaf715ea0cea5e9cbd317aa0cea8acc15d226e142419d51578242092439a87ff0ee545562bb8518a2a705ac8a651518a5e14628a7c51b0a31453616b8250a2970d241d651498ade14628a3c3db06bd22060ac815d1101451635985d2a287092c0d48176a28315cc896513f8a76064a89ec5fb1f3944ee2fd8f9aa27311ec89b447f82ba11fc07d513782ba03ea89ac53b06e505160ac82f902891c0638088090f4d44ce03a9131a24a1e52897c573225144b62998518a23b0b3c88e512b8aea44a62988518a24f01d43a8c751224b1fdc38151238a4a1462890c6af0a62190288fc5730a311b6e38186db0ea2060288ec6c3094e0c6c090877b2237203c39951198d8e178c88bc31b0fde1fc43bf5115886e1082889c81b0f791ede40d87b68fb7201c3ed47538ea61c663f18718a2231b3c36586c9152e16c45495101a2020d7a3ccc7c30f31443e87983b68db31b64001510d8f561d32885c00d0216000c3b5d0f10e591b8e00186e18dc61b82369c6d302f6442c886876aa1cb43941af510da21a2bfa373c6e70ead4436369817b221714c436b51098eae0d8c883c6e70f3544164048700a207115c06f51018f321f0c3aa50f98a5215823d4c7f70f511b4e36586c90aee1b4c33a474b8dce1d2a87bc6cf0d9643da86bc00321ae05a2387c8070e1d042e088810a947716d42d88a3aa1ef07ac2d150ed871615825ddc02b03052d6601181f903091b4e0bd86d30dbf1b5c36f8aff8bfe43b23a0c37706bd1b7e0bd876b0daf1b343648333064a18e431d845904f91b4e2bb86cb090a1b3c2898a110dae302c36f8c130b42168c1dc81d903d60ed45dd8aff0f4a003c60d86d30e8205940ce85fb181e14ac61046df8dbe1dae61085fb183502a6088800d01511b7e6058aff078215e4281850d07a21b3c27d85370a560fac6038c0f07b2177c53a46d78dae08dc2bb86cb0d9219dc2428a110dbe2d6428990fc8daf15dc36586c90cee121450886df16b243e436b474f8bfe326a36bc513083e0ab428684fb03a207341f88175032a440c880845708b243dc13282350ed61b5c3a781830056432a881c263046a1dac40480270e9e060a880c5ff171d43e62428a110dbe2d64289841b21f643e487e50ff8a261b3c366850d0a1214b41d2856aa1fb07340bc50fb839a05d287cc237055a1b34364850d09f606540e883f121f214dc31e825b046a1dac36b874f0306008c0158b3ca1f3180c87bc5790a0614341e88c6b16a62c7c1ef81f9078228025acc5ff16b243b63018c9a96b3319c0bd86cf0a1a13ec19b83330a6e14ac1f58c4d037e43b463c83d90bbe273a36fc6df0bfe319a3d5c8070e811b7e28982ad0d9e1b2c36f83b921ed1b7e28986cf0d960ed43d287ab0da61b7c3a0872f16b243de2d085ff19092d6628986cf0d961434281833906660cb45ac90f7172f143428183d096b3143428183d10d9e1b2c2d181d903d643e45cb8b59002608ec0b450f9821643e42ff8b78a1f304442ff8b1a8df3201c37c50f78b4607ac1288129079a43d621b80b89423284460b476d8fc61db2879c0030f5243c63fb86d8a1df188454a49dd802e05924edc6cf0d9627744ed47ad8f861eb2876cbcf033a31e2875c3d921d30edc873c36321cb433c3d350e3876a0d1c870c7a50f0f201c3c350df8d9a1b2422a8638942317fc64749dd8d9e1b2c2bf85811421276e4ee857b13b543368668c8ea197432c62650dd804e09ac0c150db82ce436600190d78e82201c36850d58026077c1e0811100c9434e1de8346a1a3004c0b450cf90121e4a866c5fb1925432e2fd8c4ea1931b3436589f31412184450550c788ae108a862c8090e9d430e1ec8362a1831b3c36482050ba542fe0158184a17b14e431d50bb87fe085c2a185e2a1730cdc1998187037d) (ReplayFast.packedGroup 6 0xce4196824714460d040b58a3313d2249c2be812b190a02c43078a7886831b243668a810d962a0c30383410d9e147c36685631436306a51ac8010ca928ce364824714460d040b786cb15061b3c53f850d06720cdc0b581bb13d2025c2b5886c93c3147c36786cd0a5e06b42b1464f93c22faa123c6c90d962a0c3668a8105220b2430881610d7e28cc12387710ee61ba437587fb1022195432784e70c021a42519c3410d9a1b2454086cb15061844367851f1436158c0d686030dae326a50dc333064a14bc2958bf11936278613f85a184ca0fea1a0c6c90d962a0c3668a810c0e31e20b7ca1b046e1b2c36785a703b21b243668a81150629fc286850902de183c2d091a90a26146c29089e10c8a14fc53383a321be30d41a08bd093c32c3c5e18c27001e46ca2d0c6cb0d9e07ac2d3416f94361b2c36785a70d921b345408a7f13c205ac0b789cd0b42150428b856318f1286e36586cf0b4e1b243668a81150629fc511861103d6278658d86cb0d9e169c0ec8bcf2352003c28d852118f230cc29f8541138b0d0c8e08164901f1ccc40787208b571bb43f745a78b5614542d3485f866e0cb40f7456b8afa016458945698ad6144c2b444eb95a22b3c1bb8ad687f71b3c36686cb0d921afc28485031496291c52483fb146a0ffc234853f237646e44598155052e13ac4f082130afa17943f686eb0e461e7442f80ef237e0e12275c6c90d9e291c3668a4907f628d429f84eb0d96292c19b832d1466184450d89c5146e15ec63881ef0d9e1b340b7816b0ad546fe19e85d8938b217c36486cd14921b2c5258a330c22286c8dc88b3052e1b3c52383fb146a14fc23483ff09d614342818337065a0f540f7833d02c205ac1c289c50f46085c0d291bd8de21d7a42fc6c9237222cc1fd8a35005a00e48e2885ea37328cc8dd86c90d9a29243658a4b06660cb43088a1b121702bc12947fd837605d21fdc6c90ffa28dc1fd802d0a1a0ce419b80971216217a558c34907950fee27586c90d9a29243678a470d96292c19b833307f614f42a089c515622b640e3857d13c205ac50d861115c12ac636486cf148e1b3452483fb0a822714024885f0ffa28dc485c6c90d9e291c3658a4b0af613ac2818339065a2c4c02d812912151ff6275850d0a060f541a491ba87f713ac36486cf148e1b2c525850d0a060fec2bd8a370ffa46f41ea4a3fa37204823fec6c90d9a292451f86cb1496183c57086c90d9a292451f86cb1496183c3678a4707f615ec51b84eb0a1a140c1ea839f18f10fee27586c90d9a29243678a470d96292c35f8ad918e20e7c8e183fb0fda1bac3fe91bf156228fc30784650ca92ac636486cd149213ac56c91bf18e20e541cf86cf148e470c1fd87ed0dd61d646148c4506ea1094558846108da22cc02589c503460694015801706c2471e1a287918f0e1e428dfc295052e271402588b2956313ac56c8c71073e1b243678a4723860fec3f686eb0ffa1c8c55886cd14921b2c52586bf0a12140c32a86530c2246fc21c8a1b01da02bc45943fb89d61b243678a470d7e143428185e507f60f5451b51c3842e08644e2804910bd46fe05e861709d61b2428484fb18e20e54622845d088229128dec4eb0d921b3c52386cb14960d2451b857b15b20e7c63851b98a12140c2ecc099087113ae36486cd14921b2c5258333065a46f427585230a36176463c51738432100c2f2516d85921a5287fc2cf094e195434a8bdd8ff613c6407880c89d71b3c36591bd0af21b243668a49148e292c35f850306720cb48df89c5052a085c275809909e22f7432a87fb0ffa1ba4375880d0fda17942748695059e46e25eec4eb01321b3c36585710b421b243668a490a12140c2328469147e45b451a44f18d961b243668a490c0e292a275c6c90d9a29248df89c5052a1b2c8de8a4b0d7e142419c833322e628fc5ee91c309d619543088a1b09e243fc8e2885f006e22cc05780fca38b143419c8337012d43fe36786cd15822b5c21b90ff0ac513c636486cf148e085c3668a49052a46f42bc86bf005a06943ac875b0dd61bb43f687250bca13c41ff840301de28d442f8047116513ae35f86cb0d92292c3668a49237a46fc4e2829522e62f7451f86cf148e085c2b885a10af2143428484eb08c211a42f28a45146a1fb41a486eb0a321d641b481a5005a0e928e1c6c90d9e291c10b86cd14920a548de85790d7e143419c83370ffa200437586ed0fda1d6c2f281a5080600b404b885ea2e7183c232849f0caa10ac8b987fa97bb46fc36786cb0ae216841dc85a303b246f436486cd1492292c51f8bdd16da10dc63c8c270c22005c8d9d1c3068d2f763648a3f0d9a29241dc86cb14961b3c2b1852f0a5615ac1ba834917ba18448d94bdd86822f743698c330bfa30e21a0c341002e470e3c7874b02d144368868182a3831d243c6c7c30f1946fe36486cf0d9615c42d18333237e47028d9cbf119361b4c8d951bf8d921b3452486cb237e292a8e0d153143546f636486cd14921b2c3678a470a8227141998571237a168c8a986c90d9a29243658a4b143646fe3088a32a37b1b243678a470d9a292429f8a350a82271429e86cb14961434284850306720ccc19685210a460eb4128804b1436184460d8bcf04762de409480b2a3771b2c3648a4b0d9a292451f860f14651ca63788728a373)) (q (ReplayFast.packedGroup 6 0x129c0a986cd15461afc281860f08ca1a542bc808117ea10b402d833d07aa02c2040c6cf0d92142419c83330132027c04040cf8d921b3c28683370672025c43a86cb154a0b3c25381530a120ccc0908ab9013200e4040c0fd117d01f64f086c90d9e143419b8339012e21d403d86e90f621ccc3658aa5059e129c0a9850309f601f419e83490162016c1fe811f15f60f143698b23092a45b203ec51f0d921b3c28683370672025c43a807b0dd2203439986cb154a0b3c25386cd15461afc2848503074a14b42b1807d00b2016c4f780b102d60f545168579150101f60a98a3e80f71b2c36486cf154a0b3c0a986cd15461434284850306720cdc390807b145a01f445f846d052e03b4075802d0132027c04b8a9910ea00dc01c89d714de02040b0816b13de016421c8211067a0d2405883fd22d50206199832d04b101f62848339066601f407c9157171d01f63fd86c90d9a1b3c55186bf0a1a0ce419b813f153a118403e8875012e091c0788045008e275c2b48295161e2db43298111028101f636486cd0d9e2a8c09f8a9d08c21f1c39e86cb154a129c0a986bf0ef60c3414a828d13ae0fec57880cf01e226ac26284f30286020403e8ab88ef71fec36486cf00f628b43668aa3027e2a7423089cb0ef61b2c55282cf02a61afc18d91b722ae194431083fb019e26ac17782e7142607445324af186720ccc28480fd0d921b343678aa308c21f1c3658aa5094e054c35f804b14de100427984c5233a26aa4e5c6cf0d920ccc1968317042a08444eb89ef02d6093c36486cd0d9e2a8c35f915701e2272c32a413f8d921b3c3bd86cb154a0b3c0a986cd15461afc06880d313560fec14682eb027e0c6a4e5c53d17b104fe36486cf0a1a0ce419b91c90d9e1b24108820d13de072c509407b8ef61cf439086cb0d921b3c55282cf02a61b3455186bf0a1a0ce419b86110522470c45f813f09c611842348a9d14de2e3c06880d313560fec175831b012621d44e586cf0d921424199830f042a01ec4eb8143009626ac068913693971b2436786cd154604fc2348a6f08c22a742718721238622fc148877b0e7a1b2c55282cf02a61afc57880d101a626ac1fd82eb0636050c10a807f13ae012c55c413f8d921b3c3668aa30d962a94308813f1635091e0228047139504fe19c83330d921b3c3668aa30e42470c45f8509048e026407c82910d962a9430886bf0ff619443bd873d059e054c28683370222050454e80d101a626ac1fd82eb027e0c6c03d91c882831f1c39e86cb0d921b3c55284a702a61b3455186bf0a1a0ce419b862107f6033c4d584c509e6050403e91c9812621d2123c6c90d9a1b3c55182910d962a9430886bf0ff6195439091c3117e091c5bc51c58d921b3c058835300b6011c43a4247848e1b2c36486cf154a1b345518611171e1b243678237021e143419c833701e2025c43a805b016202e421b90c0848f14f436486cd0d9e2a8c14886cb154a184416784a7066e0ccc5778af1048e03c40b08ab9038e06844eb51c38522054c236809d01d547060aa84a7013a2fd25becb7d16f146ee392875b8fe21d6a5b8c15516e11c8e3ff87228efb1df418d51b98a3a15828cfd19f063546ce0aa80ef011a45fe39187ff0e0d45b62478aa0a2cf147c2b051578d961b243678aa50d9a2a8c3078611153202bc516477590361dd2860c50d0a060f3264dc7cf0e4d321e5708379186529fe2a18a7e98e310dc8b24bf5859e0482540c61122d9288e148865489d7288c2758c2506fe309a4e5c6cf0d92272c29f8a8093971b3c36489cb14dd2f6619b833322fd2f4639d87c4979f13cc5bac7230ffe1f22376c6ed0e111cee40d873a96e303bc4078120959f0ce48ce80d8949303c406d4a2389d60e0451145818d9e1b2c364858114922a92327cc13190e0ccc192864e950315144eb49cb8a82272a53fc03b15ad29e636586c90d9a2a9c3678aa50a1a14241d68a710a7e00e456b4a678d9a1b2c3648aa70c422a7a524c57f13e128de36586c90d9e2a942868339066e0cb404b81ef10ee27c402e857f1625160636786c90b01288e1bc8c4094371b3c36685690d922a8c45f89d714de151401e8ad68b0315ec2c089ee93d31b3c366850d0a120cdc19981bd074a14bc2b049cd84f618f2493c39f06a522de1a3856ba382059a0b7c6cf0d9a14bc0da8562816302c40b786c90d962a0c3678a7f0a060ce419b832d03de27a42b5886d866e143419c80928de31bc4386456b90da15ac094892686832fd43018bd8848f054c8ab40b182c205bc36686c915021b2c54186cf14fe1434284850306720cdc199832d048e14f429f854114ce27341a0886d0162055c50d816b14460b2451b812b124e29241d581c501fa14ec45b8a33013a2dd42ef8b7094930a44016804b116e11b404e80ef0492459c3904a378d9a1b2454082910d962a0c16486cf14fe15044e6853f14ce05bc04c82490ee21ba43908a37005a012c45b8a4788da03ba51bc53d0a1a142419b83330756071429d8c850bbe323c519c5752181286e05886c90d9e29fc0b786cb150627a42be8c8481631b243668a810d9e29fc123853f14ce15044e6834110da05bc3658a830a060ce419686110c1e288c53c816b13d215ac49380b102550d062868339066e012404b424782de1b343648a810d962a0c3678a7f0a06) (ReplayFast.packedGroup 6 0x21b402748e18d961b2427d8325067205344d7815100f629c41ff802d0d9e1b3435f88bf0ad206ec022887704322384045870b0f9e1fcc48f857922e5247e59886cb0d92217c4f88b4903be2baa470c6cb0d92143427d806b07da2a5a45fc6cb0d9213ec1928339029a26bc5a28b8710eb04bc5d3480d88722a6a3ddc3f304161dea3dcc20b14291dee36586c9152e01ec50a85b30ef51ec65688079160d1dee36586c9152e1b3c50a85d700da2d2a3b9c7cf0e151dc610c840301111cf622e8a9e8e731b34364852b0c711cce1e183d515051bbe14a829713b2012c460463d949618f409f46eb80f61b2c364850d0a120cdc19981c707562764374ca7f14e1155e22b80d8823f1b3c365811f0161119603d86cb0d9215f402c893c885b0e341a9413f8d961b24533813f153d10ae3e78738848f1b3c366852d0ac504fe0628b90817702ec49b891f020a238205dc0bb13120404531411d961e2e9c0888b6c819f445c2f240bb820603fc4d44097871a013a03dc6c90d9e0ce4281832d00f604a449c407b8d961b243678aa50d9a2a8c2868339066e0ccc196832500f602f4067809722b221d445f80bb0162016c55c8039006e29bc4eb8b1b0c2228b408e811f8b4e1604589411d866e0cb45ec816b0aae46a40f740bb8d921b343678aa3066e0c94196833300f602f40679159117e0a5c236850d0672025c43a86cb154a0b3c25380bb0c1e184454c8a2d048e46345378a1b00722ae408e80590132462c4f740bb8a1a140c1e885790d921b343678aa3066e0c94196833300f602f40679159117e0a5c2368339012e21d408786cb154a1afc57090ff1636038c01c80370a7a01645bc8a6f13ae27bc8c68bd90175033e36486cf005a10ac54c80cf117e1b2c55284a7059e091c3668aa308da0a5c08e809d023e28b208ec1530e65033e123807b017a1b2c36486cf154a0b3c25381530d9a2a8c35f850d0a12140c19c833706660cb407c9157015e0264516811d0e6a1ce437586ef0ee62054067869502c215e40f7813e848f01ec05e86cf0d921434284850309f60ce41998325029226ac0808aa1048e22fc07c9157086e2c6c6198c67079a0efc058442b80f602f436586c90d9e2a9416784a70d9a2a8c35f85090a0613ec19c8333064a183c232842d029226ac0808aa1092a198c34888110dd61eec2158099013e1ba2216c6c90d9a1b3c55184650d962a94307807b017a0b3c25381530d7e1434284850306720ccc39e88bf01f2026408e87350e721bac37787bb102a10b434a833d079a02c41e18b1a8e7b11940a98297013e1cce077880f02391ba607c88be848f1b24367832509f601ec05e83390292091c4d54249859e129c3488bdd0ca1091e061841b1539020628f807d8a56146203dc6cb0d921b3c55284a700f61ba403e86bf0d9a2a8c4068081172e01f436786c9066e0cb4058824703de27bc2c0805f1625091e03e807b0dd2203436586c90d9e2a9425386cd15461afc040c579150246d4516407d80fa148c8d486cf0d921b2c55286cd15460b3c03d86e9101a129c35f807d0af21a543078a9901020d24860407d8a1a140c1e880b1048e01f4058833706660cb41928b0116260ef4585407d8d9e1b243658aa50d9a2a8c199832d00fa184451682490132094a123c6cf0d92143419c8337048d092636486cf0d962a9403d86e901621ccc25381530a1a0ce419b8bf5048f016c8e4407d80fa020403d86e9048e0d3436486cf0d9a2a8c58d91c5117e11b436586c90d9e2a94167807b0dd2203425386bf0d2202041a6807d005a054c3668aa3238a22fc14b80ed0e4e1bbc40186010ca1091e058880d0d961b243678aa5059e129c3668aa30d7e2a6430784650d2a092412383c58a4a0d5a124c7b90e66129c0a98bf5078610b2123c6cf0d920cdc199832d064a027c45f804710ea016c58583bd160105062928354827f0f442c080b0810301ec374880d0d961b243678aa5059e129c3668aa30d7e020451686110d22198c36586c90d9e2a9428184fb065a0c9415d8a650cd6125455040818102047e04c91b6810301f40b0807b0dd21dc439986cb0d921b3c55282cf094e054c3668aa30a1a0ce419b8bf5019e28b48e486cf0d9201dc02c808113dd033e3088291049102060b5805080fb01ec37487330d961b243678aa5094e054c3668aa30a1a0ce419b809710ea020454c813f0c2228b40678bf500b227bc0b5807d14de286c057811e80fb1b24367850d066e0ce404b88750d962a94253815300f61ba4399813f0d9a2a8c3088a2d019e2fd402d80b101022a64284807d2295033e36786c901022a6428683370672025c43a87b10e661b2c55284a70a12140c1998099019e03f421c88bf067a0d24058805b07fa05041e4413f8d9e1b2403d86e901022a6428683370672025c43a880d0e661b2c55282cf094e1afc28483330d2a15e409f809901fa22fc04e8a2d019e01f41d683490162016c0a0c581157205ac01b89d6819f1b2436783390666142404c80fd117e0274516850d066e025c43a8a6f1436033c0b5805913dd04fe36486cf0a1a0cdc19c809710ea1b2c55284a702a6140c5fa805b01620f541a48a6f086e047e36486cf0a1a0cdc19c809710ea142419980fd158200e445f40818d921b3c28683370672025c43a880d0f721ccc3658aa5059e))) (q (q (ReplayFast.packedGroup 6 0x2b642b8870c825701ec36486cb0a1a0cdc19c8047012a21dc2018219008a1afc56b85e5023a0e2c3844047814602640b086cb0d921b34553807b005a1bac10b812b0092011c4ec88c10a820a54377815508da46ec077412b8dd601141c68937042e00b405180990d961b243668aa700f61afc19b832510ee055c095854113b2012c0d588c10c962fc414b846d01de46cc5a787270e121f3c3f984eb0bc1192e36486cb0dd61b34553807b025615044ec804b118206ac43b8157008a0e3449b8217005a028c04c86bf0a1a13ec19b83250c9a192c07791b30e4e1f3c3f987090bc21cce2d6820b07e21dea386c52321ed1c2636586c90a1a140c2bc873307aa24f402d8a8282571b24365887702ae1bac49b8217005a028c04c81610d9a2a9c03d86bf025616b42f187ef0fea1fc43c287250ebe1bbc4ec804b11820a5c52346ef852a0692095c0450dd60e545a280a30d961b2419c84fb064a04ac0d5804d01e205345c38875135d04ae63a8b450d961b2419b832502562fa2375c02d008a0d6436586c90d9a2a9c03d86bf066e0c9453883ff0a7e11a41c187a10f9e1fcc08e8b4510da21dc02882190356178c5f484eb8b5a04ae0fc87b8823b1b3c366811c81471b2c36483390a1a0cdc05188be823b14b48b340a3808a1b2c36486cd154e01ec19c85090a060cb4275812b127a04741c6839508721bac54d8c7916f22c6c051854100b228bc4ec816b13e1047636586c9065a140c19c84eb025624f403d80770d9a2a9c53880510a7e06ec08e46eb8d961b243668aa70dd6203461386450dd230d2375cb7d0dd314dc86f44eb8d921b2c19c83330a1203f44608161008a01ec281832d02561c2449e809f013a2a6c51784390a4a13ac02c805b13e22a0c0b5834913b2091c37444eb867a1b2c36486cd154e01ec199832515721bbc01b8a7113b20d248ad811e808b1e8c3868337064a1b24365850d0672011404a887709f60fcc3bd8a9709d61bac28e86cf0396074c0a585a3135e01ac48f47a38d921b2c28683370672011404a88770e1a1bac3d1852f14651e8e27586c90d96143419b8339008a025443b86eb0a3a1b3c36683330f7606f429485628e1b1b24365850d066e0ce4022809510ee1b3c28484fb0e1a0eac4f087bb0a5215d41f685d08e1b1b24365850d066e0ce4022809510ee1b34553807b14e214fc3868b4515ae1cf603c8b0e8e1b13ac29286c90d96143419b8339008a025443b86cf0d9a278439e44eb8d921b2c28683370672011404a88770d9e1b3428483a50e1a29c427589e10a3e1cf687c87ba8e1b142428683a50d9e1b3436586c90a061bac2b489e90e17146c1ea8a3715051c265778ac100f22c9a377c46d080608640ab853f007202341c2870d0f0a1e8a08dc0c122f2292a022c6cb0d921b34553807b005a011429f854114e2276410b804b0092230443b8155052e11b420186ef011a46cc385870d0e121f3c3c287f10f021f4439280ed0d961b2427d8325067202f40a689af01321afc281832d15d604ac09d813d127a0c6c08d84f28ddf1b24365807b0d9a2a9c022853f14e215044ec804910ee012c460850d0a1214f41d18217005a0ce4281832d0dde06ac3dd85ad08ca0264095893d00b202744f8816b145d119603d84030d961b243668aa7118211b414b81550d7e03bc39387cf0fe61784399893d08ca016c4f88a8302d60d2451780b71536184c5bc47338672140c19681288ddf01ec36486cb0d9a2a9c022853f14e215044ec804910ee012c460850d0a1214f41d186ef0e661cf48da80b68e7b1b2c36483390a060cb41a48a8300b604a449e47338d961b24199832d16f209645ae8a2f047a2d8a377c6cb0d920ce42818333065a02640958259127a027451740458d961b243668aa7008a1bbc02282170e7a0e7c49b86c90d9621b443b8157005a26ac3e7870b0116023439987f50f0a1d7c3f787f110021c9c3668aa70d7e275c4ec804b0376230423680ef0caa026449c473380f61b2c36486bf0a1a140c2f185e5139615e43998c2493af065436786cd0d961b242868503066e0cb40d181a502f605843dd85290ac6146c1ea81ef150601744f849ab8d921b2c4368877008a1cf449b8217005a1b34553807b0d7e1d743f985e30b5a1eec0bd81b513b20a540d149378d961b2403d83390a1a0cdc49b473d808a085c03d86cb0d921afc19c850d066e2d1462089cb0e7a178c49bc403117f024c43b473d808a31e410b802d0d961b243668aa706660cb43f787f50fe21e143af873d1182012c4ec8295034a058445f80f111c32db412c8245145d1cf63928801155e310436586c90d9a2a9c35f850909f60a5c236865301da185c22080bd0e79085e03d86cb0d92085c10c89d9009221da022c02d0d961b243668aa700f61afc53883ff08d2238449b88c101e226ac63c8b4518822db440683850f421f3c3f989cb0bc642ec10c89d9008a21da4e5c6cb0d92143427d85ad07c20fcc54b480d8d961b242848503067a10a440649ab91c21b243658937118203c43668aa714e211a403d83ff0d9e1afc199832d0ad206d40dd804504b221dc517821905221eec2d685290bc615843f7851d0fe224e451a47bb8a1a13ec19b83250f7524e636586c90d9a2a9c284850306660cb412c8439145e184c54d493781c224da470c8e1126f) (ReplayFast.packedGroup 6 0x2a2c5468a8f0b6219a450281d114a50ffe53e8a7b0afa279a1b3c36706a50ea605886cf0d9629d42d789e50afa29da1d3c53307d90a564fe8a6d0b6229a2146c95510c9091e097802100ea000c87887028487054c04f829301dd089601c821100b246ca10bc225012507862dc83b30f5a1f920eec4d10d7903d607a80b6837b0e9c28383a8827f10141f6413d881a12ac288413b8d8e178a095c41501250476167869282371474493404981a60a7402440fb88e21354203851081a313cc5e88142815b055c02d84a5024102ae0a982cb00b20482051c23d048a3a1a050c0030ed6041a025c29708da13cc5ba80ea809311d407c4047a20e060a022c35106aa14841e8403b8d961b243668aa700f60cdc1998045008e00ec024804b168a14fc2a08a7113b20e340e3404b8d9e1b34296838b2371012601d80450d961b243668aa70672143419b86e9088a012443b8095005a0e54051404980762bac36586c906721434281832d025224f402d83cd150500ee19c84fb064a052c0238045007601241ca838b06661b24365850d066e140c02581bd0e16091a025c6cb0d9226bc01d80450a1a0cdc19c8049072a025443b806b152e0d9454f84c50d9a2a9c23080470716012c1998509014203ec06f8069142a026403d840302ae1afc281832d030e09441238a2f0a36107c056885f127a27c4163805922ea0f2c2528a8281431b2c36488c1008a0ce427d83250142115c10b40a18d921b2c28683370672011401d8049072a025443b84fb06660c940a689af00d201ac50a8a9706ca2a7c39c80c3027e2b145258037050a061c4ec404b8d961b2419c85090a060ccc196825901fa24e421c8a2f11822de40508a9a809300ec02380450d961b243668aa700f60ce427d833706660c94055854113b2071c024804b10ee2304068814d135e01a40358a15152e42e41b2863c81a3011c19b8333038e011436486cb009221dc025833909f60c9414a90b90ef60d9456740ab808e31e45e186cb0d920ccc1968251181e08f4517403b808e01141ac86cb0d921b34553807b14e20ffc29f846900760e0c3cf87f10e4a028c55780d1013202ac460829701dd02ae36486cb023628bc023807b0d9a2a9c538853f0076028c0688aaf15ae0ffc234804506b20e0c3ce87ff0f921afc19c84fb064a03c405780ab029a2e1c54d893d135e04f425084f2823700ec03d86cb0d921b345538a710a7e028c56b804701a202645578c7917860ffc234804506b20e0c3cf87f10e4a1e843e787810d7e0ce428684fb066e0c94148824301de2304078814d170e26bc09d80930636086443b40d198f22f0c36586c906660cb447040a380f61b2c3648a7107fe1b345538469008a0d6429f83830f421f3c40180470d9e1afc199832d0a5a158428e80a304b224e45118a2e81471b3436780450a5a158428d86cb0d920dc42b4807b14e20ffc553846906b214fc1c1879f0fe21c943d087cf0fe61e0419c850909f60ccc1928099014605344d7815108aa034457080fb15ca230432480ee81a31b2c36484fb064a0ce40a689af02a2011c3668aa700f61afc19981b510be0a144f88a4b04260a3417585e5063607840ee8af68147028c022403b8d961b245388047008a0ce42868509066e0ccc016809510ee00e401d88c113b203ec0e380a38a5a115c1b84047808a1b2c36486cd154e01ec19c850d066e011c04a88770256028c538811d0a7e1192051c0a301c2046c09580450d961b243668aa70d9e0dd406884eb0a5a147c1c58563032a192c5a78b351672007400580430dee1ddc3c78343068a0ee43098a2f02d6115c39c85810b4e193a325c6cf09d6147c36680450a5a158c1c583750146038436586c90256143419b8339008e025443b816100f200640ca86cb0d921b345538333064a2c0c58d800b00861bdc3bb878f06860d141dc8613023e456c51744eb81a21b2c364812b0a1a0cdc19c8047012a21dc3668aa700f60ccc0e289d90a82119639e8b4481a30ce402284fb064a03441b2814b13c21b2c364811b0256143419b8339008e025443b86cd154e01ec4d780df04f6111403c8069142a061c4ec8541161d03464f080450a76028c08d86c90d96143419b8339008e025443b86cd154e2a5c1b980d108b626bc0358445969e2d143228b5281471b2c364811b0256143419b8339008e025443b804509f60c944608039006e29c44ec80a3159e0d943bd8187052b052c06b421782960362051c6c90d96143419b8339008e025443b81570146026408d80bd0d9a2a9c236829701d61c9c3e787f3025600dc4ec807b0806086435f84fb06660c940e2853d0e66178a08dc12b0d921b2c28683370672011c04a887702ae028c04c804506b2142427d8333064a03ec0a688c1135e00e401b8a7113b2085c1b28a970ef601ac08d8b28842f1b2c36486cd154e11b414b8333064a2a7c06184c5171e03ac38f881b0f7a111430b864514ce2e1c52589e1050904ae02380450d961b243668aa706721424199821701f6230423682970255085e10b845715c21ce42fd8ae4842f2b8436586c90d9a2a9c03d833706662b5c2a0864513b22b940e2845b139904ae03d86c90d96143419b8339008e025443b84030432055c05180990d9a2a9c07080ef23661c9c3e787f3025614f429f854114f229c44ec84650bbe)) (q (ReplayFast.packedGroup 6 0xab424286bf0e57151438483630f2620243d386df0bfe0edc63346df876e302a35fcb8b175600a45a587e1025e0d8c086879310121caa332c11f0c4b308c2ff8c9c823f181408f454580520094594411f8bfa306a03dc63d0dbe218405886cb0d92143428484fb07d60d043128709023e15dc28c86750cee1d3c03d843b08ba106c2a280d3090a0ce419691a5016a19945a08b0b16d20094006871e8ccb0ce42868337076e024c3d388090f260d8c1ad801f004a0dd40278abc8a8b02c40e8819280f7107c429881b0c3e1b3c366854500f6061c33286bf0c3a1cf2312c8612199187e31286cd0d92187a03dc6cd0d9201ec54a853f14d921b601290e88e131f841ec8b408dbb1b7400146df82f602c436f43fb87f6325c36786cd0a1a13ec1f58c6f147646c4384486ba38e0d7a2f1c0170689160e34085828b731b2c36486768b0316042f186cb0d9216e2432c0b10a3121862ba850d0d9202c436785d109f60fb236bc0b10dad216660385ff1899215e893818490ab005c45b48538a1a14241a683a28eaf1d5c1db87770f5d21264cc806910e5189636686c90c4a43bc1fd46258c3a189451e47099092193a2a2c6cf0e12214c2a2854114d1214e36786cd1522150c535484f833e060a424c61d1479206e3018c0e901b005c1a3479f8f3e31fa30fc61f15111c2636786cd0e111f8640687e1189120361ef83e118791fbe3408c4c8fc30f6c630474f8e9e30823dec6cf0d9601ec3338a928f731ee43ca42958d9e1b2414a47bb8056440485f47b98fee1f823d1c48f076d1c2e3858c528f3f1814607477b830a1b8600186e10ea91dae00781648c9f00ac327475f822202822d0c325066609fc6248c53189e2f842d08c068e7b16c454846658d9e1b243328a028c3f28e430f8a868e6715042a189fe8e4f038c44b45a18d46168238fc3630e1b000c3c988090da91c2e3028c068e13273c4e8853f13911c0e220826714711bae31e8c9e8d7f1b3c3668a09140e14fc4fe4665951216c4542464fa2120612325c43b06c518f630086051841178e337866b007516e62c08a8f0cd22a322c0c6cb0d92294c52b866714a911a63328a6088cb16bc42a806b12b9111612d8184874f2eac2478c96823f327c2fd8c9c8163143427d80b1074e0fc2058c0b10da61b2428b86cb0cee073422285130d9e168c0e88503065a0ce409483370a1a024c2eb811f161631845f28c5b0a5e14ec62b8c3d0bbe0f8449589ed00b221c208fc6c90a2e1b2c058867703a21b3c2eb86d3039a111428685030a26168c1e88339233a0cdc04984650b0211a45898b17023e276c1ef85a78b6221c2234c33706721434049919d0d92145c36580b10cee074428185130d9e07342d183d10da6111423285810bae1424234817507820efc5f58c290a5e14ec0d583ab06a51606427886900de20ea234c5130a2e1b3c36585a306660cb4128846919022f1c6098c8507be08f442c44658d92145c36580b10cee074436785d70da60734222850d0a06144c2d183d1067246742d38b13162e11941ef858113b5169e36485170d9602c433b81d10d9e175c36981cd088a143428185130b460f4419c919d065a04a403c85a702ea16e41ef846100d2280402d88f88b732fb40d58adc8b4f1b3c36485d70a26145c36585a306660cb41288469190232141ef90c90b0301a4230446987822844232c3df0751111628685030a26145c36786cb0b460f4427d8aeb16822cd45a485350a760f041f88b4b167a0f641d440b18672467419b850d0126145c28986cf0d961b2428184fb092a1114298853307da175c0e581d10b460f441ff84690b02140c1968339025211940588563091e2124435805f106111a622286cf0d92143427d853307da175c0e585130a2e1b2c2d183ff0a060f440e88531092a0ce48ce84690b0331bc3008c6a88d3140c1968339025211940588563091e11a44f5892900be29ca2b1cc5319160f6c1e08a73124604044c740b1976a2e845d483db078202c4539866f149d11a61ed806b188a0f044c844659646180458f43ff8a1a140c1e884fb092a1b3c3658aeb16822cb45ab8b49091e0f041ff44458a0613ec24a8339233a0cb409483370a1a024c364832507e211145d28c6f1682318423281d1041602ec29c86a318d5119636786c908ca11a45f281f910aa21442d7885688d31b2429d8539187a31ac1f086a310e5119636786c908ca01ac036895d0b5e257a222c50309f6125419c919d066e14340498325088a11a41ef83db1756325c624848f0a76082c275884100de214a275c06b00da256a234c6c9066e0c945a58b2d16ae0f642478b3d0a7614dc1058b530d4601ec2d98a0e888b13ec28683f10a06125419c919d065a04a419b80930d961b242228bab162e2d2c64b848f151a24a4547886f132a19a402c806914a627ac0e48a04888b140c27d8495067246741968129066e1434049844516ae2ed423481cb039a1184232886101fe20ba234cb230a2e144c36786cb0a1a140c2d183d119160f041d4446588c201a447c81011409118636786c91332265c2d88956888b145c36686c906660cb4222848f08c2108421b8baf08ca00ec54a86810c222ea4515870d04b11196365866f0cce444452a81d1141511862478af30d96143428183cd173a0efc058866714ed111636786cb0d92) (q (ReplayFast.packedGroup 6 0x107c1a884930fa51bae1ed86ea850f0ee41a84283850e0c7c14146eb8dd60d7a3f1c10500e91f8621287dd8ee20d1a21ac43508411bd61ba86f48fab121421d84228fa711c422e47d1837e01323e7c491092614423e5c67b07520c741a047c98ee20d0a3e3c01b000e1b723e2c5df0a8d1f0e135802703091efe1c683548f7b0a5c06a47b3870e0dba3d8c52d07160dba389c19b0e251e8620283528f0b14b43c2470980121c223cfc6bd06351e7624283b68f2700ac1b0478587160dc22b0c5650ac20aa43c1c473066d1e0600c8d008eff147428c477981e2014a3bbd0e107651dc63c380028ecf0dfc1b04763835605c23acc02507b6439c1d9473f80321b8a39ec29b05011ce629281788e63120405b472f849a05e2395c7fb09e21a42100c5350402069c0c7406380f2018a38ec4090e391bd637a836e8e3b08ac2fc471b83421c4e00481648e23096c0c9470b8f520eda384c01b0dc51bfe16f83a88dfb07c42ee85d48df7006403c80050db2187c03146f78f9a208237ac3d707651bae1d9837507720d4a372c545219e0d8236bc0250dad1b7e1e083b28daf0f6c1b146d58bc21b4e2d585f08b6b054c8ba422588020892232c5b508c9092636182488097055402546d18d8643fa367d191230d1b360a9911c8487119c121411d8d860472365c6c515011ab636691a08cab1b1432a46538d8a194a090c15302411aae36086aa8d531b0435646a78d821a9a0abc6c10d51021e0ab80868ca31b14328468f8d861a3a046c157011902260ab80888bcb1b1c2f240ef82aa03ba075c15501d503a60aa80e881db055407646918d861a4234ac6c30d291a4e36186928bc31b1c2f046c98f0a1d9a35fc7cf0f411af63e7873e8ac71ddc2b146bb8eee1cc235cc7770e391a7e3bb87128d3b1ddc37f469b8eee1bda34cc7c30e3519963e186fc8cc31fc43d9465f8fe21d8a32ec7ff0f7d196e3ff879c8cb31f8c397463d8fc61c42312c7f70fb9187e3fb86fa8bef20243ea45f590121bd22f9c8070fa513ce3e884f28be31f2c27945b98f9213ca2d3c7c709e516863e284f286371e0418d45818efe0c6a001c6d10005158e37280028a8b1b54001408b82ae022a0a1c151028504fe267813e83bb1b240ee421782be085a095c15f025514360ab87708a131b1c8b9450388ee463a27dc15923451186206918c87ff0a848a9409182be0242049c15f0125049e0ad8126824b056c092412982b604a20a6c15902990fee36785f687eb1b3c2fa43ef8d9e17ca1e5c6cf0be103f60ae80fc81ef057407b40f982ba03e21d4c6cb0d3d0e9e366866086831b2435e43398d9a197a19bc6cd0cb90cce366865a865b1b3432c414782b2051a0a5c15902950c9636486ba852b1b2435c41d58d961a720b7c6cb0d350526365869880930574024411f8ffe1d6206ac31b09e645ec3c140b18ef20c6a04ac31b0f0a1e0a03dc3f509f20fba01dc0b10672143427d8333065a0c94430807b00761ce422c80950aee146428f814907d6094406a8b83180e31345d08bbd167a04bc11e87e112c9035604a86c9007615dc365867500f60354430873908b2121421d872a81ab143443084fb012a15dc1f580b100f6146428d85030a3a0f2c19683330a3e094460b8c6116962f2c6408c2b191e08f43f08664812b1c2c03d88610a1a13ec1f5809513c203542b8811f0e12189428184fb065a0c9424a82bb0b01047e196833304a2143427d83eb0d96325c60b8b4b17963204647823d0fc21a0451440d5812a01ec4f0850d10c213ec1f580b10a32146c28e80d50e12047c35f40d58a0614341e5832d066609443658c97182e31845e58c811856323c11e83bd0d02288204ac6d70077432c01d857700f61b24365867510c2121436986cf0d9a0d0406a90cd0e1207544048793012a10ec1ad836306ea007c0128569036a2af204ac8610d9215dc365870909f60c9419c814b065a01ec05885190a3e0ccc128850d07d6147428d86770d9e14242818337083e036421c80f110be02541d281d102de0a542308c872192212403485a683ab1e9c57f86de82df140c28683cb16822d2459c83bd07510356286886109f60fac2848333064a117414085a10e12187c3a7403b80f6218436483390a1a13ec19b83fb07e6035459e8c4918a6313c351803b0ac605bc04a87e10f6221ca06ac4fb0a1a21841f983390a060cb41d385710b7218f437580d503aa073c24a83ff02520f443f085810a891bae28184fb092a108a31ec3fb01620e9c0e981928b730ccc19282810b710e9e03d83fb13c213ec286886107e60e9c38488650a36147431e86bf865a0ccc12885030a1a0f2c19b8325184631bc5e98c39193a322c11e8665877a287a1d3c4fb0a1a21841f98b4b0fc2218403d89e11796318460b850309f60ccc1968251191e08f424a83a7144916e627d850d10c20fcc284845d0b421c2430f86ea8b4313ec28683f319262d2c3f0861e87f721841fd85a08ac7146c3f78c448a8b31bc5da856316450fee430863d064a0ccc13f83fa808f00ac02343fb97f2308c64f826507f501ee42c886101621b34364850d09f601ec31c843b08b216e42bb857107d619942a2870906c61e4c40487a70f3e18943028c130dbe177c3de466590c216e42bb91aa8b7301ec36686c9016218e422c843b10c21b2c33285b90cea) (ReplayFast.packedGroup 6 0x2d2e25583d096930e341b84a9780162a5a5a2c01907be443a522c7af076d290621791648e8f18f43a348ed8a561dfa44ec52d071614742b2476b83be1daa04fc15b02ba227404f88ec93431abc8d7499f8a6a08142ea48bb82b20574520899f018222ea45ec15902ba29144d080c11179222e0ac815d111603144c94b418a1e14143bf85190a360f5259ec375009d2ce622a841e8aaf05640ae8556966b098c5ef49bd8e461df2407c30b061a203c0904943859e1a42454c15f02ba065401b8055156d15ae04f809d0ad5225e0ac815d1286030444b485b82be05744de88a9006e216a598c26315f92cb614e819096530a8414c819096170e0432283451616152241fc39506dd085e0268053082a085a414c83f018220a2593cbe304d62e12591c51b12712c7e01283db0e3d11c6029804d08e2105419d474187c21d0258dc219080604ea58bc29708da03b48bf808a962701a4177814289bf0a6c10e81870389053626f814c85f3051417c814b08a6134c2114b0f88ee11bc1b84b0b8f1a1f5a07dc36501f60d4c25881408baf0dcc2ea85d70ae6291a583c5390a310cb6239832c960709d40c9469f8d3e1e3a502c1ab0a3e14bc43881770e9e064417e829900750f4e09582a3053a0f4c0bb412b809a04ac5024b01875a0dc2578caf115ff2bfc1ef83e11ff12bfe80583db1ffd2bee18384df02952bde57b818e8e3b14d438e4af78a2605d2579c20304ad2bc67108e1907b2386a577c1ad0a3e05d40e588708b4b07ac29185a495d7147c572c52b22a92b86268867305292b7623e847902812b6626d830105292b5e2e88ad18bb608842fc40fb81f613540a0846f067504f6266813c959f177c2c24ac5877e0d0a2d4c1eb0a4616a2560c179054205d255ec1b902e92ae60dc8176955f0e041a146bb8d761eba553c07900812a960d582d6954711f41d34aa19ff60de47f64a9f89620cea16bc17505ae05da538c5230ae207a4194831d03ae05e40ba820b05b606b45384a9d8e9e06ac1e9c51303210f3e1e98501079d2a6e31d864108e60e9a54cc69b0f1d2a5e1bc8342952b0a9c06b4a9381c6010a548ca790a912a3e26784d508452a3620f89cf08452a2e0fe822b031d2a260da818e950f15d429a85da827b11c409e4a8587be0eda541c29f074d1c061db870100e92a062ba82050a6a2a0453682ff02952a0626e84df0bb529fe2148344947f057c0ae8a3e94fb2e640888b5e947f06ac02648b98a6e28fa446c15f02b2057445c882900d6223225bc5a30b4a0b6c25b816e94f710242e2822107f529e63cc87d694e714ec1b74a718b52168c537c40f07f529b61028535032529ae290843706ae0d5420f8421073a133409e43cb88260f2a534c4d9028d299e06683630d731ae43cd4a658a621abc31c471d8ba6176c38e818e8c434314867802b0f2618840c14a6384c6279a316c29f0fde0e9c316892694af18bc3f742138afa084a52ac459083d293e154915e94971d840f1429185221844328421384261782523c4d7060218d414a448189020aac07e46e7803a067c2a486e7030516f62c485bd07e928fe22d8372901f203c07544fb89b213ea4dbc481074d238e44989b7013e238a51ec4ab0962108251dc5e70b49249e2b7914e807700ec493439180760e42403c03b100d1f3e01d87ce827b00ec09e40fb807603ea4c5c03b1315144601d9198867700ec288425780760cea12ac257064e095251bc02506bd28d651189a69467040448e456b8ad60d12517c4cb05e6466a516c2f30d5128ae26582f301a921f646b80c110f9253e492899101fe29424a5c8c5129e040c4a54a29888209ac0234a25927e270406188949447298407f893494431f6c3d246e980261ba250fc0170685286e8bb85b8942b25fc4b580c5110d2626333898894271a3406a4a1187b60094507d0e50765282e30c86aa9413185c3554a058356014a501c19d03011d3e0d581748dd309140b3403b8e9e1ba401d46e78dce1f623a7c74f0bf6180c60d4a018ada14624ffc5710a3127f62b8864c93cb27942f049f1825e01d24f7c19513b927b6140819093d7067443949e983f2008c0c045a789e2169a4b8c8af018625c24f3c6e1030527962d5881e93c306ac0c749c5802e0ddc4e249db803e272a3c8c37706861a963c8835e8c9b148c28c41538432100c16784a702a620543f986930d2a17842f2864d0d4a0c6a4ecc12702520b6405b49d7896a27461698128939f12a424a49cd88ee11bc1b549cb8e1a0d7a388c1f10e2127261ec83b2935f1a743d749ab88ea03f24ccc4f12309263e1de8347076a259621284850841257e30f86d892bb10ec49ec425083d24e62948518926f109420e492b80422022084c6dd0cb20422493c2d704360cea491c53306dd247e33e8677095a1fc2470c57304124512460c6450a9122fe20785f8916f0f041de8d8c90ef0f041de8d84844f089c1fa48718a5e21c243ace1706f232f2375c0250dd521ce013818290e306b40c74865a2d21aa2430c7a90769217e15081c490b3104410b48538a3e06ec1ca85649093144c1b7481b873e45921c8c457235a0dc4203837108460e443e748098db21f243d486f4900f108420f84470f9d1ffe1f387b283bb19ec33b830103b91fee33e867505aa0ea23fbc497068d1fc616d83a88fdf0a7c19b47d38842))))) (q (q (q (ReplayFast.packedGroup 6 0x1724499893589fa0c8c33d82949267056430b862b134a181c12446f789fa0c8c37b4901865614141d446f784da0c922dec50f066a170c1fa44c7844e03fc344815f02b22104042814f02b60cac2878505066a2404108820d0432252c4ad89a30b7a0fd43fc85ad0b8a170c4c68995017619f420084c703aa1aa45c886f69203089c07f868902be056442082c3111e142c0a7877d06361c8c3b987c1131a240452789a49203089c07f8159111e057c420814f0d120b0c3be872306361dcc3e0898d0ff2268c04a8817065614141d48227058603fc042815902b62e444d3811d0d2218442be896907fe252a3fcc50f066a15742fc47c180721004347c0ef0d170444046468982b21b1c36289a317162692113c15b0656141411383a9126919fe01b8215137a03ba234c02d0755089e0ac815b11b20b9c0af8831111e143c33f82c508d224cc14b846d0d1219e4345853d0d1e0844106821911e223ec49885c3044d1a3e23682970d86053c04a88050c0e1952345c67f052e11b434486790d86056c0af883109fa053c2878335064617e4498821908060254402868b0ca6446430b85ad06811a2e40b815b066a143c2fc8931010a0564282853f12421a2c34786930c1e128c4968ab1129d1a2e0ad83350a1e17e4498853f1242205c0ac80850af6253c34586070d211a2e0ad850f0a0a127c558892c8d131b0c0ad815f1062056446c808509fa053c28783350646322434482950176132c345853d0bf224c410c85df10c91a2e0ac815b11b2132c361815f1062053c3e089310432100c04a80d5100a1a2c32a47c182b2056c46c84cb0d86057c418814f0a1e0cd41fa85ad0d522074410882322ee025432a820d0d1623ec3e685c507ee24a2344c6c302b6057c418808502b2053c28786170d1214f432987f9100a206404a8211041a086447888fb1262089c2e185ad02ae02ea344c617010a3224361815b02be20c40a7850f066a17e463e8931043215042be809511d223c4402829107fe2402234c67f111e142c19884690cf20e9c042815b02be20c43428ae7007200dc490855f11d11a160af815d0cba157c026465d82be0574027448980aa00dc57344698cfe13f4191846906820a542b9867a88d319fc0ac815b11b2223c042815d0c5618a448480dd01822e4c136c5770cf5021627e815902b60cac282832302ba198c0ea8469052a09b4315862901ba0214342888f091203fc511892f0cba2422244c15902ba0374282832b0cc607544d3896f133a0314244468582b2057406e85050656198c0ea898114c2296c518865d818e12265c486811719021633184fd06460a5430b83250a0a0cac0ea8159029e0574244848d05620c4447a86c3010a04043438a1512fe118c221c5b90cba110a042c6c302b2057406e815f029e056c466882d120a2454060828b05d6118c2218b890f82444c34487290162168404280ec856305640ad868484db11a4282832b0cc607540ac815b04da0ac4342c105020619ac46f42b18cc613f419182950c2e0c940af815b14660ac43428687020220b420183f7123217044884685862211b414b85050656198c0ea88f50d861234244815f029e056c287833514361f3429e88030bf2194434280d510f604044168219123121ee0af8159106e08644c142b18a0a0cac33181d511ea0c4427e8323064a16b414a861710f60ac2519c15902b62614080891a91eb05640ad8a3290f7057c0ad868702020bbc41688f70806170c48c468782be056441b840307ee260c2e0897a862305640ad815d10f6040444342b1861e0c34188848d091205640a7815b0a1e0cd42368a1b0f9a14f440187f30bf2194434085e11306040448c426d8cc613f41918469064a16b414a86170a0a0cac0ea815f02b2053c287833502ba09b42fc8801056226044318a61116a297c52e86c3059e0a5c236821908061a1c3788729012a04d409887758a1a044407542b182be05640a782b10566223c07f89a5134e21043ba89a29003057c0a7815b02ba245c49a8933106221fc49882b105661dd6361829708da086420180950d0f20143fa86510d021782136c66309fa0c8c23482950c2e0c94282832b03aa05640ad853d171e0ad415882b30d0e09b4262c93301fe2692136c88f0c2e057c0a7815b0d8a0a5c23686530ff2200440287750b5602545cb8a1b173203fc26484c5026620c4494892f04da08342e7863511e92e662d6815f02b2210458d820d1346170c4ad4b978b5a057c0ac8b9701fe210458d83f7134617044ca4b978b5a057c0ad883116360fdc49885c112511a1e282832b0cc607540ac815b172224d4341868719052e4607f84a7134d223e0ac815b02ba223c07f887e94371b1414b846d1436194a5c7c5ad02be05640a7815b02ba26044318a61122e22d452f86c3094e0a5c23686531002200c2d58b1b14ba170452984c907ee1f325c5c50f066a156c2fc446982b2056c23480ba970f022c376858088d31414195866303aa2e145c184688f3f0304145879f02852e160ac815b0cde19a451a4b8382b2056c3338a339466261a5bec4fd0a1e0fc25bcc32b066a07ba5bacb5700561e6c1af4b6d8c0617fc7d74b0196a62c025b4c47b01f92d8e007801707912d762578128854b0a941d34b578056158a380c3df03f21c025a9c371080e0dca5a7c56f0cf9) (ReplayFast.packedGroup 6 0x2fc0ad811f0622142c198846708c611ac4be897f12ee18a405d8489074e07ec43d815913060a3c0af88370a7a157c4a08037011a1dcc3f9813b0b5a16bc5be897a891305640af883702b62334287850500b62ac44bc41fb8a1e0cd40fd428f82b2057c41b850f066a100c200898312ee07ee2ac85f882ff047c0ac815b017e233424e815f106e0c440a7850f066a1f3427988150eba1bc4394817f130617e45c58559128225dc10a82930f8105fe08f815902b602fc466849d02be20dc18880850a160cc4195850f0a0a177410c817f07520e9c19b88f50a7a14ac08e857b0afa25e44a581fb12fa0f544b1828f0f822ac44bb43d58656143c282833503de0f5428f816b069215920fdc15902be20dc19583350c2a258c0f7816102d6250401b8293034905fe0ac815b119a0cac282894301a30ea44c340bf865614141d481fb02be056c08f8101105a034448c84030432056405f80bb0d8205fc2608311010a053c47a86790936322464a85df18fa1224519829708da03543e6868d10061952244c15f02b620b43428ae7007200dc486855f11cd07ee0af815b023e040441680d11232100c10c8159017e02ec360817f09820c44042850b0662053c19585050b5a1aa440f88210b5604ec29e80dd03aa23d424d87cd08da0e9c51940dd8ae619f2068c15902b602fc05d86c102fe057c08f8101105a130418880850a1e0cd40ae83f50bf216b429e89010d5223d433c881d1042208c24d8c8922ee03445198b8b0ab2122447340d182be056c416814f052e11b432a87cd0d1a0fdc04a8911041a171447b40bf82fe057c0ad811f020220b426080850a160cc40a7850f066a02fc48c83f50b7a170448088f71222131c47a820d00d20fdc5a38b550d861abc5a88337169a28cc3238649142502fe0bf815b023e040418880850a160cc40ac815d01a2089c05f8a330c5618a448280dd01822e4c3578336817f16b40af815b020220b447b80690806086436384c10622053c23684c70f9a168427987690fe61cec37881fb02762c4c0458541018202fc43980310dc1089e27e8323044d03460bf811f09fa0c8c0688227864a0cac28283a904d903460af815b020220b420186c709820c440a785ad0b9e244403584c7044e28cc3158629120a2454060846301a1089e2368226898f056c195850509360ea448e422782be056c416840304321b1c285814f0a1e1f342d084f30fe61edc378813b07ca022c29e853f06b200b41d5890c82ff057c0ad811f020220b4188808502b20c3c179813502620bbc17580bb11ee24142de862b123228cc2018b17005e00dc01886e311ce1d54480818702fe1bdc5fb85c90d5e24d208fc15902b6089c4c0877d14ba047c17982ef017616f44fd411f82b6089c48b81591302143c19a877d14ba0fd44808a23059e129c2d6815d116a047c52f846d052e131c0af8863010a053c50d80bb09961aa441088230f9a02541fb820d14a617144fd4a1b8a1e0cd41fa815f10c605644c0814f0b7a17044fd8a53041a13241fb80d4942b132c516472b8e5619523bec15d044e22d408f8a5f098e056c48b815f10c605644c0814f065614140258a1a8eeb1dd4201821901aa0c6c08a81190ee6326c286812f01d51dd610c8774809708642368297059e012c3bac139026e04cc18d877319361dd2025c2cf094e100c10c846d052e0354279813502621bc428681110095047e263822702ba22d40ad891702be218c0ac8981010a142c198814f0656141408f82930516271c5188b8b0c56297405d840307520cdc5278a230c2e2934253846b145d131e11381591302056c19585050d86286a08fc227155a296c263815d116a056c48b815f10c605644c080850a160cc40a7832b0a0a0cd418d91850efa2694278811f149a28544e3803707520e9c511853d0ab2129c08e81a514ba05842be81ef13c528561138aad14b6131c50a4aad82b226040ad82f305d602ec3158a3094b7056c113891702b226041958505059e286e1d48a22942b057445a815b122e057c431850b029e0c6c4d28a4f1499269664d877308d61f02263c15f10c6085410c89c717162972113c08502be05640a7815b111e089c07f82c31082131c27184ed08c611ac236899d131a2694345862901761d6c4b48095042a08644a487f9134525a628581590526293c4a4475b8a160cc441187258d56185c19b46298a160cc431483368d1705640ad82e305d225bc344c62b0175131e0ac822701fe057c42082c3111e0214198814f02b60cac2638949006e08541498689017628544d186c7080619fc171896f0c5626942a0868b2366023404c809d0e0e25a408f86ef02c20962345c293042a00dc0ac815b06560cd402c8111129603bc0f7872502c21d6c377467f8526085401b831b0cfe1dcc3454a1582be0564420814f0a1e0cd41fa85c10b7a26544ad83f709d60b945568b868d13223c149815f02b203fc4208215006e0b0c0a7850f066a1b04174867f012a0c6c08888230ee6023427284030d52268c2d683f4898f056411380ff02be21044478085029e056c19585050d12131c186828b052e25bc4d28b8b1346100c31580bb1266185c317899d09861aac41087cd07522e42499c50b0fdd18ae285862b0fdd131e11380ff02b202140ad84c705ca0b8c174895b12de02ec48089a70dee)) (q (ReplayFast.packedGroup 6 0x82c0eb448983d6075a233c0a90e1e000a1eac15902b613121adc0dd02b2056c518896b02022412148c56f0b350a3e2b78b22844f14a43bf42138ada179c29485d283ab1154211417f96460e9a0a9c56d164504ee10c85e0823f086420186d481a311b43de40858a0a021419583a9175a09b406840dd975a17fc5cd40d18bfa2eca05fc0bf0cd619a44d440bf93122602042c50b0662057c0ac814f02b60cac282815d010a047c05f8105020621e441580d111b61b1c10c840302a6089c2d6817f0176037417481d50d52237c40f8819093616ac2d0813b08da14f41d388dc82ff089c2d6815302b6047c05f810502be0564081882b01a2236c20186c7029e0cac28281fb04262c6c3f9817f0f99084e08f80bf020a040c0fd822702a6056c0af81591056034446d84030d8e02142858331029e0cac282853d0426185c35781d51912237c24d857d0b72252c8bb83a711ba150414888c307fe2322109c53d051e07ec0ad815f02b220ac20186c702ba21e428584fd06620cac2828323052a0ce42b988dd052e14fc2a088cf11860f541ad821302ff126c0bf421383f616b40ad815f02b220ac20182190d8e057443c814f065614142dc85f10e461bb42d580ef011602342f0800d00421b6430f817f042615ec03243d58a160cc428783350c8d0d6e0ad815902ba21e40a7850f0a0a03b439185b90932125c4688ab111a90a3e0ad815f02b220ac201821902ba21e428583310a5214cc29a85310b9a172c19c88c711a623740368b5116762d0c599853f0a8200ac3108a290a8a00c458b422782a6056c08f80bf020a057c0ac81031056034446d840304321b1c0ae8879010a0cac28785050752237c24d82c5044e02ec33c82e9191215ec468828f08ce11ac46a8ab1119d0a3e0ac815d02b621e4285814f0b42035440c828b052e1aac46588dd0c2e1fba0fdc15b02b2057443c846308da235c31488dc82a7047c05f810502b6056408184fd064612ec25f84bd11ae02ec46983eb02b6047c05f8103020a0564195850502a60b140bfc3a911bd054e05f811f020a040c0ac815b097e02ec25e88d30b9e231c17285cb0b8e16b40ae88790976235c31488dd052e138c0af882b01a2236c20182190d8e0214285814f0a1e446418d853d0a7e1dcc64d88cf06ca0eac263802d148e314404680ef03260d6c0068bf716ae1e6a068c11f017e040c082815902b6143c19a83f501a212fc25e80bb0b82234a068c11f017e0414081815301a205640ad850f066a0fd42fc890111be0b1424d86c30a7a057c415815d10f202142858331029e1f3427985b9102a1d74394865b0d2205fc4678039070a0cf40fd88dd17160cdc02a8ae70d5e19e20fdc15902ba056c43c850b0a0a0a5c30780ef0bb223520bfc15302b2056c28783350bf2240446f853d02be20ac0ae887906620cac0fd87f911ba230c14b8611006e085437788c901de058404c825882a705640ae815b10f211ac23688cf03f62372068c0bf02b2047c082810302b6143c19a83f51202237c16286c30b5a057c415815d10f202140a784e507ee100446988cf051e17140fd80bb118e2374174820d052e219205fc11f010a057c0ac814f02b60cac2878505066a0c4405f88cd106e03440bf8a33052e054c272840307ee260c4bd83f5051e17141d485ad0176254c47a82f1041a0b3c4324153823e0c440bf8a3308da0a5c068815902b602fc466849d02be20dc042814f0a1e0cd41ea80bb097e1f3427988210de21ca40a983f50b5a1aa418787c10c2a25dc01b87f91281054e08f831102fe28cc236814f02b2056c05f88cd093a03441ea80bb097e1f3440a880310420a5c042832b0a0a12240a985ad01ba1aa435381d50616191434888f489131864329415382b2057c05f8837023e0c440ad88cd02fe28cc23680d1093a053c1ea80bb097e260c3e68085065614141d4815902b602ec47a867902a6177c64a43d5823e0c440bf8a3308da0a5c068815902b602fc466849d09fa053c19585050646157c3e6880307aa0d0430b86510752181c47a43d581a2047c188817f146611b40ac815b017e233424e814f0abe13cc39486f10f9a200c14b815f106e143c19a864912f60f542fc85bd0a7a24044a9865511ea0834036860f0f8202244be848912ed0f560ac80bf0c9225ec2d680d1023e0c440bf8a3308da056c466849d029e157c27987290de216843db87cd0fe60a5c0af88370a160cc42878335130621ec1ea813b0f8218542a08977005a25040e383ad075614941ac853307ca01b44a985c90a3119262d680d1023e0c440bf8a3308da05640ad80bf119a12740a7855f09e61ca437887cd0fe60a5c0af88370a160cc42878335051e171c2e5898310f60f5409d87c10a8225dc4a086150c8f00b40e391230759185639486f10d1d157e08f8159017e021425d848b097a25fc4bd855f0b8e131c636456582b20d944bb853f18a9131e1958505098d157e27e832307d70d0427e850f08aa0faa263c3a90cf50f5629e80bf02b2260c08f831102fe28cc236829702b6233424e815f106e02142d6852912022c6c47a87eb059e13c4395811d0c1e18442bd857d12fa258c4bc83d512950a3e28783350b820fd20bfc0d102b202fc08f815b051e131c0bf84bb097e25fc31480ba81a3056405f832b0a0a1b0c06844c782b2) (ReplayFast.packedGroup 6 0x21427e815b0646084410682191296256c2e485890b2e02fc08ac5c30cf60c9205fc15f02b2037402580ff108208642e4808502b608444a585991322016c2cb857b0cf202fc59040ab82b2037402580ff0586223c0a7815b0656141405584e308c611b4235899d07aa26343148969017602543ad866302de2e12055c15901ba012c07f888f010a15e40ad80ab05160a5c4b783d50c5602ec089857b172219e45c2811d102a202c40c8115098626743178932822b057c0ac80dd009603fc420814f0f9a100c35585c90c2e166a089c08506561414056cb4f02dd02ae0af815901ba012c07f88410586223c04285790a16053c0ad850f0b0202548c2831b0cbe19842d588172236326c4d2898d022619fc05680ab01aa2e4425281150942253c077899b0b2a00b41a485c9075a14f406740ab81ba012c07f8159129226340af8841058602142bc850f066a138408b85e10b9215741fd80ab0af61a4c05f85c10b8613ac4ca40ab82be056406e804b01fe2104161888f010a15e40ad85970b2a252c4c8805903ca02ac1e48b630ad5045e0ac80dd009603fc27e850f0b5a0f8c1f88994815b053c02582c3230a044c04a88170b0216ac376815f02b2037407f8841010a15e427e815b064602b404484e100b2016c4a5894f0b3e16642bd85c90d2604ec33180bf0b5a0c92089c15f02b2037402580ff10820b0c042857902b60ff4201894f0b9216644a58059149502b62c080d50dda0464044404b82ba22d409c83d508da1b14090811302be218c0ac898101ba02140a7832b0a0a02b452e804b0432100c3ba8a61026a04c417782eb02de2c5c4fd835b0ade00b401b8039138e29342a684de815b05644c080dd010a13f40ad850f066a0c8c05682f305de02ec4fd85c307f60c94075c3410a56249a056c15d116a04e41ea846d024203ac089815f10c602140a7850f066a089429e83fb022e02b44f180591631045e0ae88b502720f5423686c501d6044c0af886302b2260406e80850af2053c0ad8211041a278c4fd81170b32170c2bd8a510176129c34a83fd0996169a112c6c50af21b4432a8a61100a165c04a821113c504e609080eb0226057c431815d116a037404285790a160cc40a78aad15660e9c29e80cf14ba1ab42ac89c700aa00dc56f412182ba22d414b83d505160d6c14989c7062e0214285833106561414356862d14ba05bc167857a81d7057445a80850a160cac282813914c205bc075828b052e0d6c31683d481d70cac0ae88b5066203ac04c809d062503ae0af88630242278c108811302ba22d406e814f01d613b4273846d01560f542158aad063503ae042832b0a0a04e4530816f0ade057c431812113c60164108815d116a0374285815902b6143c1128a4d01d613a425284a12366253c52c802d006e0d244e3854d075903ae0af886302ba22d409089e3044a293402c8211022605644c080dd0a16053c0558b710e6a10ac01b8723138e03ac527813107aa1b1418d413982be218c09089e300b208440ae88b502b2260406e84a70a1a0f542368297027202643668131101d04e628683d50c1e29643088a1d02ba22d414b813902be218c09089e300b2084408980dd010a15e428583310656141412c843902c20d240f28a4d134a1d92286c15f10c604844f18211059e2974361811302ba22d406e850b0662053c1d38aad0d5a15644e38a4d0526269418d413982be218c09089e304220b3c52e805902ba22d4285833114a204e41ea83a70d5a156445489c68273057c43183fd0242278c02c82110226057445a815913020374285833106561414308860f08da0a5c50e8a590272026412c843902c20cf48b84139894e1b0c36681390b690486089815f10c6057445a815913020374042850b06620cac08b857b0d86129c0568317042a08644e38a5d0d5a16641ea8a510c2211b41fe805b143a05ac12c8099024216d439a81330e4603aa056c1170af6057c43181591302021427e850f059e29742cc8a5107fa016c05686ed011201a403589fb14a617141f840ad82be218c04281170af60b3c52e859914a2016c089815d116a0cc41958737015a470404c831384a62872167c4a70d86044c0af886302ba22d40ac898101ba02142bc850b0662053c0ad804b08060f541d38aad0a7a14243f987f50b561dcc04a85bd0516271c1ad8a4f0c56293405d846b099617c208bc11302be218c0ae88b5010a165c2cf8a5d14a2016c25281170e6e048404c82cf013a2872167c3310656094a08bc15f10c6100c10c80850af213f428786ed0cc216ac28683c70bc20f7c2d683f114a5044e06e808506260c541658117058e044c16789e3143a29842cb8a5d0c32057c431840302ba22d404285790a1602348d9877308da1fcc1ea85e50a7a0a9230cc9e3010a163450e815f10c6057445a8331066a00b401b8039138e29340b5854d038d033e10c8403019d181e0ad815f1062245c06e80850422086447885970b91176620186d30a1117260ac815b126203fc4d1459b82b2056c06e84fd06460a5405d850b06620ce4447808502be05742f3855b0ab201542e4859b006e00f443345c982b2056c47480ff129116f601b8293011a045c04a459b95ce2b8c3518ada8afb15b489443d581ba0f5452f457b81ba05640ad8a348abf0ba435544c783e2075a262c3350646))) (q (q (ReplayFast.packedGroup 6 0x185c06e808502be05640ad832b02ba041441588790156230c1498215006e019c46d85590bce01544678adb15be11ac20081130eba06940d18161022e022c383872301de026412282591191045e0bd815902b60cd419181f90416231a089c15b02be0564415840102ba21e423584fd0a1e1dcc35f808b07060d641f083f311a5019e0ac815d02b60374017810510f2057c4158037042a0a4c0428579029e1b1c20185090fd21fcc3fa88190ee646f4045808d034a068c00780230dba1b6431e861f00ce07ec05d866f0abd019e0078c9b05261f340778499092e02a40b180648097037401780890662142c1d3853d010a15e40258a4f0226057c0ac814f02b60c4441688cd1232243426086c70432100c284846b00721fcc3b986bf0f9a022c04683850932125c03380110fb9044e198850b005e0e9c29e80dd010a15e40af8159029e056c0ae8105105621e446d88cf0d8e0864201850908d600e43f985ab0ee61afc045808d07060e1401280110ac61e3c05585f109321fda055c02f01ba05640ad84bf097602ec31488d6811305640ad8a33020a237203fc50b06620cda025c50b0662056c02586ad1235012e01780dd0a160cc40ac815b020a1ab446e402f81ba142c198815f02b6012c48b8831005e085410c88e90b9201fc35683d480ff0214025802f01ba056c48b815f106208642e4807f042223c42c98589042a23a410688fb062e056446c815d10fe0cc4191846d011203b405e80c1018624244978187050a18dc28c4089809600bc303857b02b6057c418821111e2021406e8917043217242cc892509460ff418a831902b223642bc814f0e421c8c27885b90d2613240448928810704bc09b8bcf01d901fe0ad815f1062020c03f8ae8805f056c025802f0156056446c815f106201a447d806b1252044c07fc4fd0a1e0892055c02f06561414055866302dd02ae0ae815b009621fc017815f106202ac01b88e90072248401680850a160cc42878335017e15bc2a680d1875607140e3853b0c9902fe195850502dd02ae2858331017e04640ad815f009620c4055815911b2057443f833106462c5c05e80c10502242205fc15b02be012c41880ab01161c1440c8773122e056446c82e702ba21fc06e8617017e0f5458b80c1018604cc484892f0d5618d405d40bf805e056c025891702b223641738085029e02fc07f831b058223c42c6859d01a2044a07fc15b0096245c06e808502b21b1c3608ab50b9202ec2b7859101a3189c28c40bf82ba056c025887f051624243158112805f02ac0ad804b122e03740ac88d905ce057c418857b017e1384251849f129e24b406880ff017619e408b802f01161c140908819141100be0ae815b10fe057c4188039006200bc49087c9069230da090c15b0096245c2bd82c50d86056446c82e702ba21fc2858331029e1dcc18d829702330cdc1ea411781fe19e40ac815b01ba02fc068804b11b2057c41884fd0a1e04bc0358b931252045c2ab83f2822f012c0ad815911b2057c418806b125201a447d80dd01fe02ec05f80d10156245c04285790b5a171450a89e50b9103fe0ad8159009623640af883101fe24a408b806911f6173c37b41178096056c07f89290af602fc24f892d02b20374251894f09c2245c16286c301562364173815d10fe057c418814f0f3e242431583d5052e160418d86ed0d7a022c0a1802d0072030c490892f06ca140a07fc15b009615ec05f849f125a056406e84a3129e138448b82c50d8602ac46c82e702ba21fc0af8831029e01ac3cf89090c560f5414b85810dda022c01c8461124103462bd815902b6012c46c815f10621a0c044892900d62d3205fc15b0096245c2bd82c50d8602ac0ac88d905ce057443f815f106203740a780bf0cd202ec044892900d613243cf80d1121218ac1ea40898cc613f4191815902b603742bd804b122e19a405d82950c2e0c942d680850a160cc404485c702fe200205fc15b0096245c16286c302b22364173815d10fe037404285790a160cc40a786931016205c40c809505160a5c48483d50c5602ec26587248157056c025891702b22364173815d10fe057c41880dd010a15e4285814f09de13a41fe840307ee253c2e489290b3216542bd88f301121a4c40b809505260a2c14b88e912120f542ad8a828113037427e815902b60c8c3318669010f02ec2e0832480970374042857902be0564025888f01fe210405f811701560c3415982e50d160f5423680890af62e4408e88111026205c39186ed023203bc30a80ed0222026c1fb8247010d046606e804b01fe05640af8841111e02fc08b80ab061a02142bc82b301122e442bd811d102a26944c688130b560b944ad82e312de00b401b894909be14f42ae85090b91022606e804b111e03fc05f811701561a2c1ea846d02b2056c17480bb05ca256c171896f02be210416180850af213f40a7850f0232172420181211296167c2ce899100b612940f287f30ee61ed43e68089078e0f744ca82258b9e0fc20f2c15f02b2210420184fd064604ec09cc5ad064a0d0431991548243100c02c81e30eca1d843b987eb011a179401680370a7a137c4a4411989fa143c19a83230b22170c1fd832515ca0d0208bc15f02b2037402580ff1082021436386c30b92269c2ca899100b62aaa05fc15f02b2037402580ff1082) (ReplayFast.packedGroup 6 0x11b436280850af20cc40a7833509361764279808d0a7a02540e382c902d623f2041c15f02b600bc06e8067020220b418880850106126c24c849711ea243c489858b011600dc04488e68117021406e802f0106126c47a80670202056c24c890f0b160cac282816f092e244c0af882d010e246402583110af2022c034806b11ee244407f867c8113056c487815f105a00e4044854d1219022e0af815b105a100c10c829708da142c282808b0e0e1dcc39187f301de142404c853f08720d24486408982be056c416850b0a1e00b401c914b1219020e0af815b005e03740338101105a021c48c8403043213040258311052e11b436280850af2142c198814f0656143c282833501d6047c2ec84f311ce16b429e853f0de2243404488f502de15bc041802d01a1020e041808a811b012c06e802f062211b40af815b00ce040441680871232100c36284c1029e13cc37880850af2176429e829701d6239c10c813505de0bac04588f706b600b426f4089809611b40a7802f09821b143e68815052e0374042857909fa05640ad8323059a1a4c5158663064a02ea043c15f02b600bc06e8067020220b4260804b06220a5c23686c5010a15e427e8159029e0c8c089808711ce022427985f10f9a1bc43948661102a03b44778211011a243c2ca80ab11ea23cc331866701aa02ec17783250b8623da076c11302be056c4168311052e11b42bc833106560cd42cb88f50d9623f40b58259013203bc0168039038e1574486408d82be056c416850b0a1e084402e808d079200b401c833d121a15741d640ab822615e40ad85990b2a23cc34988f4811300bc06e80670202056c04388e702be20b40258311052e1b14042815907fa0fdc200890f122224342cc855d11de022410880bb05e6045c0554087810a037401781010226057c0ad882d0982012c188829708da1b1427e8159029e0c8c07583fd07ee243c488859511ea03b43318667010d03b6080815b02be20b40a783110982044c07583fd121e165447a859911e600dc10a857901561a4c09888110e4603b2089c15b0936126447a8595121d03ae01b8215015b020c27986f1011502ae0af815b105a15e40a784e907fa243c2cc859511e623d404a88170d25019e06e802f010a057c0ac815b106e233403380bb015a045c1fe840312f2260c2cc8595129619e402c8b2080cf0564033894102be20dc025802f01ba021427e832301560ff4201868712f2260c19285870b2a19ea055c31102b2057c41b8037042a056c466849d052e11b4362857909fa053c19585050646185440b87f509e6123425e811d12f623d40b7807f130602242e080ea80ff1504284406782b2057c41b80dd010a056c287833500ce21ec108820d1296254c2cc897907fa02b403f85c307f5019e017815902b6233424e815f106e012c06e8311052e11b436280850af2053c03380bb097e02ac4bb8113022e02b41fe840307ee25e44c1897b0b32165453d894b11ea254c165869305e22662056c0dd005e05640ad80bb022e12fc466849d00960c4423686c5010a15e40a7832b0a0a1f3440a811d015a23d208bc32b0a0a198c0b78b82822705640af8837029e14f42ae8112815700e4200861509e5019e017815902b6233424e815f106e012c06e8311052e11b436280850af2053c03380ab0a7a01fc089c5d9130501fe27e832300fd02ae0ac815b119a057c41b850b029e143c19a80ab13060fec04485ad0d0e170c4bd85a109e6254c3db86f10e52185403683e50f8200b41ac83ab12ed02ae2bc84fd0662053c19a83230806047c27985ad0c2a0d04192802d0ade07140e385390c99019e0ac80dd005e0c4402580850af213f419184e5091612f425d897b12fe019c044898307d605640ad88cd02be20dc14b846d0a16143c2d6856502761fcc3fa89a50c2a11a44bb40898a1e0cd42e083fa80cf0564272857909fa0c8c29e80670bca260c03fc5e70a96249c19240678a7a0564246815b119a1274188829708da15e427e832b0a0a0c8c3f587ed09e245dc08e865311ea185c0b7828f0681012e01780dd010a15e4285833102be05640a7815b02ba012c080849d020620dc443898500fe293c1d386ad12ee14f4033898310f611ac36385090fe626943e6828b097e1a241ad407f805e0374025810102b2040c4a080dd005e012c081815d02b20404443815f106e00dc10a8985010a15e4285833102b60cdc1d3852b00ce01fc046805900b6252c4bc858f168101fe0ac815f106e0cc428583a700ce14f40ae8887006e085414985050e0e1dcc391865b0fe6090c2f2897d130615644bb846b070a46fc0774067880610044c1855912ed012e01780dd010a15e4285833102be056c044807f074e012c0338311105a044c0558403080224642ac890c8157057c0ad882d11ce00dc10a80ab0115044e0af815b105a239c01b82150526056446683310a160e9c29e8579029e0cac097806b026a244408989190d8e142406787f30fea326c8de80e9034a02640b0824104b223f2089c52b09fa057c287815d0ab2179c02a83f31586116c1b840ab82be056c41688e7006e08541498159119a1304198850b074e14f40a7850502ba1c1c3b986f10e46196c3f985e51232156402a890d155211ac1c284f301de0cf424b80990872244a033c3310a1600bc1d3853d00fe)) (q (ReplayFast.packedGroup 6 0x5c21e3c23702cd0ebe0ce8bba875b1a9454b439b831e064c14d81c6872317f47c243859f1617fc7ba4383833a1ba21adc6051a810cde2fe8d1486330d7c53c87c4860b007c18242cd859a161218bc27b03210c56156825b04690c4e3028e36862309946f9430f8e8e029a186ce3d0bfe3862185ce090bfe3812183d0650a3641b207bc47501ed0c161bc835e811b023402842f381c6226a178c5150a261abc568811e85df0ddc3d587870be62774044857f0a8d0bae26789ce844304140da818f0322033c11042e9833a066c66242cb86ee0b2a173c2a308ea44da172c46f08710b8e01486e2859f00a46f842cd8c4a1d12165c0290dc906c6190832f036227b2164c2f504ad0b160c982c38e7a063a10ec513088e2c3c20f40d381e203cc0698191032608740e342c184de2a540c842bf8a2a144c10481930602176a159c4f509ee10e2158c6af0ce90aae28a85130ba2164433a42979432258406188a2852b134c0a342939bf237fc1ec8df685230a444b380c1114d0a4606380c51109090e20f8243084504de1f385e9026d0a3e0ae815b016508861b28221051d08361068ddb0476388a147c3650ad210242e283f4848712a421c42418f1e0d1a112c305064908861108568842b12b40a44211a30203e2106c23d048a37320fdc2a9074d07961de83ae83c70ddc3c941c38896107a0e0c4a9067506961ca83708347386c1de8e1e82ff44dc23f847506d5058e05991390171053e0058b0a825706ac09540838106075a0a6c02714c5050e0148a66827714b41c8413983560f4a09bc5330bad03ee29280fa826b00943a04063800a018a099c571091104c60e1832f038104862ba899e823f15cc4d0411d8736290208cc205150d045e0158180822b14d447041138a5a214a082c52d107d040e183814c81ff14ec1b840ed947e2812075c47d149d034615589b6819f11cc52b40bf85f62b8205dc52506a502b631085488157002c1c08344812b06440c981a9034e2bca046c2a701f1022e205809281130ddc50f4087840a396a042c3e103f2193a041c0f1149213ec06b407f88820d82033c53904f6064a025c2a3121500be27e815902b60c8c042857901ba00bc0338103020a021c05d807f0096138427284bd11a6020c46f82c50d26204c2d58089064a15bc33d408982b6057c0ac882b0b5a170409d88da810705640ad80dd010e02ec0178067020a040c042807f009612f446984bb11ae020c245815f105602fc2b782910a3223442ce894b00ba2c22041c4fd0646172c318834080ff0cac282866302de0ac2025c15902b6037404380bb009600bc033810302ba041443c846d02be20ac36280850af213f40a7832301120c2c17182e51196231c045807f11be1a4c40a87cd07fa100c46888db0b0e045203fc08500961b1406e802f00ce040c082815902ba056c43c846d01120c2c04380bb05c6232c17288c701160234364830f02be20ac2bc84fd029e0c8c04185f10b5601fc46880951296165c2ce88db0272047a04ac05d03c501fe041857902b2056c2ca858b0b3e01fc46d408b82b2056c19585050936126446f88d101161734148816e811713f41918325068218cc148407f82b6057c0ac882b00fe178446185ad030e1312044c15902b6037404380bb009600bc033810302ba041443c829708da057c41586c5010a15e428584fd029e143c19180890fea022c4a582c104220234274849b0932125c46f88d111aa165446d80cf0bc214f429f85ad119e0c941a08349052214dc1d1408d902e15e40ac814f02b613cc349808311bd022e0ad815f02b220ac0a7808b09e60ff420188d10b32236a045c15902b60232044c04b01ba00bc033810302b205740ad810510f20a5c0af882b0d8a02140a7808b12960224046c49b0932237c2cf88d0811303740ad8159005e019c082814f00961b14081815f1056057443c82970116252c04380bb08da02142bc84fd06620cd4191808911be020c2f885ab0b1a165c2ce88db0432047c2ec807f01aa16b429e88c3057e0d04464816b0a3214e40df408b8582084404a4089809603740178067020605640ae815b020a21e414b846d02be20ac36280850af2053c1628693012a205410c82110f9a236c4a583fd0b322342043c04b01ba00bc033810302b205740ad810510f20a5c236815f10561b140428579029e19bc25f82e9010e237c24d82c50d26205440b87cd012a0ff4201821111a2236c2cc894a810f019c174802f097e19bc02580dd020605640ae815b020a21e414b815f10561b1404285790a16053c28780870932125c46888d50b2a167c46d894b04320b0406780950a7a14fc41188cf0d521aac1a485af0c3a0e8c469836511ad021e04280dd005e019c081810501060ba425f866f009605640ae815b10f211b4362814f0b422064505408382b6057c0ac882b07fa100c468859511b5019e02580dd005e0c4414b846d0d8a02140af814f02b6019c2608101105a021c48c82190806020c4778089015a126c24c88f50b3e243a044c15b005e03740338101010623bc0af882d010e2464260804b062211b436280850af2142c198814f0a1e0cd401680370072239c486808911ea16342cf890f0932176429e80d0811300bc06e80670202056c188815f105a00dc473802d010623bc043891908060864260804b052e) (q (ReplayFast.packedGroup 6 0x1da461d875f188d1da61ed83e118bd1d9606280c711051c363868a3688cb0d4c1ba8b7485db27d4425806b12a10b1e2b6864c843315bc32640e986620c8c14284fd0b5a0d0428783f102be05640ad815d08ca27cc503889f10a223e44ab8a0d13ea027416386c704320bb4074446586620c8c142815f02b20f7c2328c69164e27e213fc27f01ad00de0af815d113e214401b89b08ec30564445896c8ebf0f641ef8b3a8ebb2d342148b248eb700948a3474797fa17fc6174745848a068447147418bfe2d3239dc33106560cd41918bb7165e2e545bf8b5b17aa008c097875e8e6f005c0af815d0f92000c1ba87ab13de015239ac20d165d0a360d0819f176d01be0af815912aa0a34426806f10710a360af815905191b2624282ad005d0a9628f86c88447088c0e240eb95ba03ac1c582a52329159e28e85668e6311e4398472f877e438a23ac479083d03e623d80f8835b11d406f4151835a464a074c15101820a2c4de80e88e57147c3fe42ff85fe036c0a3416f85b605ba394c52302e9049625a8124897314940ba441789720ea2116c417045906de0f381b702e91c9600b837716e90b2614c82c88e470824581421781e2085a25ac0b3016e12d409442978a5a1462148c291052d03e605780f88e4315dc33e41ff840e07fa383c5750a6a2a2c2e945a98ae216a2382ce091db204bc79a46f7834e1bda116c22d01251bde0f381fd15ed029e0718007014d1bd607e80d6853f29948979121053e14741d342b18ae60ac2378c37f13b504f609e83548ddf0efc1da413d86ae04f421046ed899e0cea333c35506a611bc54f4653825a01d2279c00d09e506c629781b0844314ec110447f800e199a234c67f0ca50e4e234847e82730cbc09c431b8a6e0e4a0d2c52d03490abe64d82af06351b561028535031d07fe0ff8256893715dc24d46d3948e1c72368c38103422a9a366c6af02311b2e89b84ff02511b260dd81768d8745f43dc835e8d7f076403246bd825e07e424646ad8a724552355c15102aa0322354c0110ac51a9e3aa89e8813f027c4ef46a58dc22d62351c6852286095a350c26516b11a7e00e884e8d2b094c349c1eb02f11a4625b81788d1f180c78c8eb50992420a2d3c5a71f6d1a362ff8fe2859b0b340b24651a33e1942187c30f02cd19863c787af0cc11a2e1ba8a728d130dd44914687804204bc34386dc821b0084097810d0db91a1e38c80cc8d0b07a43974683857600ba10dca3f0435129e00884a684372a944f081ab0e9e06440bb821b05fa2ca412b467f8c06181485a4661877a198233ccf4d0bfa3d22337d0190bf6405a335c5ff0c06427a334ce270bfa388a01dcb290075196e32d8ef885f70bec1a0466780362a4a332c0190ac5198637a83428cbf197c2fd86012059197e81785fd2055196e3008efa8cab17ec8124653a04e1804814464f8bf64032325d0110bfa4032324c02704c61dea323c5ff1e7d18de1df880c8c67008c25346318bfe0c1a317d05b0a364162316cf930a3e4192315c23f1f2518a62ff905e8c4f17fc787459f833a008c2cf46258046158a271c4e31e6518660fc80748c2b0b44129461183f245f2307c5fb1d25181e1358e928be717fc75345e1801617822f8c5f11f7e180c7f145f18bfe179e2fd8fc08bcb17fc83645e18702006c3e445d98bf638922ebc5ff1c1115762ff855c8a97152c7bc45d18bfa40122e6c5ff1c21172e7e785ff1f6917267bb85c58bfe3e4a2e1cfb70b8317fc7e845bd9d0217fc74145b98bfe3a1a2dac017048a10a4279c3bf09e516be72a851b1c9d16ae3bb8a1e8b4f180c7e945a188aa4482277c1df21aa13bc0b4459f8dc227a22cec0270fb90b7e16f867683c30f7c0f0458583be1612110c2210349113601087c8821b19640864393889a0e4c1b8459b8042158a2cbc26316b116560cf81808b273d3c2908f608b1f402428d900687970fbc1e5822d045601422c6c3bd0b17005421487dc8b130f6c1e48a448b0f177c4cb45818c822a0c31c41038a2a040a2bfc3db10d915ee28a87fa8ad715ac29285211f2d15ae81e85231f0d0fae1f5851d0a42425a0a2c3db048d040e14a8145020619f22b4c51315160fba2b2d19b0b6d157e840851d208115767cd85232109143628685230a363e8a2adcf9b0a3e42022accf230a363c72286c50d1f4d152e2ff8f9a8a1b147c84b45098bfe3aca281d0810a36421227dc0250ac60f6c3d783b289eb1ebc4e444f381521a7c1a344f1802e00446bf44ef8cca1d22276c5ff1eb113ae00883770f9113a67d385211f15139e2ff8f8a89cb17fc6b444e38bfe3cd2270c5ff1b0111ce097847289bf146c6df44cb87ae192a264c3e5033a13163a687ab08c1130e0ef90d689831abc33e44bf9efa14947f744bd9fda14947bd43d387a61902233c24508cd129e1e187dc894b077c86844a387861f22250c49d0a42127e2ff8da4893b17fc6e0449b8d5e081438e449983e2123224bc5fd1d291236012913306bd12265e780ee88ff3a6c0098f8a88fb0f840fc824688e711040664469802e005473f4463825e265a230c0130476059a1d6c379075910ae00f87c88807109438f843b08390ff61f0871e87ef0f5c38f43f5804a1b8a1f5d04b0a3641221f2c26313d50f8e12d814287ab064c14d818e87a71a842dd43c9804a158a0dcc1b90496) (ReplayFast.packedGroup 6 0x5740bc81bf06a601341d2405789fa0cac28283230d5a125434140358ebe13f428783f1102a05743b0877d018e030c455403396d62ddc3228b7a806300c402e8033006a003c0028821159100d6019805d0cb22bd2019c05d00661ff43dc87f8806701740af815d073e06ec02a4031879a00c401a800d000a0f1c55f8a3f00ae10ec5af815d00ba057c04b8b65102a00cc3f44057801a001455f8a3f02ba01740af809716ca205404d8057018611045bd83ab16e62d9427e815f02b2143c19a832302ba2c9410583f307c21b3c4134057801a001455f8a3f02020cc4191827d00ad0f1e3fe805c80af057c0ad890700ae217204dc81502be05640ad815d018e21f402b8828806b00d4582815d00ba057c04b8ab7000e113201ac05d089a2c3401883cd102a0404198850f066a0c8c0ae8007156e28fc57c80350136030c06383ab07f62c541e38b110bbe09f445743c780021ca42b885a5032a0ee40c18b090eaa1eb44e443ab80ba1494895409b879a001c55b8a3f15f201743b483cd000e2adc51f8af91662205201acaf906b22054080850b09fa0cc40ad832302ba0a1458e845d088209ac483809b115900c60af815d075600c401a800d009e2ada01ac03100ba197437d403384c62d82018c15902ba00d4018803311110eae02e83cd0d720eac226843b000e2adc51f8b1901322054080833102b20cac191815d15fa09f4129823f05210eae02e88150a16057c0ac815b0a1e003400286c90e5a0eac51f87fd16c20f1c5af472d80ba057c0ae872c8d9301740808331064609f451f86fa8d730f343648005001a01740af815d0d721cb604b86fb8ffa2afa35cc3750002017440a850b0a1e0eac3fe8a3f16c22d945af826306c21ae406646c9879a0dd4000805d102a057c0ae86c9000e2adc04b8a3f160a2be41b087970e322cc406646c9889a01721e6c05d079a003c32cc013089b1ff457643cd80ba0cc4195833506462f5400687fd16b5029607187c70c7a029202ec05d0a0a143c1e643c784c6232c02b8834820f08f441240dd92b20304450405f902a008436e8659020d01763a3805d002220da02ec05f01b9016e02e805a80bf0f1c41b86d90e5a017c36483bf089a1bec592858b16991bee1df881502be05640ad815d025e0174468805b0df604440f58b6f157e2cf425146c9902a2d9c59f8111020f04bc08386c902111136354878f089a2cbc3ae880c889b20540ac815b025e017446886fb02222afc39b8b5a80bf0f1c41b805f077e056c0ae87e10169017e1e38837102a318c59f812f00ba016c02f83c318b207ac5df90d7047a302202fcb3f102a057c0ae8793089a0dd414783ff00a901760af815902b601744688059107501760af815902b6017c02e882a906f20dc57e43c7902a008400d802702be05745998abb167e28fc597804d009e06541ba8b4d15d20efc2da8a1f164a1e3c147874b078d20ce247810c80b7057c0ac815b129a231402d8832907b15b48964839902a009c0148bde821300840978108906f17fc58c4831884a438a417c19503e209fa416c51b13fd209600790d682830dd40a048239162030c521481f8a422de2074c10103f203a201ac15f02b2057441c803510492056080881e8e831d0459b453f88aa0dc2035c823051a04042858331064609f440a889700d62f5c3b98537074e115431f406b82020cc4191827d051a142c195850f066a01ac5f38bb704ce2fcc1c0853717b6455429083a717de09442fc823d137214fc4dd481582be0574416406b82be05641318815127e211403589be905b216c422803911291ca60f5872890470cc40af833502ba013c0e2482182be05741cf804e903f2e042ff8b8c903b14b440bc51d22a92056080833102be0564191815d04c609f444a893f108a030c01c89c106ca216a409c437083d0e96285850f075623b41d2480b84ce2fca3deca7d15f1155e2ba822684ff00ac370811682031ef457e87bd166e040424287bd181205640ae880a8203155c0ae81590f7a09fc5eb80d908762cdc5cd8c0909fa143c60183ed004a0f6c0808079159a28fc5dc800f0e3d04060af815902b620bc41e810110dd09fe0bd8323066205640ae842308b209fa3fac529223d0a36409828d17cd01a65ef87f5159500de0af8159006e211c03489449027066c0cf8bc0902300542b1480f802e059a405c0d908761ef42ab857f1805201611d80a885db2cec5ef84fd02be056428783350646311c10583f303f20bb2401c23d16ed2006017832b06460aec8aa834d08411fe63fc8abe8ffb056c0ae843701691fe60028aec8fef14bc3bf47f586fe2f9a3f9c3310656143c28285250176050421b869507a11b6e36d80728fdf00240cd90da8fdb0f64507473386620cd40e28ad515962b6c0fc89b10e66281a3f5c38b22c91fa60af815d009a013c3e6c19506ea011a3b4c15f02ba0134027839f0ed11ef62ff86030f7a32623e0c43b0dc91ef60ac815d08b203623dcc007001a2ada3dbc3bf0b151ed622a91348f3f30245b3823f18c51e4e59f8ad30df62c223bec4fd0a1e0fb40ac875f111a28e406089928ef714d41634777980617fc6254775916222b430e88b28ee7098c1358c1c8e4f142c28783ab02ba300c5668c0d16c20dfc0cf87268dcf191437347698662057c19a815d032a071459e80468ebf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x492062c4cf095210bc06080c50f410a1600681110211017606c80df08f60172139c52d235a115c073817c84b3009c13181850ea6033212bc0f101b1093e842823d1f2d09260d781b3013d082e2b984c083ff10141cb8352838313541a98405027505f620f82eb0845057e1ca805082bb0c9c15084b4805f00bc20f415ba212045a0a7c4070826047a09ec19f029d00be017813c807700bc01d4159805e07fa09dc02f0ccd048601782c8820300bc3514095805e025207ec02f08e103ee01780fa81d300bc53540e7805e04ea072c02f100d031e01787ce818b00bc4c540c3805e469a060c02f0675027e0178256813b0ddc04e8001068a43841db409d86ee0d7c3858794813700bc2898373099e2d4c20f821d0381025e23c80d1074e09cc06d407f8a2609ec0c8863f0aaa0aa423c83a680d700943c84069804a1c3202fc02f0a6e12a422a8b530dda0dca02ec29d01f900d6017838d08ae0db41b88513006a0d548638a3d080a10bc376405b8ade2c1a02bc3db076d00de29b8638806b144c1b340338a422802018c3db076500be0178035006220540198bb1173e2e8c22080290e3e0f6c595403380ba1ff401a8031102a00cc0148545219e00dc0188b1d16a22dec088805e806f01fc1ba87f3006620542208031005e040402e87fd0052151486780350a1613f422e833102b20cac191815d04b20a04148879f0dae1cd2019c777005f01741958323006600bc15d881d06560c8c019802f057615dc0ae805d02be025c1988335006e149402b91610389015e02e852521f500de191832b005e0aec080803506620a040ae805d02be025c40a850f066a071c01b853b0a66031c1fd820b00d20da43fe824f0e8201ac56580e915b500de0ae805d02be025c1988335038e0cac191802f0576040401a8281102a143c28281910e8245540e687fd0a42200401b83d100d6016c0978ac680670c8c080803506620a040ae805d02be025c285815b06560cd412487fd02420ce402b85330a32094c29281c70322031c034841b0136027c47289c3112a26cc04e8032813f20543b9880a80d30304062405789fa141424a805d0ffa092424280690836015c289836906a9015e331815d00ba057c04b85190a4a015c301809a80d30c8c01a810106620a040ae805d02be025c04f805d102a0cc40ac832b02ba4554292852102fa094c0348291047e08ec5e6409f8a1e0cd41fd8323020200d4198828101ca057402e815f012e14ec0e2820b0186039c04f42498a2a145c27e850522aa12520bec031157e2dcc5928b4516cd048602e878508361faa060c0c11029031e1468ad51592067456540c5902a05640ae8a248183030406380c51101030640a815902ba226406089468187142c1988339064613f41a08815018622f44fb8a43138216c42a08c728187142c1988339064613f41a08159018625444ba89730b62187464840c38a160cc419c881502ba030c4118775112a150463d40e5902a05640ae80e512e222ea06ec52d124d027e40a815902ba027c06e40e7902a05640ad815d01ce031c062888110f205f43de40e7864613f401a834106620404142881502b2056c0ae88bd10fa16c43de826b1921039640a815902ba22ec06380c51121027e40a815902ba1d92037c521075100de02e851d0662149419a81bf0656096440a815d15da2c3457c8af516322adc122819d01c6224a01ac03700de0cac282805d006a14841d48323005e0ac415d403780de017428584fd0a0a00dc14f8494806f00dc037805d006a147419a850f0a4217e422a84fd0a1e0fb4090409b86620cd40e3832b04a2056c0ae8acd1772303460c874516c101be02e80350a3a1484292861701361ff4037860500d1026e198805d0a4a0cac128828f00ae01be0ae805d02be025c1988525065609441478521009e01341ba881f069a06540378bb9182230645b08afd048a077c04f406f80ba147429085250062205403780e50e92026c1718c3e81cb00c4230880302cd026e01888150e861d242fb82e3188e1f14621406f866a143c2fc833102b60cac1918bc5172a2f045e48bcd23122f542ef823f0222240a02bc33500ba148428e83310a4a071c02b85ff00d30cc419a81c70a1e17e440a815d159a2ee46068c11182a2d840d085df05e5015e19a850f00ba148428e85f9065614141d4850b06620e9c292881502b605745e68c83191a31dc56f85df0342226c47589d513a603940738248806f015c40a805d006a1474191850b06620e9c289810104fa1d04010863f087600c422a80370ebe1c7a02bc0350a26017428e850b06620e9c080832304fa18fc21d8525066a06fc28785210bf214543fe84550eee20e4018881502be0574372871f06ea0f5c02a85d500d207c43248726806f0404198832304fa20546018b3505d900d602b84fd0a0a44ac01b849522aa14dc037810106620c8c13e841b006a1d02037c05700ba00dc27e8505092a15dc47691550a6e143c3fe833106560d5c1aa83d1074a1a54198815f066a05743e8403786460cac01782bb22aa14dc02e912b0a1e0cd42bb88ed07f6015c10584fd07e20ab408087fd0062142c198809b08420d243f9865d074e06fc39d87410ebe01bc3998069033600da04dc02f00ae0c8c19582bb0aee01748aa85370ffa0cc412981cd00ba23b4198815f066a) (ReplayFast.packedGroup 6 0x143628683eb002e140c2d785130ab121ee28185af0a1a0fac00b8879804a2c7c4ae87dc8ab3143c495855889bf137c6e04873802e21be36c85630f5221b63c7898e90cf396483883db211121962b6851b14750926124818e8bf32a2c2fc486390c63e3c28d8f9090c7148c28f906285e314741788507053d2176014837713951f1e1c4844706e11d1609780e30e8a1f1a42dc5ff1f55214e2fd900290a3407c427c5fb204117662ec8e22909b00844f8484b8012003c65444dd89ba105e013841689bb13746f1801d1971137601180211095051e534814709ba0dca1cdc2a716590c860c983d507360c84140484b8032339220bc021003632ea170c2e1082d21262ff907a908f17fc422c60320f121061338686907f0674009883ba1b2118241cc00d0db913a62748523209520de2ff9040906b17fc71948318c0638d21e9c25b07a520ae101809e905317fc81b47ff8bfe180c829476783be209204ac277012901b603680b883c307e40f044a986fe067c2fb80ac84a300240cd8250851b12a4587828c8bc30efc2f04727834200240b346db80461b6a239c02908e51b4600c86d08d4b008c352434d82c20d3220ac53108291c2e012870a8ddb14d439343ad85321bb2168c00b05a10db600f83ac867700ac1b6432f865e0cea380c0230e011976301865c8e0f007c3b344b18a661ffa0fec1fd0e0d12ae25584b08e4714bc54447138a6a1c8a233c00d08cd040637b81008c7718fc26b863a83ff14b40ff4595803a1652181c1df0e250bf618182fd01ad209e70f86031cad208e06b845c904337742fd8dda903f10242ed48158d5e2a6a405c5ff1995201e2ff8ebe82b700ac0ad48039cb617ec72e48018c0633323d0c7a101811ff672d85ff1c41028e315900101463dda3fcc57d1cc91fce1ed89ca8fd3391471783bf1aa11f8e6928d230bbe34823f0cef704ca3cb23e8c5fb1ded18ae315823b047a3a9a315c62b1cf51f3e06384228f7b17fc82647b9999a180c65e42fb89ae0bea3d0c67b09a219da3cfc4ab099a03023cbc6031bc91e4e7888f1907b637ca3c1c53708aa0daa13bc27704e2027a036c06d083d1df625789d081f30f7c3f18a8480ab015415180f88eef007c1bc83d913951dd615c809e814b001c052477384ca060a042c44104d602120ffc38b03fd19b633685ba8e8f03c4027473f80121cfa031c1df0782018a2bec23b048a3bda23ac32b1cc90d3623a834d1a0511d60cd819d1a69116e87383b0819f29942be80cf2241031645c845b0a6e295428790c7018a1d1a067c51b019e11d454147698a3a0a3a3b2c42308421d86227843301811d7e1bb80688ebb043c0594753804e158a237c3770ba6078a0ffc51d06e20dbc0ff851d08dd1d1e587827316010d761bc800b003e0d741db843b090a24dc1a247458e32032a3a0c5d306c10fa607880d681b7036c240863e85db0fa4176473b801600443868737801600446544397802e0e5a39ac5eb08e11cce29c82188e5b29a4211472784121c7418081928e1b17fc659470b87c21b0a37dc6fb002a00440058ca28df71bec66b80051abd1bee006800719551bb68b182808dcf141c8b746d38f321eb43754051836a0142367c12d0876037a364c5370d731154351c423099f107c1b98b53099e12a458780c08857115412142d186f210aa090c2d1024112c62678405018111be26a813a885b14740d2881b085a041423784b109aa07fc060453f871614b429f45ab8a3e454210dc5250435024e23c8a6480a314bc0c7839f02360144208809288ff0efc2d544718a6211c20a0c01514fd029e292817902ea08dc0ca80a708fe10940a041c38862070a34ac3df077e0eca020c041030117b629d8190882b1abc2b9811f15ae17b445f40fb94e603fc20280fa8747180c2ff8f6485b303c4211825709a60b8a150c0f100990946886816681a7034c05b80b516521a52026c053009a10541d140fd81e2108420f80b7016a114c16c84af04a20a8407e469585b2094232cc3810cb10bae30182ea8d071814333c5ff2125197630285ff216d196613286e68c3b144c22c863e8bcf121487145d3887624f41a245b1883e121441845a5a15a148c7d84561877a28422aac19d101d01fe22c807f14a9150630285ff20a9143e22b809a8a17180c2ff8dc68a0b10dc59c44fd8c06415a262c4c51e32115c83044c588aa116478344c193b202d2173c2050da629b2036c2e70169010603680408137026c211447b86e62d4c06144718d5e15cc2e9421f885a0e344244093843e024a226c4cf07e1104e1ef8021221d0fce11d823f1e690f9e219842087a317fc7e743cd8bfe4192154c51d21da227415487830f090f1e269814a8757114421142cd801e077c1e085df059900ee29d818f0322465425c82fd00750e9628a85170ac10e5e0058011194d0db61f081f90db50d9e7c185fb1f010d4e2f38fbe869b3f5c0d08f70869317fc7f0433b9a0a0ddc683433986620cd66828d0706ee342a198caa1065f0dfc1c08fe88657098c1328e7086533bf4784838119d50c8e71282ff8bfe397a179c4c503050bb61f380c085d717fc79642e385fe052a16ec01721a50b2673a823b1e910aee759823b20190a7674a823d1d89032601380c885230ca41978252851f10dc017428d8a7644d45a984cf0181049607880b305ba)) (q (ReplayFast.packedGroup 6 0x1bc21184790b020dcc33983f280df13b420d831904160ac489782d500dd03de0ce841f0842124418c86af05c2095407b81271172238c12282c885c31084147806d0a2a0b843be8676863306741b985ff1ec233e418c8f62919b228c2718a5508b210dc21784790846160433988c3033a191c015837307e7095445c83f305e608cc4da43739e8e33d418c8f4486e32324237889306e211540ea841f085e232c4e74371912611bc46480c388aa1f1c1b88b5306e6160406383e70185231e7648027118d232e268858086330dfc1ec83188da745f436987e48fdf00743f7482583b22092464c46f102e21f245dcecd0bfa3b2a45cce750bfe39ca458cf5f0c0a3d0a237c46f10f922565ab84f490fb19e42cec6050bfe3d9a2c9c3bf0b3911be45d915508de164c29347998dc6436c3aa887c8b2715e42c9467583e211c2237c4ed112622ec27188b1002e11bc33a8799077a21cc2f3887e8f33005c392cf5306ee1fcc6fe46759eb622e47a8446fa2aa1c9435780cf0892116408f859108e207c443f88c308de280a2c8c5150b22102406386748e4b13b446181e38e4a3d8c7aa8f4700560ddc0f147258c8e0f64392478d8bfe3d0a237c0170eaa1d343cc878d0f5611bc44a487f804e00ac763459390fe164a463cf431eba3b2467b823d118b098c12848c39e8617fc7ae48bf877e22f60088790917714f449384e31162455444e88a90c8e00ac43984ec917300ac43948b584b622ce22c91208c8f191c7ab48b1912622be2819154915b08f486d48ab8bfe37d244ec89d060d22a67a7887f8bfe3cf20dfc1bf10fd0e0e7a18f49070639ca3cfc0b5086e07045a48405043a113c3cf83e7018121fe1f48a4909b221fa453c0e109810dbe29089fe83832d241c681c106dd228e290914891430ef4018489f87b60d7244ec5ff1e89226e1c0801d0f9122661df84ea912f0dd444b41e383c608f43a48554912f06543bc48959ea23d5c79f823d0aa9133e22b84ce9127223c1d1c3a31e95224679b85ff1e75223e30182298bf63d22092c0e1096902de0788125016602dc4eb81d681f703ec05d415b87c207e40ad41138376044c116815e837f1d1c3bc8229053606fa446c53914aa09ec03f84230c8214642688671139d21b60f681d689a7134c12b45e386f2178a07ec43701f912be2578494899f133c86344ed89da3d020a0c78f02811cb61258ab885e3148417846c586ee194600884a28c9b0304176838f124515861bb85608c730ef4326439d873a21b223cc5310d5e299423c8580861f08ec187408d811a013a1b0c3611b15181e1bb87f28b2b18147ef447584ca098c78c432b8656181c23a42398d8a08f411c8650880f181477443898c0a3caa1c3c02b22122eea14ac2950e590dae2fe8e9081b30b8c06c436980560dfc880859486cb10cc1b540c3880e030a05ac43710260d441c6834f086e113c22b8351070e0d941b48765018212bc05a436b8a6e18e20bec7610f9e05f41b5434f885e0e2410e834e911717ec72340e39a56038c75648899a66038c75a46158e722b0430a48879d5e077c6b14885a0ee41ac340907290f7177c6d54411886e1efa10fc4110816087a3fdcf171a62038c75947bf871a10141a88a3d008910161c387bf06a2144c20287b28f9741f47ca81df1b690bee3fd82fb0f9521b61cc80c0901f3bb470c812f1e7d1e260f587388ee310cc24884208ea3030406384530845179e52a8459084a179c21146fd8f5e21b2326c4550b620752146c53b083e0a3421146438a72075422a828d083d05fe006800f000a334a05ac0b902fe02d231fc5950dfa11aa2eac26b0d0d151e008801909451226244800f000a33ea244cd7d001232aa235c19f0a8d05fe151817e8803066c40741a7834e06a404f433b8a5217520aac079067500e62358155080200e424441e583ca12741df83b08c431a1c3ea810c89430f84426449d8942060624e81810a2614543268d7a83030604281849d0c27366c1f5c5fb1b310d8e07880b486c317ec6c442cb80421b8a0c0c49d1b32060424e85fb1b35078e3cc878d11020d820c0c887030201fc24e801703c60fac6c78d7106ee00a43b885e283c7109400b81e2855736642fe8d9c83c7107c21d8617093a1d441f582cb1b1d060624e8d83093a363c1558181075e1d543cc878d03c6005c23741e3855606041d7874d0f561d543cc802b033a058424e887b0dd2221429e85271aca10dc20f843b06c636dc1ed8d50830312741f5849d1b061274443825b030200ac6c74181802e06746cc8d8f06ee06043a1878902ce178c3098a9108dd0606862818103e217dc86785150a260ddc0f1835f0a92151c21d83d70c8618842ee85b30c7e17546e24887893a1284442c5211b1912866ca849d910a127428985150c9a128400b84e0910b12842ff88851b62140c44148858bfe137c6dd83770fe63552441c6031b8d220621d893d0bc51fce01287f28c7311ec31c487f81e21d1c0298229037e0c7c0a5487d845e060a43dcdc10a4236923a8cd9b08b235c22f4ca4715b20dca2d7c43b0a3712142bf450d83f2165c3a8884c8543070c150450388aa026a155c3070bfe0faa08fc0cf0d5e047c22482ab0bd2031a26fc5ff060d0fae6ca851b1b250c1e26f850307d60efc286887b060d14361f58503077e14322acc12d07d1) (ReplayFast.packedGroup 6 0x19348a04157a00e364c7f68695077e405450f914106ea087417689228163008c37187490a8a4314058819d0306436c02f832b0dd21fe486e902a8163008c8038e8b1de202c46c987bf08ce405a058c0230a8a431402f8fed203221bc2ea87c3202610ec0fc809b107a4052050d0c708ae133c01a8485083e14cc21280230ac61ebc050859f1b2e402c7f883bf048102868038a85202901660f28ffb033a301460085770046198c2a286e30996436c86287491ffe280c0c181651b1e07c40fa81f3051207640ed80b103ae206415682f906363bb4407826b0142400c0ab80590d5e11c41168842863708dc2bb80b70145017e0ea84550636017c20f4855a18e115c078885509260b8a42ac45704ad193604d844f0c9910b608f912e83cb0794216857711da0bc6429900083cb008c17881e50ac61b6430f870d04e603740d2843b08aa215437e90d51b19215677985d520411c36011870d1fd21d764378ffc8e1b008c2b187e7124e054c295900315fe3ffc0fc85bb0c461a920f2c2f1004615dc38680dd020a069414b83d7088e1154227875d05aa0bb417d848510aa07945428ff090ab008c879475d9d0a21cc746470d85e2008c7438fe90e1a203c2a2886f220a3ff40a98aff0c323ffa386c2d501e2070c3a884c10742363c21287790e8e0efc1a3819500ee1e2c42a861f046e1d7403042f19ff209cc0d2843b08aa3bbc2ea900e853f44bc14f86e705e119de20483ec895b0024007870c84171abc2b9820b075319dc25683a8912717fc69847918bfe34ea130c573044d09767268e210f22396a037c02b0a8a17d43eb87550e9241fc62e8f15033a0ebc501883f02ce097413081f100de3ac411b80b71a5d1b3e803900b033a1a5a03ac02b0a8a44141f081f908fa167c352871f00ea1b3c78948918e924024803819d0ed63642367c25b0d9d181e70b86071c65223e70d888d8bfe391a43fc5ff210121ae301885d8bfe424241acda920b63fe4228905e904b06743b947bb8b3e401c35090828f3b180c8464791833a22b2368c6d115322aba3c6c46d2015128e181876b0946225c68f477d804e162a3b3c2630d0d1d362fd8f8c8e87098c3524125802e003c6c6403f824a00fa2acc6031db512361f081f90f76123412d85588e4f05fc65380071ab11c9670585fb1c111b3668e819b0dd2414a35bce1d0bfe393a353c8351c2d119e21284668083005c015819b060a0de4020440388061f72220c4410ba91a5e29881308cf30ddc056c02b16ae15143ec80ac8ce7180c6ee46719c6a180c70b46479ca2180c70e461d8bfe36c2303c23d0fdd17e600e8cc08b63009c787459d8c0636ca2b7c52b0a5241d22a8cf090b3e37a2271d0750c063ffa265cffb0b3e3862257ce1908da341a24ac0230fb911be13286a488db066c39f86a688a308f43b34405833a05321f9c01710b90e0e11e882486e3121486341e3808e0dc40d8c4ed008e06c42718373112614dc29881e30a260e0c2ff83f3080a20fc45c43f38a260fca1c1cf3d051e3d1c0ce83830e8643144f48df4880b00ac0118df687e70a3c7a743a3877e431c22b85b086e706c44614371912614e444842f580260a4a0f7c40501c906c6023888f0a560e8a08cc3d9052503f61bc82c8818715d410282e10e3a1adc54640478186011c2ce40c3808e19e2035c575040a06c453683d505020c7417a81ef03ad011e035804709da15dc27180c3112623b41b78647023203f42ff8e011ec60f6c01283190526004c45c41198d5e081408c8471081217e207ec0c300d615dc02388930d5a191c6fa802509da0f6c4768f431e920dbc271807b1e8e03f42b48319117209541228a26818701ac06188928587081453686ed05850c6621b841f222a10ec24290ea818714fc06142f789621d8407242cd856e0922044c0890f161ea44e442c990d60d7c212879508421ea43ce406b80d621f2149c71f04731f54887406b912622a402382e709da138c00b83190c8601ac1b882cd05ee0ef416488790f220f5c366829280d71ab432180170af2191c1b982390bfe01aa1b9c78d060d0dc67638f53030237da18cc4ed008e138c00b853d124e190c356889d077a191c43c88ab1c010bde01480251bbd0bce2a8847085cf116444642e18aea0b9a16ac49108690b363928f5a85933b246fd8181804221ba035c5791bea0f6c03583bf030108e67ab86071c0104de102856f0a320a34227821d099e44fc190813707aa193406382810d2e0bdc33d420f8012068400c90da808f011c4484131a18a433c357857300562eec08b825b03e2448426585da81fb3d142ef8f4680df00ac0ce800906fe1c9c021846b0a9211b41078238808f0dc4464846f112601bc27186471162067407e8679026210dc88a841f0876114424a8a3d06a20dd40238263117503f652a8459086610bc21188cb092903de21b911514aa107c0368451095d01be4498371119211bc276806f09c6228c461864701ee00ac0ce80fd02620e0c73987ab0026000a098c8b90bfe132476540fd886e445420f84850926124421d8449073a15fc1a884ab082a37d42ff8f611ec60b346bc40f78056067452a845901fa10bc21185810ce2146404b861d04b60ebc3a688b90f560bcc1c1406f88de224c1b888c90262228c27684e3119a21fc463819d0c8e03dc21b8433085e))) (q (q (ReplayFast.packedGroup 6 0xa2616a817b10aa070c3a881bf0732367a084c01700461da414483db0212180c150812f04c6065c0a18857087607c420f84310f9e005c15787350f790abe2ff905285431da414bc5ff1e050a263b4800f002e0b543018289054204140d2815707ae1154827850d1e090a263b482731b3d02e604c802303b6016404c80b10172008c2a290c50c4a1e3c16a817b0c060a240fa8297055e055c208904707ca3c02157c0230a8a431415980230dc61d2477e8f091ae603a40ce876b1e150a5e0118545218a180c16a886f055e055c16c85ff07ca426a0fac29703e90b667948f210a0614dc4ff42af8046151486282af1ae60ace2ff83e520c90abe011886f0c4a1ebc16a8695077e1f742128421083e13042428493087646041d8876708ba0f5c786842d1e150a2616a885501e2070c3a881bf09f20dd41cc80d908b240e41a183bf1b6502e601181db0c061da401186250f1e0a2405c886f0542069421d84550ece3c12150c769105102e630182d5054203740d2815708aa02e485342a1854214ac05c856e854314f4318915485131da416a827301e2070c2608751084a13e406c8459207218dc6d940b180b202c4009800f09c9065e1ef850c8163026402c80230162076c0118545218a180c0cb828900be0f341f2883f1ccd0a5e0118545218a18943d78597150a154424281d48513008c2a290c503ea0a241f2883f1ce10a26833909d1e3e14cc3b3822d88761a8a0fac0230a8a43142cf85971e3d065e312860300461b7431e87af032e116452a8097084610942428a8500be3a944028dae832f008c0cb822d107e3aa40fa8ec0845b419c84e81f58a66133a0cbc59f150a0dc483340b18046076c2bb853d004602c40cb805f00fa23b42ff8199a06e21bc1834197804602e430181970ece17fc21d81a520f1065e7948153044e03be792886f1e0902e60118545218a165c35285ff0fc102c62bb82730162116452a88ed054102c601186d90c3e151486286250f5e02c4301856f1d5236cc49390d520dd02c61ef86a1076636cc1dc83bf023640e204cc059004602e404c8017001e02c407782411aea04bc1318db507ca17fc3aa8699019a10ec20f8437208103be6d0828f0a261e7c31440b18ed220da04cc0590172008c2a290c5013202c4120807507fe03bc2988131033a21fa077c0230a8a4314077844107ca420a077cf131e3209941d740b18046151486282d5016211f40ab83ff0b3e165c78940b18046151486282d502f621540e181bf05f2114c0a787508133008c02c86dd0e3202e404c802d051202c4083812f04c61d9c0a686490bfe1aac0648621087a06640cb81f518ca0abc07740b18046151486282d50aee070c08480b10ea20f5c1d087790e8e065411682d904fe1dcc22c81f106764232144c38705123c1c17181a485131da429e80230dc61d24312878f05aa09cc07881c3206213043a88da9084a128c406883520be18bc1dc85ef0706457205cc2b30aee008c36e85450dc61db48628297017201d415d83e907fe14c4098819d1d5a3c4c11d8263051208d21ffcf1507ca41fa1f4c6170aee02f404b806e8577151486282bb033a1dcc41f8eb48577180c84140b9852e008c2bb80b9020e098c2ff862105760a261568288820f17fc78b40b9852e008c36e863d0aee02c405c84590dc61d243ce8153020e08ec0b486031b7a077c84341079d66221c0838d628173107c211842509260fa411380b9048502c60118545220a0f84058429780461514862829707fe1a3c02f847d9e0e0f9482c43ff852e0ffc04b84530a6e133a229d05d0b3e41621ffc0230a8a431436e863d0f760be422b84cf083e14cc21283e99b72201475842f9a0c2209482c42978aee0be41c38f070636140c14b43878bfe1d9c21d81a520bd0c6e3018f1885f3008c36e863d017a09cc74f823b1b5202a4212841f05c7180c26242b38026142204bc45914aa025c53242a184860acc05cd18101b1016602c831b01720a8400b800f04ae3632150c0b903ca0162120c2d50aee03c40e1824109821d4457d82f909f219f420d82e282130b542bb81c30ea20e843a3877900ee0b640ca86db087607c41c380b704b60ffc04140b98172003c6c840b980b20c6c01185450dc602e480380751122067436780e9201e19e47f540b985aa15dc011853d0ed23fac1508eef08fa1104805900f0fea054c357858f0af612140868109055a043c48f80b9084a129c6c842a18ed23fac29e82d5004603c415084c10fea364421284a70b1d0c6e18d800f0026357218dc1e500463a2400986e30e920c6c803819d0dd2403218dc01300461b8c3a4853d07d23bbc23e831b20150fa629e801300461b8c3a482a106371fd4806858f094a3642150c0230a8a44141ac8aff201602c60fc865301610a262a290d7218a076426390be84af10dc88a85af083d09060bd8257048206fc229839c84830d640bd825707d20a8421d81bf04b61f320f7c3750f8107961ed80230525076e1ed82928163008c1f0871f0d4a10ec12d80de80b3016400b800f0026363c6c684111ab9028621b81ee80b3079402c80a10161055e8a0821d03b502c62bb80230ac6151437187af0f1e43143a480b105aa10440ab819d0b3e280c0b290db03e2076411b81d7056e12d40949181017210940ed8ef51b2e402c2c98ff083b7) (ReplayFast.packedGroup 6 0x17fc6e640b18bfe38f203ac6031c7d01be3cb8df280b300fc71c803f00be01064458e48807f00fc02c84ad109500fe03a80590046158c2a2879b0bea431401f80c9028602e4020806f07b61b5c378843b10261fbc11e904880df008c2a290c50172066c5dd825b029a1dcc2fa85630f36010423680b10aee10dc147806f083e144c21d81310e0e420a05cc02303b6008c2a290c5017234ac697819d07ca0ebc3b98ced04b622cc69941438046151486285f50ac61e6c3b48143033601043b98bbb029a096c0ed80b19dfe02c445990428287008c0ed8892819300fc02c80c90286008c15d4143804615148628143033207540fa8533099e45540ad819d07ca1dcc2818cf282b7180c0ad41f582f634d41a683e50ee633c40628d3c83ab008c2a290c50b3e1a840ad4199804615148628d21033a167c1f287730306349467588b51a4d050e0118545218a02e46958d1f1a5e0f9429984cf19d9032601f80230a8a431403a80590a7a1da4064819b0ee6050c0cc852d22aa1fbc11e830710de140c829419980461514862819b0ee611b429e856f22aa1fbc11e81988287008c2a290c50192066c3b986e30e92050c29691550bfe140c84841438ed240c4200823d20bd03263b4802305aa224c06480dd0a5a09cc8aa81430c06075422a8a650cae154c176878283ab34e44378d1c8287008c2b187af028607542428a850f2103260118545218a345c4378d2302a6249c692852b0d420aca01fc0230ac61e6c03a8059007e0d6406482d90dae1d6c21d881306620d6419a40c98046151486285f50ac61e6c3b480c90082076c7f540c9804602660ed8d08807f008c2a290c50ac61f6403a82d500b2032404c819b03ea15dc01f8533099e447c281820f043a0bb4344863e841f3bc486e9018807f15dc236819b00461b8c3a48545218a17d480a820f14061c6c11b81f103b2075c01f8d9683eb066c01186e30e92151486285f5050e3fec2b9820f14061c6c11b81f103b2075c6c7803f856e01e401f409980b201d406480230a8a431404c40c9804615148628769019207d40cd830301ba14b413991550a060cac4378ff521ba3baa195cef321ba408218dcff110de4072181c2871fd2054c3ae41f58ed203240118d071a0a03744378d0c8193008c37187491a123fe406e900906063642049c05d083d01d603a809300b2008c06481db004607d415dc19b0f3107d601186030a8a43140ad83e5107e336466880c519c1056e6908d37018a11540fa841f08f234d2064c02300ea076c0118545218a024c064819b02b60aec34f825b0636168429984cf00461514862869f041e0cac351843b0e8a15f218dc0a3041d0aee37187491d161ba480b415b88da066c01186e30e923a3c37490248193008c2a290c50126016404cc0991a1e341c6858533033a447c267818319ce09ac2818d128133167c685407581260164011815b0132151403a82bb0c2e03240cd814d0aee1a5c037c0230dc601ba04cc05901310b66011854500ea342480386cf0952403a0adc0230132151437182bb218a1d24064819b08c23a7c75680c507ca39a2064cd2b107e336a05cc46d0b3e34aa04cc0230dc61d24684819b02ce3a24122900c8127016401180930132076c01186e30e92151486285f50c4a1e6c29e80b90ae61fd411380c90082224a05cc0230a8a43142fa86250f3602e4449846d008215dc476903e8133024c0f28098819b27a40ad875508761eb421184851509026604980590a7a008c5ab85450dc61e6c2fa90c50e9202642b987f50a521dfc06480411a11032668c8e99019a157a058cd1908da40fa04cc78d1a11024e29e8059004602c437187490132032406e881d05b21fd43018093073221bc15742d9903a09cc29680dd0706050e0118603028621bc7828197209d050e16c8197214d032601180c90ae6054c294877f0c561fbc68b886f1a45032631286030f5e0acc064843b08b21d9c675846d1e19032601186e30e92050a04cc0230dc61d2436e8719013209cc40e833b01260c6c09782630bfe1fec064433b903a14b41c180b9817234cc236879c8173008c2a290c50c2e1a843ce40999d3e347c0cd80988163016405880b9103a008c371874901ba14f402c833b070e1fd4049839910de1b3474e439987320c1a049c4550856024c20f43999d7a033469c43878a5a0e1c1c18ff4870f14b406e802310de0e0c853846d1a710e0e22a81d50856107c283844d13990cee011852d0a7a4554171886f05f317ec7f942e38bf60c1a16cccef08da3c8205cc059017214743fa82868567349c2369074850f12bc7ff4143884612145428ea51a4a41cc066c19b0dd102e602c870d016302c4139852d004602e4066812f0dba1c6435181098876115444480ca819b09cc7348ced0fde091478b40b980463bbc2a290c521ba066c68440b19d3e347c0cd873f0e920266374905e80b3008c02c809901620b5405c8017021203341ed82410c06050c21b9115083e1214249843b08b60e74143414387b60a5c0978263032e050c21d841f055e11e43de42a18ae60a263578531103e11c2066c059013202c405c8109001e005c16a80230512180c1508437222a0a3c20f84850926144c21d839d0f3e0d441dc8d73025e098c06688610e2d0a8616a82a1032e20a40ab86c9209d0a8677e86c91e09)) (q (ReplayFast.packedGroup 6 0x14b41028a6d0c8617a4109806a808b14b441682210c8614b414e8045050607542cd86610c0642ba141cefb0302408a022c52d091e011415a8833050618045a28cf2850714b467882830cca1bf2022c48f0566166c20980448567180477c429d853a13f47fb429d891e0a7415a883319d22d14780429d9fe2104c7754287856a20ca141c82d1e4109762ff8fe4848318142ff8f2e841f1814106c5ff1cc1053e29d814e8417181430190a283eb180c67980191be507be30281d58c063cc20cec23b0539066630286031fcd057e70680211db9056e0ad8cbd0042339a0adc019003637920a7c78502871ec422783f108120aa209fc3770d8504c63e88ef8823f0be47fa410596ae1f9c3cd802b07b22254861910f13960fe425d848708be110c36386c10b6d032600b80131d3102e61df8808815b158c3d783bf0dde25943ee40ab87be121488740758ae61abc16f820a805b00b40f140599fe244bc7fa40458cc2407201fc3df076500b601f802d008a01640558075017200240cd802b02321b8c2b185450eaa1e6c0568437083e10ec12e87070d2e38743b98e50815b00ac0048545033638b4718837f015a1a5c71a40b9841a1fba055ce4300ea38ac1bf8009033600ac70d80b9107e02b46e98e49086e295202cc045005a00fc02c87690c0e01d6015805f86f200242b186e50f1e10ec49e85e280b301d40228009033600b4015803f02320164437879902321b8c70b87490a3a1fd46ec86e91cb50116016802b06b200fc02f80ab0192005c00781051a9a1a9c21b9115051e0c6420f85211aa6011422480c7029e0d4409f8414808b44542498437083e0a3c16a87d308ba0d2c2838044820b032400b80ab007e1da435340c98156017c016802b007e041444781190dc61d5408f8131086e0a3c20f85210876032412e871f0dca0f5c1ba841506a1047e01581190286032412e912f023e033a0a1c86f067a1b8c3aa8e1f02be0f94725411f823e10ec1fb41058ed2223c353802b023221bc02c40ab807e02ac01f805f005a00ac082814302321b8c2a2875502b603240cc8697033a1ada0cccdef1c4213247264131841e379a082c03f005a00ac03a811900b221bc0cc852b102e1a9a02cc0590a56249c70f85ff1ca9017e016803f00be041400b800f026209040dfc80b197904c63b48d48820b017c016803f020a075416a81c30ea213e4015817b0dc6151408c8755037e0ba40988697199106fe07881bf03de03620eac03f005a017c082802b1c86386c0ce8798820b00ac16a81c30ea207543b48119020a385c71881531c6638bc2288d48820b00ac37187550e920b540e18751020a0e842bb8779032a09fc4ee8bbb03e2076412d808283ab13e46618e1b01e20e8406c87790dc611640ca87550ee63922082c11910de33240a98cc680bf00fc055803f005a00ac02f81d506b2046408281f508b20a0c14f825c8507025c71841f5805620840fa8e51107e38920fac6030bf6388a098cccd197a0ba43b94105805a00ac01f85630f1e0464082813114aa116421280cf068a0ddc7264131807e00b401586e30e9208342aa8646820b21bc19e8e4b020a067409841d59ba6390c41f8e1a80bf00b401f807500be02ae00780131a89017e01581190156066452a8459084612443fe8573044e017a0ccc8030ae6089c33840ab867a00ac08c886f00b214ac52a8459124e108c729849100bf299432b843880b3200c0a98826805b00fc02c801d0336002402f802d0332075437180ab0eaa07d410785050191083e70b83e51c5907d66f28de70ee607d2055c0090192115420f8425015507d62828df283ab143c22b828f083e109435380ab8012066c00e85630f1e02ac3cc8e1c833300fc02c805f0012007440e80dd04e601d40af85630e121d2435380090dfa100470f823d1ca9057e6f3886f1bd901d601f888e805b017c004819b003a00b403a805d0dc61d243aa815b08c2007400486e30e92066c3748e2282b7372c6e683e51ba9050e6e98deb1c86132470d405da18e115c249841f01b201745b4831f078d01d602f80090336007440e80dd04e601d43718749020a04c42308e1682631b8c3a4886f08c2387a082cdcf10de375a03ac01d1ba637ac70d823b1189017e70c87ef047a38f202cc03f00b2003c6508013001e005c01f805f02b602846a4405f801e352a02cc03f02f60164660805f05d201d465c814d197901d606287b880bf330c40e80dd04e632fc66384dd10dd016601f805900be01d442a86c9019102e66f58e43080a386a03ac2d51c3238ec0ce814d1bd203c40e1875109f2036422c807480bf0b5401f830d10aa0e5408281a501ba055c1eb844f088e1154060840b0812057c0ca805f074a0bec24283b70f4a1ebc3d5875302ce379411e8df080bf37ac0a68e1a80b300fc02c80b9061a00d402f80c98192191c0ce814d0bfe37c205cc81d0619016601f80591c52385c02f883080b302e401f80590286017c0cc81d5026208ec86384570926107c06c842501c213cc6a7819d061d075606483a31a8d066601f80590286056e02f8820828737446a585b51c7904c63018e51099237ca064ce251c3a37940ce80270dc2437205cc059007e05ec186805f01ba09cc1418255041a0f3c05c80c910de0ef40138a1706223792064cded1caa1fa43be40b99bb6) (q (ReplayFast.packedGroup 6 0x3fca062c53f01890376022811c815700dc05a81d50156381401b80b503aa175c055c0370046037405a81d5015614dc22a84cf02ce3b5c2b183df03f21a943f383d282cf06c422a85370046075409786e30db21d54892817d1efe098c0b38f890a7e2d240ff417d80460f7c30c41678a6e075413181990a0627fa055c0dd006e02d40ea80ab02fa07bc0b38edb006a3e320f7ced1006a3dd20b3c03704ca02d406e80ab02fa07540b386a5006a3e220bec1d503de180c0be8f7e815700dc06e80b503aa008c10e82211db63eb405590c6844307543018ed108ae431c20f8485084a1cbc6bd421d806e037405a81d503de00dc05a80dd04d6075435286031efd07be7c187431f590666011886f0d4a3e9206ec0b50a6600dc0ea80dd223e381430185031c15037601b80dd016a075410d8533099e07bc0cc821b88aa03aa0f7c5591da106660ea81b1033210ec3b385d51f05066629986a281bb02d440e8533223e00dc0ea850303de02d406e8037004614cc26781d5033200dc05a80dd03aa0c0c21d81b10b361d9c37e8f7c83ff33f434f8fa083eb414c43790aa83df1d347c5419990de3b520bec26b0d49059e76d846f1dad057e0f787430cfd02d605a85370239056e77d85fd1ded04c681285fd205103ee80d85fd202d02d635c811c811f0e447c0405d8d4a0c6a022c503225500ee1ef87af0fce19b45424039816a445425587b2806f0174321805d006e011401c803b0bb204ec01dc53b04320584267808f02be059c098803b01f6086c0ab819506ea056c37187d70f8a15248138645204904c604781670a76133c08f886f004204c20b3c53b043221420afc4cf20263bc4010886f097a4552047c53b0432133c335815f011e00ec07d819506ea060417582cb0fae1f143018136811f14ec267808e82bf14ec2678157011f023c175802110de1ffa047c53b0432060201cc05d006e011401c808e81ff21bc7fa4071a09e21bc853403981fe176407f853b099e00e445181570262057c2fd82cb0fca14ec81380712041057e16587e50a76409480f807187be45f40f8808b064100e607f853b099e00e409880710bf600842b187af1fea051e81386951b3501c601085630f5e3fcc81286951b3100e607f853b099e04c401086d9224a1b7438c85630f1e0b2c3a4853b223e026c196843b01fe051c2fd8ff5183e3e0c40481e3077604bc34380cb04b60a2c2f6913f032a07c40b386e9048e01c430683dd00720d120a3c2cb0fae14ec88f809b0876133c81581e3028e04bc343825b0c46186c2f6913f135a06542e7868b0a9103fe07f813a82af447c258809b05b2039209dc60305fd03fe29d84cf22aa078c07f809b08760bac343825b04ce44fc0f8824707be04de2ff90b081ff14ec8aa821d013604dc17b8526811f011433780450cd500de02e853b008a047422a87b50a0603fc5a98519011e190401b82711545023e26d85c707e1022e29d87c716920e343cf844f14e602341f8808f0115047632e865e8227408c2fe901e81d711e420f40c588aa14dc0628485083a2c3c219847b0b0103162b187af08aa443c1da83d707721e0c1e2834f01d60d9202ec6c90be100d62878035051e017205dc2d502ad02e6301868c814f181412e4045808a2bbc022851f0a5a45540be80a7008a02e40af80c51f863ecc371853f071602ec3ef83b91f7e047409d40a7817201140af80c5022633fc7dd8fb30a7e0e2c05d86dd000631c409d863d0de63a042cc80a6817302e40bec0c504e63b7205cc0450226105c062852d0172360a062c04515de011428f852d22aa03120afc11303fe1e04707411d8bba160a062c045023a044c0cc80c5080d04760af80450a5a07d429f838b01761fac08e813b081e05f20facfcd1c1e0a1c79c415f808a044c20b886f0b2a14b44164045808a057c0fa8221052e20741578f74852f03747be422183ea088414b881d01ce0abc775429781ba039c779422183ea0374110881d052e0abc70b802112be34140318d8c855f21bc06e822101ce056a14bc1f5052e037429688af109d0a5e296853d060e45520fac2af103a039c14b853d0a5a039c06e8221061e190c0fa886e855f190c188853d06e60c4c40e852d22aa026c21d88310d0e099c157431381ba08842968643077a1bf4404859b00362002188c0dd0a5a22bc0c0430f89be45520c0c6030bfe42aa0afc181008a037440e80e702be3ecc4378fba8303011406e881d01ce0c3c7678f6f1ed60604701430f808a207407380dd061e037440e852d22aa180c2818fcb1fba0604709430f9dce3b7c772823d0dfa1d2c0b481df1add0c0e29686a285f7149430a42ed80221b42174c00b1135094600e825082bb0a9c0ae42df802218ca16cc42f0ec10aee00c8744856714ac41642a9872e122214ec00b155d0a0e29c831683ab0584016414380161dda035c5ff1fb10116022806b03aa14fc296814283ab1e14022406b808a01ac29f813b8a5a0aa2035c38b0a3a17ac3c2844f0275011629684cf008a01ac02281d5042709747e141d58c0a011476e8fb303c6123c2cd87af0dde360a0a7c5cd1c1901be242842280d738343028e14808b011429f814f0f0a115c03540458a5a078c267806b008a14b441682210c8607540378e270c06398a037c06f0c02395c666801b10dd07561898e1680d7) (ReplayFast.packedGroup 6 0x35ea052ca6d0e7a1b5204dc011001a3a12045c11101490176072823b01cd00e600880ac806f0044397402d805a00dc057808a805b00b43648037013600e4016c03700ba00b429291550a6e01c6022803480bb02d4057802d006e032403880af019200dc27680bb004600b436490431e32423480780c500ba431c3528eb5090a36f4119910a819300dc057802d019200dc05e80af01761b24821900f211a11d435280111b7901c62998071019503260388034818b00b401b8015002235d402e8d62817702bc01b80bb0d923f4a05dc037051a115401a40af806e0116301864e805b00b401b804501171b247244045805a00dc445402d805a011401b86c91f3901160168037227500b601680370d9200d642e900e805b078c30b811d005a03cc01a4039806e011201ac617005a00dc01a80bb015e00d401b8039051a022c21d80c51dde3a2415d8d08818b210408340af815e036205dc0090026003c65784111ac5026e84a85fd2121011630085fb212500b60168533099e00dc016809b01763de47f58017006e3bbc7bc8fb71c36078c0628045201d031601186e30eaa175413590dd087627ac0cd9007034a342205dc0370136190c327900e813700dc4478605013600b401b80c5017614cc26780d8818b00dc1ac8603098a0a3205dc533099e3c6a04dc037005a03240f18f87018a14cc88f809b0a0610ec7ce82670d0e005439d80bb1cf903260f18605005a00dc06486c901c214cc116868681c3099c42e40c9802e0024064904501763462065c4cf1e3100b601680cb006e192a065c037005a1b2402040c58c0a3e7a020c6050c064252016c03702ae010444786c9005a3e647bc8f9d08de3db2016c6c9006e00b2057c88f00421b8c3aa81471ef23db42cb8f98808300dc32180410a76133c146803702ae0d640f180af0a7615dc146844f088e10ec3218687018a0084097859b04b60f5c2a287d90bda064c5398715032a080c0e883750a9a032c1a0872101c2124420d80c709820e3c07181091182099c806415789e236840078f86828f07542d340d99da60754770402d805a169a062c6870e22091a057cf170bf61312055c147000e003465840a181b20312046c737015500de36480b5006e02bc01a8157011a02840adc15b000e0034654415b99aa00146ae4157806e02d4057808d006a0284301803a828f359c0028cdc81430b5421b9115083e01b4260844716ba0c9c89b408d806a02841c687bf085e023410f842f018e1d9209bc72702fe00240098ca281e714cc0ab40e7847e3dca072ce77047a3a0a01cc53b0f8e10dc01c80e4815f00dc07380af05f200441f540e7806e1ffc008850a80bb115c146805c81bb351c0068dcc81b3001c0068ca4818b33440028d56815f3fd40088d9a815734140028d8c807700ec65a800d19c100ee00280071ad500de01d80af01ba14dc26780ab006e379c06c82190c7237b201bc0dd0a6e133c055803702f614940e084dd0189036606e8537099e02bc01d80f31bc9017622b90c70926036420f850f01ce0172096c525051d02be01b80270156037429b812d043202bc06e80ab006e009c062812d01ba17fc01b80270ac614dc05582190076395437e8e32825b037429b80ab13fa03cc01b80ab01ba009c057c0c5015d03ce01d820e81bb00ec2ec803b027502be01d8e1710de387a01dc6c9007501c62b980810435017642a80f3015e03ba01dc03b00ba02ac06e803700e204b401a8137204e057c1ef81f9048e3d2a09bc15b05d504b6038803701ba02ac0968ff5028e057a096c071006e037402e80ab02b604dc09682ea82b706c40a640718c0600dc06e805d015601c401186e30fca19541ef81f90c4616ea038c0230dc61d540c1405d80ba037401d803702b6057c038803505d5057e813812d1df101c601b80dd00ba056c011856300e21ebc0af803f1e4a0ef4782415b80ba037401d8037004605f440e86e30eaa1f940cc90272042056c80c41998b2e04da0bec0dd015600dc01186e30eaa01c42cb81471fe903be0bb822302f1017607780dd007600dc01186e30fca017440e80350c063bc477a8ef302b70f7c308405d80460174132815b02be0c6a0adc5fb0fc103be01b826b01ba1a94301865480bb008c301805c81bb02ac01d8533223e149426782c7006e008c06e80ef0c063bac07fc86f1de50376055803b0a66447c29282c7006e008c06e81f50bfe03fc81040dd807614cc88f80370c06026c21d85d5045100ee01b803b01ba056c29b8455099e06640be8ef4833314dc2678455071205f60fc83df00461b8c35287e507a504b61b881f900462a1438087a7025a4314222910282bf008c36c91250d4a05f412d812d2205056e0ad80dd006e431c24280230ac61ebc542846882b700ec32d815f01bb00ec29984cf02b600ec29984cf048100ee0cc80dd006e00ec05584550a6e008c37180c50fca07bc7f883df03f207fa0f7c53713fa07ba0ffc3d30d4907be011886f0225066601d80dd006e02ac29b81990046098c35280c50c0a41420ccc02310de27f413186a50c0a42a201dc03701ba0664011856303de09ac813902f03f200ea0f7c0370d4a11a20a3c0230ac61ebc371875503de060c135814683df008c437833d00ba09ac81041838046060c0d8c1950e51066605e815f82be00da0b3cff70bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc1b7849b203504562ba87f70bf64062069d02901a64052084d00b0a6a15d408a87f706de126c08441158aea403c07c8227200d04262fe901081f30dfc0d040f787921ebc806902507b6011c378902d04c2405a01ec04f07ea1d2401283590b5a0f840d2819b00f61bc421d881304aa03641498375200e3a2429782450dd2065401e85670902229206cc0250232403204cc0250131034e2bb87f6815b422c82082212109028e3028ec4808317fc1ad400981460aa402080a30012003c0698605196d028e30280ad041a02b4020804f01a603e407b8109003e000c3c380d90daa0574051860300be38d206cce3101b2354a084ccc90daa0574051880081f303dc08c81b1005232e4173880081ef330c11c8e2a815b010402783c90f361ebc3c780ad01ee199c1ed85ff20aa0d746a040f781ee0472056c04f07921e3c3d7879b008203e406985ff004a042436a815d0146180c8489053015a371a069c2d5086e0a3c3b4841f0982144c069839b23050426845904d113e34ea07cc041009e00940cd843b07921e3c2ff8813083e04642128d310bc64102045c01f197101063028040808f0f6c3d1404181160104009823e8083022c02085ff1d890106027808b008e010436a81951075011e012801f199d0106045820f0116013c02085390a5e0094301867f0416350c1bf8108808300942b187af0a8a44141fa876f0e92011c012823b08c206540c7819103e2096c11a804104f604540a280f91e55045684784a11e350106301804101f242d2045c1370116045436a8a6d0536028c33981150daa29b414d80a3032a022c0278169107504560458115009d05a600f8800822b0454014801f1972036c40041158bfe043e72381191cb5022e027808b0daa29b4540819505360fd43a484610146043c049843b0c062c7c75a410f840a14d4058915481470814357822303fa071a045c04f011617fc0128eb30232201a045c04f011608ec01290db032a180c2ff8283049200d2045c1e3009e009436e8719011614e42978115021e07bc0514115847614bc29c83f50ede1d24012857708c2435c0ca81d90c0605a408a81f1031a0c540eb416986b23c7c67987930de104560128545220a0514301884d07c24232045c08b009e00942ff816921b606540c781f1022905a62ff822f046218847374115822a201a045c23b009e009486d81950bfe063c0f881151b8634ec0458f26822b009408c83e1048e3c5a051ce6b19a2028c736410f9d723b0467080a387c21bc2027c02d0146013c081d00501cb17f480040638dbe26bc03140e3807e41da051c04f00ef00b4032c5ff043901861df9032809f019401680771c323ddc7f481e30146341c6c78ff90aee40042da8e87009e3ffc29a8205046601840628a6d0daa1c8c05881d7035e149c05bc1ed04ed013e00b8695009e1ebc2cd8eec81473fe46c7801701ca3fec0c18ffd0dfa1a74031407780ca00b42bb87f71ff640040f18e1900ee3ff442986ad05ce126c081880f15fe01ec7ff85690b0d01de6c78e190ee21484147823301460954743812715fe01ec08888fe80cb07fc016806500ee078c051861d0c5217cc10f85ff016e13bc83640b78a42016c422407780ca01dc10f8d4b1b3e36a405b886f004235cc173859c816f36b424e805b0b3901de0f185ff01463a9c81b905f1c7a13cc2128421090a0a1478782e7108d01861028a81058215dc06280b7229a075a027c0f1077e003c1ef869508fe1e941ba86f90f0e013c1a38077084a038c030406580ca00b4314406584ce019412e40b1805a0b1408a810f057d019603282e70161043e5478676816302c40168626816300b441480b1001e0084056401b8042006c66040658a7244544518485001e00b42f283c103be0ed43d286f90f5601940b4810f046e43d2133c02d0c3909961df89c484bb00b4423425982323fc2124d0b11a7e06c61ec8009036108fe0048ce281b30de406c4239803e017a119c535223d06860d088c081130ef404442298a6a00cc114422d959e28844e442298ae61abc476871c844b0efc16842238ae60bcc58342218a6a00ca10fc00f0026358207ad069053a34a2026c39b165206cc02980f508ee013210ec60520f5086e1bb83791a5507de2d681f683ff00b42e241f7816a05f601685c88217123c37786bb0215057e0148562816b02d40af414d86ee1d0205ac14d0a9605f400884e1016907861bc83bf0fd905360f083850002152c18c814d1cf200346bd414d80020c642ff8e7f001a3602082c3d9005604145ba8b57029a1924887871f08be0dec3f3854303ee122c243856483c3152c0bec17d0a960784012872482ff10345a5408f82ae023a0bec1e102fe0b9c0be41e187b208e40f041f583e209620f7c26708e507860cd871f07b2381a0e0c79b0f5e1e3c1ae41b1803e0a4a0d2c0250211066e01283fc8333116421140db8a7209ec22c80da830714bc4934073a26201ca0bfc025005237820bec0250056380a0afc85b1efd055e30285ff1f61051e1d38a9b09ee0892084c3e11395039e00280e6820f0f8435e40f387c207e41b440e7833e0dfc5ab8b7504fe1f642d9846a81cb0efc17640e3821e0d8a070c203160503660088ac48197177c0f040c98a461a4a062c2b9040a0b3205dc573040a1c4c12482b710d902d600b80af8022) (ReplayFast.packedGroup 6 0x149401940b5842e05d2058c6490481023e057802d011e095c039408f811e181407240af8d06192a047c8492009021e011802b0bf101ce107866880df04ac000401b8052006a02fc139000100ce019830a80af1aa401a404fa1e600fa026c025060a01e40394033805a00cc2e44045890a0ec2019c0b5008a00b4000804d16da14c40198157053e15cc897843b08b211240078485018e15fc0f182891eda3b4c09781f4809b02d4022802d06ce14c4019808f053e44bc21d8f790a36003a022c17d070a023c05a8045225e013402780570a4e14f42ff855a80af44bc2bc855c809f023c05a8045225e013401283db009e003c242910f00221382027c3db011e02d4022912f009a1abc012802d085a033c37385910876116414985ff08e21d6419f8705093101367bc808f016a011489780250002013c026800f1ed23df424288a10afe1e9c21d90c52242299412d854f0cea0612027c3db016a078c357912f005a10b406786e70b2210ec22c84710dae07c43ca9125109a3b42026c0b50a4e44aa022cb6d06cd00260098118800300040048045015e0004047804f000200247028f7907b6011401280471ef6060c4378f7c808f0ddc16440458002023c0278001001238147bc8f75016a0d641198f81044217ec7c1829f007b16bc0074009801200042eb40098002023c004803d009e0004022873b016a06d436a404583c602d40c18233004a158c3d7804500fe003c24280570ae63b4c08682ad00ea08140eb4045804a14f4022886f05c63ea2022c53d227a156a007c6af00be1082004c04f000202d4119803d0bfe003c0228f9b16da01fc39d83db07261c140048ed8808b02d411980250ac6030c01a886f1f2900f6007800109cd00d63c7879b0299003e0078001011d003e0278001016a14d42b985ff16da088413085190d5e03ac21d8f9b0afe12141f3857a800300d4007803d0002351a01ec035000200f409240098d5e14e41ac804d001203aa01ec001006a004c007804f1aba10dc88a841f090a10ec2bf8d90800300d400780170002127a004c43b07c62a6a000c0350012013c01e85ff0c06004c00780011ad20c640748dc7010e370a01ec0350bfe003c6dd4035807a00d4334803d006a083a01ec035007a002402780471c2e0114023803500de386c027835915e20b9c05b8de480df011c01a85d8808f002403780470d5e15cc36a8205016206d438e40b780520a4a037c04f006a011c17385ff059e043a034c02910e5011e01a813a808b15cc29a86d5040a031470d8195036a075c70e81d904ca351a01ac045006a013c023815300de01a2058c535223e15b436a820514da02ec06281af016202dc0eb406f804a01bc0ed900680df00942b1878f06ee22043724069807a011402780991fd5011e0378045006a013c1ac8af103c601a402380ad85660472023c0250ac61ebc3af804680d300940c1806906ee405408c900680df011401e8ff1008a00f4027802501ed0116027802503b600d4022856d0a6a16b42bc804f004a17fc28c80c30159011601a804f004a00f40ed85ff0c06013c8208579004a158c061879b01b227fa01ac06f006a013c01281db201100d601e806f009e002401281e307ea0f243a4879b0f5e034c1f080f7026a2284803872303e2011401a824705ce3bba07bc1191fd5034e07b88a101a6402a07bcfeb07b61b7c6c640c38ac61e3c18383770ba61b92037c0c300de18142ff8603009e00941ac80f72112219c14940f781ee0ddc3f9908481ef0c1c35691550a5e4262061c06f0bfe002402780250ac60fd400187af0e92228406186d5032a06d417787cb13b9036629c852f211a04d484140c3804a422c0cd843b083e10942538dba80df17fc01e904b009e002401e83f50e92181403785750daa08140ca81b3036a06bc0b2876b0dda027c0ec8da7056e075a037c0250ac61ebc2ff904100b6368408c8da280b70f6c36f4051878213ea01ec03d00de01442908e230cd217ec02d8e2480a3002401e806f01b214d402880c30aea021c16140d99c36013c71080c31bca00a408c40c385ce1762037c06f0442013c004806f007a0d640f18af101d2009404c89cb20163a246c8837501b2119c8cb406f809e00f406183f500de1d241ed900901a736443b581950da9030e01e804f06b22bc4037c0250e3e10ec40980c300de1622061d0091b22403474482450985021e028849b018500f601e80d30bfe16b4107813b010e08a2069c03d01a6013c2ff813b1cb60b9c167811881a7223401ec04f007a02662c487d5163d00f601e8535006600f402780250daa06541fa90db0e9208f4127876b1b7500f601e809910d500f600480510796013c30185ff03c60d6403d80352102421401e908b05ce177c78b829508c5026629c836e80c70cdc688405f856212cc2bd403d87c20f6c84540098012212c01e4047a036011c803403d83c600f40278009197a386c02f88751c2e007c3e483bf1a8d017e004804f197a386c711801f0a8a17dc08c8e210cd214d4130836f1c3a126c07c8e24807b013c004803d07921ebc02f83db008e026403181c11fed018e1ed86f107921e3c3d7879b06ba3fb40c18fef00c6363204ccd0510f20efc654405f804a342402f8fea807b002402783c90f5e1f6404c803d01ee04241ed80470de2034c29a8575022a)) (q (ReplayFast.packedGroup 6 0x1643db825880b300ac29185ad0fea1edc01581eb0a46010c5fd8bff1e7a01647f68b570a8a12a43cd8d05157a05d40bc8e17032a08dc129875b0dae279c13f8083057a0df41bd843f04be09a40f9842701a9043e6c6858b102204641dc80351b2e21946c940dd80560aac2fe87b71fed03160628003005a3fe48048d911fd600ac1e1858a818b000c01680c51b1e3ff47f4842905be3862062c0430006026c015804303b60502056c5ad225204ac0874003805a010c0568d992002003400181eb0ae21ca417d882f03ad000e056900d1b32407c1e0802d200200ac0068525005e3d2421281110106000c11b86f90d7e1ce2056c525008602b406281eb0f120bec5608a7104a50316056802d026203147fc802d1b1e3ff41e080dd15d6214a06ec02d1ffa3ffc7fd80cb1c31031601581310a4a010c0178425086610bc09380c51b2213b40888083046e182c30480710e72465457586ff03f624ea062c131015a1494062802b005a03740068af10525037629280431b2e184c1ec8aeb1b26039406e813b83f21b4a098c02d0ba202b409840c59b2a031480e41318a4a02bc1558131018b003407240ad8a4a010c2ba80ad223e03140f5878905f62b0409982530b7e04ea062c5250b5a050c2fd80c4828714942ba9129005601c430985fb001a408436c83c10f5200c42ec40ad8aea149405641419c3e385c711858d1b9904f6408814082770b6c2d14139805a17fc423912f20e503be0778180826f049409ac5ff014504be021860e825722647f985fb00b101861e08060824b0dac74a411f800e00346564117878208b2011c02b0046374200ec02b003a3362086ccd9000a358203ac0750755020e0418838820f15d449c41038bfa3aaa04dc09b1aba00546c640f381e6369400a8d6881e700440068e9a80ab06ec39582a5073e046c40d885900a903c600380051ad903be89790a481cb0f64072889481d7396c8978e5e81cb0ee423240b1805a040a031c04100c5020e31e80a88087010c0478083010f15040b34083810600b402181030106010c01582ab007202ba041c02d0086019402181610056020c28f85ff0c0a16946e486c52141020e04380430d0a19742ff860500e644ac6e490b3002207e404180b081b300e46e440d38332295422c84d3139d02b6894811c810f034c016808f015a147c29180870086059c07d811305560cbc32840d380860364056851f005a010c2ff860500ca42840868d40818b00b4801912b1ffd02b605d804300e605ec02180c5011e02b407780d302ce010c062802d01f6044c0578561020502b602180c5011e059c0628043005a021c04780ad011a044c43780ae81a715c406940c5818a010c06cc08f0a81034e0f58729096e08ac07240c5805a010c03280430cba44ac06240cf87de01ec20c40c58bfe181434190b302863502005c00b01f902d61ed83df2069020e04180b4809b013425a40bb849605740bb40b581e212d204bc3fb14de14040b785a881071cb406980f104f2035c17e8afb016a05ac0dd80830a2e2a6a03ac4f7099a232a02bc0051a35013636581628087010c28f85230a2a144c047817b009a015c0168fe91ff63ff48008ff9077a17ec80182e91a0e38640658fff0176025c1038075037209f40624057809a010c01580cf01b20ddc02b80e9007228446a3405780ae364206cc51f200e00e46c940cf811e010c026811f1fd6147c0b084bd0a4612fc45b8e170eb2032c21d80eb1fe103361bb87ec809b010c291808f0c0617fc026802d20be41e481b906d077a36c401680110072179c2d8404d811e010c28f804d005617fc08a8039093a36fc2b08d54809b010c2ff8603011e41048298da5001f0584274851f2092148c026904d001e03ac242843b0afe38ca026c3c1019638ca021c02d011e033c0218fe920023fe46c785fb00220efc80185e71dda009c01c4043819e023c015804300e2047c01c8612808700ac067802d011e44bc5758af1019a013402180391b2635dc6a38377008e041c046848d1ae10336575912f019e1a140478feb1fe23fb470b80cd01e60654682872901b1033e016808f0bfe033c82f8109a06e36c401c8105804638f2067c5ff0c06023c01580cf01f204248978aeb1b86015c84d40cf805617fc301808f019e01c46e3905307b20112067c02b0d0a023c575811507b2041409280d30572033c358872902661c840ca81f1090a1d5c08b4125805617fc01c8dbf021a32ca082c5ff0c06198c0478c2d18623d3c6d290491c66041400280cd032e346c0ca80b51e0504562ff90411b76015c840410f821e17ec81287f5202d043e81387f520310436015800b16ae00d2084c0710072371a07cd053225e4132042c4d715f6208a021c2d50056023c042912f01ee023407c8d991b3632a46c9837903821a6c02140f9877e22f41b68d0a810b405445f8d96809b00ac6c8804d00ae401a026cd91005a1fd4575900b15e2386c80781f9010a01347778d09037602d2022c011077e1aa420187af008903de34285770e5a034c0ac82b90d6604cc05b4043827a067c21288a70085015e008805681d30ef41df849c81cb05740e240d9819e034a03ac1c900e9034e34281b70e5a027a067c57705721ac405b40c58a62205205dc6af0542176c37383ed09aa160205bc3a90cf9023e04781d5051e) (ReplayFast.packedGroup 6 0xbd40194051829e0094028912f06c200342b1879b0f5e1baa025c0bd00aa046c0fb83b90026012a028c009008b17fc7de403d960e0472008c6f508b90026063814f0b8600447f083df019600247e480451b1100260088fbf014e00247b985771fc2032c2e1814f06321494741915501b236247ed800d00a100462ba8fbf002244a405c4011829e170c0168fcf07b6032c7df80a701720a4c0088fc9053e148401e401180223622065c14f004a031e0168fce818b181457840c38a4607ac2b88690815b00a410740a980be094a029c073005300a402940a389720bec0c481d6805300a435680a2805300b418680a9005202b46f885ff1bc902b603f80a28117006c0458de8815302a4016830c8153028c05685ff00a6000439985390152396c7238e5507b2030c71983bd06da332c07689e11c9e07c409f40c38002149435640ad80a602a471085771c36000439985ab160e38742928e1703460332054c053000215cc3bd85ab0936028e19186030bb1014e029814e813b06ac0bb409b8002020c0d4872881071bdc02e86f7010604cc538882a81131bdc080805d040604ca041c2050265003e06b80df13560a8c007407d84021c4c04f826f00f902060d680d680fb14d438981a7032101ae00f80191c7101a610488710dd9017615b877480b71bdc0d586d500be01bc02d851313c2064410181cb03a2027c3b182db049a0774141821080b7017c0d587290dee1d3c55281cb039a027c0c68301016d0166063842080a70754027c0030065010e37f87f10e7100de0018fa303aa4282004c02d0b820d2402180a7009e0f440298009006d014e029803787b20acc01b806b0bfe3b9c1f98fc8806f0acc1ec8a550332109424285ff006e02747e440379f8a00dc6c3404f87a2013c02c80098bfe00240148ee680130c640048e8280b30f642bb85ff00b2016c7728fc707e63f5202dc05b01123f2202dcfc51dc6005c1de815f09e9016629e807d060e3b9c0348fc8809f013c029c3d902c229540cc81e3084a10dc242805d076e17fc3d28e830e1e02a46c4404f87b215dc52a8199084a12141db87a50bfe1e1c3ed804f00a6027416e8fd480a73f1c7e285df10ee16146c2404f8a7a01f418382dd1f91012e010804e8087010c0b0800106a5010e0b08001017100d60ea80868047052410a8434803b038c7204003805a000c021801d1d6635a4753802b0046149428f8e9b11323ada011c003008600747538eb30046010c0018e9b005635a474881350c0615dc44c8ec301023ada011c023003a010c0018eb31d2200d475b804b1d7615c406c82190145012e00180431ad20f0400180431d2204d430191551d8614c475f80cb1bb5008e0218003003a3acc6b48ea719be008c29282251d35008e00e80430006337c7538d691d2204d4301857722aa3b0c04085311d6e039c75f401d8006010c00e80230b72147c29185250006010c0258e991ac63abc3628eac8097149400180430bfe357401c8e84803b000c02185b90006010c00e80830bfe000c0218d5d01363a141df8043000617ec749912b112a3a3a00ec0030086020c2ff800300860074746857101b20dba00ec0030086007401a8e8b1aba0f04025912b1d1e032c6e6404b800604ba00ec0430096149437d8523000600740298e9f1d2e21bc75140538086000c02580830086000c28f8525003a17fc6ae8e8511323a2a025c0430006007402580590b72010c001805280b3010c02580030aea01647438cd91d2e44a475486591d421fd408140598096000c02180830aea010c001801d0bfe357405681248097012c021800300b2016c2dc40838bfe3a2202dc4b9032a17fc00180431aba3a3c66a81551b9901660258739008605ec14884b90aae217a029c5ff1d1235747478cd503c23a12025c04b00a6010c00185ff092e15dc03e860e80a7010c0f581d90006014c2ff8e8c80a7010c2ff8e891d0e357474781171d15012e00185750bfe010c894860e801f0a9c0b94003805a003c02c905f0056000c02580af00e22bac08a404b801e000c0218525009615c406c91550d05012e292800f00b236ec006802d20be00ac00184ed009608dc8ca8195045e279a025c02b010610941aa835702fe108201ac72b0376206c152839f03d2012c029400f80b2000c01680c50212031406a804301e605840158035001e016c06184e880b700ac3018119007203e2007cb570f5e0f0402d88950c06037437e800f20a5037630180ea806b00ac02180f31b4a204437e849d023200d46e187f51b7d035601680d500c9031601680430a4a0374062857722aa0364087810520da03940774105805a0f0408881050a4a00b42b181390f5e00fc71e41118a4a03945ab86030f361ebc37580ea821f14940168db10c0603946e3912f1b850316292802d0c0a0474032912b0189037600686051b92220c02185770a4a455406c8dc1005a36c4575912f1b7e370c1ec813b1aa9036629281eb0f120bec56081d704a60b6c53885bf0b450356015860501b2021a062c0e5216501662ff8003805a010c001809b00b2366480690011fe600ac1df889509d6409480b851f020d0166001802d018a148c0f580591ff236447f5802b085213b4041823702f1016606280430006026c01680591b1e3fa421483bf092a386202cc1eb0086026c01580dd021e))) (q (q (ReplayFast.packedGroup 6 0x35a2008c00100122bbc00c8021003a005401181e9039e022c0e581cd003e06340d48011001a007400080090046072c00c81e9039e022c0168015003e06340d4800f005e2da421781a7039a006c14a856306121e6c3d78085084612142688a8d005201c43758a8509c5007e0048001002a003437b8025075a05dc0c5801e804b09bc13a809e804700240118577004a0b9c08e4025802a003c011800903a6145c0c9825b0aee0004560800d0e72094c18e8aef003a00b4140801b00ea158c546879b087601cc43e80af0dae1a1c03280bc80470034007801500020024051801fa2aa00f2007c01d0032003437d800e8033005400480010dee15d41028a6d003205e409081d68033002429a820507aa000437b81e903d600e404f400f800200245778021005a0054007809d02f243f40bb81e9039e022c0d4801f002300f400480010dee027c13a802d001a02dc57d86b501260204008400f802a0004004800f03522b0414c81cb0319003e000800915de008400a800d04a60c740f48aa505ae003c0c591550031003e006800900460004577802d002a003c00f85390d5a016c06381928047052c1e384d908450066016811d01b6006c00c401f8036158c3cd8071003e180c2ff82eb0cd634fc82985e11b8d007e57882f106720d7a00ec015001a0004004809d154a02a200cc0af010e018c039873b00320f6c005401980ca1d7200ac0010012149400686f70032072c016801500de2a7402491810485005602980010a4a147c00686fb001208140f8852302c2007400a806b003e009482d802320b1009610d81a51d6204f4845401f8ad640ec818903f06fe1c2a00ec0010a4a002437b8091040a01ec291851f07de074400e80b5003e00ca00ec0e90012000437b851f0a461494030800d0df602441f7801d090a438c1da84250f4a1ebc3c383430b36009420f84cd0182112c43c8328804b03a437d8485076a1e943c390e3084a13fc02c887900f600cc06280f4803b03a40008525001a1bec211802508421094259834704da1e2c3d48031007e00747ff8f551b5e0114752402585ca108200cc5150002002437b851307aa064c0c7816d03ae0174156825b0a4a00344f086fb0a460094031811d10fa021c039807f0c42006412080fe804b145400080090dee144c1ea818f02da075c02e80ae801b00040048057001a06a48a181710a26072c1ea4023817236a200acd2f1a3e330c6958d2d1a32086c385400d804a0034034804d00be01440168057000207a40b88009030e081418e85250a2a008c0a886f7037a01b4068806100b60b5400a405180be000402681e900d21454006802500ae002437b819303ae019c028406d8012000402b8151037a07a401186f701660b4c09181d7040a018400a404d801a009402b800100121bdc026809e80d300340128057000200243428101009b0384026400d801a002429c8070804b00240008057013a144c01240578002093402b805f801a01c202dc63b064a42f202bc009012a000200ac075018210c48c084490e62120a006c001002a00342898525004a007a028c51102c5007e00f802901321cec04685ff00ad009600080090dee017c0d589e10406072c04f824d02e1007e0288025003e06fa028c073010e018c1ed873b01f9003600480010d0a025400685770239003600480010dee008c577810100720fbc016807b001a04b416a805b00a201840e18750801b00040048685001900e600080090aea01a2011c00100122bbc37b8038802b00040048aef0dee0054011803983d6148c3bd80c900722b040418096804700b4000800915de0b9c01186f7025a070c08e82d50ea201842bb805a80c30f3c04881bd019d008e004800105ce2bbc2ba82050e3a01f40f481d7056e02fc1708422802b00040048aef002a1dec29a8575040a29b438e8069014a126c03a863515190056000800915de1bdc00a802107dd00560048001005a01ec0968aef0dee00e40368515004600a402d8091002a00ce1e7803301361f8c030807910d1008e016812d079e01ec0b08023011200cc04d806114ee2214056862d20d21a0443140ad8bbe01947fe409b9b5a21ec6d74089805a0194578406d80020024016807b0d0a0254028811c802b0f7c05a8aff1b5e0054786405180021a1405d8039025a0f3c0048aef005a1bdc2bb805d05aa016c0948091037a013403684190fe210c43d04039800200240f5852301862b040444033879e29d40308dad077a367a010c00900021bdc04d80c9012e030a00ac039004202b2000c0010011003604a811c801300b42e580090b86003400a80cb00a2033200ac14f0b8600941ed803300720a4c00a8d5a8067170c1ed8025001a035408382930a3e005c01940d58b86002401283db001600342fe85ff04260a4c00b80331f72158467f8fbb0a4603da006c00d00110156012886e808b0ad4085400d808a170c1ec80d701aa17fc06c8fb300aa003414940d781ae0366012814e81af170c01c80d58bfe360a066c5fd0425032e2ff8fb280b7016c00040898a460222045c1e7011501f603e8000818f051c19940958dee14e404a408b8a7207a404a401b8036022a05ec02d1dd9006e012801b003233aa05cc3810a8d015e02b8da4814f047c08640518b5a014402ac14f04ae16f2028c5c3029e00941ed80510a4a) (ReplayFast.packedGroup 3 0xb40f28064800f000400481d5011e003c2ff860504c604d40ce82511a82001c039400f802217f4006800100120754001802d001e4002008c001001207540169005001a000400481d50006003e5ab800500e50036000800903aa004c006808f026d00360048017006a0002004c04f0001000e000800303aa02ba001c0010006152a003c1d5099217fc01b80af0aae012c859400587b61e6c3d786d70faa0eda000c019000200245778015001a00b400e807b0042003c00880ab02b6029c00285770d5a455401780290076028c21983e103d2073402180b703ba19ec57d841b01261c0c050400580c6001c00280f10bfa)) (q (ReplayFast.packedGroup 2 0x240ea8135000a004c5ab400d8012003400081d500ed0036000800903aa02c2003c007001a0004013800903aa000c01680110bfe17f4043811d00e6401402a83db002a408a008c007001a0004013800903aa000c0168087023a01cc008900100aa0f6c0898015808e0acc07d401180060034000800903aa) (q (ReplayFast.packedGroup 1 0x7540438001000600240ea8007001a00ac02983db001e0904009800b0081004e007800100120754069865c802300040478005801e000c029800d0002) (ReplayFast.packedGroup 0 0x1400880010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32596 : (runProg 6 (evenMask 217) (s32596,get4 s32596 0) p32596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h67 h69 h85 h89 h105 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s32596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R (R Z7702 u89 89) u122 122),(R u1 Z3 1)⟩,⟨Z1181,Z5551,Z1181,Z1181⟩,⟨(R u48 Z2048 48),(R Z6497 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R (R Z7079 u71 71) u77 77) u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z360,Z4921,(R (R Z7805 u101 101) u122 122),Z360⟩,⟨(R Z1409 u89 89),Z5815,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2287 112),Z6676,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3163,(R Z7216 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z622,Z5122,Z622,Z622⟩,⟨(R u96 Z1605 96),(R Z6062 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),Z6808,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3384,Z7358,Z3384,Z3384⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5263,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1834,(R Z6250 u89 89),Z1834,Z1834⟩,⟨Z2754,(R (R Z6956 u70 70) u122 122),Z2754,Z2754⟩,⟨Z3618,(R (R Z7519 u89 89) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R Z7725 u89 89),(R u1 Z99 1)⟩,⟨(R u96 Z1236 96),Z5623,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z6528 u89 89),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3009,(R (R Z7124 u71 71) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z475,Z4973,(R Z7841 u122 122),Z475⟩,⟨(R u96 Z1450 96),Z5865,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),(R (R Z6713 u70 70) u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3211,Z7259,Z3211,Z3211⟩⟩,⟨⟨Z697,Z5152,Z697,Z697⟩,⟨(R u96 Z1645 96),(R Z6098 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2554 113),Z6850,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3433,Z7388,Z3433,Z3433⟩⟩,⟨⟨Z1005,Z5302,Z1005,Z1005⟩,⟨Z1863,(R Z6316 u77 77),Z1863,Z1863⟩,⟨Z2781,(R (R Z6993 u70 70) u101 101),Z2781,Z2781⟩,⟨Z3658,Z7553,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z164,Z4779,(R (R Z7745 u101 101) u122 122),Z164⟩,⟨Z1324,Z5694,Z1324,Z1324⟩,⟨Z2209,Z6580,Z2209,Z2209⟩,⟨(R Z3051 u121 121),(R Z7144 u71 71),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z518,Z5056,Z518,Z518⟩,⟨(R u32 Z1521 32),Z5964,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2405 48),(R Z6739 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7288,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z746,Z5197,Z746,Z746⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6140 u71 71) u101 101),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2646,(R Z6882 u122 122),Z2646,Z2646⟩,⟨Z3488,(R (R (R Z7436 u77 77) u89 89) u101 101),Z3488,Z3488⟩⟩,⟨⟨Z1038,Z5357,Z1038,Z1038⟩,⟨Z1934,Z6378,Z1934,Z1934⟩,⟨Z2821,(R (R Z7028 u70 70) u122 122),Z2821,Z2821⟩,⟨Z3724,(R Z7586 u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4851,(R Z7774 u101 101),(R Z269 u5 5)⟩,⟨Z1371,Z5745,Z1371,Z1371⟩,⟨(R u48 Z2248 48),(R Z6616 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3104 u122 122),(R (R Z7171 u71 71) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u96 Z1561 96),(R Z6020 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2456 48),Z6762,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3325,(R Z7324 u101 101),Z3325,Z3325⟩⟩,⟨⟨Z883,Z5235,Z883,Z883⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6190 u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2675,(R Z6908 u70 70),Z2675,Z2675⟩,⟨Z3528,(R (R Z7480 u77 77) u122 122),Z3528,Z3528⟩⟩,⟨⟨Z1115,Z5453,Z1115,Z1115⟩,⟨Z1996,Z6416,Z1996,Z1996⟩,⟨Z2864,(R Z7054 u71 71),Z2864,Z2864⟩,⟨Z3821,(R Z7627 u122 122),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R (R Z7707 u89 89) u101 101),(R u1 Z38 1)⟩,⟨Z1192,Z5563,Z1192,Z1192⟩,⟨(R u112 Z2064 112),(R (R Z6502 u89 89) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2950 57),(R (R Z7092 u71 71) u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z377,Z4927,(R Z7811 u101 101),Z377⟩,⟨(R u32 Z1414 32),Z5827,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2305,Z6686,Z2305,Z2305⟩,⟨Z3167,(R (R Z7240 u89 89) u101 101),Z3167,Z3167⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5133,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1624,(R (R Z6070 u70 70) u101 101),Z1624,Z1624⟩,⟨(R u112 Z2482 112),(R (R Z6831 u89 89) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3395,Z7364,Z3395,Z3395⟩⟩,⟨⟨Z969,Z5267,Z969,Z969⟩,⟨Z1846,Z6274,Z1846,Z1846⟩,⟨Z2764,(R (R Z6968 u70 70) u122 122),Z2764,Z2764⟩,⟨Z3633,Z7527,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4745,(R Z7729 u89 89),(R u1 Z103 1)⟩,⟨(R u96 Z1244 96),Z5630,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2156,Z6552,Z2156,Z2156⟩,⟨Z3031,(R Z7128 u71 71),Z3031,Z3031⟩⟩,⟨⟨(R Z484 u9 9),Z4992,Z7845,(R Z484 u9 9)⟩,⟨(R u96 Z1457 96),Z5875,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),(R (R Z6720 u70 70) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3233,Z7263,Z3233,Z3233⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5167,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1649 96),(R Z6108 u71 71),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2602 113),Z6855,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3439,Z7393,Z3439,Z3439⟩⟩,⟨⟨Z1017,Z5306,Z1017,Z1017⟩,⟨Z1868,(R Z6332 u77 77),Z1868,Z1868⟩,⟨Z2785,(R (R Z7001 u70 70) u101 101),Z2785,Z2785⟩,⟨Z3665,Z7559,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z186,Z4808,(R Z7756 u122 122),Z186⟩,⟨Z1333,Z5706,Z1333,Z1333⟩,⟨(R u105 Z2218 105),Z6588,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3056,(R (R Z7150 u71 71) u101 101),Z3056,Z3056⟩⟩,⟨⟨(R Z533 u9 9),Z5060,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1532 32),Z5974,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),(R Z6744 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7301 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z773 u77 77),Z5203,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1749,(R Z6152 u71 71),Z1749,Z1749⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6891 u70 70) u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3495,(R (R (R Z7441 u77 77) u89 89) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u85 Z1070 85),Z5374,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1950,Z6386,Z1950,Z1950⟩,⟨Z2828,(R (R Z7035 u70 70) u122 122),Z2828,Z2828⟩,⟨Z3760,(R Z7594 u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z308,Z4868,Z7786,Z308⟩,⟨Z1378,Z5764,Z1378,Z1378⟩,⟨(R u48 Z2259 48),(R Z6622 u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z7180 u101 101),Z3109,Z3109⟩⟩,⟨⟨Z586,Z5083,Z586,Z586⟩,⟨(R u32 Z1576 32),(R (R Z6030 u70 70) u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),Z6769,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3331,Z7331,Z3331,Z3331⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5242,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1799,(R Z6204 u101 101),Z1799,Z1799⟩,⟨Z2679,(R (R Z6914 u70 70) u122 122),Z2679,Z2679⟩,⟨Z3542,(R Z7490 u89 89),Z3542,Z3542⟩⟩,⟨⟨(R u85 Z1126 85),Z5480,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2020,Z6428,Z2020,Z2020⟩,⟨Z2869,(R Z7059 u71 71),Z2869,Z2869⟩,⟨Z3826,(R Z7688 u89 89),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3876,(R (R Z7711 u89 89) u101 101),(R u1 Z42 1)⟩,⟨(R u32 Z1215 32),Z5582,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R Z6514 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R (R Z7104 u71 71) u122 122),Z2959,Z2959⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z4933,(R (R Z7815 u101 101) u122 122),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1426 32),Z5832,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2327 105),Z6694,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3181,(R (R Z7245 u89 89) u122 122),Z3181,Z3181⟩⟩,⟨⟨Z676,Z5140,Z676,Z676⟩,⟨(R u32 Z1631 32),(R Z6082 u70 70),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2487 112),(R (R Z6836 u89 89) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3417,Z7368,Z3417,Z3417⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5280,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1852,Z6288,Z1852,Z1852⟩,⟨Z2771,(R (R (R Z6984 u70 70) u89 89) u101 101),Z2771,Z2771⟩,⟨Z3642,Z7534,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z152,Z4763,(R Z7733 u101 101),Z152⟩,⟨(R u57 Z1261 57),Z5658,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u105 Z2166 105),(R Z6559 u122 122),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3042,(R Z7133 u71 71),Z3042,Z3042⟩⟩,⟨⟨Z504,Z4999,(R Z7849 u122 122),Z504⟩,⟨Z1476,Z5934,Z1476,Z1476⟩,⟨(R u112 Z2385 112),(R Z6727 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3250,(R Z7268 u101 101),Z3250,Z3250⟩⟩,⟨⟨Z736,Z5183,Z736,Z736⟩,⟨(R u96 Z1653 96),(R Z6116 u71 71),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2612 113),(R (R Z6860 u101 101) u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3449,Z7397,Z3449,Z3449⟩⟩,⟨⟨Z1022,Z5332,Z1022,Z1022⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6342 u77 77),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2796,(R (R Z7006 u70 70) u122 122),Z2796,Z2796⟩,⟨Z3672,(R Z7565 u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4818,Z7765,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5720,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u105 Z2227 105),Z6598,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3075,(R Z7161 u71 71),Z3075,Z3075⟩⟩,⟨⟨Z545,Z5064,Z545,Z545⟩,⟨(R u96 Z1546 96),Z5996,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),Z6748,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3317,(R Z7309 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5223,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6162 u71 71),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2667,(R (R Z6896 u70 70) u71 71),Z2667,Z2667⟩,⟨Z3501,(R Z7455 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5394,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R Z1974 u70 70) u101 101),Z6396,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2834,(R Z7044 u71 71),Z2834,Z2834⟩,⟨Z3764,(R (R Z7609 u101 101) u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z4879,Z7790,(R Z321 u5 5)⟩,⟨Z1395,Z5788,Z1395,Z1395⟩,⟨(R u112 Z2273 112),Z6656,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3145,Z7186,Z3145,Z3145⟩⟩,⟨⟨Z593,Z5097,Z593,Z593⟩,⟨(R u32 Z1581 32),(R Z6040 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2469 48),Z6775,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3339,(R Z7347 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5254,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6216,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z6921 u70 70) u89 89),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3564,Z7497,Z3564,Z3564⟩⟩,⟨⟨Z1148,Z5508,Z1148,Z1148⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z6440 u122 122),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2887,(R (R Z7065 u71 71) u122 122),Z2887,Z2887⟩,⟨Z3830,(R Z7693 u89 89),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3880,(R Z7721 u89 89),(R u1 Z89 1)⟩,⟨(R u32 Z1221 32),Z5592,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2079,(R (R Z6522 u89 89) u122 122),Z2079,Z2079⟩,⟨(R u57 Z3000 57),(R (R Z7119 u71 71) u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z459,Z4946,Z7835,Z459⟩,⟨(R u96 Z1440 96),Z5849,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R Z6702 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3205 u122 122),(R Z7249 u101 101),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z680,Z5144,Z680,Z680⟩,⟨(R u32 Z1640 32),(R (R Z6090 u70 70) u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z6840 u101 101),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3427,(R Z7375 u101 101),Z3427,Z3427⟩⟩,⟨⟨Z991,Z5291,Z991,Z991⟩,⟨Z1857,(R Z6298 u77 77),Z1857,Z1857⟩,⟨Z2776,(R (R (R Z6989 u70 70) u89 89) u122 122),Z2776,Z2776⟩,⟨Z3649,(R Z7542 u101 101),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,Z4774,Z7739,Z159⟩,⟨Z1312,Z5681,Z1312,Z1312⟩,⟨(R Z2188 u122 122),Z6568,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3046 u121 121),(R (R Z7137 u71 71) u101 101),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5030,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u85 Z1507 85),(R Z5956 u70 70),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2390 112),(R Z6732 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3260,Z7281,Z3260,Z3260⟩⟩,⟨⟨Z740,Z5189,Z740,Z740⟩,⟨(R u96 Z1657 96),(R Z6132 u71 71),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2616 113),Z6876,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R Z7413 u77 77),Z3456,Z3456⟩⟩,⟨⟨Z1029,Z5348,Z1029,Z1029⟩,⟨Z1924,(R Z6358 u89 89),Z1924,Z1924⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7012 u70 70) u101 101),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3708,(R Z7582 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z261,Z4830,(R Z7770 u101 101),Z261⟩,⟨(R Z1359 u122 122),Z5733,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u105 Z2231 105),(R Z6610 u101 101),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R Z3099 u122 122),(R Z7166 u71 71),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5068,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1557 96),Z6012,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),Z6755,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3321,(R Z7317 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5229,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R Z6176 u77 77),Z1765,Z1765⟩,⟨Z2671,(R Z6903 u70 70),Z2671,Z2671⟩,⟨Z3510,(R (R (R Z7465 u77 77) u101 101) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z1095,Z5417,Z1095,Z1095⟩,⟨Z1989,(R Z6408 u89 89),Z1989,Z1989⟩,⟨Z2838,(R Z7049 u71 71),Z2838,Z2838⟩,⟨Z3800,(R Z7620 u122 122),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z354,Z4904,(R Z7794 u122 122),Z354⟩,⟨Z1405,Z5801,Z1405,Z1405⟩,⟨(R u112 Z2280 112),(R Z6664 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3154 u121 121),(R Z7204 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z614,Z5107,Z614,Z614⟩,⟨(R u96 Z1601 96),(R Z6050 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R (R Z6790 u77 77) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3372,(R Z7351 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5259,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1822,(R Z6224 u122 122),Z1822,Z1822⟩,⟨Z2734,(R (R (R Z6943 u70 70) u77 77) u122 122),Z2734,Z2734⟩,⟨Z3614,(R (R Z7514 u89 89) u101 101),Z3614,Z3614⟩⟩,⟨⟨Z1167,Z5531,Z1167,Z1167⟩,⟨(R u48 Z2041 48),Z6448,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,(R (R (R Z7074 u71 71) u77 77) u101 101),Z2892,Z2892⟩,⟨Z3858,(R (R Z7697 u89 89) u101 101),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3863,(R Z7703 u89 89),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u85 Z1185 85),Z5560,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2050 48),(R Z6498 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7082 u71 71),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z365,Z4923,(R Z7806 u101 101),Z365⟩,⟨(R Z1410 u89 89),Z5816,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2292,(R Z6678 u122 122),Z2292,Z2292⟩,⟨Z3164,(R Z7224 u122 122),Z3164,Z3164⟩⟩,⟨⟨Z628,Z5123,Z628,Z628⟩,⟨(R u96 Z1606 96),(R Z6064 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),Z6814,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3385,(R Z7359 u122 122),Z3385,Z3385⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5264,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1843,Z6260,Z1843,Z1843⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6960 u70 70) u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3619,(R Z7520 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R Z7726 u89 89),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),Z5624,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z6532 u89 89),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R u57 Z3012 57),(R (R (R Z7125 u71 71) u89 89) u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z478,Z4979,Z7842,Z478⟩,⟨(R u96 Z1451 96),Z5870,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2362 48),(R Z6714 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3222,Z7260,Z3222,Z3222⟩⟩,⟨⟨Z716,Z5157,Z716,Z716⟩,⟨(R u96 Z1646 96),(R Z6100 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2555 113),Z6851,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3434,(R Z7389 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z1014,Z5303,Z1014,Z1014⟩,⟨Z1865,(R (R Z6318 u77 77) u101 101),Z1865,Z1865⟩,⟨Z2782,(R Z6997 u70 70),Z2782,Z2782⟩,⟨Z3660,(R Z7554 u122 122),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z165,Z4783,(R Z7746 u101 101),Z165⟩,⟨Z1325,Z5695,Z1325,Z1325⟩,⟨(R Z2212 u41 41),Z6582,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3052,(R (R Z7146 u71 71) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z519,Z5057,Z519,Z519⟩,⟨(R u32 Z1522 32),Z5966,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),(R (R Z6740 u71 71) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7290 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z749,Z5198,Z749,Z749⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6146 u71 71),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2647,Z6883,Z2647,Z2647⟩,⟨Z3489,(R (R Z7438 u77 77) u89 89),Z3489,Z3489⟩⟩,⟨⟨Z1039,Z5360,Z1039,Z1039⟩,⟨Z1943,Z6380,Z1943,Z1943⟩,⟨Z2822,(R (R Z7031 u70 70) u122 122),Z2822,Z2822⟩,⟨Z3756,(R Z7587 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4854,Z7782,(R Z270 u5 5)⟩,⟨Z1374,Z5746,Z1374,Z1374⟩,⟨(R u48 Z2249 48),(R (R Z6618 u101 101) u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,(R Z7172 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z567,Z5075,Z567,Z567⟩,⟨(R u32 Z1573 32),Z6022,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),Z6763,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3326,Z7326,Z3326,Z3326⟩⟩,⟨⟨Z894,Z5236,Z894,Z894⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6192 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2676,(R (R Z6909 u70 70) u101 101),Z2676,Z2676⟩,⟨Z3531,(R (R Z7483 u77 77) u122 122),Z3531,Z3531⟩⟩,⟨⟨(R Z1119 u21 21),Z5459,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1997,(R Z6418 u101 101),Z1997,Z1997⟩,⟨Z2865,(R Z7055 u71 71),Z2865,Z2865⟩,⟨Z3823,(R Z7630 u122 122),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R (R Z7708 u89 89) u101 101),(R u1 Z39 1)⟩,⟨(R Z1199 u71 71),Z5564,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u112 Z2065 112),(R (R Z6504 u89 89) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2953 57),(R Z7093 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z378,Z4929,(R (R Z7812 u101 101) u122 122),Z378⟩,⟨(R u32 Z1419 32),Z5828,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2310,Z6688,Z2310,Z2310⟩,⟨Z3175,(R Z7242 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5137,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1627 32),(R (R Z6072 u70 70) u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2483 112),(R Z6833 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3397,Z7365,Z3397,Z3397⟩⟩,⟨⟨Z971,Z5269,Z971,Z971⟩,⟨Z1847,Z6280,Z1847,Z1847⟩,⟨Z2768,(R Z6969 u70 70),Z2768,Z2768⟩,⟨Z3635,(R Z7528 u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4751,(R (R Z7730 u89 89) u122 122),(R u1 Z104 1)⟩,⟨(R u96 Z1245 96),Z5631,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2159 u41 41),Z6556,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3032,(R (R Z7129 u71 71) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z497,Z4994,(R Z7846 u122 122),Z497⟩,⟨(R u96 Z1458 96),(R Z5879 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2376 112),(R Z6721 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,Z7264,Z3234,Z3234⟩⟩,⟨⟨(R Z723 u70 70),Z5168,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1650 96),(R (R Z6110 u71 71) u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2603 113),(R Z6857 u101 101),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3443,Z7394,Z3443,Z3443⟩⟩,⟨⟨Z1018,Z5309,Z1018,Z1018⟩,⟨Z1869,(R Z6336 u77 77),Z1869,Z1869⟩,⟨Z2786,(R Z7003 u70 70),Z2786,Z2786⟩,⟨Z3666,(R Z7561 u122 122),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z187,Z4814,(R Z7760 u122 122),Z187⟩,⟨Z1347,Z5707,Z1347,Z1347⟩,⟨(R u105 Z2219 105),(R Z6590 u122 122),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3066,(R Z7158 u71 71),Z3066,Z3066⟩⟩,⟨⟨(R Z534 u9 9),Z5061,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1533 32),Z5978,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R (R Z6745 u71 71) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7304 u77 77) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5211,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1750,(R Z6156 u71 71),Z1750,Z1750⟩,⟨Z2661,(R (R Z6892 u70 70) u71 71),Z2661,Z2661⟩,⟨Z3496,(R (R Z7442 u77 77) u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5381,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R Z1971 u101 101),Z6388,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2830,(R Z7037 u71 71),Z2830,Z2830⟩,⟨Z3761,Z7595,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z309,Z4871,Z7787,Z309⟩,⟨Z1380,Z5765,Z1380,Z1380⟩,⟨(R u48 Z2260 48),(R Z6624 u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,Z7182,Z3115,Z3115⟩⟩,⟨⟨Z588,Z5084,Z588,Z588⟩,⟨(R u32 Z1578 32),(R (R Z6032 u70 70) u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2465 48),Z6770,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3333,(R Z7343 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z920,Z5247,Z920,Z920⟩,⟨(R Z1812 u97 97),Z6210,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2680,(R Z6915 u70 70),Z2680,Z2680⟩,⟨Z3555,Z7491,Z3555,Z3555⟩⟩,⟨⟨(R u85 Z1128 85),Z5483,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2024 u101 101),Z6432,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2872,(R (R Z7060 u71 71) u101 101),Z2872,Z2872⟩,⟨Z3827,(R (R Z7689 u89 89) u101 101),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7718 u89 89),(R u1 Z43 1)⟩,⟨(R u32 Z1216 32),Z5583,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),(R Z6516 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R Z7105 u71 71),Z2962,Z2962⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z4939,(R (R Z7816 u101 101) u122 122),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1430 32),Z5833,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2333 105),Z6696,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3182,(R Z7246 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z677,Z5141,Z677,Z677⟩,⟨(R u32 Z1632 32),(R Z6084 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2506 113),(R Z6837 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3420,(R Z7371 u101 101),Z3420,Z3420⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5286,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1853,Z6290,Z1853,Z1853⟩,⟨Z2773,(R (R Z6986 u70 70) u89 89),Z2773,Z2773⟩,⟨Z3644,(R Z7536 u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z154,Z4769,Z7736,Z154⟩,⟨(R u57 Z1267 57),Z5662,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u105 Z2167 105),(R Z6560 u122 122),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3043,(R (R Z7134 u71 71) u122 122),Z3043,Z3043⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5001,(R Z7850 u122 122),(R (R Z506 u66 66) u73 73)⟩,⟨Z1482,(R Z5943 u122 122),Z1482,Z1482⟩,⟨(R u112 Z2386 112),(R (R Z6728 u70 70) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3252,(R (R Z7269 u101 101) u122 122),Z3252,Z3252⟩⟩,⟨⟨Z737,Z5184,Z737,Z737⟩,⟨(R u96 Z1654 96),(R Z6118 u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2613 113),(R Z6861 u101 101),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R (R Z7400 u77 77) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1023,Z5340,Z1023,Z1023⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6346 u77 77),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2797,(R Z7007 u70 70),Z2797,Z2797⟩,⟨Z3675,(R Z7578 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4821,(R Z7766 u122 122),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1356 u89 89) u122 122),Z5727,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u105 Z2228 105),Z6600,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3077,(R Z7163 u71 71),Z3077,Z3077⟩⟩,⟨⟨Z548,Z5065,Z548,Z548⟩,⟨(R u96 Z1548 96),(R Z5998 u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),Z6750,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3318,(R Z7312 u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5224,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6164 u71 71),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2668,(R (R Z6897 u70 70) u71 71),Z2668,Z2668⟩,⟨Z3503,(R Z7456 u77 77),Z3503,Z3503⟩⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z5412,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨(R (R Z1975 u70 70) u101 101),Z6398,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2835,(R (R Z7045 u71 71) u101 101),Z2835,Z2835⟩,⟨Z3793,(R Z7610 u101 101),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4882,(R Z7791 u122 122),(R Z323 u5 5)⟩,⟨Z1396,Z5791,Z1396,Z1396⟩,⟨(R u112 Z2274 112),Z6658,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,(R (R Z7191 u77 77) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z594,Z5100,Z594,Z594⟩,⟨(R u32 Z1582 32),(R (R Z6044 u70 70) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),Z6777,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3351,(R Z7348 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z931 u81 81),Z5255,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6218,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2718 113),(R Z6923 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3566,(R Z7498 u122 122),Z3566,Z3566⟩⟩,⟨⟨Z1154,Z5513,Z1154,Z1154⟩,⟨(R Z2028 u71 71),Z6442,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2888,(R Z7066 u71 71),Z2888,Z2888⟩,⟨Z3831,(R (R Z7694 u89 89) u122 122),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3881,(R Z7722 u89 89),(R u1 Z90 1)⟩,⟨(R u96 Z1229 96),Z5597,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 Z2110 105),(R (R Z6524 u89 89) u122 122),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u57 Z3003 57),(R (R (R Z7120 u71 71) u89 89) u101 101),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z470,Z4948,(R Z7837 u122 122),Z470⟩,⟨(R u96 Z1444 96),Z5852,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R Z6704 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3207 u122 122),(R Z7254 u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z690,Z5145,Z690,Z690⟩,⟨(R u32 Z1642 32),(R (R Z6092 u70 70) u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2549 113),(R Z6845 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3428,(R Z7376 u101 101),Z3428,Z3428⟩⟩,⟨⟨Z992,Z5293,Z992,Z992⟩,⟨Z1858,(R (R Z6306 u77 77) u89 89),Z1858,Z1858⟩,⟨Z2777,(R (R Z6990 u70 70) u89 89),Z2777,Z2777⟩,⟨Z3651,(R (R Z7543 u101 101) u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z160,Z4775,(R Z7742 u101 101),Z160⟩,⟨Z1315,Z5683,Z1315,Z1315⟩,⟨Z2189,(R Z6570 u101 101),Z2189,Z2189⟩,⟨(R Z3047 u121 121),(R Z7139 u71 71),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z511 u66 66),Z5043,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5958 u71 71),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2402 48),(R Z6735 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3261,(R Z7284 u122 122),Z3261,Z3261⟩⟩,⟨⟨Z741,Z5190,Z741,Z741⟩,⟨(R u96 Z1658 96),(R Z6134 u71 71),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),(R Z6878 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3460,(R (R Z7420 u77 77) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z1031,Z5349,Z1031,Z1031⟩,⟨Z1929,(R Z6360 u89 89),Z1929,Z1929⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7013 u70 70) u101 101) u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3710,(R Z7583 u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z262,Z4839,(R Z7771 u101 101),Z262⟩,⟨Z1360,Z5738,Z1360,Z1360⟩,⟨Z2235,(R Z6612 u101 101),Z2235,Z2235⟩,⟨(R Z3100 u122 122),(R (R Z7167 u71 71) u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5069,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z6014,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R Z6756 u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3322,Z7318,Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5230,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6178,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2672,(R Z6904 u70 70),Z2672,Z2672⟩,⟨Z3512,(R Z7474 u77 77),Z3512,Z3512⟩⟩,⟨⟨Z1112,Z5427,Z1112,Z1112⟩,⟨Z1990,Z6410,Z1990,Z1990⟩,⟨Z2839,(R (R Z7050 u71 71) u122 122),Z2839,Z2839⟩,⟨Z3810,(R Z7624 u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z356,Z4910,(R Z7795 u122 122),Z356⟩,⟨Z1406,Z5807,Z1406,Z1406⟩,⟨(R u112 Z2281 112),Z6666,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3156 u121 121),Z7206,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z616,Z5110,Z616,Z616⟩,⟨(R u96 Z1602 96),(R Z6052 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),Z6796,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3375,(R Z7352 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z936,Z5260,Z936,Z936⟩,⟨Z1824,Z6226,Z1824,Z1824⟩,⟨Z2748,(R (R Z6948 u70 70) u89 89),Z2748,Z2748⟩,⟨Z3615,(R Z7516 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1173,Z5537,Z1173,Z1173⟩,⟨(R u48 Z2044 48),(R Z6493 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z7076 u71 71) u77 77),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,⟨Z3859,(R Z7699 u89 89),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R Z7704 u89 89),(R u1 Z36 1)⟩,⟨(R u85 Z1187 85),Z5561,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2058 112),(R Z6499 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7084 u71 71) u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z372,Z4924,(R (R Z7809 u101 101) u122 122),Z372⟩,⟨Z1411,Z5824,Z1411,Z1411⟩,⟨Z2295,(R Z6680 u122 122),Z2295,Z2295⟩,⟨Z3165,(R Z7238 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z634,Z5127,Z634,Z634⟩,⟨(R u96 Z1607 96),(R Z6066 u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R Z6829 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3392,Z7360,Z3392,Z3392⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5265,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1844,(R Z6262 u101 101),Z1844,Z1844⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6961 u70 70),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3620,(R Z7521 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4734,(R (R Z7727 u89 89) u122 122),(R u1 Z101 1)⟩,⟨(R u96 Z1241 96),Z5627,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨Z3018,(R (R Z7126 u71 71) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u9 9),Z4983,(R Z7843 u122 122),(R Z480 u9 9)⟩,⟨(R u96 Z1452 96),Z5871,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2363 48),(R Z6715 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3226,Z7261,Z3226,Z3226⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z5160,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R u96 Z1647 96),(R Z6102 u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2558 113),Z6852,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3436,Z7390,Z3436,Z3436⟩⟩,⟨⟨Z1015,Z5304,Z1015,Z1015⟩,⟨Z1866,(R (R Z6320 u77 77) u101 101),Z1866,Z1866⟩,⟨Z2783,(R (R Z6998 u70 70) u122 122),Z2783,Z2783⟩,⟨Z3661,Z7557,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z184,Z4787,(R Z7747 u101 101),Z184⟩,⟨Z1327,Z5697,Z1327,Z1327⟩,⟨Z2214,Z6584,Z2214,Z2214⟩,⟨Z3054,(R (R Z7147 u71 71) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z522,Z5058,Z522,Z522⟩,⟨(R u32 Z1523 32),Z5968,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2408 48),(R Z6742 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7291 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5200,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6148 u71 71),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2648,(R (R Z6884 u70 70) u71 71),Z2648,Z2648⟩,⟨Z3491,(R (R Z7439 u77 77) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z1040,Z5362,Z1040,Z1040⟩,⟨Z1946,Z6382,Z1946,Z1946⟩,⟨Z2823,(R Z7032 u70 70),Z2823,Z2823⟩,⟨Z3758,Z7591,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4860,(R Z7784 u122 122),(R Z272 u5 5)⟩,⟨Z1375,Z5749,Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R (R Z6619 u101 101) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 Z3106 57),(R Z7177 u89 89),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z573,Z5076,Z573,Z573⟩,⟨(R u32 Z1574 32),Z6024,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2458 48),Z6766,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3327,Z7327,Z3327,Z3327⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5239,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1796,Z6198,Z1796,Z1796⟩,⟨Z2677,(R Z6912 u70 70),Z2677,Z2677⟩,⟨Z3533,(R (R Z7486 u77 77) u122 122),Z3533,Z3533⟩⟩,⟨⟨Z1121,Z5473,Z1121,Z1121⟩,⟨Z2002,(R Z6420 u101 101),Z2002,Z2002⟩,⟨Z2866,(R (R Z7057 u71 71) u89 89),Z2866,Z2866⟩,⟨Z3824,(R Z7631 u122 122),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3874,(R (R (R Z7709 u89 89) u101 101) u122 122),(R u1 Z40 1)⟩,⟨(R u32 Z1209 32),Z5565,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z6510 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2956 57),(R (R Z7096 u71 71) u89 89),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z379,Z4931,(R Z7813 u101 101),Z379⟩,⟨(R u32 Z1420 32),Z5830,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2311,(R Z6690 u122 122),Z2311,Z2311⟩,⟨Z3176,(R Z7243 u89 89),Z3176,Z3176⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5138,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1628 32),(R Z6078 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),(R Z6834 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3399,Z7366,Z3399,Z3399⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5272,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1848,(R Z6282 u122 122),Z1848,Z1848⟩,⟨Z2769,(R (R Z6982 u70 70) u89 89),Z2769,Z2769⟩,⟨Z3639,Z7529,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z4757,(R (R Z7731 u89 89) u122 122),Z141⟩,⟨(R u96 Z1247 96),Z5649,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,(R Z6557 u122 122),Z2162,Z2162⟩,⟨Z3034,(R Z7131 u71 71),Z3034,Z3034⟩⟩,⟨⟨Z498,Z4996,(R Z7847 u122 122),Z498⟩,⟨Z1466,(R Z5883 u71 71),Z1466,Z1466⟩,⟨(R u112 Z2377 112),(R Z6722 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3235,(R Z7266 u101 101),Z3235,Z3235⟩⟩,⟨⟨Z724,Z5173,Z724,Z724⟩,⟨(R u96 Z1651 96),(R (R Z6112 u71 71) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2604 113),(R Z6858 u101 101),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3445,(R Z7395 u122 122),Z3445,Z3445⟩⟩,⟨⟨Z1019,Z5311,Z1019,Z1019⟩,⟨Z1870,(R (R Z6338 u77 77) u122 122),Z1870,Z1870⟩,⟨Z2787,(R Z7004 u70 70),Z2787,Z2787⟩,⟨Z3668,Z7562,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4816,(R Z7763 u122 122),(R (R Z188 u66 66) u67 67)⟩,⟨Z1350,Z5712,Z1350,Z1350⟩,⟨Z2223,(R Z6592 u122 122),Z2223,Z2223⟩,⟨Z3067,(R Z7159 u71 71),Z3067,Z3067⟩⟩,⟨⟨(R Z538 u9 9),Z5062,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1534 32),(R Z5986 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R Z6746 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7306 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z775 u71 71),Z5213,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1752,(R (R Z6158 u71 71) u122 122),Z1752,Z1752⟩,⟨Z2664,(R (R (R Z6893 u70 70) u71 71) u101 101),Z2664,Z2664⟩,⟨Z3498,(R (R Z7443 u77 77) u89 89),Z3498,Z3498⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5389,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6390 u122 122),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2831,(R (R Z7042 u71 71) u89 89),Z2831,Z2831⟩,⟨Z3762,Z7596,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z310,Z4875,(R Z7788 u122 122),Z310⟩,⟨Z1383,Z5767,Z1383,Z1383⟩,⟨(R u48 Z2261 48),(R Z6626 u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 Z3117 57),Z7184,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z590,Z5089,Z590,Z590⟩,⟨(R u32 Z1579 32),(R Z6034 u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R Z6771 u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3335,(R Z7344 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z922,Z5250,Z922,Z922⟩,⟨(R (R Z1813 u67 67) u97 97),Z6212,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2708 113),(R Z6916 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3559,(R Z7493 u101 101),Z3559,Z3559⟩⟩,⟨⟨(R u85 Z1130 85),Z5484,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2025 u71 71) u101 101),Z6436,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2876,(R Z7063 u71 71),Z2876,Z2876⟩,⟨Z3828,(R Z7691 u89 89),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7719 u89 89),(R u1 Z44 1)⟩,⟨(R u32 Z1218 32),Z5586,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z6518 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R Z7106 u71 71),Z2965,Z2965⟩⟩,⟨⟨(R Z404 u71 71),Z4940,(R Z7817 u101 101),(R Z404 u71 71)⟩,⟨(R u32 Z1431 32),Z5836,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6698,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3184,(R Z7247 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z678,Z5142,Z678,Z678⟩,⟨(R u32 Z1633 32),(R Z6086 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2507 113),(R Z6838 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,(R Z7373 u101 101),Z3424,Z3424⟩⟩,⟨⟨Z989,Z5287,Z989,Z989⟩,⟨Z1854,(R Z6294 u77 77),Z1854,Z1854⟩,⟨Z2774,(R (R Z6987 u70 70) u89 89),Z2774,Z2774⟩,⟨Z3645,(R Z7540 u101 101),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z156,Z4772,Z7737,Z156⟩,⟨(R (R Z1275 u9 9) u17 17),Z5671,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u105 Z2169 105),Z6564,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3044,(R Z7135 u71 71),Z3044,Z3044⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5007,Z7851,(R (R Z507 u66 66) u73 73)⟩,⟨Z1485,Z5951,Z1485,Z1485⟩,⟨(R u112 Z2387 112),(R Z6729 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3253,(R Z7270 u101 101),Z3253,Z3253⟩⟩,⟨⟨Z738,Z5185,Z738,Z738⟩,⟨(R u96 Z1655 96),(R Z6120 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2614 113),Z6870,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z7408 u77 77) u122 122),Z3454,Z3454⟩⟩,⟨⟨Z1025,Z5341,Z1025,Z1025⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6348 u77 77),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2807,(R (R Z7010 u70 70) u101 101),Z2807,Z2807⟩,⟨Z3677,(R Z7579 u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4822,(R Z7767 u122 122),(R Z192 u67 67)⟩,⟨(R (R Z1357 u89 89) u122 122),Z5730,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u105 Z2229 105),(R Z6606 u101 101),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3078,(R (R Z7164 u71 71) u122 122),Z3078,Z3078⟩⟩,⟨⟨Z557,Z5066,Z557,Z557⟩,⟨(R u96 Z1549 96),Z6006,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R Z6753 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3319,Z7315,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5225,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6166 u71 71),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2669,(R (R (R Z6898 u70 70) u71 71) u122 122),Z2669,Z2669⟩,⟨Z3505,(R Z7457 u77 77),Z3505,Z3505⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5413,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R Z1976 u70 70),Z6400,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2836,(R Z7047 u71 71),Z2836,Z2836⟩,⟨Z3794,Z7618,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4900,Z7792,(R Z326 u5 5)⟩,⟨Z1403,Z5792,Z1403,Z1403⟩,⟨(R u112 Z2275 112),Z6660,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3152 u121 121),(R (R Z7199 u77 77) u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z605,Z5103,Z605,Z605⟩,⟨(R u96 Z1599 96),(R Z6046 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3352,(R Z7349 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5257,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1818,Z6220,Z1818,Z1818⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R Z6924 u70 70) u101 101),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3572,(R Z7512 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z1165,Z5524,Z1165,Z1165⟩,⟨(R (R Z2029 u71 71) u101 101),Z6444,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2890,(R (R (R Z7071 u71 71) u77 77) u89 89),Z2890,Z2890⟩,⟨Z3832,(R Z7695 u89 89),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3883,(R Z7723 u89 89),(R u1 Z91 1)⟩,⟨(R u96 Z1232 96),Z5603,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6526 u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3005,(R (R Z7122 u71 71) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z471,Z4953,Z7838,Z471⟩,⟨(R u96 Z1445 96),Z5859,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R Z6708 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3208,Z7255,Z3208,Z3208⟩⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨(R u96 Z1643 96),(R Z6094 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2551 113),Z6846,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3430,(R Z7385 u122 122),Z3430,Z3430⟩⟩,⟨⟨Z993,Z5298,Z993,Z993⟩,⟨Z1859,(R Z6312 u77 77),Z1859,Z1859⟩,⟨Z2778,(R (R Z6991 u70 70) u89 89),Z2778,Z2778⟩,⟨Z3654,(R Z7544 u101 101),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z161,Z4776,(R Z7743 u101 101),Z161⟩,⟨Z1316,Z5684,Z1316,Z1316⟩,⟨Z2198,(R Z6572 u101 101),Z2198,Z2198⟩,⟨(R Z3048 u121 121),(R (R Z7142 u71 71) u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z512,Z5046,Z512,Z512⟩,⟨Z1519,(R Z5960 u71 71),Z1519,Z1519⟩,⟨(R u48 Z2403 48),(R (R Z6737 u71 71) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3262,Z7285,Z3262,Z3262⟩⟩,⟨⟨Z742,Z5192,Z742,Z742⟩,⟨Z1712,(R Z6136 u71 71),Z1712,Z1712⟩,⟨Z2628,Z6879,Z2628,Z2628⟩,⟨Z3462,(R (R Z7434 u77 77) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z1036,Z5353,Z1036,Z1036⟩,⟨Z1930,Z6368,Z1930,Z1930⟩,⟨Z2817,(R (R Z7014 u70 70) u101 101),Z2817,Z2817⟩,⟨Z3716,(R Z7584 u89 89),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z263,Z4843,(R Z7772 u101 101),Z263⟩,⟨Z1362,Z5743,Z1362,Z1362⟩,⟨Z2240,(R Z6613 u101 101),Z2240,Z2240⟩,⟨(R Z3101 u122 122),(R Z7168 u71 71),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z563 u67 67),Z5070,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1559 96),Z6016,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),Z6760,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3323,(R Z7321 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5231,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1787 u33 33),Z6180,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2673,(R (R Z6906 u70 70) u89 89),Z2673,Z2673⟩,⟨Z3514,(R (R Z7476 u77 77) u122 122),Z3514,Z3514⟩⟩,⟨⟨Z1113,Z5429,Z1113,Z1113⟩,⟨Z1992,Z6412,Z1992,Z1992⟩,⟨Z2840,(R Z7051 u71 71),Z2840,Z2840⟩,⟨Z3813,Z7625,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z357,Z4915,(R Z7803 u101 101),Z357⟩,⟨(R Z1407 u89 89),Z5809,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2285 112),Z6670,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3157 u121 121),(R Z7207 u101 101),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z617,Z5116,Z617,Z617⟩,⟨(R u96 Z1603 96),(R (R Z6058 u70 70) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),Z6802,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3378,Z7353,Z3378,Z3378⟩⟩,⟨⟨Z941,Z5261,Z941,Z941⟩,⟨Z1826,Z6228,Z1826,Z1826⟩,⟨Z2749,(R Z6949 u70 70),Z2749,Z2749⟩,⟨Z3616,(R Z7517 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u85 Z1175 85),Z5543,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2045 48),(R Z6494 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R Z7077 u71 71) u77 77),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,⟨Z3860,(R Z7700 u89 89),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R (R Z7706 u89 89) u101 101),(R u1 Z37 1)⟩,⟨(R u85 Z1189 85),Z5562,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2061 112),(R Z6500 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2947 57),(R (R Z7087 u71 71) u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z374,Z4926,(R Z7810 u101 101),Z374⟩,⟨(R Z1412 u89 89),Z5825,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2304,Z6684,Z2304,Z2304⟩,⟨Z3166,(R Z7239 u89 89),Z3166,Z3166⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5132,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1608 96),(R Z6068 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),(R Z6830 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3394,(R Z7362 u101 101),Z3394,Z3394⟩⟩,⟨⟨Z967,Z5266,Z967,Z967⟩,⟨Z1845,Z6272,Z1845,Z1845⟩,⟨Z2763,(R Z6965 u70 70),Z2763,Z2763⟩,⟨Z3632,(R Z7523 u101 101),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4743,(R Z7728 u89 89),(R u1 Z102 1)⟩,⟨(R u96 Z1242 96),Z5628,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2155,Z6548,Z2155,Z2155⟩,⟨Z3030,(R (R Z7127 u71 71) u89 89),Z3030,Z3030⟩⟩,⟨⟨(R Z483 u9 9),Z4985,Z7844,(R Z483 u9 9)⟩,⟨(R u96 Z1456 96),Z5872,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),(R Z6717 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3232,(R Z7262 u122 122),Z3232,Z3232⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z5164,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R u96 Z1648 96),(R Z6104 u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2574 u122 122),Z6854,(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3437,(R Z7392 u122 122),Z3437,Z3437⟩⟩,⟨⟨Z1016,Z5305,Z1016,Z1016⟩,⟨Z1867,(R Z6328 u77 77),Z1867,Z1867⟩,⟨Z2784,(R Z7000 u70 70),Z2784,Z2784⟩,⟨Z3663,(R Z7558 u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z185,Z4791,Z7755,Z185⟩,⟨Z1329,Z5704,Z1329,Z1329⟩,⟨(R u105 Z2217 105),Z6586,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3055,(R (R (R Z7149 u71 71) u101 101) u122 122),Z3055,Z3055⟩⟩,⟨⟨Z531,Z5059,Z531,Z531⟩,⟨(R u32 Z1531 32),(R Z5970 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2409 48),(R Z6743 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7298 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5202,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6150 u71 71),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z6890 u70 70) u71 71) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3493,(R (R Z7440 u77 77) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1041,Z5368,Z1041,Z1041⟩,⟨Z1948,Z6384,Z1948,Z1948⟩,⟨Z2827,(R (R Z7034 u70 70) u122 122),Z2827,Z2827⟩,⟨Z3759,Z7592,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z305,Z4863,Z7785,Z305⟩,⟨Z1376,Z5760,Z1376,Z1376⟩,⟨(R u48 Z2255 48),(R (R Z6620 u101 101) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z7179,Z3108,Z3108⟩⟩,⟨⟨Z574,Z5077,Z574,Z574⟩,⟨(R u32 Z1575 32),Z6026,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),(R Z6768 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3328,(R Z7329 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5241,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1797,(R Z6202 u101 101),Z1797,Z1797⟩,⟨Z2678,(R Z6913 u70 70),Z2678,Z2678⟩,⟨Z3534,(R (R Z7487 u77 77) u122 122),Z3534,Z3534⟩⟩,⟨⟨(R u85 Z1122 85),Z5476,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2009,Z6426,Z2009,Z2009⟩,⟨Z2867,(R Z7058 u71 71),Z2867,Z2867⟩,⟨Z3825,Z7632,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z7710 u89 89) u101 101),(R u1 Z41 1)⟩,⟨(R u32 Z1210 32),Z5580,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z6512 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R Z7097 u71 71),Z2958,Z2958⟩⟩,⟨⟨Z398,Z4932,(R Z7814 u101 101),Z398⟩,⟨(R u32 Z1425 32),Z5831,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2315,(R Z6692 u122 122),Z2315,Z2315⟩,⟨Z3180,(R Z7244 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z671,Z5139,Z671,Z671⟩,⟨(R u32 Z1629 32),(R Z6080 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2485 112),(R Z6835 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3412,(R Z7367 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5277,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1851,(R Z6284 u122 122),Z1851,Z1851⟩,⟨Z2770,(R (R Z6983 u70 70) u89 89),Z2770,Z2770⟩,⟨Z3641,Z7533,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z146,Z4760,(R Z7732 u89 89),Z146⟩,⟨(R u57 Z1258 57),Z5652,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u105 Z2164 105),(R Z6558 u122 122),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3035,(R Z7132 u71 71),Z3035,Z3035⟩⟩,⟨⟨Z501,Z4998,Z7848,Z501⟩,⟨Z1472,Z5930,Z1472,Z1472⟩,⟨(R u112 Z2378 112),(R (R Z6723 u70 70) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3248,(R Z7267 u101 101),Z3248,Z3248⟩⟩,⟨⟨Z735,Z5178,Z735,Z735⟩,⟨(R u96 Z1652 96),(R Z6114 u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2605 113),(R Z6859 u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3446,(R Z7396 u122 122),Z3446,Z3446⟩⟩,⟨⟨Z1021,Z5312,Z1021,Z1021⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6340 u77 77) u122 122),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2795,(R Z7005 u70 70),Z2795,Z2795⟩,⟨Z3670,(R Z7564 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4817,Z7764,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1354 u89 89),Z5717,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u105 Z2226 105),Z6596,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3074,(R (R Z7160 u71 71) u122 122),Z3074,Z3074⟩⟩,⟨⟨Z544,Z5063,Z544,Z544⟩,⟨(R u32 Z1535 32),Z5992,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),(R Z6747 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7307,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z5217,Z777,Z777⟩,⟨(R Z1759 u97 97),(R (R Z6160 u71 71) u122 122),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2665,(R (R Z6895 u70 70) u71 71),Z2665,Z2665⟩,⟨Z3500,(R (R Z7450 u77 77) u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5393,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6392 u122 122),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2833,(R Z7043 u71 71),Z2833,Z2833⟩,⟨Z3763,(R Z7602 u122 122),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z320,Z4878,Z7789,Z320⟩,⟨Z1394,Z5785,Z1394,Z1394⟩,⟨(R u112 Z2269 112),(R Z6628 u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z7185 u122 122),Z3121,Z3121⟩⟩,⟨⟨Z591,Z5091,Z591,Z591⟩,⟨(R u32 Z1580 32),(R Z6036 u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2468 48),Z6774,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3337,(R (R Z7345 u89 89) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z927,Z5253,Z927,Z927⟩,⟨(R (R Z1814 u67 67) u97 97),Z6214,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2712 113),(R Z6919 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3560,Z7496,Z3560,Z3560⟩⟩,⟨⟨(R Z1147 u70 70),Z5505,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z6438 u122 122),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨Z2878,(R Z7064 u71 71),Z2878,Z2878⟩,⟨Z3829,(R Z7692 u89 89),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3879,(R (R Z7720 u89 89) u122 122),(R u1 Z45 1)⟩,⟨(R u32 Z1219 32),Z5589,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z6520 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R (R Z7118 u71 71) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R Z405 u70 70),Z4942,(R Z7834 u122 122),(R Z405 u70 70)⟩,⟨(R u32 Z1432 32),Z5837,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),Z6700,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3192,Z7248,Z3192,Z3192⟩⟩,⟨⟨Z679,Z5143,Z679,Z679⟩,⟨(R u32 Z1636 32),(R Z6088 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3425,(R (R Z7374 u101 101) u122 122),Z3425,Z3425⟩⟩,⟨⟨Z990,Z5288,Z990,Z990⟩,⟨Z1856,(R Z6296 u77 77),Z1856,Z1856⟩,⟨Z2775,(R (R Z6988 u70 70) u89 89),Z2775,Z2775⟩,⟨Z3647,(R Z7541 u101 101),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z158,Z4773,(R Z7738 u122 122),Z158⟩,⟨Z1307,Z5679,Z1307,Z1307⟩,⟨(R u105 Z2171 105),Z6566,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3045,(R Z7136 u71 71),Z3045,Z3045⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5028,(R Z7852 u122 122),(R (R Z509 u66 66) u73 73)⟩,⟨(R u85 Z1501 85),(R Z5954 u70 70),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2388 112),(R Z6730 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3254,(R Z7280 u122 122),Z3254,Z3254⟩⟩,⟨⟨Z739,Z5186,Z739,Z739⟩,⟨(R u96 Z1656 96),(R (R Z6126 u71 71) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),Z6872,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R (R Z7412 u77 77) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1027,Z5345,Z1027,Z1027⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6350,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7011 u70 70) u101 101),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3680,(R (R Z7580 u89 89) u101 101),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z258,Z4825,Z7768,Z258⟩,⟨(R (R Z1358 u89 89) u122 122),Z5731,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u105 Z2230 105),(R Z6608 u101 101),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3086,(R Z7165 u71 71),Z3086,Z3086⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5067,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),Z6008,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),Z6754,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3320,Z7316,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5227,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6168 u71 71),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2670,(R Z6901 u70 70),Z2670,Z2670⟩,⟨Z3506,(R (R Z7458 u77 77) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5414,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1977,(R Z6406 u89 89),Z1977,Z1977⟩,⟨Z2837,(R Z7048 u71 71),Z2837,Z2837⟩,⟨Z3799,Z7619,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z353,Z4903,Z7793,Z353⟩,⟨Z1404,Z5794,Z1404,Z1404⟩,⟨(R u112 Z2279 112),(R Z6662 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3153 u121 121),Z7202,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z613,Z5104,Z613,Z613⟩,⟨(R u96 Z1600 96),(R Z6048 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R Z6787 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3359,(R (R Z7350 u89 89) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5258,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1821,(R Z6222 u122 122),Z1821,Z1821⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R (R Z6935 u70 70) u77 77) u89 89),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3613,(R Z7513 u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1166,Z5526,Z1166,Z1166⟩,⟨(R u48 Z2039 48),Z6446,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2891,(R (R Z7073 u71 71) u77 77),Z2891,Z2891⟩,⟨Z3854,(R Z7696 u89 89),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3884,(R (R Z7724 u89 89) u122 122),(R u1 Z92 1)⟩,⟨(R u96 Z1235 96),Z5617,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z6527 u89 89),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3006,(R (R Z7123 u71 71) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z472,Z4971,(R Z7840 u122 122),Z472⟩,⟨(R u96 Z1446 96),Z5862,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),Z6712,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3210 u122 122),(R Z7257 u101 101),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨(R u96 Z1644 96),(R Z6096 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2552 113),(R Z6848 u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3432,Z7386,Z3432,Z3432⟩⟩,⟨⟨Z999,Z5299,Z999,Z999⟩,⟨Z1860,(R Z6314 u77 77),Z1860,Z1860⟩,⟨Z2780,(R Z6992 u70 70),Z2780,Z2780⟩,⟨Z3656,(R Z7545 u101 101),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z162,Z4778,(R Z7744 u101 101),Z162⟩,⟨Z1317,Z5692,Z1317,Z1317⟩,⟨Z2206,Z6578,Z2206,Z2206⟩,⟨(R Z3049 u121 121),(R Z7143 u71 71),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z517,Z5053,Z517,Z517⟩,⟨(R u32 Z1520 32),Z5962,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),(R Z6738 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3264,(R Z7287 u122 122),Z3264,Z3264⟩⟩,⟨⟨Z745,Z5196,Z745,Z745⟩,⟨Z1725,(R (R Z6138 u71 71) u101 101),Z1725,Z1725⟩,⟨Z2645,(R Z6881 u122 122),Z2645,Z2645⟩,⟨Z3465,(R (R Z7435 u77 77) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1037,Z5355,Z1037,Z1037⟩,⟨Z1931,(R Z6370 u101 101),Z1931,Z1931⟩,⟨Z2820,(R (R Z7024 u70 70) u122 122),Z2820,Z2820⟩,⟨Z3719,(R (R Z7585 u89 89) u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z267,Z4848,(R (R Z7773 u101 101) u122 122),Z267⟩,⟨Z1369,Z5744,Z1369,Z1369⟩,⟨(R u48 Z2247 48),(R Z6614 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,(R (R Z7170 u71 71) u122 122),Z3103,Z3103⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5071,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1560 96),(R Z6018 u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R Z6761 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3324,Z7322,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5234,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6182,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2674,(R Z6907 u70 70),Z2674,Z2674⟩,⟨Z3515,(R Z7478 u77 77),Z3515,Z3515⟩⟩,⟨⟨Z1114,Z5436,Z1114,Z1114⟩,⟨Z1993,Z6414,Z1993,Z1993⟩,⟨Z2841,(R (R Z7053 u71 71) u77 77),Z2841,Z2841⟩,⟨Z3816,Z7626,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z359,Z4916,(R Z7804 u101 101),Z359⟩,⟨(R Z1408 u89 89),Z5813,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2286 112),Z6672,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,(R Z7212 u122 122),Z3158,Z3158⟩⟩,⟨⟨Z621,Z5119,Z621,Z621⟩,⟨(R u96 Z1604 96),(R (R Z6060 u70 70) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R Z6807 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3380,(R Z7354 u101 101),Z3380,Z3380⟩⟩,⟨⟨(R Z957 u17 17),Z5262,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1828,Z6238,Z1828,Z1828⟩,⟨Z2750,(R (R Z6951 u70 70) u101 101),Z2750,Z2750⟩,⟨Z3617,(R Z7518 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u85 Z1178 85),Z5548,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2047 48),(R Z6495 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 (R u49 Z2902 49) 57),(R (R Z7078 u71 71) u77 77),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩,⟨Z3861,(R Z7701 u89 89),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32596 ok32596)
