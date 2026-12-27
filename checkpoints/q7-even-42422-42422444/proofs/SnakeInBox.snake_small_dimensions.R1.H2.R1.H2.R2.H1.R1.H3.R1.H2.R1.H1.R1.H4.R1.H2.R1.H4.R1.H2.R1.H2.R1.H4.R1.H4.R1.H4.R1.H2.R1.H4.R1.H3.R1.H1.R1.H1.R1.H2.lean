import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s12741 : Store4 := (node (node (node (node (node (lf 155655) (lf 12819292319) (lf 3514795) (lf 141296640294924)) (node (lf 44531361898505) (lf 999913480378728590) (lf 3408225) (lf 111061479538758)) (node (lf 52231030431767) (lf 138003542139091) (lf 9371657643955939688476) (lf 134150485868566)) (node (lf 12215287987) (lf 140753663295664) (lf 9298140892434703007788) (lf 107759387852868))) (node (node (lf 13745036271621) (lf 2105505) (lf 3522841) (lf 141297311465494)) (node (lf 5570453523) (lf 1728595) (lf 3342711) (lf 9002641686692668473352)) (node (lf 1351717) (lf 16980353181) (lf 9298140883638609985564) (lf 97867541135396)) (node (lf 65424633258007) (lf 1684415537855774774) (lf 9371864823832450269238) (lf 65424633258007))) (node (node (lf 1663117) (lf 14027399305) (lf 3391797) (lf 10805493798)) (node (lf 118209782210711) (lf 14832804051) (lf 5829873768000938803216) (lf 639588120148426764)) (node (lf 828759099802157192) (lf 1826977) (lf 7379535385880762466334) (lf 11946262578)) (node (lf 16711622839) (lf 2072701) (lf 9298086866831360507980) (lf 16711622839))) (node (node (lf 112711552868493) (lf 100344237589254090412032012) (lf 3457353) (lf 2105452)) (node (lf 10404224882845128286226) (lf 122060287959190) (lf 6862891440528599253016) (lf 9530343438)) (node (lf 12752117902) (lf 16712081609) (lf 9372026940224896368670) (lf 13556891722)) (node (lf 8389107757) (lf 1056881) (lf 1157502079175065608) (lf 8389107757)))) (node (node (node (lf 2483134469) (lf 466993) (lf 3244303) (lf 1157509776159227918)) (node (lf 79724190736521) (lf 5436465225) (lf 3514795) (lf 137449758998598)) (node (lf 8191210140627843104918) (lf 9224371956933029675162) (lf 6862972507520915324956) (lf 945838390623387670)) (node (lf 33538661834789) (lf 68727597867061) (lf 8043618181331607306286) (lf 945866977925742662))) (node (node (lf 40133852274697) (lf 5704851525) (lf 3391773) (lf 945844442769276954)) (node (lf 12080873624) (lf 1522266157712302098) (lf 3473785) (lf 107761266884616)) (node (lf 12080971941) (lf 8523603999) (lf 6862945487022662680606) (lf 115459727441956)) (node (lf 855785096552530070) (lf 13872528070710125068344) (lf 9372026953419035902006) (lf 855785096552530070))) (node (node (lf 111061010333836) (lf 181425459003467) (lf 3375425) (lf 13153894433)) (node (lf 117659959279767) (lf 16443416773) (lf 6862900443329807499280) (lf 97865930522636)) (node (lf 96768634421388) (lf 1777825) (lf 8855274911780210950174) (lf 115461874925636)) (node (lf 138001394393267) (lf 114852675792889672121417788) (lf 9298239990318203011150) (lf 138001394393267))) (node (node (lf 25840603766799) (lf 112713566560397) (lf 3293515) (lf 17248977012)) (node (lf 33537051025421) (lf 5973385241) (lf 8043492068447412797464) (lf 882783599672721422)) (node (lf 7583703081) (lf 136355549610152) (lf 9371864816135868874792) (lf 14093762642)) (node (lf 16980091067) (lf 2105585) (lf 801729253485199368) (lf 16980091067)))) (node (node (node (lf 4764803079) (lf 2105535) (lf 3490065) (lf 882794047180668942)) (node (lf 7674638256168252850316) (lf 5436448785) (lf 3285391) (lf 115459526410322)) (node (lf 270367) (lf 8389369941) (lf 8043618171436002656284) (lf 9002812833374113513498)) (node (lf 12685058227) (lf 138555110105300) (lf 9298239972726016966702) (lf 12685058227))) (node (node (lf 110512261243017) (lf 14228750533) (lf 3211559) (lf 1157522971775352868)) (node (lf 1237015) (lf 14363033811) (lf 3391869) (lf 9127690248)) (node (lf 1324087979945549830) (lf 17114587351) (lf 8043555122140730982430) (lf 11006820388)) (node (lf 8120639543) (lf 69827377979451) (lf 8043735281518988918842) (lf 8120639543))) (node (node (lf 42333143965709) (lf 14698520779) (lf 3506497) (lf 2105414)) (node (lf 10268893321) (lf 65426781003847) (lf 9371720687753653223440) (lf 134149814779916)) (node (lf 1433647) (lf 958573) (lf 8043681222930297585694) (lf 13154304068)) (node (lf 9224227824150620029082) (lf 69827243729007) (lf 9372026971011221946454) (lf 9224227824150620029082))) (node (node (lf 9961593105863934074886) (lf 990906280989720716) (lf 3227987) (lf 1157532868319674418)) (node (lf 10478164998020239958028) (lf 14564384981) (lf 8043618169236979400728) (lf 9002920913168100835342)) (node (lf 16174686381) (lf 62129722466349) (lf 9297942734051098345516) (lf 16375513196)) (node (lf 4228341807) (lf 3260675) (lf 88519813808136) (lf 4228341807)))) (node (node (node (lf 2617434119) (lf 1515681) (lf 3326231) (lf 88520216461326)) (node (lf 3422740499) (lf 14027448521) (lf 3506545) (lf 141303619698804)) (node (lf 1319071) (lf 14832853197) (lf 9371783744745506291740) (lf 9002956948562189631514)) (node (lf 1499191) (lf 1135043461982617780) (lf 8043618184630142189620) (lf 1499191))) (node (node (lf 109962438312073) (lf 1646665) (lf 3424553) (lf 1318950)) (node (lf 84023517546408279781031942) (lf 12544308438262711230546) (lf 3506557) (lf 7748434226463977652232)) (node (lf 22542605918217) (lf 1056857) (lf 8043564129339985739806) (lf 16375513126)) (node (lf 3825541145) (lf 139654890217690) (lf 9371927876426256826426) (lf 3825541145))) (node (node (lf 13758505101) (lf 42336231399437) (lf 3227975) (lf 14093533217)) (node (lf 50029859676187) (lf 119311441748119) (lf 8043618164838932889616) (lf 90169483231246)) (node (lf 104465417232526) (lf 958501) (lf 8855419026968287068190) (lf 901190)) (node (lf 8389107771) (lf 2105473) (lf 9372081028500401651824) (lf 8389107771))) (node (node (lf 9346855575561) (lf 61028197556239) (lf 3391829) (lf 97867340365874)) (node (lf 17044242358287) (lf 50033349713947) (lf 6862900449926877265948) (lf 107762206408726)) (node (lf 1378131176279400466) (lf 62129856700463) (lf 7600977387255553949740) (lf 16375529588)) (node (lf 4228243487) (lf 3350935) (lf 1157509776025010188) (lf 4228243487))))) (node (node (node (node (lf 141838207991812) (lf 17114325175) (lf 3547567) (lf 1157559254048997388)) (node (lf 44531361882121) (lf 122059751022734) (lf 3440993) (lf 115459526115398)) (node (lf 86441664234464075638292494) (lf 138003676356819) (lf 6862945485923151052828) (lf 10067296278)) (node (lf 12483723443) (lf 2007157) (lf 9371927868729675431980) (lf 107759522070596))) (node (node (lf 22541129293829) (lf 9445588753034933305504) (lf 3244315) (lf 10335035418)) (node (lf 14295474329) (lf 1522266157846528083) (lf 3408249) (lf 78074452492296)) (node (lf 3557105701) (lf 8523604059) (lf 9371927859933582409756) (lf 107763145932836)) (node (lf 65424633159703) (lf 2039929) (lf 9371873831031705026614) (lf 65424633159703))) (node (node (lf 1269903) (lf 972891882211803272) (lf 3424565) (lf 17247944742)) (node (lf 100066162573463) (lf 134704470319301) (lf 6862891436130552741904) (lf 82472767504396)) (node (lf 59926403915789) (lf 2105565) (lf 7527109338470707314718) (lf 134152364916786)) (node (lf 16711622837) (lf 68727329366109) (lf 9372026965513663807564) (lf 16711622837))) (node (node (lf 112711552966797) (lf 100344827939109294114897932) (lf 3539273) (lf 901153)) (node (lf 10404368998033204142098) (lf 8120901719) (lf 8043483061248158040088) (lf 134149948997646)) (node (lf 3288702993) (lf 16712081577) (lf 7600842277067709333544) (lf 134153975529546)) (node (lf 8389107741) (lf 2105599) (lf 725157614459142152) (lf 8389107741)))) (node (node (node (lf 4630618117) (lf 96718788214909369626001440) (lf 3293455) (lf 9529729038)) (node (lf 97316510998665) (lf 7583965263) (lf 3539297) (lf 1157559258209747018)) (node (lf 8191210140627843104910) (lf 9224371956933029609626) (lf 7896026204447548293148) (lf 90170288537626)) (node (lf 64324987412517) (lf 139104933028053) (lf 9297996778346138517550) (lf 111057922768966))) (node (node (lf 92919001391241) (lf 117111747322053) (lf 3440925) (lf 141297579835418)) (node (lf 14228357272) (lf 1522266157846519826) (lf 3506553) (lf 9127378952)) (node (lf 12081004709) (lf 14967070935) (lf 8043537107742221467678) (lf 11006738468)) (node (lf 104465954169010) (lf 1153058410180837560) (lf 9372062982216054931510) (lf 104465954169010))) (node (node (lf 1155085) (lf 181425459019851) (lf 3408193) (lf 13154656324)) (node (lf 10330573028833030774806) (lf 9003002018649834406084) (lf 7895918111459421437968) (lf 107761535320076)) (node (lf 103365905588364) (lf 2105553) (lf 9150422816960100646942) (lf 13154222148)) (node (lf 138001528610995) (lf 114852675792886373586534460) (lf 9372026966613175435342) (lf 138001528610995))) (node (node (lf 43432789811215) (lf 990906280989769924) (lf 3342667) (lf 966689)) (node (lf 51129237069837) (lf 8120901705) (lf 6715371531134182948888) (lf 9002893891570336563214)) (node (lf 7583703057) (lf 8389533805) (lf 9372026945722454507560) (lf 134154512400466)) (node (lf 16980091061) (lf 3195139) (lf 945844441561317384) (lf 16980091061)))) (node (node (node (lf 1543626759) (lf 1548465) (lf 3522833) (lf 88520216068110)) (node (lf 7674638256168252850312) (lf 7583965257) (lf 3408241) (lf 141303619682412)) (node (lf 270365) (lf 6241820701) (lf 8855274910680699322396) (lf 1098962979258941466)) (node (lf 12148170917) (lf 138555110105268) (lf 9372026949020989390894) (lf 12148170917))) (node (node (lf 92369178460297) (lf 1468216364308684806) (lf 3227943) (lf 945846092506480676)) (node (lf 17044108140551) (lf 14631469267) (lf 3416479) (lf 9127706632)) (node (lf 1324087980348203014) (lf 14967038111) (lf 9371720695450234617886) (lf 137449960325156)) (node (lf 3825639465) (lf 68727731871803) (lf 8855419042361449857082) (lf 3825639465))) (node (node (lf 42334217707533) (lf 119860593524939) (lf 3522881) (lf 13556596769)) (node (lf 7969822190145161576584) (lf 47834326425623) (lf 7600842263873569800208) (lf 9396207628)) (node (lf 26941189316623) (lf 892997) (lf 7896125284738862252062) (lf 13556596806)) (node (lf 1126004373065261210) (lf 69826975227999) (lf 9372081014206750490710) (lf 1126004373065261210))) (node (node (lf 9961593105864873598982) (lf 1695823) (lf 3277139) (lf 945853789087875122)) (node (lf 10537361549) (lf 14564384969) (lf 8043744270026546003992) (lf 945833994321805326)) (node (lf 11879653521) (lf 68726792233005) (lf 9371729710346070769708) (lf 966764)) (node (lf 4228341791) (lf 3293443) (lf 1125988426656464904) (lf 4228341791)))) (node (node (node (lf 4764917767) (lf 2105529) (lf 3408153) (lf 1157562552718147598)) (node (lf 5570224147) (lf 14027432137) (lf 3539313) (lf 137449758998646)) (node (lf 1319069) (lf 14832804045) (lf 8043681221830785957916) (lf 1098962979393536026)) (node (lf 65424767508503) (lf 66528440148023) (lf 9371864822732938641460) (lf 65424767508503))) (node (node (lf 900812294652559497) (lf 40136939708425) (lf 3277107) (lf 2105382)) (node (lf 100615985504407) (lf 12544308438262711230532) (lf 3539325) (lf 909801898902110216)) (node (lf 10920724719606218129416) (lf 106390194915959185433296928) (lf 8043591150937750011934) (lf 107764085456946)) (node (lf 8120639529) (lf 139654890217658) (lf 9372026955618059157562) (lf 8120639529))) (node (node (lf 13758603405) (lf 59928551710733) (lf 3260743) (lf 14094180434)) (node (lf 50031738724379) (lf 122609976631447) (lf 9372026932528314974224) (lf 97866064740366)) (node (lf 12752126127) (lf 565285) (lf 9150566932148176764958) (lf 16375513158)) (node (lf 4094074909) (lf 1056895) (lf 9372081032898448162936) (lf 4094074909))) (node (node (lf 26939175854093) (lf 61028197523471) (lf 3424597) (lf 141299190513714)) (node (lf 52228882915351) (lf 67626072694811) (lf 8043492070646436053020) (lf 111060741341206)) (node (lf 1378133375436873746) (lf 1648386740299874350) (lf 9371864818334892130348) (lf 137455329034356)) (node (lf 8523341855) (lf 3416479) (lf 738678858970333196) (lf 8523341855))))) (node (node (node (node (lf 872488965) (lf 516153) (lf 3383707) (lf 88520082243596)) (node (lf 82209907429036952849072140) (lf 122059683872910) (lf 3473761) (lf 17247862854)) (node (lf 86441664369572614550765582) (lf 138003407855819) (lf 8043537106642709839900) (lf 882787997585014806)) (node (lf 12483739827) (lf 8389599349) (lf 9372026947921477763116) (lf 107760058941508))) (node (node (lf 22541666164741) (lf 1613893) (lf 3277083) (lf 10805788698)) (node (lf 14295670937) (lf 12470404365078758055954) (lf 3424633) (lf 90169080578056)) (node (lf 2751766533) (lf 6376087583) (lf 9372026939125384740892) (lf 11006427172)) (node (lf 101717107957911) (lf 113643749955258445950812216) (lf 9371900852629469298742) (lf 101717107957911))) (node (node (lf 1663119) (lf 1663051) (lf 3359035) (lf 137449758998566)) (node (lf 117658348617879) (lf 14295916741) (lf 8043483056850111528976) (lf 90169349013516)) (node (lf 846773498580074636) (lf 1810593) (lf 7822257243650597011486) (lf 13153910852)) (node (lf 1531963) (lf 68727329366077) (lf 9372062994310682837068) (lf 1531963))) (node (node (lf 918828892453732493) (lf 114912724082885) (lf 3195211) (lf 1319022)) (node (lf 12550643867) (lf 5973401625) (lf 6862900447727854010392) (lf 9530425358)) (node (lf 7583703085) (lf 16174882985) (lf 9371765736944066543656) (lf 13556957258)) (node (lf 12685107373) (lf 2105597) (lf 738678858701897736) (lf 12685107373)))) (node (node (node (lf 4630814725) (lf 1564849) (lf 3408145) (lf 10805690382)) (node (lf 114908697043081) (lf 5436465169) (lf 3211631) (lf 115459526328402)) (node (lf 8191210140627843072142) (lf 8389369947) (lf 9371765730346996776988) (lf 107762474844186)) (node (lf 11363716799950966136868) (lf 139104933028021) (lf 9371783754641110941742) (lf 115456103563334))) (node (node (lf 110511187435657) (lf 13691846853) (lf 3490077) (lf 1157559254988521498)) (node (lf 116560313417880) (lf 120410953392339) (lf 3539321) (lf 111059801817096)) (node (lf 1324087980348211239) (lf 14967070879) (lf 6862963501421172195358) (lf 11006754852)) (node (lf 855785096552530070) (lf 2056315) (lf 9372080996614564446262) (lf 855785096552530070))) (node (node (lf 15944059559941) (lf 120410416455883) (lf 3440961) (lf 573473)) (node (lf 84628054252200188107210760) (lf 1761367) (lf 8043492064049366286352) (lf 111060070252556)) (node (lf 103365704188044) (lf 1712289) (lf 9297996769550045495326) (lf 13154238532)) (node (lf 138001260109979) (lf 1153060609606779068) (lf 9372081009808703979598) (lf 138001260109979))) (node (node (lf 43433863553039) (lf 8117504253868195217548) (lf 3391821) (lf 2105462)) (node (lf 10478164998020239958042) (lf 5973286937) (lf 7600842268271616311320) (lf 78072573902862)) (node (lf 11879686313) (lf 68727060930637) (lf 7600842279266732589100) (lf 14093828178)) (node (lf 12684992669) (lf 3227907) (lf 141296371859464) (lf 12684992669)))) (node (node (node (lf 2617368583) (lf 1548449) (lf 3211543) (lf 945844441963970574)) (node (lf 7674638256168252833928) (lf 5436416017) (lf 3441009) (lf 17247944812)) (node (lf 270361) (lf 8389369933) (lf 9150422815860589019164) (lf 9002920919765170602010)) (node (lf 16443154611) (lf 136355885252788) (lf 9372080992216517935150) (lf 16443154611))) (node (node (lf 109961364504713) (lf 1468220762355195910) (lf 3309863) (lf 141298250907684)) (node (lf 30238650343447) (lf 14631485651) (lf 3441021) (lf 134149546344456)) (node (lf 1384489) (lf 778329) (lf 6862972508620426952734) (lf 13153894438)) (node (lf 3825639449) (lf 69827243499579) (lf 9150566947541339553850) (lf 3825639449))) (node (node (lf 42334217805837) (lf 1679437) (lf 3547567) (lf 13557309514)) (node (lf 1269787) (lf 65426781003799) (lf 7896026197850478526480) (lf 9002956940865608237068)) (node (lf 34637770711055) (lf 892965) (lf 8043735266125826129950) (lf 14093533254)) (node (lf 4094124085) (lf 1153061709118423230) (lf 9372026973210245202010) (lf 4094124085))) (node (node (lf 927837191354318991) (lf 61028197556295) (lf 3293523) (lf 141299190431794)) (node (lf 8117414157133615939724) (lf 1794139) (lf 9372026936926361485336) (lf 78073245302798)) (node (lf 1466419) (lf 69826572574799) (lf 9371765739143089799212) (lf 16375513198)) (node (lf 8523341883) (lf 3318163) (lf 1157503178955145228) (lf 8523341883)))) (node (node (node (lf 4765048839) (lf 1450145) (lf 3424537) (lf 10805755926)) (node (lf 3422773267) (lf 14027432081) (lf 3252619) (lf 76974940848136)) (node (lf 1319065) (lf 16980353229) (lf 8855419025868775440412) (lf 9224470999834437779482)) (node (lf 30239992635415) (lf 69826975031351) (lf 9372026952319524274228) (lf 30239992635415))) (node (node (lf 1171597) (lf 12101460473106039078920) (lf 3309875) (lf 17247862822)) (node (lf 118208171548823) (lf 14564368595) (lf 3383707) (lf 9002956938666584981512)) (node (lf 11342749833) (lf 1827025) (lf 8043600158137004769310) (lf 111062620389426)) (node (lf 8120639513) (lf 1144052860663316666) (lf 9372026963314640552008) (lf 8120639513))) (node (node (lf 13758734477) (lf 44535388872717) (lf 3293511) (lf 884769)) (node (lf 50029859659795) (lf 122060287959250) (lf 9372080975723843518480) (lf 107761669537806)) (node (lf 11812593806) (lf 2039977) (lf 9298140884738121613342) (lf 115462277578826)) (node (lf 8389107765) (lf 1056893) (lf 17247862817) (lf 8389107765))) (node (node (lf 44531361898509) (lf 122059751022794) (lf 3359067) (lf 141300398391364)) (node (lf 52228882915343) (lf 67626072629275) (lf 8855148809891132719132) (lf 115458787917846)) (node (lf 102816619602099) (lf 13577380161132323012656) (lf 8855364991469339918380) (lf 882803390747803698)) (node (lf 12819325111) (lf 3449251) (lf 10805673996) (lf 12819325111))))) (node (node (node (node (lf 2483101701) (lf 516145) (lf 3211535) (lf 1157562552583929868)) (node (lf 82209907429036952849055752) (lf 1712209) (lf 3490145) (lf 10805493830)) (node (lf 7010483411371519295630) (lf 8191345281055680184474) (lf 9371720694350722990108) (lf 882787998256103446)) (node (lf 1482805) (lf 68727597867093) (lf 9372080991117006307372) (lf 107759522381892))) (node (node (lf 22541666230281) (lf 46734412161093) (lf 3375389) (lf 88521021374490)) (node (lf 14295670941) (lf 1522263958689046546) (lf 3449251) (lf 7231862342004387381256)) (node (lf 99517413531813) (lf 6376054815) (lf 9372080982320913285148) (lf 111061680865316)) (node (lf 105015642841239) (lf 13872528070710259286072) (lf 9371909859828724056118) (lf 105015642841239))) (node (node (lf 1663131) (lf 181424653697099) (lf 3350935) (lf 11946696754)) (node (lf 117659959230615) (lf 16443416787) (lf 9371648630159615164432) (lf 7231862344203410636812)) (node (lf 103365905588388) (lf 2105561) (lf 8043618172535514284062) (lf 111063828348996)) (node (lf 11585104751533025091610) (lf 114852675792889672658288700) (lf 9372081008709192351820) (lf 11585104751533025091610))) (node (node (lf 1171471) (lf 121509793849541) (lf 3244363) (lf 2105454)) (node (lf 981886983952629915) (lf 8120901717) (lf 7895918115857467949080) (lf 7453367389375915655182)) (node (lf 3288670225) (lf 16711753897) (lf 8043618178033072422952) (lf 14093746258)) (node (lf 12685107357) (lf 2105593) (lf 10805641224) (lf 12685107357)))) (node (node (node (lf 1006706695) (lf 1564833) (lf 3440913) (lf 17248141326)) (node (lf 114910844559497) (lf 7583965261) (lf 3244399) (lf 1157559258746617938)) (node (lf 1318945) (lf 6241869853) (lf 7379535384781250838556) (lf 10335649818)) (node (lf 12416622771) (lf 136905641074869) (lf 9371873826633658515502) (lf 12416622771))) (node (node (lf 110512261177481) (lf 14228717765) (lf 3408159) (lf 17248321572)) (node (lf 14228553884) (lf 119861130461395) (lf 3219847) (lf 115457848393736)) (node (lf 1324083581899038726) (lf 14967038159) (lf 7895981169550786134046) (lf 134151425392676)) (node (lf 3825655833) (lf 69827377979483) (lf 8043681238323460374586) (lf 3825655833))) (node (node (lf 24740957921293) (lf 13893214411) (lf 3473729) (lf 1318982)) (node (lf 10330573028833030774792) (lf 48934106488855) (lf 6715371526736136437776) (lf 115458116829196)) (node (lf 846773498580074636) (lf 9445732885817342951584) (lf 9371783745845017919518) (lf 134153572876356)) (node (lf 855787295844221082) (lf 1153060609204125884) (lf 9372026969911710318676) (lf 855787295844221082))) (node (node (lf 9961593097067841052678) (lf 990906280989769868) (lf 3195219) (lf 17249026170)) (node (lf 85837127663781805736280076) (lf 8120901657) (lf 9371765728147973521432) (lf 909805197302775822)) (node (lf 11879686289) (lf 68727060930605) (lf 8855220876281263800364) (lf 901228)) (node (lf 16980091053) (lf 3252619) (lf 1157559253780561928) (lf 16980091053)))) (node (node (node (lf 4764852231) (lf 2105533) (lf 3277079) (lf 1157559254183215118)) (node (lf 1812127763) (lf 7583965201) (lf 3457393) (lf 137449758998636)) (node (lf 270353) (lf 8389369885) (lf 9297996768450533867548) (lf 945840591391571994)) (node (lf 16443154597) (lf 138554908508340) (lf 9371765743541136310324) (lf 16443154597))) (node (node (lf 109962438246537) (lf 1468220762757849094) (lf 3326247) (lf 311329)) (node (lf 47830836387863) (lf 1744981) (lf 3473789) (lf 9127772168)) (node (lf 26940786663461) (lf 761945) (lf 7600842271570151194654) (lf 884774)) (node (lf 8120639541) (lf 139105067032763) (lf 9298140900131284402234) (lf 8120639541))) (node (node (lf 11611021453) (lf 59928551710789) (lf 3211591) (lf 17248632906)) (node (lf 32437673631771) (lf 65426780905495) (lf 9371765723749927010320) (lf 76973196804108)) (node (lf 61026049777679) (lf 958533) (lf 8043744273325080887326) (lf 884806)) (node (lf 4094124061) (lf 140754602934462) (lf 9372063014101892137072) (lf 4094124061))) (node (node (lf 1187857) (lf 43435743043599) (lf 3342675) (lf 1157559256599134258)) (node (lf 1302559) (lf 67626072694859) (lf 6346391615862070296604) (lf 90170020102166)) (node (lf 32439284441139) (lf 69826572574767) (lf 8043618180232095678508) (lf 966766)) (node (lf 4228309023) (lf 3326211) (lf 1157507577001721868) (lf 4228309023)))) (node (node (node (lf 1122313) (lf 2105521) (lf 3490073) (lf 1157559254720086038)) (node (lf 5570256915) (lf 14027399313) (lf 3309943) (lf 7231754255613330292744)) (node (lf 1319057) (lf 14832738461) (lf 9150566931048665137180) (lf 11006165028)) (node (lf 65424633258023) (lf 1684412239320891446) (lf 9371846809433940754486) (lf 65424633258023))) (node (node (lf 1269901) (lf 13490495625) (lf 3326259) (lf 141303619682342)) (node (lf 118209782161559) (lf 121510330785989) (lf 6715299469142098378768) (lf 78074720927756)) (node (lf 11879653513) (lf 2105567) (lf 9371765731446508404766) (lf 115460666966066)) (node (lf 12416639145) (lf 139654822838458) (lf 8855365009061525962828) (lf 12416639145))) (node (node (lf 95118293082253) (lf 59928551661581) (lf 3342663) (lf 1319020)) (node (lf 50031738740763) (lf 999917878962176150) (lf 5829873772398985314328) (lf 115458251046926)) (node (lf 104465417232526) (lf 1646761) (lf 9371927861033094037534) (lf 13556875338)) (node (lf 4094009373) (lf 1056889) (lf 725156514947497992) (lf 4094009373))) (node (node (lf 26939175854089) (lf 114363102478478) (lf 3318163) (lf 1157559257807093828)) (node (lf 52231030431771) (lf 104576584825608357357895706) (lf 9297870667660967264284) (lf 10067230742)) (node (lf 102266796671155) (lf 13577380161132188794928) (lf 9371873825534146887724) (lf 909834881834991684)) (node (lf 12819325087) (lf 3482023) (lf 17248124940) (lf 12819325087))))))
set_option maxRecDepth 524288 in
private def p12741 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfa41b585c2814705d410d82110c7e1a64049c1ab033e0172044c4290966106a031c3ff092d017e10f8217028d01761f483e707ca0f8c1ec85ad0b5216ac02e859f05260bac04984ef022a06f402f857502ca0dbc1bf849507fa1074067806300960f8c04984ef00ba167c1a58221043e007c014809509ad018e1f183e90b5201742cf829307ce16ac1f285ad00be15d41b783d902ca0dfc24b83ff090a113c24a83fd083a124c1fd8429019a1a4c1c48597012613bc0de811500c60bac05380cb0112143202fc3e307ce16ac02e83e50b5a087c10b805f0712165c0a383e907ce049c1b4405f87c60f9c2d5809309de06f406683e90b5201742cf82eb05260f942d683d906960d0c34983a906da12a42d083ff08c2028c11e805f044a09c2051c3e3012613bc02e859f003e00a421084d68127018c1f183e70b5601742cf82eb07ca16b41ec821f042e040407e80a50146165c28681dd036e0ea404984a3029e0fec090844081fb018c1f183e70b560f9407e85ac8203033403183e307d216a41f385ab07ca16b42ba836f0d2603f61c480a50b2d033603183e307d216a41f3805d0b3e0a4c1f285ad07b20e0c1c980cd0aea05941b781e106fe124c1fd84b107960c5c053850c819b0f9c1f283e900ba0e4c1b4838300c60f8c10f821b042e1f34093801f029e1f4c02fc04b07c60fa42d483e70b5601742cf82eb05260f640de83a9094a0ff40498115081e143402f84d702d6021a049c04b07c60fa42d483e70b5601742cf82eb07ca16b41ec87d701fa0db426b80610b41018e02e822f07ca0f8c2d685a507d216a402e859f06960d0c03181010b41018e1b682270cf901761a58063003e05a411283e307d216a402e85a1051e0f942d6836d062a0f64110821f019a012c131846d07f6124c1bf816b09ae00f404940cd87c601742d08063003e0d2c110821f012a033426b416980c6007c1a3834b0485017602e81690d260d2c1a1828b045609ac138428b87ce0f941c8426b86960d0c115804104d505a61f183e70b560f942d6834b06860e1c2d2822b020101761a5834300ba0406135804104e103f61f283e30b5a078c18b83e90b520a5c0b5811707ce16ac1ec82210752128c25283fb07fa10a4207848301de021419d80d501fa019c3e5853e80bb0f8c1f285ad00ba0f9c2d583d9044a08ac2d2838705ce0c441d484a307f611e415d40cd87c60fa42d483e50b5a0db410f82170c02014c0a58574811302c41f283e30b5a0f6419f822104220c5c0f1833b01de082c08080d5021214fa031c3e307d216a41f285ad06960d0c044836f06da15d42d0805d02d21f74138804b00c2018c26b850d022e05ac18b81e3019a10341fd842901e101761f183e90b520f942d6836d0b420dbc2ba83e70b56087c10b81bb036e15942cb812700ba053a0b4c3e307ce16ac2d283e50b5a0e1c0b483910bdd05a61f183e70b56169417383e50b5a0e1c1ec83a9094a0ff420783e90b5202241b685a106de15d41a5834302d2033411f8270819b012c03084d7022e1f6a044c3e307ce16ac1f485a907ca16b41ec85ed047e05a4044849507fa129414580cd0b4a0e1c1d3c2e7075103361f183e70b5617b4145823f07d216a40b48089092a0ff421c867d019a0bbc27780310aca0d6c09d428b837606f42b2803109dd03362f6823f07c60fa42d48169011212541fe84a5083a17741f385ab07ca16b41ec83a9074e0e242d38597019a1f4a044c3e307d216a41ec834b06860cfc1bf828f05160a5c2d085a309ae09c4044828282d305a40b58565005e135a2d3c0b107c60d1c19f868505c20b5c2d347dd87c60fa42d483e50b5a08ac2d0836d047e17b23edc297010d1f660b5829706fd1f5e0f1831707520f2c25187d5896612c23e9c0a509dd10861a58221043e018404a4403880610823d6c2ab08e7000c239849107e110de21b87ad04691f4617b82a88f9f065c1c947cd82da049c0a047cb84220cfc0854441888206323e4c45704691f1e225820a8f8b100c24544878802121c19d4423893a108a3e1c2e7057505160938144859708ac16547c1823a034c1a382228f7f049c0a347438e820d443a1463b8c7218ec111463186a21d8a20ac63108291ef60c980a881a704740694107823207fc083446788ce11c23ddc0730f7312f422c47b78cd20aaa219c433097b12742044445897a11121f7c40907de10cc09747b5858a0aca20bc491082d17261f483e507c617341bb85c88f67055c30747b18f5608ca22ec47f08b90fd600183f387ea0fca2c8c59104650fe61fc84368f5f10dc11b87ad87f2117a203c4af080d1eae22e847f086919c611b866988ae18c6257846e88cf1274233417b833e05ea1ddc3e507760f9c3cb866887770eec318867706a219d2318c3e507760f9c1c883930592065c338835b0c610eee1f283e30f560eea23ac47f08e91eae0ba82170422073a3d4c49108e51e9e00e81308f4b11d423f843c8f4700540ab81328f430674310479f87ce0f9416383908877124421d479d84921e6e00184670ae312741f6456f87d20f942b8856e88d311fc234425784ae09223ccc2750f27092c11b85918f2a11922b8c3e907ca0dc41b985908adf15c41b6856e8cd31e4c3344797832a0e4a3cac4af08ad1e4e1a88660886312bc2184791813e0aaa3c7c01d0265) (ReplayFast.packedGroup 6 0x18b4213840508fa0bfc1d683b30b760a4c0e8402d87ca0f8c1f485d903c60c5c089805706960d0c016802f09ea0784076862d085a017c20084b9006209c2017c02d07c60fa4108833f005602c411081090ac20f942ec83e70bae0d1c05b80b50ba20174049802f0b9d024e1f383e50436084415b83870c5a0e640ca81ac810311ec15c402d87c60fa4108833f005602c411081090ac2085c07d80d70b7602042e7802d075a074a040c3e307d2084419f802b01620884084856100d613d407c81e1008a094402f861680d70f8c1f48211067e00ac0588221021215841a380b70ba200be15682de805b0f941f183e90bb2078c18b811300ae0f9c2eb83d90696088410f838705ce0f1c25884b509720fec1fe84010836120423d842d06760aec049825d01fa09342e5828d0512136c2de8095005e00b400f856b09ea06ec067403183c60c5c1ec8343067e0e0c1318168805700ac1fd8429006219841f183e900ae085c10f806b029e16140a1862e80d701ac01583fb08f20f941f183e90bb20c5c02b83e70bae0d2c1a1808104e2089411585cf070e1f0a040c0a3010200ac1fd84290061020602b83e907c6087c10b80550296161203fc34b0686087c10b8047029601f61378175014501ae035813d03b901ee1c481b7031901ae01583fb08520f941f183e90bb20c5c089805707ce175c1a58221043e025426d807d07121674049804f0b0a049c0ee83e307d200ac1fd806b00f6173a03ec3e907c600ac1fd806b0b9e12c421483e50bb2078c18b83d9078e0eb41f183e90696087c1108057012a136c1f285d903c60c5c0898343067e024c076805101aa03f413882c9058a0c2434782fb0ba901ae1f183e90696087c1108057012a136c23c842907ca176418b811307ce175c1a1838705ce024c15d8051044a01aa018c3e307d20f942ec81e3062e00c203dc3e307d20d2c10f822100ae025426d802b07f611b421483e50bb2078c18b811306860cfc03d82250456028c028829101de098406a83bb048a181c185822680f70f8c1f4834b043e088402b809509b600ac1fd842907ca17640f18317068600c4028806b84e203f2018c11301e100ae1f183e902260f9c2eb841b005613d417781bd019500ae1f183e90062167401581e10c3e065410d81e10c3e08440d6805d0f3e09aa015c05707c60f9c1f4834b0442087c03584db012a00ac016836880d70f8c1f383e90bae01ac2e882e3090210bc1f285d9062e044c02b83d900f608140d8805d017603442b0832706760414040807d0bc101ee25183e307d200c42ce83e70bae01ac2e882e300f61204225842f07ca17640f183170226015c1ec82170422082c0f080d1074a0e6c02e80bb0ac20c9c0f9833b0b7605f40e780d505fa040c04085e080f708241f183e707d2175c1ec81e1075101ae1f183e90062167425183e70bae0f6405f805d0362078405283a70b9d00c6225842f08360f941f183e90bb2078c089805707ce175c1ec834b0442087c1c481b7051e13d4066833505c60b9c17585d10b9e16f403580bd017e158402e81f704160414033809109b600c403f406b80ae187c02f82c900d500c61f483e3068e086c103816700f615ac08280310ac202f4069407f87c60fa41f385d7019a0bac2de82e30ba20cd420d828f09ea06dc225842f07ca17640f1811300ae0f642fb80bd017e158402e81f7041604140b3807f0ad600c42f040cd87c60fa41f385d7036e0f942ec838901990bf6240842f07ca0f8c1f485d9062e044c02b83e70bae0f641a58221043e0e6c02e80bb0ac20c9c19d810300ce01f404884da851f06dc08982ef019509ae1f183e707d2175c1a3833f0c420b7c135426387ce0f94161839082b3129c20e4069889a082a02bc3e907c6088410f8211007a00fc13181590f96164c2b0806909b6016402b80a302ea1982131c3e507c60fa42ec8343067e085c108803d007e01041dd81d30616186c2dd83b30ba9090e08a80cf010e1074253840e814f173c053859c844f0bf42ea41e187ca0f8c1f485d907ce175c1c383890b9e02942ce416986120eb41e3406b87d20f8c1a583430442087c10b826d04a20114023824f0baa024407a87cb0b96136c292856100d6036430440c78912107a049c1e301e1017e04983e507ce0e640cb8101044e0f9404983e70732065c02f80a281270a4c0808169058e028c1a3833f0436084416e81ab00ba031c0f082430125031e06880c684870fa41f383e304c5089e147867c82d30d1c1a5824307d20f9c1f283690f9e05a202fc05f02eb0fa41f283e302ea089c2ec429387ce0f943cb428f86b618d2049c6750d2a086c10880928517025426d426384c60db42eb826b87361742131c3e707ca0f8c2ed839b0ba5089e1b8858682eb0fa41f1817483c319ec3d0864283bb0fa41f3836882eb0db41b9858482d3087c10d814082030b2411840a387d20f8c2e183e50b8e0dac051863502020d6c33e8165847e08b2080c5ed014618d41f1821f0436050431e81390ad103f610f80a307c60f942e383e90b86085c0a7857b06de1982066c3d909460ea2017c34b0442087c017809481470f8c1f385c507ca171c1c283e301fa03342cd80a3032619da07ec3e3019a065c2cd40cd87ce0f8c2e283e50b8e061c1c480cd07261a4a049c0930c7903361f183e50b8e)) (q (ReplayFast.packedGroup 6 0x46c1da83b105750bf608c811b075e0ae615c854c81c7108c071416f82de025217dc09d000507f600e8002821b07f4095810d0251084e32583530cbd08061aa868c83ff0564034414d83c6082a0a4c1930251042e0a482130299041e0b5829700f903060608185020e07fc08582db05f5030610080c102160bee19682b485e70b4c153407f865601fa12fc2f704bd07860f0820a83cb0c1415a407f85e601fa0dfc279049504360df81e4818308040608333021907960b681e504450bae08d811d0f79098608d811d0155081e05c8237040e117a0f7c1ef02e900ae015826080ff00ac03f42e780560d3a111c02b04450b8e1ce837a8583005c11942bb8526157215cc0d90a2d0aae2c5858d075e162214dc4f70a62036c29642938b6e035c29040f381e602ba148c591048d09fe09a827e851f03e4039428d82ae005409741e18faa0782145c193030507b60f6814a85130e8c1cf4179814205e2142c0f1040a038a141c197025105e60cf817882e305c40dd427f830e04a213ec0190261093604d82d50346093211ec2d1047909c611c822e84df0b0c159426d812e000a135c3bf077207a40db41c18382069a134c2c10565098e17a82cd056909861808303069d097e125825d88ce0aa212cc0110469094623982a6849b006405c4245847e08ba11ec01d046908ae164822e8317062c0bc42278472089615b822e8073034401c400f801e0fd2110c3f5087a05e210fc01b0469086e0f2814a842f08e412a822c816302c40e8420d802e0832108c2f90f21083613b823681070a54041408585d20212036c3dd00d904561ef83a8810f045c04340cf822a033a065c1150195082e1ee83c68007111c0014209888e10fa103c44708310816248842483ef122c19d41e189020cea0eec4510415000e1fb800283a30fac0014055822e01520e1c3e10fb1025608f809481eb046c07a410d823204320ddc3e9070106de1f283ce83630f8c1eb41a787ce0eaa085c119021506361f183d482eb0f941e64169894e10e20b0c20b06761f14229415f8892082a0aec20b08aa114a0a2c46705550426142833d04fd04160ae820d02c1040e134814e80bf007402f40fd802e1e4a078c3f1000503be23f840a81db0fb400140d3803a1ec43c740bd817a08da066c79b049502fe00183f30869028e00e80a2817b11641e8849d091e0dea05bc237016b000c22b84af07d502c625787c8814f12bc24640a38f5e04ca049c2cd046d02462bb83b10b0100ae0158660805b064c057402b843e024c10b814b07ca0f8c11083430422199c0588045008e057c07a80b5005a09441dc802b0cde0f44336402d8c1e087c110834b0122085c0a583e9005a194413d80a30ade0ddc05385c8816b01141a5833f050502c6333821f042e052c2ff834b06860cfc32b826f04b602d413e80a381460fa41f280b10b7d02d633382750ca102c61ba857906de1702049c21f0436085c108803d02be024a053c3730af9024e31d866d0cce0f8c1a5833f008200f401f86570502183c3d983bb04f2163c1e8866e8113025c07c801300e6000c2b88408810b044c0dc80ce810700a40b1804f048502060d3818503fe030a03fc29b06320d3a03ec3e106f901ee1f281c3071a0eaa036c1e3079101ae16382b280bf10dc098405d847a104c22a846280af1224208405582d60a5c042402f805e148c28c80df0a0100be017854f01b216e2029c195030500c6115827080570d0c10b822101ea00ac1f283e30062149c1b78506806308843e5834b043e024401583e507c600c41b784dd0b2a1734027806d0be900c601583e30afe15cc299858306f20364315402d814605d4016402f81b6035c2af402d87c6087c10b8601029600b4263805509a100b602880530a0d00ae10b8057068608841f183e900561494016805f01ea0d2c023826e805b085c02b834304420f8c1f4802b0a4a00b407a807f0d2500b61f183e9005614941f285d907ce175c1c38389014d00ae02b83e507c60fa42ec83e70bae0d2c110821f0436085c108802b016200bc04a87c109b613d401680a300a21784013856b00be180c1c4859d006205d43004031843e085c0a2402d8696015c016834304dd00be1f183e9003e00c42e7806b09ea0f942ec831703c601741f385d705de00ba035c05d005a0f941f183e90bb2078c18b811300ae0f9c2eb83d906960d0c10f821703c202942ce80ed085610b41fe8401088612e403d83cb0242053c03e405d805a00ac058805707d20f8c1a58343067e088410880d50212158406c85d5060e01ac27a81e10f3e0b14301867f0d1609b412c80a2806300b401580b107ca0f8c1f485d903c60c5c1f385d707b20d0c19f822104220e1c173803101aa04242b080d90baa0c2c18383ad05420f1c25a83fd010100c61f183e707d2175c17383e50bb20e1c01681e3062e044c02b83d906960d0c076842b085a0ff4200847b09720aec1e5822504da028c02f825f0c0500be08981bd019e0224076402d808e091401580b100ae0fa41f1833f044208440848561005a175406c83250bf200bc27a83e307ce0fa42eb81bd05de0f942ec81e3062e044c02b83d90696088410f80ed08520fec20d8481019e0cec00f8083051500be1f183e904220cfc01580b1044204242b0832501b20f942ec81e3062e044c10b81e101da) (q (ReplayFast.packedGroup 6 0x33e17c826d08ee0a92065c2d3043d031e1688236815b1e9415340a384760962048c11d023602a2042c2f90491020e04d82f280fb0b64158407b85f21e72036c473055101a600d820680c70bb40414057803a04ba02ac31d03dd012e13d8157014500c61e883a08053046408d80e700521892017c145049100a61a0820f0362012c1c180310236015401480df023e046406d84c1062a13f414b816b07c2047426f8091021e08541a2802f077e07d40ba84ff061a076410584b90976121c0ae86450d120b9417681b9035e017a025c341041e06c402a802901be046408d80db068a08540db84ff062a13f404883bd053500c602a811b0232015a014c11f02320d3410e8029099200c414b81bb0a9100c602a82ab00620aec17781bd0096046408d802909f20c3c08f84c9021e0c0c017832303ee100c034831100c6150401383650a5101a602a82ab00620aec177810f0232046c01484f9061e012c181802f0646121c24c84ab037a047c2648549022a0d440e140638806033a018c04b023200a402a811b00d200c4031805786460562025c11902360f6c0ac4031823200a408d805505560ba417685450a820c0c017803106c20bf408c854900d2047c264821d041e0d9c2948027010e015c24c807d06ee056c29a40318232047c264811b09f20d341a2804b00a200c42a140698232047c2648297052a15241b0854080c7015408c811b005213e4187810f090e12e402a8119023600a427c830f01220d2410c80630706069a031c119023613e410a8345023a05342a680ad036d00a61818345042a00a41df81748053047c08d805501b2130c18a8513052e05ac08c8303005e0f6c03183250556024408782b9077a0c3434b8029057606f41778161090e0f1425581148053047c08d84c3061617cc01480270a1e0d9c28140638236015406c81f905fe142202ac063069a0874036811d00c613c403485b505de06f4042811b0a22047c26c81190a8e043c10a821d02d60a5c0b8805503b6077c07485990aee090c01387bf0acd015603d829702d605840ee80eb00ae031c02a80f9019501ee0b580ff01f6077406380ca80d30214031811d09e2046c08f84d90232151c0488349043201ec03481b9036a159c2cc8363060616cc01782970652069c08e84f10236144408c8547021e0e0c1c7838d0b620a4c18982e903c10216031834d043a0f84036c1bb0b6501a6031817100f6035c08e84f10236144408f84d90232151c048810f042a0d1410e81dd0f8e01a402b80c702c61f540b485af02ce159c01380850b62041c0db829306c20c5c036813b0b66048414b836f010e15dc025814e82cf018c0b8807b01ae059a0b8c1190a8e046c0fd815880f7046c03185110232151c10a834503b6078c2cc807b0525059e08e84f1023e136408781dd02c60d9c2d74163818e0bb4188410787060e2c14983170415035e08f84d902ce05ac2b383630b65018e048811f0232043c0b1818d01ae075c266806306720cdc17482ed05de15542a8855b020e05c40e0815d02ce05ac29583650ab1070608c81b906ce14aa0b8c3490432046425d81a707060e2c18c41078232046c0fa815880c704640c680d70236018c295810702b30c0c017410782c606e408f811901ae13340eb810f07b607d40f940638232063406b8163012207fc0ac81af037a06d429e855b0a760d8c031855880f70e340db40638232046c06b8303005e047c266829703ae0d24087807b038205c42ae83bd07061a6c10584b70972018c24383d3020d05660c680d7023205640f882ff0a710a6e1b5869682b3063406b811f023213341a6821d02b205ac0dd855882b3063406b81ff023e046426681d702c6043c03481590622154414d83670ab50c66105855c8537063406b811902c6047c266810f03fe075c0348159062215441b2855902ba12ec2568215068a0a6c0db838302290a6e0c681d701ae024408c811b042a08740b8855d00da082c1c4836f0a761efc14d43118052033a0ffc11907c20f7c2ac83630ab502b61c6838b015907ce013816703fe033a0c6c11b031a14841a2821502ea0c0c1df418d8232046c27d81f302c60764188851f037a0bbc0c683c106060ef20c6c11b023202441a0820f0d2e06340178119023613ec19483dd023e131408783150a3a05ac14b815d02c212b41e18114862b0d3410e81ba86230f040b18303077a024408d811f098a0c2c2f98029004e146c1b385048617047c08e830b06ce00ca185c11f023a00d2181c341041e06c2048c341041e0eb40c6809085fb047c08c84c902d6152215dc1190236152c06c85148573046408d82b88557046408d811d09c20364272417181ae0c5c2ae41638232046c08e84e901ae138a048c345042a0eb40ba811f0232046c1a6802f05760bf426c82ab0606058c0b5809102e216ca181c11b0a220d1410a83ad02ea16dc18b81e30232151c19481fb023a13c408f84d907b6043c181815d095a0c2c2d983110b6a0d842d7829505da0582188c345042a0eb40ba85b7023a13c4177838502290c2e087815d0936047c08384d8860704642a38329023a13c408f84d907b6043c0dc81bd0ace16d41b185b3052e0d9c03e85af09320bb424342ab868a08541d681750232046c01782bb05fa0d3410e81bb0b660ddc15582ff843a083c0ad42bb8232) (ReplayFast.packedGroup 6 0x4e009828e8187063436e4091803a024205ac09b019501ee04f807a80db027c0364087859202d200cc019010d02b605080ac814b060405280c2823f0d543af411d84b60bdc3ce411b86aa1b8201dc01d007504661aa8740822f0bd43cc411380560ad204ac30504a5008e0118095053e08b2088c19f0261043616b81a3009500d60688034801f001c007410384ca00a2017c02f051503ee0c881b681cb0afc014402f832600ba03fc3b700fd038e1ad86a880df0344061401b80360394324401b80de1964162806f00361962037c6370366193407d862301c6194c022806e81f718dc0d9864d008601be305806f04f6198a037c01d022e044403787b9046d03c604d82d502a60932071c09f0226044417c80e3042103ae16882a681cb0d4c32e402f805e0602070c767019f0d443b540c5856e095404240b984ee0b0203ec2bd00f902d61cb8183015e07a407281ae8167072c1df8203030902c623a82a281570b1c1584023853a008a051c0a1013e1c4204cc09f0f59024613d8157024d020e14c802880ff0ab41cb40638e560d4c39140618e2a1c6417b871c80af0b1400d40518d4600f434e404f8586006a026c35b0e91006e00d82b080771ebc02b401b803601fa017c01b021900ae00d802a8053006c17340278036088a012c2f7005d008e030816e8043005c05a82c08037008c01081ab02360474021801b004e02ac15b800308ee193c0418024804f084c0a380270356026c1008172804f084c0a38026804b084c0a3865a803706ac00d8024804f06ac04d80990ce5009600986128047084c0118341042a0d1410781d30052051c1844023804a189c0d5801b0426009c1a4802306820b8401081e5030e18a401d80f104721ea40d84025804e01141a4802306820b840138213009a009402781ab012e00840758477028e1a0c16a80c5054d013e0d580f90026025c020802105ae038405880b90336046408f84cb023a139c10a821d00c6052c29740258356013407c80970426047c01380410692008c1a082e100420464343860501c2051c01280b90996014402785530a5e040c175817c809b06ac04b80270692008c1a082e10042184c30c801b05ae074407880b10f2a1ea411c81e50c2a0a9c15b81ab05ae006c08f811d006a028a013c213028e009c15b834900460d041708021035604641a2811d030e0c1c02686870d06189c34082d5019e0be427980b30aad01360d580250036061c01080f10f520a9c32d40278692008c1a082e1004e0abc32781ab030e008400d802503a21e540d5801b042609c411a403b804206ac00d80250161009e1a08213068a051c18340218426051c08d811f0076010410e8021009a056c07d8219023a02440558195035200d40a0802681f7183401e803a809b084c0a3803b007e0bac09d403b842600ec0268009000a03ec2f2404d8076084c2fd800701f6177a01dc5fd00760bac1098147000a17ac2f481ab00460d241a08219041e06b416f85f105aa0684026403b8426047c08e823f0075013608f811b0a16013426a40e18356004c078820501c1008608f811b0041038607c80e10372004c07c8284837708fc11541ab8046187209dc041027506a61a483450595061e04d80970c5105f60de864080cb09e40ae40238232047406180650052008c0be809082e70bac31940c5856e0982051c5e3046a028c11c822f0c2101960628119023604740dd4021804201920a3c11b023a0b14055412787de01c2062c3490682046408e82dd018903ee08f811d047e00d2012c2d305ae1a42010c025004218e2012c1730047086408c820f023a06ac06140218c3a02440b98219041e06a40b98647028e049c0c3819d023a047c01980fb0bce047c08e8023099e00842754023823e04740128023097d009e0138664837b067433c413b868208541a2820f027505ce175814682b70d041a2803f02e5009e1a0834d00ce0a0410e820f02b6086410a86550bce18ec13c8157023e047427684d3004e158a0b9c30702e506ee06282ad015504ee0e7813a8207085410e8102807704f401d40fb813203ea0a3c215043a051a0dcc2f5038a00a20b9c215041e00a401f81ce812b05cc04a41b78392060a0dac16d03d9038e0718470836719ac168864c83630894041405f85a2017a047c08f027e090401d415f83aa057a0d7c32101e9057e0d9815e80ff01fc11741a786aa1cda03fc23100fe0aca0c6c74d02ae1cd20bbc3530d6105c6023870a810b027c042410f86ae043a0b5c35b029d03ee00c80fa82cf116c22f843b07f205e40b3817a82d300741538669046902b616880ad054e11bc23b8431041205e40b3c18702ee04a409a87a6815b0b44056817a82c70d4c3ab4161886a0a320aec2f9049505661a9874082a71054153414f86a61caa05fc015017e1e8a0a6c3530ee505161a9873682770c1c014412f86b21af208ac3530ecd021617c825d0109043e1a987708173004c07c80b901e1041e13f81788173105c05c40ff85120e5207ec01505f503ee0ce822081d7004c00140e9833a1e8a073c2f904ad037e13b80fc810f03e4039806f02a6021a005c6c500161c8a06dc0170f7608ca044c2d7034201a203bc27b02ae022201bc077006d036600b800281af19c4153405f833e017a065c2d30f6e032a008c011047608ca036c2f900d9)))) (q (q (ReplayFast.packedGroup 6 0x3540608057001e1be407c8109020a030c29b403780660034001800b006b015c3a340338006002c01980d500ae003c01a8097018d00d613b8015019900ce00180298016035400786fb00ee1d82013c00300ae05a2009c1590e75003e0a1807d009200a4120808d0069000e00981670026000c00386a30026000c006800b0dba05941228255056e021411f822b001d008607c80888027009c00180070d5e002c0018027002600343a4875d004209dc00486cf0ed203a403c86fc8043009c3aa4013804e000c00386af0006009c00980e50eda002c3ae827702ca0954123846500421da2009c00b0006009c072800701aa004c35c805b025d004e06a80370f1a1e240ab82790e12004c20384650282091a013c0030066009c025800b00de001c35982f901be002c37f80d5006f01e402440278016000c019806f004e001c00487610d5a1b3413d80e90df600dc11c803500b2059203cc165047e04ea013c00b000600cc3b2800700160b4401380790d75009e0058009004e1b3203cc1250075009e005873d0ec2043401386fa80df0034037804b0e9901be006874680db05940628244806700cc0014065801a1d12019c0330eb2012e032846508620494146403380160d543c540038006022a010c15704ee1e5421880a7041a0b8c3d14003800600cc0058021003a0be404c83550de900ce0058003013e0364235811f04ee0572001c0030115009e06880810066009a023c3510dc5000e001816c80830d6c373400380160054001875300da0adc118825500f5000e015809f002a000c235875701ce1d12015c35b0efd00861aa86ee801f0d64378400b80820114005800f02e1002e023800f004202440054021808e0244025801d0056027400783f5086a1b6439180210e59012e00787248057003c06a8047060a1c9415a82b30db21c8417880c10096024c015404b808e003c18282b505660b34005872d00ee012c37b81990149011e007806f0e51003e023800f06b601bc09f80910e1901c61ad80be80df01c4037817080e3011c08a806f854201e201bc27b02ae034c06d819900dd008600e80ed097a07f422f828d04f6055c09a8021002201c411c80370d4901e60228041001e1ca407a80eb001e1b64007809f003a1b1439187310e5a0b4403c827b01ae07f415b8005048a1a9207ac00f029d03ae007872481cb00343a440cb86aa1c1205bc3550ef9003e020800e81670d6436a400f808a003a00bc45d08ea005a048c3050f69022e1aa876680f311dc22f809f002f022c075400f86b605bc00e8079001e1b7436d86bf013a00241fa86e5086a10f40cf8111031604e437181bb0d45003e03c835b02de005c00780910165003e0b7807906b6005c048801d013e02dc364869d0da604e40078172816f027c0b7807906b6005c048800903fa027c07b8153020502460b28245056e024405b80930d9d02de00480930e7e1db40ad87688127099418d80928123027c04886c90da6032c07a86c2812300240fe847701d6023e1aa8772802f1cec0a5809d002e1d2400e80b6802f03f400b875080f30d6c04880790dba015c36f4079811e02441ad816f00f202ce02b86af027202ca03cc6a90d9604e403c874c817f0d543a54093860a09bc0f2818101c9023e048835b02de023c04980090296015c367409383fa117c00e80bf06b20d54049804f0ecd023e048835b02de025c04781050216060c0c280fb030e015c3b4418784f6055c2b640fb80ae03ea0c2c24f02c9060e02b8766811f1d2404786f883030cc413540bf8e9202de18282b5059a02dc13d874c81230d6c0b780bf0122046c04f800702a607f4081c0170eed024604881030d4502460048091010e0d643504103813e07f407bc0170d6d02fe1ad816f017e03dc00483550d8103de00e80bf013e1b743728103048902fe1aa80bf0012049436b803b05a21b4a064c3590e9d02fe04f81fd017e005e23b845f013e005c11e80eb04f608e415b822f0e9902ce36780790ed1023e18281e504d202cc04740938ed61dd4182827b01260ad205fc01d03a2101c0fe845f0eee01dc13d80bf02ae08dc0cc8073059a03dc064870281330b4404c417d86b21baa0bac6a90e9a054c36e4173886a04420b7c3550ead05a61ad816882db0d54376416986aa1e020b3c3550de5058e1ad878282c3058c3a2415b813a056a041c35b0f0900ae015808282b7067c05f41538272003c0b0414b801a0024365411780d6045c0554147859208ac118823904aa0a4208bc2cd022d02d610b80b4819b02dc13180cc82870c041344039847e00e20a0c25502c904fe1aa87168247048c110413b80b200d2057c167015a022e113823c807709ec0ab803a80b7065402982c9015e079c02d82308067022c09f803281eb007416880eb02d211bc11c8431007204d4088408f85b200a401380d1011d016e18f805b01e9040e16882b704a1031e1ad86f8802f005c063405580aa05d40f5812a81cb0bc4072409582da086a041c103057e0254041822c8207099c0814031893e00c2015c32b065e094a014c02900560b6c15a40df85a6037a093c70b022b0d5438740fb82861b3a078c1150e9102460488009000a1a9a048c6c7000e1a7a03cc0790121021e0ca808681d3055c0748433002501be07b806e804f03ec013818f034a0602065c0f901e1) (ReplayFast.packedGroup 5 0x60678027001e00040238043007a18c41a880a30eb61b4435a801d000900060078027032605240958135008e010c01e8095001a008c0bf802d0152066415b80bb06a200043b187d104be11bc1398431003601d2000c001013e04c438d871300c210d416880b0803f009400380cf000e00a41a887790eb60b4400f877480570d443ad4005800a0472014c00f000f0b2411582830202065c1b380070731009e09e8038802f0b240ca801700b50096392800b8022002c396402185a6026c17b80b50049005e079808680171c7c395801d00161c9c13a8351028e1cba005c0270e421c7c396800b0e660084398819f009e1ca405082d1002e00c2013c02700b60082013c03f010e008639583510e5d007e00e827b02ae02f200dc1510259005610483f9020e0442009c10f003500460388062801f0d443bd400d825206d40954009814202ba003c31d00a9000e09080030086003c0068003000e015c001801f001d001e003800901ca1abc122803d059202ca007c00f00ae0034045400f86b6003c0b481270026027400880b680270074005874700260d543c3401180220322007c04d001b049c0018067001e00240038015001a01b4028400d801e003405f4015801e002400580150005003e0938021013e05bc0fe846b06aa003c3b7401f807a052a00dc74f06a21d2a00ac03d0d99000e08d816f00e2007c001801500ae022a00ac08f01420b4400b819f014200541d68435087a127c088813302f205ec1d0813702aa06241ed81c7003611140af40218016047a00fc1190006049c0e6805300330d541ac8770801f09d40ae4003804e007400780030032015c1ad801e8033003c001800b0031007e0be8057022e1ba200cc0570081004e13a80cc802301ac0558053032a01fa007c00f0006006400f80110272004c02b835b0e9900460058003001e006400f805702721d843a3827b051a1eac008401f80ae038a00cc019001e000c00580570d5604e40108163002a055c13c801f0519008602b802a803f10d4077846900e603740df40198006003c02b801902a605d41a9876e8033015c0bb817480270a3401d8435059a11a415a82f5037d003e001800b002600a40198009001a027400f80d500ae00d413b800f004200dc07c819d00d20b3416782b1057a044c143812504fa10d422e80ef0172017400c403780ae1c1a010c2770042032a01ac05700c900ce00180130052027400a8033006a015c0414035813a00540e88431033e048c0884021813a0082019c277019900a6001800b0052003401a40298006002c01487528027000c0198057002500ce0138003001600cc006803704ee)) (q (ReplayFast.packedGroup 3 0xbc002800302b10016001802f00021cea001c003000205841418135032e000400e80f1000a1d440cf80ad05a2005415b84a101fd00160a680ad0452017a001c0130003015c00280090002000c39240058012001c00240098002000c005802f0012001c3a140098002000c01280070002000c01280e100121de41a88772800f08ac1af8282800b00ac3ab400180ae00140908001000d0016002800f003206ec006400f802e0062006c00506aa00643a087670d621d5c11581390472017c3b94007805e1d5c3a0876700121dca002c72b0003007c01280070002011400380468003033c000800f0c620d4438080210eb5) (q (ReplayFast.packedGroup 1 0x14000873500061c8a000c0010e6e0014003871e800b048400281a6800f0d440038738800b000400840038006000400982c70506065c1ae83948007) (ReplayFast.packedGroup 0 0x28003028a0002002c16b0003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12741 : (runProg 5 (evenMask 217) (s12741,get4 s12741 0) p12741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h74 h85 h115 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s12741 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1604 96),Z3337,(R Z6084 u118 118)⟩,⟨Z360,(R Z2027 u119 119),Z3759,(R Z6570 u99 99)⟩,⟨Z743,Z2327,Z5072,(R (R Z7340 u21 21) u85 85)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R Z2890 u118 118) u119 119),Z5501,(R (R Z7736 u99 99) u118 118)⟩⟩,⟨⟨Z152,(R u96 Z1657 96),Z3439,(R Z6288 u123 123)⟩,⟨(R u1 Z426 1),Z2083,Z3857,Z6728⟩,⟨Z883,(R u112 Z2390 112),Z5185,(R (R Z7501 u21 21) u85 85)⟩,⟨Z1376,(R (R Z3025 u51 51) u57 57),Z5679,Z1376⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R u116 Z1863 116),Z3564,(R (R Z6442 u83 83) u123 123)⟩,⟨Z557,(R u74 Z2169 74),Z4751,(R Z6896 u118 118)⟩,⟨(R Z1036 u83 83),(R u112 Z2476 112),Z5258,(R (R (R Z7638 u21 21) u85 85) u118 118)⟩,⟨(R u96 Z1446 96),Z3158,Z5794,(R u96 Z1446 96)⟩⟩,⟨⟨Z289,Z1946,Z3656,(R (R (R Z6476 u21 21) u85 85) u118 118)⟩,⟨(R Z639 u5 5),(R (R Z2240 u99 99) u123 123),Z4910,(R (R (R Z7113 u21 21) u85 85) u118 118)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R u116 Z2671 116),Z5309,(R (R (R Z7663 u21 21) u85 85) u119 119)⟩,⟨(R u32 Z1534 32),(R u48 (R u32 Z3284 32) 48),Z5956,(R u32 Z1534 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1636 32),Z3385,Z6112⟩,⟨Z380,(R u48 Z2035 48),Z3763,(R Z6598 u99 99)⟩,⟨Z773,Z2344,Z5104,(R Z7363 u99 99)⟩,⟨Z1312,Z2959,Z5537,(R Z7769 u99 99)⟩⟩,⟨⟨Z159,(R u50 Z1726 50),Z3452,Z6322⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z2108 u33 33) u57 57),Z3862,(R (R Z6819 u21 21) u85 85)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2411 48),Z5197,(R (R Z7505 u21 21) u85 85)⟩,⟨(R Z1407 u83 83),(R Z3078 u52 52),Z5704,(R Z1407 u83 83)⟩⟩,⟨⟨(R (R u69 Z244 69) u85 85),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3614,(R (R Z6453 u21 21) u85 85)⟩,⟨(R (R Z564 u67 67) u73 73),(R u74 Z2182 74),Z4773,(R (R Z6971 u21 21) u85 85)⟩,⟨(R (R Z1144 u85 85) u118 118),(R u112 Z2483 112),Z5264,(R (R Z7645 u21 21) u85 85)⟩,⟨Z1499,Z3182,Z5833,Z1499⟩⟩,⟨⟨Z308,Z1957,Z3668,(R (R Z6484 u21 21) u85 85)⟩,⟨Z679,(R u48 Z2255 48),Z4932,(R Z7133 u119 119)⟩,⟨(R u32 Z1219 32),(R u116 (R Z2680 u114 114) 116),Z5389,(R (R (R Z7669 u21 21) u85 85) u119 119)⟩,⟨(R u96 Z1549 96),(R u112 (R u96 Z3310 96) 112),Z5986,(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u96 Z1647 96),Z3397,Z6130⟩,⟨Z403,(R u48 Z2045 48),Z3823,(R Z6646 u123 123)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2360 48),Z5143,Z7441⟩,⟨(R u74 Z1339 74),(R (R Z2993 u114 114) u121 121),Z5582,(R u74 Z1339 74)⟩⟩,⟨⟨Z187,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3500,Z6360⟩,⟨Z512,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3874,(R (R (R Z6824 u21 21) u85 85) u118 118)⟩,⟨(R (R Z960 u17 17) u51 51),(R u112 Z2433 112),Z5217,(R (R (R Z7510 u21 21) u85 85) u123 123)⟩,⟨(R u32 Z1420 32),Z3109,Z5733,(R u32 Z1420 32)⟩⟩,⟨⟨Z262,(R u69 Z1906 69),Z3618,(R (R (R Z6460 u21 21) u85 85) u99 99)⟩,⟨(R u74 Z593 74),Z2203,Z4812,(R (R Z6979 u21 21) u85 85)⟩,⟨Z1148,(R u50 (R u49 Z2527 49) 50),Z5272,(R (R (R Z7650 u21 21) u85 85) u123 123)⟩,⟨Z1515,Z3222,Z5859,Z1515⟩⟩,⟨⟨(R Z323 u5 5),(R Z1976 u118 118),Z3701,Z6496⟩,⟨(R Z697 u10 10),(R u112 Z2269 112),Z5007,Z7149⟩,⟨(R u96 Z1242 96),Z2750,Z5429,(R (R (R Z7679 u21 21) u85 85) u118 118)⟩,⟨(R u32 Z1574 32),Z3323,(R Z6022 u123 123),(R u32 Z1574 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1653 96),Z3430,(R Z6162 u123 123)⟩,⟨(R u1 Z420 1),(R u112 Z2061 112),Z3831,(R Z6704 u123 123)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2376 112),Z5147,Z7471⟩,⟨Z1360,(R Z2998 u114 114),Z5603,Z1360⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1818,Z3510,(R (R (R Z6402 u21 21) u83 83) u85 85)⟩,⟨Z538,(R Z2159 u10 10),Z3878,Z6832⟩,⟨Z992,(R u48 Z2466 48),Z5230,(R (R (R Z7575 u21 21) u83 83) u85 85)⟩,⟨(R u32 Z1430 32),(R (R Z3152 u117 117) u121 121),Z5746,(R u32 Z1430 32)⟩⟩,⟨⟨(R u69 Z277 69),Z1931,Z3645,(R (R Z6465 u21 21) u85 85)⟩,⟨Z622,Z2219,Z4854,(R (R Z7083 u21 21) u85 85)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u50 (R u49 Z2531 49) 50),Z5303,(R (R (R (R Z7656 u21 21) u85 85) u99 99) u119 119)⟩,⟨(R u32 Z1523 32),Z3264,Z5871,(R u32 Z1523 32)⟩⟩,⟨⟨Z354,Z1993,Z3708,(R Z6526 u123 123)⟩,⟨Z735,Z2313,Z5062,(R (R Z7333 u21 21) u85 85)⟩,⟨(R (R Z1278 u17 17) u57 57),Z2797,Z5473,(R (R (R Z7685 u21 21) u85 85) u123 123)⟩,⟨(R u32 Z1580 32),Z3328,Z6044,(R u32 Z1580 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1605 96),Z3339,Z6092⟩,⟨Z366,(R (R Z2028 u99 99) u119 119),Z3760,(R Z6574 u99 99)⟩,⟨Z746,Z2333,Z5077,(R (R (R Z7341 u21 21) u85 85) u123 123)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z2946,Z5502,(R (R Z7737 u99 99) u119 119)⟩⟩,⟨⟨Z153,(R u96 Z1658 96),Z3445,(R (R Z6301 u21 21) u85 85)⟩,⟨(R u74 Z498 74),(R (R Z2104 u33 33) u57 57),Z3859,(R (R Z6736 u21 21) u85 85)⟩,⟨(R u50 Z898 50),(R u48 Z2404 48),Z5186,(R (R Z7502 u21 21) u85 85)⟩,⟨Z1380,Z3052,Z5686,Z1380⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R Z1866 u99 99),Z3566,(R (R Z6444 u83 83) u123 123)⟩,⟨(R (R Z559 u67 67) u73 73),Z2170,Z4757,(R (R Z6920 u21 21) u85 85)⟩,⟨Z1114,(R u112 Z2479 112),Z5259,(R (R Z7640 u21 21) u85 85)⟩,⟨(R u96 Z1452 96),Z3175,Z5813,(R u96 Z1452 96)⟩⟩,⟨⟨Z293,Z1950,Z3660,(R (R (R Z6477 u21 21) u85 85) u119 119)⟩,⟨(R Z640 u5 5),(R u48 Z2248 48),Z4916,(R (R Z7115 u21 21) u85 85)⟩,⟨(R u32 Z1215 32),(R u116 Z2672 116),Z5332,(R (R Z7664 u21 21) u85 85)⟩,⟨(R u32 Z1535 32),(R u112 (R u96 Z3300 96) 112),Z5958,(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u32 Z1642 32),Z3388,(R (R Z6121 u21 21) u85 85)⟩,⟨Z391,(R u48 Z2038 48),Z3764,Z6620⟩,⟨Z774,Z2345,Z5132,(R (R Z7399 u21 21) u85 85)⟩,⟨Z1316,Z2984,Z5540,(R (R Z7771 u99 99) u118 118)⟩⟩,⟨⟨Z184,Z1749,Z3454,(R Z6336 u119 119)⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z2109 u33 33) u57 57),Z3863,(R (R (R Z6820 u21 21) u85 85) u99 99)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2428 112),Z5203,(R (R (R Z7507 u21 21) u85 85) u118 118)⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z3101 u123 123),Z5706,(R (R Z1408 u83 83) u123 123)⟩⟩,⟨⟨Z247,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3615,(R (R Z6454 u21 21) u85 85)⟩,⟨(R Z588 u10 10),Z2183,Z4778,(R (R Z6972 u21 21) u85 85)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u112 Z2484 112),Z5265,(R (R (R Z7647 u21 21) u85 85) u118 118)⟩,⟨Z1505,Z3184,Z5834,Z1505⟩⟩,⟨⟨Z309,(R Z1971 u118 118),Z3670,(R (R (R Z6485 u21 21) u85 85) u123 123)⟩,⟨Z680,(R u48 Z2259 48),Z4940,Z7134⟩,⟨(R u32 Z1221 32),(R u50 Z2745 50),Z5414,(R (R Z7670 u21 21) u85 85)⟩,⟨(R u96 Z1558 96),Z3319,Z6002,(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1649 96),Z3399,(R Z6134 u99 99)⟩,⟨Z404,(R u48 Z2047 48),Z3827,(R Z6680 u118 118)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2361 48),Z5144,(R Z7458 u99 99)⟩,⟨(R u74 Z1341 74),(R (R Z2994 u114 114) u121 121),Z5583,(R u74 Z1341 74)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1788 u33 33) u51 51),Z3501,Z6374⟩,⟨Z517,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3875,(R (R (R Z6825 u21 21) u85 85) u119 119)⟩,⟨(R (R Z962 u17 17) u51 51),(R u112 Z2434 112),Z5221,(R (R Z7511 u21 21) u85 85)⟩,⟨(R u32 Z1424 32),Z3115,Z5743,(R u32 Z1424 32)⟩⟩,⟨⟨Z263,(R (R Z1918 u97 97) u117 117),Z3619,(R (R Z6461 u21 21) u85 85)⟩,⟨Z616,Z2204,Z4818,(R (R (R Z6980 u21 21) u85 85) u123 123)⟩,⟨Z1154,(R u50 (R u49 Z2528 49) 50),Z5279,(R (R (R Z7652 u21 21) u85 85) u99 99)⟩,⟨(R Z1516 u85 85),Z3228,Z5862,(R Z1516 u85 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1977,Z3703,Z6506⟩,⟨(R u74 Z702 74),(R u112 Z2273 112),Z5042,(R Z7153 u118 118)⟩,⟨(R u96 Z1244 96),Z2754,Z5430,(R (R (R (R Z7680 u21 21) u85 85) u118 118) u123 123)⟩,⟨(R u32 Z1575 32),Z3325,Z6026,(R u32 Z1575 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1654 96),Z3433,Z6168⟩,⟨(R u1 Z421 1),(R u112 Z2067 112),Z3832,(R Z6710 u123 123)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2385 112),Z5152,(R Z7486 u123 123)⟩,⟨Z1370,Z3009,Z5624,Z1370⟩⟩,⟨⟨(R Z193 u66 66),Z1822,Z3559,(R (R (R Z6404 u21 21) u83 83) u85 85)⟩,⟨Z544,(R Z2162 u10 10),Z3879,(R Z6859 u119 119)⟩,⟨(R Z1015 u52 52),(R u48 Z2471 48),Z5242,(R (R Z7633 u21 21) u85 85)⟩,⟨(R u32 Z1431 32),(R (R Z3153 u117 117) u121 121),Z5749,(R u32 Z1431 32)⟩⟩,⟨⟨(R u69 Z282 69),Z1934,Z3647,(R (R Z6466 u21 21) u85 85)⟩,⟨Z628,Z2228,Z4900,(R (R Z7107 u21 21) u85 85)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R u50 (R u49 Z2532 49) 50),Z5304,(R (R (R Z7657 u21 21) u85 85) u99 99)⟩,⟨(R u32 Z1531 32),(R u48 (R u32 Z3274 32) 48),Z5872,(R u32 Z1531 32)⟩⟩,⟨⟨Z356,Z1996,Z3710,(R Z6528 u123 123)⟩,⟨Z737,Z2314,Z5068,(R (R Z7335 u21 21) u85 85)⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z2813 u51 51) u53 53),Z5480,(R (R Z7686 u21 21) u85 85)⟩,⟨(R u32 Z1582 32),Z3331,Z6046,(R u32 Z1582 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u32 Z1628 32),Z3341,(R Z6094 u123 123)⟩,⟨Z377,(R (R Z2029 u99 99) u119 119),Z3761,(R (R Z6584 u99 99) u118 118)⟩,⟨Z749,Z2338,Z5083,(R Z7357 u118 118)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R u50 Z2957 50),Z5505,(R (R Z7739 u99 99) u123 123)⟩⟩,⟨⟨Z155,Z1712,Z3446,(R (R Z6302 u21 21) u85 85)⟩,⟨(R u74 Z501 74),(R Z2105 u33 33),Z3860,(R (R Z6794 u21 21) u85 85)⟩,⟨(R u50 Z899 50),(R u48 Z2405 48),Z5189,(R (R (R Z7503 u21 21) u85 85) u99 99)⟩,⟨Z1389,Z3075,Z5692,Z1389⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1871,Z3589,(R Z6446 u83 83)⟩,⟨(R (R Z560 u67 67) u73 73),(R u74 Z2171 74),Z4763,(R (R Z6947 u21 21) u85 85)⟩,⟨(R Z1142 u85 85),(R u112 Z2480 112),Z5261,(R (R (R Z7643 u21 21) u85 85) u99 99)⟩,⟨Z1466,Z3176,Z5815,Z1466⟩⟩,⟨⟨(R Z299 u66 66),Z1951,Z3663,(R (R (R Z6478 u21 21) u85 85) u119 119)⟩,⟨(R u69 Z652 69),(R u48 Z2249 48),Z4926,(R (R (R Z7116 u21 21) u85 85) u123 123)⟩,⟨(R u32 Z1216 32),(R u116 Z2673 116),Z5362,(R (R (R Z7665 u21 21) u85 85) u123 123)⟩,⟨(R u96 Z1547 96),(R u112 (R u96 Z3306 96) 112),Z5974,(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1645 96),Z3393,(R (R Z6122 u21 21) u85 85)⟩,⟨Z392,(R u48 Z2039 48),Z3820,(R Z6634 u118 118)⟩,⟨Z775,(R u48 Z2351 48),Z5137,(R (R Z7424 u21 21) u85 85)⟩,⟨(R Z1333 u10 10),Z2985,Z5541,(R (R Z7778 u99 99) u119 119)⟩⟩,⟨⟨Z185,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3456,Z6340⟩,⟨(R u74 (R Z508 u73 73) 74),Z2110,Z3864,(R (R Z6821 u21 21) u85 85)⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 Z2431 112),Z5211,(R (R (R Z7508 u21 21) u85 85) u119 119)⟩,⟨(R Z1409 u123 123),Z3105,Z5707,(R Z1409 u123 123)⟩⟩,⟨⟨Z258,Z1899,Z3616,(R (R (R Z6457 u21 21) u85 85) u99 99)⟩,⟨Z590,Z2189,Z4779,(R (R Z6974 u21 21) u85 85)⟩,⟨(R (R Z1146 u85 85) u118 118),(R u112 Z2485 112),Z5266,(R (R (R Z7648 u21 21) u85 85) u119 119)⟩,⟨Z1511,(R Z3208 u118 118),Z5837,Z1511⟩⟩,⟨⟨Z310,Z1972,Z3672,(R (R (R Z6488 u21 21) u85 85) u123 123)⟩,⟨(R Z694 u10 10),(R u48 Z2260 48),Z4971,(R (R Z7140 u99 99) u118 118)⟩,⟨(R u96 Z1238 96),Z2748,Z5423,(R (R (R Z7671 u21 21) u85 85) u123 123)⟩,⟨(R u96 Z1559 96),Z3321,(R Z6012 u118 118),(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1650 96),Z3424,Z6142⟩,⟨Z405,(R u48 Z2048 48),Z3828,(R (R Z6684 u118 118) u123 123)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2362 48),Z5145,Z7465⟩,⟨(R u74 Z1343 74),(R (R Z2996 u114 114) u121 121),Z5586,(R u74 Z1343 74)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1789 u33 33) u51 51),Z3505,(R Z6384 u118 118)⟩,⟨Z518,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3876,(R (R Z6826 u21 21) u85 85)⟩,⟨Z989,(R u48 Z2457 48),Z5224,(R (R (R Z7568 u21 21) u83 83) u85 85)⟩,⟨(R u32 Z1425 32),Z3121,Z5744,(R u32 Z1425 32)⟩⟩,⟨⟨Z267,Z1924,Z3620,(R (R Z6462 u21 21) u85 85)⟩,⟨Z618,Z2205,Z4843,Z7019⟩,⟨Z1165,(R u50 (R u49 Z2529 49) 50),Z5293,(R (R (R Z7653 u21 21) u85 85) u99 99)⟩,⟨(R u32 Z1520 32),(R Z3260 u123 123),Z5865,(R u32 Z1520 32)⟩⟩,⟨⟨(R Z351 u67 67),Z1989,Z3704,(R Z6516 u118 118)⟩,⟨Z721,Z2295,Z5053,(R (R Z7165 u118 118) u123 123)⟩,⟨Z1254,Z2795,Z5453,(R (R (R Z7682 u21 21) u85 85) u119 119)⟩,⟨(R u32 Z1576 32),Z3326,Z6032,(R u32 Z1576 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1655 96),Z3434,(R (R Z6246 u21 21) u85 85)⟩,⟨(R u1 Z423 1),(R u112 Z2071 112),Z3854,(R (R Z6719 u21 21) u85 85)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2388 112),Z5183,Z7487⟩,⟨Z1374,Z3018,Z5649,Z1374⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),(R Z1844 u52 52),Z3560,(R (R Z6432 u83 83) u118 118)⟩,⟨Z545,(R u74 Z2166 74),Z3881,Z6866⟩,⟨(R u116 Z1031 116),(R u112 Z2474 112),Z5253,(R (R Z7635 u21 21) u85 85)⟩,⟨(R u32 Z1432 32),(R Z3155 u117 117),Z5785,(R u32 Z1432 32)⟩⟩,⟨⟨(R u69 Z283 69),Z1937,Z3649,(R (R (R Z6473 u21 21) u85 85) u118 118)⟩,⟨Z631,(R (R Z2236 u99 99) u123 123),Z4903,(R (R Z7108 u21 21) u85 85)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R u116 (R u115 Z2663 115) 116),Z5305,(R (R Z7660 u21 21) u85 85)⟩,⟨(R u32 Z1532 32),(R u48 (R u32 Z3280 32) 48),(R Z5934 u118 118),(R u32 Z1532 32)⟩⟩,⟨⟨Z357,(R (R Z2024 u99 99) u119 119),Z3733,(R Z6552 u118 118)⟩,⟨Z739,Z2315,Z5069,(R (R Z7336 u21 21) u85 85)⟩,⟨Z1281,(R Z2865 u52 52),Z5484,(R Z7692 u118 118)⟩,⟨(R u96 Z1599 96),Z3333,(R (R Z6054 u21 21) u85 85),(R u96 Z1599 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u32 Z1629 32),Z3384,Z6100⟩,⟨Z379,Z2030,Z3762,(R (R Z6594 u99 99) u123 123)⟩,⟨Z771,Z2343,Z5101,(R Z7360 u123 123)⟩,⟨Z1307,Z2958,Z5508,(R (R Z7759 u118 118) u119 119)⟩⟩,⟨⟨Z158,Z1723,Z3451,(R Z6314 u99 99)⟩,⟨(R u74 Z504 74),(R (R Z2107 u33 33) u57 57),Z3861,Z6796⟩,⟨Z920,(R u48 Z2408 48),Z5192,(R (R Z7504 u21 21) u85 85)⟩,⟨Z1398,(R Z3077 u52 52),Z5697,Z1398⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3613,(R (R Z6450 u21 21) u85 85)⟩,⟨(R (R Z562 u67 67) u73 73),(R u74 Z2172 74),Z4767,Z6949⟩,⟨(R (R Z1143 u85 85) u118 118),(R u112 Z2482 112),Z5263,(R (R Z7644 u21 21) u85 85)⟩,⟨(R Z1490 u21 21),Z3181,Z5816,(R Z1490 u21 21)⟩⟩,⟨⟨Z300,Z1955,Z3665,(R (R (R Z6480 u21 21) u85 85) u119 119)⟩,⟨(R Z667 u73 73),(R u48 Z2254 48),Z4931,Z7129⟩,⟨(R u32 Z1218 32),(R u116 Z2674 116),Z5368,(R (R (R Z7668 u21 21) u85 85) u118 118)⟩,⟨(R u96 Z1548 96),(R u112 (R u96 Z3309 96) 112),(R (R Z5982 u21 21) u85 85),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1646 96),Z3394,(R (R Z6124 u21 21) u85 85)⟩,⟨Z398,(R u48 Z2044 48),Z3821,Z6644⟩,⟨Z777,(R u48 Z2352 48),Z5138,(R (R (R Z7429 u21 21) u85 85) u118 118)⟩,⟨(R u74 Z1336 74),Z2988,Z5565,(R u74 Z1336 74)⟩⟩,⟨⟨Z186,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3462,(R (R Z6356 u21 21) u85 85)⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z2130 u97 97) u121 121),Z3868,(R (R Z6822 u21 21) u85 85)⟩,⟨(R (R Z959 u17 17) u51 51),(R u112 Z2432 112),Z5216,(R (R Z7509 u21 21) u85 85)⟩,⟨(R u32 Z1419 32),Z3108,Z5712,(R u32 Z1419 32)⟩⟩,⟨⟨Z261,(R u69 Z1901 69),Z3617,(R (R (R Z6458 u21 21) u85 85) u99 99)⟩,⟨(R Z591 u10 10),Z2198,Z4787,(R (R Z6975 u21 21) u85 85)⟩,⟨(R Z1147 u118 118),(R u112 Z2487 112),Z5267,(R (R Z7649 u21 21) u85 85)⟩,⟨(R Z1513 u85 85),(R Z3210 u118 118),Z5849,(R Z1513 u85 85)⟩⟩,⟨⟨(R Z322 u5 5),(R Z1974 u118 118),Z3699,(R (R Z6492 u21 21) u85 85)⟩,⟨Z695,(R u48 Z2261 48),Z5001,(R Z7147 u118 118)⟩,⟨(R u96 Z1241 96),Z2749,Z5427,(R (R (R (R Z7678 u21 21) u85 85) u118 118) u119 119)⟩,⟨(R u96 Z1560 96),Z3322,Z6020,(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1651 96),Z3427,Z6160⟩,⟨(R u1 Z417 1),(R u48 Z2050 48),Z3829,(R Z6686 u118 118)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2364 48),Z5146,(R Z7469 u118 118)⟩,⟨(R u74 Z1353 74),(R (R Z2997 u114 114) u121 121),Z5597,(R u74 Z1353 74)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1791 u33 33) u51 51),Z3506,(R (R (R Z6401 u21 21) u83 83) u85 85)⟩,⟨Z519,Z2136,Z3877,(R (R (R Z6827 u21 21) u85 85) u123 123)⟩,⟨Z990,(R u48 Z2461 48),Z5227,(R (R (R (R Z7573 u21 21) u83 83) u85 85) u118 118)⟩,⟨(R u32 Z1426 32),Z3141,Z5745,(R u32 Z1426 32)⟩⟩,⟨⟨(R u69 Z276 69),Z1930,Z3644,(R (R Z6464 u21 21) u85 85)⟩,⟨Z621,Z2209,Z4848,(R (R Z7027 u118 118) u119 119)⟩,⟨Z1167,(R u50 (R u49 Z2530 49) 50),Z5298,(R (R (R (R Z7655 u21 21) u85 85) u99 99) u118 118)⟩,⟨(R u32 Z1522 32),(R (R Z3262 u119 119) u123 123),Z5870,(R u32 Z1522 32)⟩⟩,⟨⟨Z353,Z1990,Z3706,Z6524⟩,⟨Z724,Z2312,Z5058,(R (R Z7308 u21 21) u85 85)⟩,⟨Z1255,Z2796,Z5459,(R (R (R (R Z7683 u21 21) u85 85) u119 119) u123 123)⟩,⟨(R u32 Z1578 32),Z3327,Z6040,(R u32 Z1578 32)⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1656 96),Z3437,Z6284⟩,⟨(R u1 Z424 1),(R u112 Z2074 112),Z3856,Z6721⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2389 112),Z5184,(R (R (R Z7489 u21 21) u83 83) u85 85)⟩,⟨Z1375,(R (R Z3023 u51 51) u57 57),Z5671,Z1375⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R u116 Z1860 116),Z3561,(R Z6440 u83 83)⟩,⟨Z548,Z2167,Z4739,(R (R Z6889 u21 21) u85 85)⟩,⟨(R u116 Z1034 116),(R u112 Z2475 112),Z5257,(R (R Z7636 u21 21) u85 85)⟩,⟨(R u96 Z1444 96),(R (R Z3157 u117 117) u121 121),Z5792,(R u96 Z1444 96)⟩⟩,⟨⟨Z287,Z1943,Z3651,(R (R (R Z6474 u21 21) u85 85) u118 118)⟩,⟨Z634,(R Z2238 u123 123),Z4904,(R (R Z7111 u21 21) u85 85)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u116 (R u115 Z2664 115) 116),Z5306,(R (R (R Z7662 u21 21) u85 85) u118 118)⟩,⟨(R u32 Z1533 32),(R u48 (R u32 Z3283 32) 48),Z5954,(R u32 Z1533 32)⟩⟩,⟨⟨Z359,(R (R Z2026 u99 99) u119 119),Z3756,Z6560⟩,⟨Z740,Z2319,Z5071,(R (R (R Z7339 u21 21) u85 85) u119 119)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z2866 u52 52),Z5487,(R Z7733 u99 99)⟩,⟨(R u96 Z1601 96),Z3335,(R (R Z6056 u21 21) u85 85),(R u96 Z1601 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12741 ok12741)
