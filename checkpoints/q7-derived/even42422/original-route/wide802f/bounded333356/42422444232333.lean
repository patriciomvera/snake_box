import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s25651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346382602065745772560) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 7896107278036934131756) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360290619402) (lf 9076689873965052117004) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 9372026984762366017710)) (node (node (lf 9597722763) (lf 8043492068447412797464) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1157560353560641548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027399313) (lf 891794097059708948) (lf 14027399313) (lf 14027399313)) (lf 69827243499579)) (node (node (lf 114908697059469) (lf 8855337958876459368472) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639145) (lf 108862456561734) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 90167202086948) (lf 16711885015) (lf 16711885015)) (lf 3227913)) (node (node (lf 10478164982626875768844) (lf 7822176178857304195102) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9371806279240076607646) (lf 765686710691774472) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827033) (lf 9224471026222716846154) (lf 1827033) (lf 1827033)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 8043492064049366286352) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064430763) (lf 7822320307239519846454) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14832738445) (lf 8781316789903305113614) (lf 14832738445) (lf 14832738445)) (lf 2023667)) (node (node (lf 42334217707533) (lf 8855193843688383250456) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686377) (lf 1125988427059118094) (lf 16174686377) (lf 16174686377)) (node (lf 51132995624981) (lf 1107966880113295380) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245789)) (node (node (lf 83417800140907063963435012) (lf 8855419023669752184856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819325099) (lf 141303619682408) (lf 12819325099) (lf 12819325099)) (node (lf 16846135515) (lf 9002776811174164250662) (lf 16846135515) (lf 16846135515)) (lf 3293463)) (node (node (lf 270367) (lf 7896134291938117009438) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 8781596009781667708936) (lf 1515681) (lf 1515681)) (node (lf 893033) (lf 1099009158747635816) (lf 893033) (lf 893033)) (lf 3514795))) (node (node (node (lf 891803995215036551) (lf 7896026197850478526480) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 103915460010125) (lf 725157614459142152) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967755) (lf 891790798793261070) (lf 131405666967755) (lf 131405666967755)) (lf 1117027414004367540)) (node (node (lf 918828892453707914) (lf 7822203197156533583896) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058213) (lf 1107974028952256532) (lf 12685058213) (lf 12685058213)) (node (lf 16443416725) (lf 9076545771971115532324) (lf 16443416725) (lf 16443416725)) (lf 140204310388927)) (node (node (lf 5838921753) (lf 7379454319987958022172) (lf 5838921753) (lf 5838921753)) (node (lf 8389107765) (lf 9224002615577585745928) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 909820590465564714) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 12081004709) (lf 8043591156435308150824) (lf 12081004709) (lf 12081004709)) (node (lf 1468216364308684806) (lf 639588119879991308) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 62129453998121) (lf 3342711))) (node (node (node (lf 110511187370119) (lf 7526974227183351070744) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524510375) (lf 666609719321985036) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 7453223277486374420500) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372063017957968363702)) (node (node (lf 113811198697607) (lf 7600878297068635340824) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639143) (lf 891803996489564198) (lf 12416639143) (lf 12416639143)) (node (lf 135804653068487) (lf 9002902910864219226148) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 10671595659) (lf 7896026204447548293148) (lf 10671595659) (lf 10671595659)) (node (lf 4228341807) (lf 6125057697579801018376) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 1071965570348154950) (lf 6376087583) (lf 6376087583)) (lf 3522881)) (node (node (lf 1035923583082487942) (lf 7822320299542938452008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 7453223273088327909388) (lf 1646665) (lf 1646665)) (lf 13429788193594314162220) (lf 3473791)))) (node (node (node (node (lf 155655) (lf 7600761199080276983824) (lf 155655) (lf 155655)) (node (lf 828755251310133384) (lf 7600959373956556062766) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 981897982156300426) (lf 9076707888363561631756) (lf 981897982156300426) (lf 981897982156300426)) (lf 9372022478413690945710)) (node (node (lf 1171595) (lf 9371657641756916432920) (lf 1171595) (lf 1171595)) (node (lf 3288703017) (lf 747686058359308302) (lf 3288703017) (lf 3288703017)) (node (lf 12470404365078758055954) (lf 7748542319452104507412) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 139105067032763)) (node (node (lf 7674638256168252850312) (lf 7600977376260437671960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 111061479784522) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1125990074984235044) (lf 14564368537) (lf 14564368537)) (lf 3244301)) (node (node (lf 14832345237) (lf 9150341752166807830558) (lf 14832345237) (lf 14832345237)) (node (lf 499761) (lf 891787499989942280) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 1108000964973756498) (lf 1810649) (lf 1810649)) (lf 3277139))) (node (node (node (lf 122887) (lf 6715389541134645952528) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 7822320309438543102010) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 7453223274187839537166) (lf 44535523139599) (lf 44535523139599)) (lf 2007157)) (node (node (lf 81000834017446539126980612) (lf 6420241640352802766872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12483739828) (lf 1157516373631746068) (lf 12483739828) (lf 12483739828)) (node (lf 14564368595) (lf 1107966880113328148) (lf 14564368595) (lf 14564368595)) (lf 1153060609606779068)) (node (node (lf 117108525703317) (lf 9372062965723380514840) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001528610987) (lf 5239505895649074839560) (lf 138001528610987) (lf 138001528610987)) (node (lf 16846151899) (lf 91266713714726) (lf 16846151899) (lf 16846151899)) (lf 3440925)) (node (node (lf 1319069) (lf 7600833269868454576168) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 74774039298056) (lf 2105505) (lf 2105505)) (node (lf 892965) (lf 1108016358136594540) (lf 892965) (lf 892965)) (lf 3244399))) (node (node (node (lf 40133315338245) (lf 7600977371862391160848) (lf 40133315338245) (lf 40133315338245)) (node (lf 846773498580123788) (lf 765700456466169864) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405666967695) (lf 945833994321805326) (lf 131405666967695) (lf 131405666967695)) (lf 69827109511223)) (node (node (lf 43432789811215) (lf 9150368770466037219352) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 891802896977936420) (lf 16443154597) (lf 16443154597)) (node (lf 65427317907539) (lf 7748398213060121411620) (lf 65427317907539) (lf 65427317907539)) (lf 9445881521099733975230)) (node (node (lf 5838921759) (lf 9297915703657241051164) (lf 5838921759) (lf 5838921759)) (node (lf 12685107381) (lf 639585920856735752) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1071950177185398826) (lf 14832853205) (lf 14832853205)) (lf 3391789)) (node (node (lf 1324083581899038726) (lf 7600878305864728363048) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 127007486189767) (lf 6124985642184786214924) (lf 127007486189767) (lf 127007486189767)) (lf 16846250187) (lf 3187075))) (node (node (node (lf 756688309946753158) (lf 9371648634557661675544) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131403519221903) (lf 747686058225090572) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 8781388850795878055956) (lf 5436465225) (lf 5436465225)) (lf 9372058511608756486326)) (node (node (lf 7600842263877932630150) (lf 9150404799263056248856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577454263) (lf 91270270517286) (lf 16577454263) (lf 16577454263)) (node (lf 1108007568621101254) (lf 909817291662245924) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3260675)) (node (node (lf 14698127499) (lf 9150485866255372320796) (lf 14698127499) (lf 14698127499)) (node (lf 4228243487) (lf 7748371176069194350600) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 1107994367904022598) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 26940786663461) (lf 9298059825442386935848) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270279) (lf 8781388846397831544844) (lf 14564270279) (lf 14564270279)) (lf 1648386740367253582) (lf 6198790635077291409424)))) (node (node (node (node (lf 1130630) (lf 6198817656675055681552) (lf 1130630) (lf 1130630)) (node (lf 32438747504683) (lf 8043708253324154880046) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 9076743917160580661260) (lf 1679437) (lf 1679437)) (lf 1153054011731607728)) (node (node (lf 1663115) (lf 6715371531134182948888) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 945844441963970574) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 9076707892761608142868) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501134010)) (node (node (lf 679955) (lf 8855364980474223640600) (lf 679955) (lf 679955)) (node (lf 16711622809) (lf 1107996569813041226) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1125990074984267812) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 1302559) (lf 8043555122140730982430) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 7748542312855034740744) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 1126015363751706706) (lf 2105561) (lf 2105561)) (lf 3424597))) (node (node (node (lf 581639) (lf 8043555114444149587984) (lf 581639) (lf 581639)) (node (lf 59926403964941) (lf 9298059835337991585850) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 8781388847497343172622) (lf 43435743043599) (lf 43435743043599)) (lf 136905641320629)) (node (node (lf 112710479093899) (lf 7895981166252251250712) (lf 112710479093899) (lf 112710479093899)) (node (lf 16241868982) (lf 909815645347594260) (lf 16241868982) (lf 16241868982)) (node (lf 16443416787) (lf 6272640672762163413028) (lf 16443416787) (lf 16443416787)) (lf 69826975227967)) (node (node (lf 116560313385109) (lf 7526983236581629083676) (lf 116560313385109) (lf 116560313385109)) (node (lf 16845856939) (lf 7305541231908302716936) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956933029675210) (lf 1125991174495862822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178789)) (node (node (lf 3020234789) (lf 7600842277067709333544) (lf 3020234789) (lf 3020234789)) (node (lf 14228750536) (lf 1125974681821446152) (lf 14228750536) (lf 14228750536)) (node (lf 16040911015) (lf 9224471046013926146158) (lf 16040911015) (lf 16040911015)) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 7896134284241535614992) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189349415) (lf 909801900177178632) (lf 26941189349415) (lf 26941189349415)) (node (lf 131406606491851) (lf 1125977980356329486) (lf 131406606491851) (lf 131406606491851)) (lf 1684412239320891446)) (node (node (lf 43433863536651) (lf 7379508360984463310872) (lf 43433863536651) (lf 43433863536651)) (node (lf 103915996881045) (lf 90166933094433) (lf 103915996881045) (lf 103915996881045)) (node (lf 7986667603) (lf 9002776810074652622884) (lf 7986667603) (lf 7986667603)) (lf 1056895)) (node (node (lf 10256777044239291924486) (lf 7600833263271384809500) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 12685058221) (lf 7305577260705321746440) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 9224471008630530801706) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 96218610196615) (lf 9150404808059149271080) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007083520135) (lf 7748299120674179547148) (lf 127007083520135) (lf 127007083520135)) (lf 7584194637) (lf 3309947))) (node (node (node (lf 900812294652559497) (lf 6641539518842936737816) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 105015105904783) (lf 945844441829752844) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448525) (lf 747678908983590932) (lf 14027448525) (lf 14027448525)) (lf 113643749955258445145505848)) (node (node (lf 1187857) (lf 7600896311467144855576) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 945849391041364010) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 9076707901557701165092) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 14698373259) (lf 8043744272225569259548) (lf 14698373259) (lf 14698373259)) (node (lf 12819325087) (lf 9002749773083725561864) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 945866979670638666) (lf 17114587351) (lf 17114587351)) (lf 3162443)) (node (node (lf 57727112241161) (lf 7896161319033439420456) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 747674510937079820) (lf 14564270217) (lf 14564270217)) (lf 132507191861423) (lf 7526956208386795044880)))) (node (node (node (node (lf 1409392645) (lf 7379409277394614468624) (lf 1409392645) (lf 1409392645)) (node (lf 1342104577880973322) (lf 7822320306140008218676) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912724082829) (lf 1098955282677858316) (lf 114912724082829) (lf 114912724082829)) (lf 16443662547)) (node (node (lf 15944059559941) (lf 7600815246673852039192) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686313) (lf 88520216379406) (lf 11879686313) (lf 11879686313)) (node (lf 133055538430163) (lf 8781596016378737475604) (lf 133055538430163) (lf 133055538430163)) (lf 9372076526007534436538)) (node (node (lf 29139004497941) (lf 7896161310237346398232) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548475) (lf 1098993768604794962) (lf 1548475) (lf 1548475)) (node (lf 12765696389844770185298) (lf 9076897052742051069988) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3293461)) (node (node (lf 14966579343) (lf 8043564129339985739806) (lf 14966579343) (lf 14966579343)) (node (lf 1548465) (lf 9076707886164538376200) (lf 1548465) (lf 1548465)) (node (lf 1925351) (lf 130849266565224) (lf 1925351) (lf 1925351)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 7527055287578597376016) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292621) (lf 9371909873022863589454) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271330887) (lf 6272640660667535507470) (lf 61029271330887) (lf 61029271330887)) (lf 136905641074869)) (node (node (lf 112711552966797) (lf 6862972505321892069400) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 88520619032596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564368533) (lf 747687705076613156) (lf 14564368533) (lf 14564368533)) (lf 140204578889967)) (node (node (lf 5838675987) (lf 6346436651858344083484) (lf 5838675987) (lf 5838675987)) (node (lf 4094124061) (lf 630578721870413832) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 9224471006431507546150) (lf 8389369947) (lf 8389369947)) (lf 3227943)) (node (node (lf 99517413531813) (lf 7379508369780556333096) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 9224470989938833129480) (lf 1630279) (lf 1630279)) (lf 1108016365720617126) (lf 3228023))) (node (node (node (lf 79791760533807327459983364) (lf 6198808653873847435288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34637770743823) (lf 1071945231127920648) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 9224470993237368012814) (lf 131405532684431) (lf 131405532684431)) (lf 136905775308983)) (node (node (lf 81605370723245044522893318) (lf 8043591147639215128600) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7986421815) (lf 141298250907684) (lf 7986421815) (lf 7986421815)) (node (lf 135804250415303) (lf 7748524313849688014884) (lf 135804250415303) (lf 135804250415303)) (lf 2105599)) (node (node (lf 828750302635262088) (lf 7527055294175667142684) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16980091053) (lf 8781316786604770230280) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9076707920249398837318) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 100617059360903) (lf 7896044225443127574568) (lf 100617059360903) (lf 100617059360903)) (node (lf 963883583378350214) (lf 9076464693983683182604) (lf 963883583378350214) (lf 963883583378350214)) (lf 62129722466349) (lf 3539325))) (node (node (node (lf 5033271307) (lf 7526983234382605828120) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 141296640294924) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 9002776801278559600660) (lf 14027432137) (lf 14027432137)) (lf 1153058410180837560)) (node (node (lf 44531361882121) (lf 7600959361861928157208) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 1125993376136511530) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 8781596025174830497828) (lf 8120901705) (lf 8120901705)) (lf 3514795)) (node (node (lf 119859250954378) (lf 6715371534432717832222) (lf 119859250954378) (lf 119859250954378)) (node (lf 17114325175) (lf 7305676339897124077576) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1098989367538319434) (lf 17114587295) (lf 17114587295)) (lf 3293515)) (node (node (lf 92919941079177) (lf 7527055302971760164908) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081278475) (lf 7453376395475658784780) (lf 50033081278475) (lf 50033081278475)) (lf 140203773452463) (lf 8855121781696298680336))))) (node (node (node (node (node (lf 90117) (lf 6420169578360718196752) (lf 90117) (lf 90117)) (node (lf 6789194545579406164104) (lf 9150485875051465343020) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 120410416455883) (lf 7748542315054057996300) (lf 120410416455883) (lf 120410416455883)) (lf 8855513644349823500462)) (node (node (lf 1155211) (lf 8855148807692109463576) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 1125988426924900364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 891794097328144404) (lf 1728595) (lf 1728595)) (lf 1702429936701104218)) (node (node (lf 6493974569610265067656) (lf 9150485864056349065240) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 1071965573770756166) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 1071946878650482724) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 10478164998020239958028) (lf 7895963155152276619294) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516157) (lf 9224137723566407106568) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 115455969525842) (lf 1827025) (lf 1827025)) (lf 3457359))) (node (node (node (lf 73735) (lf 7527028265980833103888) (lf 73735) (lf 73735)) (node (lf 1053937981860438154) (lf 7896107283534492270646) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990906280989769868) (lf 6125057700878335901710) (lf 990906280989769868) (lf 990906280989769868)) (lf 16846315731)) (node (node (lf 42333143932933) (lf 9150341748868272947224) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174686353) (lf 738678859507204116) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 1125981278891212820) (lf 64327135158293) (lf 64327135158293)) (lf 139105067049149)) (node (node (lf 83418980732527781374738436) (lf 9150566928849641881624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564859) (lf 130852689133676) (lf 1564859) (lf 1564859)) (node (lf 138003676356819) (lf 891803992664358950) (lf 138003676356819) (lf 138003676356819)) (lf 3326231)) (node (node (lf 270365) (lf 8043708244528061857822) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9002956938666584981512) (lf 2105529) (lf 2105529)) (node (lf 958569) (lf 1108019656671527016) (lf 958569) (lf 958569)) (lf 3539297))) (node (node (node (lf 1122313) (lf 8043600150440423374864) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 725160912994074632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 909805197034340366) (lf 114912858300559) (lf 114912858300559)) (lf 1135041812513849524)) (node (node (lf 918828892453732493) (lf 7895990173451506008088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058197) (lf 1157560354097512468) (lf 12685058197) (lf 12685058197)) (node (lf 9003002018649834406036) (lf 9224119724561060380708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310257855)) (node (node (lf 3691241491) (lf 7600815248872875294748) (lf 3691241491) (lf 3691241491)) (node (lf 4094009373) (lf 5460875831733246869512) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 945849387484594218) (lf 8389369933) (lf 8389369933)) (lf 3244331)) (node (node (lf 1368103) (lf 9150395800859894513704) (lf 1368103) (lf 1368103)) (node (lf 1468220762355195910) (lf 639588120148426764) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16846282987) (lf 3408249))) (node (node (node (lf 110512261111943) (lf 7600761203478323494936) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524510351) (lf 1157506477490077708) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 7748371182666264117268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372063017957968232630)) (node (node (lf 113811198828687) (lf 7822239225953552613400) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577405111) (lf 909818394999078950) (lf 16577405111) (lf 16577405111)) (node (lf 999917878962176198) (lf 9076689887159191650340) (lf 999917878962176198) (lf 999917878962176198)) (lf 3219847)) (node (node (lf 12550660253) (lf 8043600157037493141532) (lf 12550660253) (lf 12550660253)) (node (lf 8523341883) (lf 6272631650169745866760) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 1098987168515031110) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 1035927981128999046) (lf 7896107275837910876200) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259986953) (lf 7748371178268217606156) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 7895909104260166680592) (lf 155659) (lf 155659)) (node (lf 828759099802173576) (lf 7822320302841473335342) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1053955576194228362) (lf 945832894541742092) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 62129856946281)) (node (node (lf 11476787339) (lf 6346436649659320827928) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 765700456868823054) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046546) (lf 909808495569223700) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 140204578857179)) (node (node (lf 7674638256168252833928) (lf 7822347312344609701912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 111061479817290) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 1071946878650515492) (lf 16711885001) (lf 16711885001)) (lf 3293453)) (node (node (lf 12684861581) (lf 9371702681051725103134) (lf 12684861581) (lf 12684861581)) (node (lf 96718788214909369626001440) (lf 891787500258377736) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 1126015363751673938) (lf 1810641) (lf 1810641)) (lf 3293523))) (node (node (node (lf 2617368583) (lf 7527046280379342618640) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 7896107285733515526202) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806791) (lf 7748371179367729233934) (lf 61028331806791) (lf 61028331806791)) (lf 68727597867093)) (node (node (lf 95117487743115) (lf 7379472332187444281368) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053390700724) (lf 765700457271476244) (lf 133053390700724) (lf 133053390700724)) (node (lf 14832804051) (lf 9076897043945958047764) (lf 14832804051) (lf 14832804051)) (lf 1153060609204125884)) (node (node (lf 117110136348821) (lf 6198817663272125448220) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532075) (lf 5460866824533992112136) (lf 1532075) (lf 1532075)) (node (lf 14698569931) (lf 1071947978162110502) (lf 14698569931) (lf 14698569931)) (lf 3473693)) (node (node (lf 1319065) (lf 6641611585233067819048) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 1071931485487693832) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 958501) (lf 1108019656671527020) (lf 958501) (lf 958501)) (lf 3260783))) (node (node (node (lf 22541666164741) (lf 7896125277042280857616) (lf 22541666164741) (lf 22541666164741)) (node (lf 846771849111306380) (lf 891801246032773128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122609439695047) (lf 78072574181390) (lf 122609439695047) (lf 122609439695047)) (lf 66528440148023)) (node (node (lf 43433863553039) (lf 9297942723055982067736) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154581) (lf 891802894830452772) (lf 16443154581) (lf 16443154581)) (node (lf 6376054867) (lf 765702103586127908) (lf 6376054867) (lf 6376054867)) (lf 9445881521099197104318)) (node (node (lf 10256632915856673882118) (lf 9371702679952213475356) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 12685107373) (lf 6051198663690790535176) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1098971775352274986) (lf 14832853197) (lf 14832853197)) (lf 3440941)) (node (node (lf 1324087979945549830) (lf 7822239234749645635624) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 113812943986823) (lf 6272559594774731063308) (lf 113812943986823) (lf 113812943986823)) (lf 16846250155) (lf 3219847))) (node (node (node (lf 900803498022609030) (lf 6198817661073102192664) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015105904807) (lf 765700456734605324) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436448841) (lf 9002749779680795328532) (lf 5436448841) (lf 5436448841)) (lf 2039929)) (node (node (lf 7600842271574581174410) (lf 9297978751853001097240) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577388711) (lf 1071947981584711718) (lf 16577388711) (lf 16577388711)) (node (lf 1108007568553951430) (lf 909817291930681380) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293443)) (node (node (lf 14698373277) (lf 9371846795140289593372) (lf 14698373277) (lf 14698373277)) (node (lf 8523341871) (lf 738665112659066888) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 1126008766681940038) (lf 17114587355) (lf 17114587355)) (lf 3293511)) (node (node (lf 31338833174565) (lf 7822347321140702724136) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 9002749775282748817420) (lf 13490512009) (lf 13490512009)) (lf 1648386740367253550) (lf 6346364587667236257808)))) (node (node (node (node (lf 872488965) (lf 6346391609265000529936) (lf 872488965) (lf 872488965)) (node (lf 1342104577880981547) (lf 8855364992568851546158) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59928551710733) (lf 76973062553612) (lf 59928551710733) (lf 59928551710733)) (lf 140753663295664)) (node (node (lf 13624500363) (lf 6862945483724127797272) (lf 13624500363) (lf 13624500363)) (node (lf 11879702697) (lf 78072305164302) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954121427) (lf 9224281845351552991252) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9372081034555501002938)) (node (node (lf 1220629) (lf 9150512885654113337368) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 115459526295634) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 9003083054849314373668) (lf 51133398278219) (lf 51133398278219)) (lf 3375377)) (node (node (lf 4228112399) (lf 6715398556030482104350) (lf 4228112399) (lf 4228112399)) (node (lf 1564833) (lf 909801898767892488) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 9003083080138081812562) (lf 1777825) (lf 1777825)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 9150359758868735950864) (lf 4765048839) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 8855365006862502707272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61029271330891) (lf 9002749776382260445198) (lf 61029271330891) (lf 61029271330891)) (lf 139104664576181)) (node (node (lf 112711552835723) (lf 8043555118842196099096) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 1157536164841340948) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 7305658340891777351716) (lf 14295916693) (lf 14295916693)) (lf 115457138711704186634616894)) (node (node (lf 116560313417877) (lf 7600770212876601507868) (lf 116560313417877) (lf 116560313417877)) (node (lf 1548349) (lf 7453115184498247565320) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1098969576329019430) (lf 1810525) (lf 1810525)) (lf 3309861)) (node (node (lf 2751766533) (lf 7895990182247599030312) (lf 2751766533) (lf 2751766533)) (node (lf 1671368) (lf 1071931485487726600) (lf 1671368) (lf 1671368)) (lf 16577781959) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 8043708236831480463376) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770743847) (lf 945844441561317384) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609439694991) (lf 1071934784022609934) (lf 122609439694991) (lf 122609439694991)) (lf 1684415537855774774)) (node (node (lf 43433863667727) (lf 7527082313574408159256) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 90170758856740) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986733143) (lf 9076563786369625047076) (lf 7986733143) (lf 7986733143)) (lf 1056893)) (node (node (lf 1677893641) (lf 7895981168451274506268) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 7453151213295266594824) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 7748542346939895201862) (lf 16980353237) (lf 16980353237)) (lf 3424565)) (node (node (lf 127005338443943) (lf 7379535391378320605224) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151111) (lf 666609717644263436) (lf 118211393151111) (lf 118211393151111)) (lf 7584194605) (lf 3342715))) (node (node (node (lf 1138699) (lf 6715326495137909162008) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 1157540562351046668) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448521) (lf 747678909252026388) (lf 14027448521) (lf 14027448521)) (lf 113643749955257345633878072)) (node (node (lf 9346855575561) (lf 7896044216647034552344) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 93469293740074) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 9224281854147646013476) (lf 5973385289) (lf 5973385289)) (lf 3416479)) (node (node (lf 102265185861770) (lf 6346436652957855711262) (lf 102265185861770) (lf 102265185861770)) (node (lf 17114325179) (lf 9076536749378697986056) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 9002956974950468698186) (lf 14967038111) (lf 14967038111)) (lf 3195211)) (node (node (lf 57727112224777) (lf 8043744278822639026216) (lf 57727112224777) (lf 57727112224777)) (node (lf 972891882211819656) (lf 9002758782482003574796) (lf 972891882211819656) (lf 972891882211819656)) (lf 140203773485231) (lf 7600743184681767469072)))) (node (node (node (node (lf 2483134469) (lf 7526983229984559317008) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 7896107282434980642868) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832738507) (lf 9003083041655174840332) (lf 14832738507) (lf 14832738507)) (lf 2007283)) (node (node (lf 42332338626565) (lf 7822176175558769311768) (lf 42332338626565) (lf 42332338626565)) (node (lf 11879686289) (lf 1071945231530573838) (lf 11879686289) (lf 11879686289)) (node (lf 133055538446547) (lf 81371109064724) (lf 133055538446547) (lf 133055538446547)) (lf 2072701)) (node (node (lf 46731190542357) (lf 8043744270026546003992) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845873339) (lf 1108000967859552338) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139091) (lf 9224471005331995918372) (lf 138003542139091) (lf 138003542139091)) (lf 3211543)) (node (node (lf 14966841503) (lf 7896026205547059920926) (lf 14966841503) (lf 14966841503)) (node (lf 1548449) (lf 9224281838754483224584) (lf 1548449) (lf 1548449)) (node (lf 1990887) (lf 134148204101736) (lf 1990887) (lf 1990887)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 7895990169053459496976) (lf 11208351879) (lf 11208351879)) (node (lf 103915460059301) (lf 88520082333708) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197523471) (lf 747675610448707598) (lf 61028197523471) (lf 61028197523471)) (lf 139104664330421)) (node (node (lf 774704907479523466) (lf 7379481339386699038744) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622757) (lf 141297177165844) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771093) (lf 747687705345048612) (lf 134704738771093) (lf 134704738771093)) (lf 140204578889919)) (node (node (lf 3691241497) (lf 6420223628153316507676) (lf 3691241497) (lf 3691241497)) (node (lf 8389107771) (lf 8781280757807751200776) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 891806191687614506) (lf 6241869853) (lf 6241869853)) (lf 3260711)) (node (node (lf 98967590600869) (lf 7600869298665473605672) (lf 98967590600869) (lf 98967590600869)) (node (lf 47834058006599) (lf 9224479997138087886856) (lf 47834058006599) (lf 47834058006599)) (lf 7584161833) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 6346382606463792283672) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61027123585067) (lf 1107974028146950152) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297862) (lf 6125057704176870785044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204310323383)) (node (node (lf 87420906365063) (lf 6863008534118911098904) (lf 87420906365063) (lf 87420906365063)) (node (lf 65425170161703) (lf 1098968479837356068) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631495) (lf 891802893152731172) (lf 122609976631495) (lf 122609976631495)) (lf 2105597)) (node (node (lf 972865490711117960) (lf 7600842270470639566876) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16980091037) (lf 9002677715489687502856) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 945864780378947654) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 127005875364007) (lf 8043618178033072422952) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035941177416278150) (lf 6125057699778824273932) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8389500973) (lf 3359103))) (node (node (node (lf 2885804043) (lf 7600770210677578252312) (lf 2885804043) (lf 2885804043)) (node (lf 7010555477762724118670) (lf 1071945231396356108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 9076563777573532024852) (lf 16174948557) (lf 16174948557)) (lf 2056315)) (node (node (lf 82209907429036952849072140) (lf 7822320290746845429784) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 909835987185123398) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 9002956954059747770404) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 119859250970762) (lf 6862945487022662680606) (lf 119859250970762) (lf 119859250970762)) (node (lf 12819226783) (lf 7453250292487068925960) (lf 12819226783) (lf 12819226783)) (node (lf 1056861) (lf 1107996566927278154) (lf 1056861) (lf 1056861)) (lf 3342667)) (node (node (lf 97318121824393) (lf 9297942734051098345516) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175256455500821782538) (lf 7748524300655548481548) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 131407143362735) (lf 9297843639466133225488))))) (node (node (node (node (node (lf 155653) (lf 6715317483540607893520) (lf 155653) (lf 155653)) (node (lf 828759099802173604) (lf 7600977387255553949740) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 129207314784459) (lf 909804097522712588) (lf 129207314784459) (lf 129207314784459)) (lf 9372026984762365821102)) (node (node (lf 11476770955) (lf 9150296712871999160344) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 725160913396727822) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618231379) (lf 9076689878363098628116) (lf 50033618231379) (lf 50033618231379)) (lf 1702428837122097210)) (node (node (lf 7674566190327676371080) (lf 9298059816646293913624) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 1107994370789785670) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1098968476817358884) (lf 14564368585) (lf 14564368585)) (lf 3326217)) (node (node (lf 85837127663781805736230924) (lf 8043537107742221467678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 7453376393276635529224) (lf 516145) (lf 516145)) (node (lf 2105567) (lf 1071972167417921618) (lf 2105567) (lf 2105567)) (lf 3195219))) (node (node (node (lf 2617319431) (lf 7895963147455695224848) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578930204810) (lf 8043681236124437119030) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1695823) (lf 6272631653468280750094) (lf 1695823) (lf 1695823)) (lf 2056435)) (node (node (lf 42334217805837) (lf 9297915701458217795608) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856885) (lf 1157515274120101908) (lf 12550856885) (lf 12550856885)) (node (lf 12544200349672429731860) (lf 1071938082557493268) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1153060609606975676)) (node (node (lf 83418980840614172431630340) (lf 9298140881439586730008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16845889723) (lf 141303619682412) (lf 16845889723) (lf 16845889723)) (node (lf 14967070931) (lf 909818391173873702) (lf 14967070931) (lf 14967070931)) (lf 3375389)) (node (node (lf 270353) (lf 8043744273325080887326) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9076743914961557405704) (lf 1450145) (lf 1450145)) (node (lf 860197) (lf 1126034055449444456) (lf 860197) (lf 860197)) (lf 3178861))) (node (node (node (lf 13745036271621) (lf 7600959357463881646096) (lf 13745036271621) (lf 13745036271621)) (node (lf 846773498580123812) (lf 738678858701897736) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 131405666967751) (lf 909805197302775822) (lf 131405666967751) (lf 131405666967751)) (lf 2023543)) (node (node (lf 1171471) (lf 8043564126041450856472) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 747687708901818404) (lf 16443220149) (lf 16443220149)) (node (lf 1761367) (lf 7305676355290286866468) (lf 1761367) (lf 1761367)) (lf 9445881521099734106334)) (node (node (lf 5838725139) (lf 7895963154052764991516) (lf 5838725139) (lf 5838725139)) (node (lf 8389107757) (lf 6051171642093026263048) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 93465736970282) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 30239724216359) (lf 9371756729744811786280) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762757849094) (lf 9002650696090946486284) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16040943819) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 7895909108658213191704) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524477583) (lf 738678858970333196) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 738671709728833556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9150697582724241866934)) (node (node (lf 6420178585566483398790) (lf 7896026202248525037592) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669479) (lf 945847192018108454) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 9224263839749136498724) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3227907)) (node (node (lf 14698143901) (lf 7379535384781250838556) (lf 14698143901) (lf 14698143901)) (node (lf 4228309039) (lf 7305649318299359805448) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 1071965570348187718) (lf 8523604047) (lf 8523604047)) (lf 3211591)) (node (node (lf 1035927981531652230) (lf 8043681228427855724584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101532535098593320968) (lf 738667311682322444) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 69826572574799) (lf 5756068777307456864272)))) (node (node (node (node (lf 1161938600137375748) (lf 8043483056850111528976) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 828759099802157192) (lf 9150485876150976970798) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1053962173263995018) (lf 945832894810177548) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 111225898279995991730552880)) (node (node (lf 13624270987) (lf 6420223625954293252120) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 891801246435426318) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157712302098) (lf 909808495837659156) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 140204578791643)) (node (node (lf 172051) (lf 7896134288639582126104) (lf 172051) (lf 172051)) (node (lf 12416524441) (lf 1071967772794011722) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 1098968476817391652) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 14832345229) (lf 7527046288075924013086) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 9076689871766028861448) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 1098993765584830546) (lf 1810593) (lf 1810593)) (lf 3342675))) (node (node (node (lf 4764852231) (lf 7600833256674315042832) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 8043681238323460374586) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534087) (lf 738668411193950222) (lf 52232104534087) (lf 52232104534087)) (lf 68727597867061)) (node (node (lf 112709673787531) (lf 7527046284777389129752) (lf 112709673787531) (lf 112709673787531)) (node (lf 16241836212) (lf 1157518572655034388) (lf 16241836212) (lf 16241836212)) (node (lf 134705007206611) (lf 9224470996535902896148) (lf 134705007206611) (lf 134705007206611)) (lf 2089087)) (node (node (lf 98966516727957) (lf 6346391615862070296604) (lf 98966516727957) (lf 98966516727957)) (node (lf 16845856939) (lf 6051162634893771505672) (lf 16845856939) (lf 16845856939)) (node (lf 16846119123) (lf 1098969576328986662) (lf 16846119123) (lf 16846119123)) (lf 3490077)) (node (node (lf 1319057) (lf 6715398561528040243240) (lf 1319057) (lf 1319057)) (node (lf 14295867593) (lf 1098953083654569992) (lf 14295867593) (lf 14295867593)) (node (lf 16577847527) (lf 1126034055449444460) (lf 16577847527) (lf 16577847527)) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 9150503874056812068880) (lf 40133852209157) (lf 40133852209157)) (node (lf 846773498580074636) (lf 909801896485855240) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717255) (lf 1071934784022577166) (lf 131405532717255) (lf 131405532717255)) (lf 69826975031351)) (node (node (lf 25840603750411) (lf 9371729699350954491928) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 909817295487451172) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 765702103854563364) (lf 65426781003847) (lf 65426781003847)) (lf 9445881518900173848766)) (node (node (lf 10256777031044749737990) (lf 6420241642551826022428) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 12685107357) (lf 6124985639985762959368) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 1107978974741233706) (lf 16980353243) (lf 16980353243)) (lf 3457325)) (node (node (lf 1324087980348203014) (lf 7896026211044618059816) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 127008023060679) (lf 7305577262904345001996) (lf 127008023060679) (lf 127008023060679)) (lf 15772246187) (lf 3244411))) (node (node (node (lf 900812294115631238) (lf 6346391613663047041048) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 96218744414351) (lf 891801246301208588) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965257) (lf 9076536755975767752724) (lf 7583965257) (lf 7583965257)) (lf 66528440393833)) (node (node (lf 7600842271574581174406) (lf 9371765728147973521432) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802505322663) (lf 891806195512819754) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 8781559996377811468324) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 12550660235) (lf 7600977378459460927516) (lf 12550660235) (lf 12550660235)) (node (lf 12819325111) (lf 738665112927502344) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 9224480031222948347974) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 22542605918217) (lf 7896134297435675148328) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 9076536751577721241612) (lf 114912455614601) (lf 114912455614601)) (lf 1648379043718479918) (lf 6420151563962208682000)))) (node (node (node (node (lf 1409359877) (lf 6420178585559972954128) (lf 1409359877) (lf 1409359877)) (node (lf 1342097980676988938) (lf 9298086850338686091310) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 12249124504285802504204) (lf 1098955282677825548) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16577896691)) (node (node (lf 1155085) (lf 7379454317788934766616) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 88520216346638) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 945837292588253204) (lf 119861130461395) (lf 119861130461395)) (lf 9372081034554964132026)) (node (node (lf 15944596496403) (lf 9298086838244058185752) (lf 15944596496403) (lf 15944596496403)) (node (lf 1414197357364871227) (lf 115459526328402) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 52232909905995) (lf 9076870031144286797860) (lf 52232909905995) (lf 52232909905995)) (lf 3457297)) (node (node (lf 6375596047) (lf 7379481342685233922078) (lf 6375596047) (lf 6375596047)) (node (lf 2105535) (lf 8781559980984648679432) (lf 2105535) (lf 2105535)) (node (lf 1712289) (lf 9076897078030818508882) (lf 1712289) (lf 1712289)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 9371720687753653223440) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307602444) (lf 9150539933640156676168) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104534031) (lf 9076536752677232869390) (lf 52232104534031) (lf 52232104534031)) (lf 139104933028053)) (node (node (lf 95118293082253) (lf 6641611576436974796824) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363464596172608667668) (lf 945844442366623764) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 134704470319253) (lf 7453232293481722200100) (lf 134704470319253) (lf 134704470319253)) (lf 115457138711704186097745982)) (node (node (lf 2080579603) (lf 7895918118056491204636) (lf 2080579603) (lf 2080579603)) (node (lf 4094124085) (lf 7748263089678137262088) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 9003083055948826001446) (lf 6241869909) (lf 6241869909)) (lf 3162407)) (node (node (lf 3020201989) (lf 9150368779262130241576) (lf 3020201989) (lf 3020201989)) (node (lf 1736904) (lf 1098953083654602760) (lf 1736904) (lf 1736904)) (lf 16577781927) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 8043744265628499492880) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 88519813693448) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 1098956382189486094) (lf 131405532717199) (lf 131405532717199)) (lf 136905775538391)) (node (node (lf 81605370651179753903570950) (lf 7600869289869380583448) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002857885867424645268) (lf 90168611373092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667591) (lf 9224137738959569895460) (lf 7986667591) (lf 7986667591)) (lf 1056889)) (node (node (lf 3825410069) (lf 9371720694350722990108) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 7748299118475156291592) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 909835983359918150) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 100616656707719) (lf 7600896320263237877800) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007486173319) (lf 8781316788803793485836) (lf 127007486173319) (lf 127007486173319)) (lf 68727060930637) (lf 3375485))) (node (node (node (lf 1006739467) (lf 6862900447727854010392) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 88520082128908) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948559) (lf 765693307493105684) (lf 16174948559) (lf 16174948559)) (lf 136905641107641)) (node (node (lf 26939175854089) (lf 9297996766251510611992) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 93469293772842) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 945846088681275428) (lf 8120901717) (lf 8120901717)) (lf 3449251)) (node (node (lf 119857371906186) (lf 6420223629252828135454) (lf 119857371906186) (lf 119857371906186)) (node (lf 12819292335) (lf 9224110701968642834440) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 111057923014730) (lf 17114587343) (lf 17114587343)) (lf 3244363)) (node (node (lf 97318121824421) (lf 9150548923247225389096) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 765688909446594572) (lf 1663051) (lf 1663051)) (lf 131407411798191) (lf 7895891089861657165840)))) (node (node (node (node (lf 2483200005) (lf 7600770206279531741200) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 8043681235024925491252) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980237) (lf 6051198666989325418510) (lf 13758980237) (lf 13758980237)) (lf 16846348531)) (node (node (lf 24740957921293) (lf 7895963151853741735960) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 1098966829294845966) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1071938082557460500) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700)) (node (node (lf 46730922074117) (lf 9150548914451132366872) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685107371) (lf 17247862888) (lf 12685107371) (lf 12685107371)) (node (lf 14832853203) (lf 9224480012531250675748) (lf 14832853203) (lf 14832853203)) (lf 3227927)) (node (node (lf 999903581619609742) (lf 7600959365160463040542) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105533) (lf 945830695518486536) (lf 2105533) (lf 2105533)) (node (lf 1990891) (lf 135247849947240) (lf 1990891) (lf 1990891)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 8043564121643404345360) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 108862456733766) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 9002758783581515202574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135043461982863572)) (node (node (lf 918820095555379338) (lf 7527055291976643887128) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622741) (lf 1071945231933227028) (lf 12416622741) (lf 12416622741)) (node (lf 16443482325) (lf 8781397866791225835556) (lf 16443482325) (lf 16443482325)) (lf 140204578824415)) (node (node (lf 5838725145) (lf 6641584557038233780252) (lf 5838725145) (lf 5838725145)) (node (lf 4094074925) (lf 9002641686692668473352) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 891806191956049962) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 11544101029) (lf 7822230227550390878248) (lf 11544101029) (lf 11544101029)) (node (lf 1468220762757857351) (lf 5460875833932270125068) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 66528037642313) (lf 3277175))) (node (node (node (lf 79791760605869319544422404) (lf 6420169582758764707864) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 725157614727577612) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 6272631656766815633428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204310192311)) (node (node (lf 113809185431687) (lf 7379517368183718068248) (lf 113809185431687) (lf 113809185431687)) (node (lf 7986470967) (lf 765703206922960934) (lf 7986470967) (lf 7986470967)) (node (lf 135804653068499) (lf 891802893421166628) (lf 135804653068499) (lf 135804653068499)) (lf 2105593)) (node (node (lf 972878685320454292) (lf 8043564128240474112028) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564735) (lf 9076464691784659927048) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 9076743949046417866822) (lf 6376087631) (lf 6376087631)) (lf 3440961)) (node (node (lf 819750800968704134) (lf 7527172394363048755240) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1035945575462789254) (lf 6272631652368769122316) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315497005) (lf 3383707))) (node (node (node (lf 5033287691) (lf 7822131139562495524888) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715651750) (lf 1098966829160628236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 7453376399873705295892) (lf 14027432081) (lf 14027432081)) (lf 69827377979483)) (node (node (lf 79724190736521) (lf 7896107267041817853976) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 945864784204152902) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9076743930354720194596) (lf 14564384981) (lf 14564384981)) (lf 3383707)) (node (node (lf 1286173) (lf 7379454321087469649950) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 7748398197666958622728) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 9003083075740035301450) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375437)) (node (node (lf 101716168335497) (lf 7379535393577343860780) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486230763086635018) (lf 891789699013197836) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 140203773255855) (lf 9371630615761105649680))))) (node (node (node (node (node (lf 90119) (lf 7526974222785304559632) (lf 90119) (lf 90119)) (node (lf 792726454291169416) (lf 8043744281021662281772) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314800843) (lf 9002920912068589207564) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762097385646)) (node (node (lf 13624254603) (lf 9297870665461944008728) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 1157515273717448718) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 9224263830953043476500) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1702429936633724986)) (node (node (lf 7674638256168252850316) (lf 9371846792941266337816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 945866983227408458) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 1107975676206317604) (lf 16711885013) (lf 16711885013)) (lf 3178765)) (node (node (lf 10537312397) (lf 8855193846986918133790) (lf 10537312397) (lf 10537312397)) (node (lf 499769) (lf 7748524298456525225992) (lf 499769) (lf 499769)) (node (lf 1826977) (lf 1098993765584797778) (lf 1826977) (lf 1826977)) (lf 3227987))) (node (node (node (lf 4764803079) (lf 6420241635954756255760) (lf 4764803079) (lf 4764803079)) (node (lf 1053944579064422538) (lf 8043744286519220420662) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 61028331806795) (lf 7305649321597894688782) (lf 61028331806795) (lf 61028331806795)) (lf 1990867)) (node (node (lf 80999653353768227677749252) (lf 9371702677753190219800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308953269) (lf 747686058761961492) (lf 16308953269) (lf 16308953269)) (node (lf 12544308438262711230484) (lf 1098959680724369428) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9445872513900345000124)) (node (node (lf 99516339658901) (lf 9371927857734559154200) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325099) (lf 1108016361022341230) (lf 12819325099) (lf 12819325099)) (node (lf 14967070923) (lf 945847188192903206) (lf 14967070923) (lf 14967070923)) (lf 3391773)) (node (node (lf 1319071) (lf 7379472340983537303592) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9224317867551502254088) (lf 2105521) (lf 2105521)) (node (lf 958573) (lf 1099009158747635820) (lf 958573) (lf 958573)) (lf 3211631))) (node (node (node (lf 22541129293829) (lf 7896107262643771342864) (lf 22541129293829) (lf 22541129293829)) (node (lf 792728653582860428) (lf 747686057956655112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858267791) (lf 945833994053369870) (lf 114912858267791) (lf 114912858267791)) (lf 69827109511255)) (node (node (lf 25840603766799) (lf 8855220865286147522584) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148056213) (lf 891802890870751265) (lf 12148056213) (lf 12148056213)) (node (lf 5973401683) (lf 7453250307880231714852) (lf 5973401683) (lf 5973401683)) (lf 9445881521099734106302)) (node (node (lf 5838725127) (lf 9150341751067296202780) (lf 5838725127) (lf 5838725127)) (node (lf 8389107741) (lf 6124958618387998687240) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1098971775352242218) (lf 8389369885) (lf 8389369885)) (lf 3326251)) (node (node (lf 1324087980348211239) (lf 7379517376979811090472) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 6051198665889813790732) (lf 118211393167559) (lf 118211393167559)) (lf 16040943787) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 8043483061248158040088) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 1157515273583230988) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465229) (lf 738671709997269012) (lf 5436465229) (lf 5436465229)) (lf 9372063017957162926262)) (node (node (lf 7600770206283894702214) (lf 8043600154838469885976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819292327) (lf 91270270484518) (lf 12819292327) (lf 12819292327)) (node (lf 1108004270019068102) (lf 7748542328248197529636) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3252619)) (node (node (lf 12550643851) (lf 7896107269240841109532) (lf 12550643851) (lf 12550643851)) (node (lf 8523341879) (lf 7453223270889304653832) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 1098987168515063878) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 1384489) (lf 9150485872852442087464) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 738667311950757900) (lf 14027399367) (lf 14027399367)) (lf 69826572574767) (lf 5829855753602429288464)))) (node (node (node (node (lf 1138823) (lf 9371648630159615164432) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 9298059828740921819182) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 8781596011980690964492) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1153054011731607728)) (node (node (lf 1400971) (lf 6641584554839210524696) (lf 1400971) (lf 1400971)) (node (lf 7583703057) (lf 909815644944941070) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846519826) (lf 9002920916466635718676) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 140204578660539)) (node (node (lf 5570207763) (lf 8043708241229526974488) (lf 5570207763) (lf 5570207763)) (node (lf 16711622825) (lf 1098989370558283850) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1107975676206350372) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 7600833264370896437278) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564857) (lf 9224263824355973709832) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 1108000964973789266) (lf 1777873) (lf 1777873)) (lf 3391829))) (node (node (node (lf 319495) (lf 7895981161854204739600) (lf 319495) (lf 319495)) (node (lf 59927477723179) (lf 9150485882748046737466) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556295) (lf 738668411462385678) (lf 61028197556295) (lf 61028197556295)) (lf 66528305913909)) (node (node (lf 95118293049483) (lf 7600833261072361553944) (lf 95118293049483) (lf 95118293049483)) (node (lf 16241868980) (lf 891801246838079508) (lf 16241868980) (lf 16241868980)) (node (lf 121510330785941) (lf 9224480003735157653524) (lf 121510330785941) (lf 121510330785941)) (lf 69827243729007)) (node (node (lf 116558702772373) (lf 7379409283991684235292) (lf 116558702772373) (lf 116558702772373)) (node (lf 2056379) (lf 6272523563778688778248) (lf 2056379) (lf 2056379)) (node (lf 16846119115) (lf 1107976775717945382) (lf 16846119115) (lf 16846119115)) (lf 3359007)) (node (node (lf 1351717) (lf 7379481348182792060968) (lf 1351717) (lf 1351717)) (node (lf 14228750536) (lf 1107960283043528712) (lf 14228750536) (lf 14228750536)) (node (lf 16040911047) (lf 9076897093423981297774) (lf 16040911047) (lf 16040911047)) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 9371864802941729341456) (lf 40134925950981) (lf 40134925950981)) (node (lf 1433647) (lf 909815644542287880) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1098956382189453326) (lf 113813078204559) (lf 113813078204559)) (lf 1684415537923153974)) (node (node (lf 43432789794827) (lf 6715425574329711493144) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 945846092506480676) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151175) (lf 8781415881189735350308) (lf 5839151175) (lf 5839151175)) (lf 2105473)) (node (node (lf 10256777044238889271302) (lf 7379472334386467536924) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 16980091067) (lf 6272559592575707807752) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 1125993373519151146) (lf 14832853149) (lf 14832853149)) (lf 3506477)) (node (node (lf 100617059377319) (lf 8043600163634562908200) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497927) (lf 7453151215494289850380) (lf 118210990497927) (lf 118210990497927)) (lf 1126030764498567338) (lf 3277179))) (node (node (node (lf 900812294652502150) (lf 6420178589958019465240) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384971431) (lf 909815644810723340) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965201) (lf 9224110708565712601108) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445950812216)) (node (node (lf 7600842271574514024582) (lf 7379535382582227583000) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287311014) (lf 909820594022334506) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401685) (lf 9002920925262728740900) (lf 5973401685) (lf 5973401685)) (lf 3326211)) (node (node (lf 14698373279) (lf 7896134290838605381660) (lf 14698373279) (lf 14698373279)) (node (lf 12819325103) (lf 8781388844198808289288) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 945866979402203210) (lf 14967038159) (lf 14967038159)) (lf 3457353)) (node (node (lf 57727112241189) (lf 9150512894450206359592) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 9224110704167666089996) (lf 14027399305) (lf 14027399305)) (lf 1648386740299874350) (lf 6862873421732043227152)))) (node (node (node (node (lf 2483101701) (lf 6862900443329807499280) (lf 2483101701) (lf 2483101701)) (node (lf 1342104577746755594) (lf 9371873826633658515502) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027432139) (lf 1071933684510982156) (lf 14027432139) (lf 14027432139)) (lf 16846332147)) (node (node (lf 15944059559947) (lf 7527028270378879615000) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686383) (lf 78073983467534) (lf 16174686383) (lf 16174686383)) (node (lf 133055269994707) (lf 945837292856688660) (lf 133055269994707) (lf 133055269994707)) (lf 9298289549712696230074)) (node (node (lf 15944596496389) (lf 9371873814539030609944) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107371) (lf 1071972170840522834) (lf 12685107371) (lf 12685107371)) (node (lf 67626072694859) (lf 9224443983734231646244) (lf 67626072694859) (lf 67626072694859)) (lf 3277077)) (node (node (lf 10551960982613844549646) (lf 7600842271570151194654) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548473) (lf 9002920909869565952008) (lf 1548473) (lf 1548473)) (node (lf 9445732885817342951584) (lf 9224471030620763357266) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 7379481334988652527632) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292645) (lf 9372062992111659581512) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556239) (lf 9224110705267177717774) (lf 61028197556239) (lf 61028197556239)) (lf 139104933028021)) (node (node (lf 112711552868493) (lf 6715398552731947221016) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950764670996) (lf 88520618999828) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443449557) (lf 7748380198661611896868) (lf 16443449557) (lf 16443449557)) (lf 115457138711701987074490430)) (node (node (lf 3691192339) (lf 8043492070646436053020) (lf 3691192339) (lf 3691192339)) (node (lf 4094124077) (lf 630578721601978376) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 9076897053841562697766) (lf 6241869901) (lf 6241869901)) (lf 3211559)) (node (node (lf 10773132750418941878276) (lf 6715425583125804515368) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1736908) (lf 1125974681821478920) (lf 1736908) (lf 1736908)) (lf 15503777959) (lf 3211639))) (node (node (node (lf 79790579942186610048679940) (lf 5829873772398985314328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 88519813726216) (lf 61026049810471) (lf 61026049810471)) (node (lf 131406606491847) (lf 9003083042754686468110) (lf 131406606491847) (lf 131406606491847)) (lf 140204444672183)) (node (node (lf 81605370723237347941498886) (lf 7896017195049270280216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1499191) (lf 141298250874916) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 7453376408669798318116) (lf 119311441748167) (lf 119311441748167)) (lf 1056881)) (node (node (lf 5972893717) (lf 7379481341585722294300) (lf 5972893717) (lf 5972893717)) (node (lf 12684992669) (lf 666607518621007880) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 909835983628353606) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 127004935774343) (lf 7822257249148155150376) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575865450695) (lf 9002677717688710758412) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 2885787659) (lf 7379409281792660979736) (lf 2885787659) (lf 2885787659)) (node (lf 131404458746023) (lf 88520082161676) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448465) (lf 765693307761541140) (lf 14027448465) (lf 14027448465)) (lf 1153058410315055288)) (node (node (lf 44531361898505) (lf 7527172385566955733016) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 1071950180607967274) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 945846088949710884) (lf 5973385241) (lf 5973385241)) (lf 3482023)) (node (node (lf 119859250970780) (lf 6641584558137745408030) (lf 119859250970780) (lf 119859250970780)) (node (lf 12819292319) (lf 747672311913824264) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 1098989367538286666) (lf 14966972575) (lf 14966972575)) (lf 3260747)) (node (node (lf 101716168335525) (lf 9372062974519473537064) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 9076563773175485513740) (lf 50033081294923) (lf 50033081294923)) (lf 140203773452495) (lf 8043465042451602014224)))) (node (node (node (node (lf 1105927) (lf 7895918111459421437968) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 8043744285419708792884) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432077) (lf 666610817155891214) (lf 14027432077) (lf 14027432077)) (lf 16577880275)) (node (node (lf 42333143965709) (lf 8043537104443686584344) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879653521) (lf 1107974028549603342) (lf 11879653521) (lf 11879653521)) (node (lf 48933972369429) (lf 1098959680724336660) (lf 48933972369429) (lf 48933972369429)) (lf 114852675792886373586534460)) (node (node (lf 46732801155093) (lf 9371909843336049639448) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393259) (lf 130852689133672) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853195) (lf 765703203097755686) (lf 14832853195) (lf 14832853195)) (lf 3277079)) (node (node (lf 1318945) (lf 7600977379558972555294) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 945830695786921992) (lf 1515697) (lf 1515697)) (node (lf 16242262246) (lf 137447141638248) (lf 16242262246) (lf 16242262246)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 7527091316375616405520) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 725156514947497992) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 891790798524825614) (lf 114912858300615) (lf 114912858300615)) (lf 1135043461982863540)) (node (node (lf 918828891648401546) (lf 7600842268271616311320) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443187381) (lf 1098966829697499156) (lf 16443187381) (lf 16443187381)) (node (lf 14832803989) (lf 9002758795676143108132) (lf 14832803989) (lf 14832803989)) (lf 140204578824383)) (node (node (lf 5838675975) (lf 6715371533333206204444) (lf 5838675975) (lf 5838675975)) (node (lf 4094074909) (lf 9076428662987640897544) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 909820590197129258) (lf 8389369941) (lf 8389369941)) (lf 3326247)) (node (node (lf 12080971941) (lf 7896017203845363302440) (lf 12080971941) (lf 12080971941)) (node (lf 12027664488512367419398) (lf 6051171644292049518604) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 66528037642281) (lf 3309943))) (node (node (node (lf 92919001325703) (lf 7379400274593406222360) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049777679) (lf 725160913262510092) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781587041621250719886) (lf 7305649324896429572116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9372063017957968363734)) (node (node (lf 113810124955783) (lf 7527091320773662916632) (lf 113810124955783) (lf 113810124955783)) (node (lf 7986405415) (lf 1157518573862993958) (lf 7986405415) (lf 7986405415)) (node (lf 135804116164807) (lf 8781541981979301953572) (lf 135804116164807) (lf 135804116164807)) (lf 2105585)) (node (node (lf 972878685320454280) (lf 7379517370382741323804) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341815) (lf 9224038644374604775432) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 108858899759174) (lf 8523604059) (lf 8523604059)) (lf 3506497)) (node (node (lf 1035927981531660455) (lf 7600959370658021179432) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575865442438) (lf 7305649320498383061004) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 68726792233005) (lf 3441023))) (node (node (node (lf 5033517067) (lf 7895918115857467949080) (lf 5033517067) (lf 5033517067)) (node (lf 8781442908838841073806) (lf 1157559254048997388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948553) (lf 7748524305053594992660) (lf 16174948553) (lf 16174948553)) (lf 69827377979451)) (node (node (lf 97316511015053) (lf 8043681219631762702360) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 108862456528966) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9224317882944665042980) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 10478020867438799912972) (lf 7600815249972386922526) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 17114325151) (lf 765686710423339016) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 9076897073632771997770) (lf 1827037) (lf 1827037)) (lf 3391821)) (node (node (lf 97318121808009) (lf 7822320301741961707564) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486237360156401674) (lf 891789699281633292) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9372026984762366017742) (lf 5829873768000938803216))))))
set_option maxRecDepth 524288 in
private def p25651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b444a2c8dd11a20d7c477493d82f2003c04180911cea0a6421183b3041639141f94939834e05b4242829906960eaa242c0bb1ce9080e0d38049008e03d407b81a5018a005400980170086080c178838f072e0e7c1d18309061a0c0c188819d0ab215fc2c085830ada15cc2bb857902b624f42428163025224e44a2835f139e273425289ca928b27644ed84a513ad24e64e089bd094a26fa242c047127a012407a81a5018a00540098017090a24fc0bc89391372250419f895702fd24fe007808f04f60a042d881e2927b1b4436a89f69273011c07a80f7034a031400a8013002e010c242893912ae05fc4a58945127a24fc4a384f106ce0b743168e9f0c5225242f186a706620a024abc015002e1c9c39486f30dea1d6c3a9838b056a27141b389b69273255c49e8011067a24e410d8e8904f5257e37a87c492af0cfc4e089c3137e14ec27887d783021e462be87270fae1e62242c1a5090a1e444a7c33f02fe1ca437a875305691e464a180cb127512164d580cb1375080e0d381591c8e13b42c085890b221424286850f0a0606741ae837106ee0dec1bf820302ca049c3c8894f090a1b4436a8a36890b255c29a848514363a045114957943a3a04512494f946a286451086d51d011e4651786d5145228ac51684a58a6a1212101c35d0406274c4f389c712820ce436a82f5070f398c0bf420382660e441ae820312ae257c4b5896912ca1b4417a820d0372253c19b8211071608cc3ad87d70e91080e1c8838d040605fc39387290e561bcc37a86f70f321e443a6820d03720b4c1c38541094a129c4ff89fd046608443558a0d0c56283a4feca0113fa280a4ffca2b145e27f636a8e2a870f27fc5148a0b042208ca101c391071a0e1c19c8347068628a45158a2f146227f42a084d3037218a41018e770d4d156e299854f0aaa220443e84858ab61212752c3ad017d0d7e1af8e808f870e7c1c780c50a0a00443378ea510dd19be10d81d104f50b7636a82b90ea21bcc3ad87c307160b74337479f83a2082a3a7c74f10f1121627784850afa12943c7c7990fae1e3a37cc6f90f3e15f2754c36f1d5221d2755c57507013aa61ae837506fa21cc4448ea78da23a02752c0cb10f63a8e23983cb07e51d3e29e85d90e9d1f1e1e580408e971b6c36e86df110e2214441853f068a18ac27a85d7094e08d43c887c70e953a86739878181720eda2efc357038208322a1c5430bbe1d3e11a84150e9e1e843c04e9f85e6193474ec38b1c3e3a6e3ac8e998fba1f6a74bc6cf0db21b6c36e8889110e22141b58e9586820bdc741c62d1d053a4e45d80cb11f13a46324864d12393a0619a82f307163a0415a4e8f919a032c48b4e8d916e032c4704e8b8022082c744c03f07e53a1e45a80cb11a93a1642e80cb10c53a0e15c838b1d031d443eb875a89a71b54253878f0de61e643e1857d09a619ba73fc50b0ced39f6192862505ce0aaa73dc47f0c2539e643682d3030b0d0c25f83ad10f215140c2872b0dee1d3411a85df0d56221a73bc32505ce18941584e75825a07045e34e7385320d440dc8a6714ca0eaa738c29906a206e41214e6b867e39aa737c1b9041939b62e5859e9cd70d7c2bdc57b056939a61a882990755399e0d581589ccb23c406588b892f725ec18688749cc71cb41c586f90ebd2aa65538aa9075539864528e4913d1397e0d381ab10d52b7e56e8adf0755397601f8010859b0b3472dc1f7037d39560968e55026539664ca8e4910dd31e62d38c789caf10441ff4e558a12391a729c2c702592ab65558aad075539460018e4f87fa374410b4e4d8b8616c42cf4e4b8b62077a724c1ab0a1a057a723c1ab02bd39162db83de9c87000c00080d907fa1c3638687cb0ee537b62da85b30082004239bcded0e6d39063ba87869c7f1e543e84e3d9c5e1d9a71dcdb50ee538e66f7848e9c6f16bc2cf4e358b9a167a719c5c71c5138c606c87391c5f1eec3874e2d8b9a103a715c4cb098e15f2714c5ad0b3d389e3b286e30ee60ff2712c5cb065a089a711c5c30b3d38862d78d028d6f1b442b286b69c3f1b4435b4e1d8da6151c1c581850eb61f5c3934e1b896612623e6c7870f761f3270cc085047a02ea70bce17178e0b2c5f54e1785920b1c5eb4e158c42167a3e4c2a9056218843128d1d058e32ba3d2c7c90f49384e6e88dd49c233814707cdd70e81383616981c08af71d443a986f30dea1d6c394838b0af60612705c73b0e3f1eb438f4df79bee0f02704c7950ed5381e2008dd10431381603d825504311d1e01a80e68de31bc43a34e038e8a380600686eb8dda1baa6e2cdc5078137fe378873e9bfb1cfc1e28dfb8de21db26fcc7cb0e1937de3b587950e7937d61f083b29be7123c6f8c3c51bdf1d946f6c7cb0f091dd63dd87749bd718942cf4de9883a0eda6f3c7950f1537963d687889bc700cc0e54de184ae08526efc02b04be0732398c7c90e611c1e3e487069bbb0ffc6edc00d0eea1eec3724dd981fa00d404080e89baf36d40e44dd580fe0ffa6e6c0811b99374e36e86db059218fa6e8c7451b9f1e543bc4dcd807a00426e5c42f1b9310046e3c3c51b8b36ec3b94dc38102370601a80109b7f02040084dbd8e8a08626ddc7cb0ec91d0e3dd87429b7307346dbc7411b6b1f2c39b4db3885e0f122e0c033039911b62da8660851b11b414685c10c19) (q (ReplayFast.packedGroup 6 0x5400980170086069c10181d705e20e3c0ce85590ada15cc2bb857902da058c0b08181112a229c44f889d11261b441b18681054e0c1417f88a3111e191c19a83b18d660c5674d838a854f229c368889d094a226c3408363112219341af86b3111e1f6c18586fd11461e5c27883ad0afa14dc44b41818b060e8c1cf838f034a03141838301061e251c38d818100220744020828304f60f442e386130bfd06060d28e871d1a0d7c732416d818a069c1c7819d0af215cc2b6857f0ab20e8c1cb81a502da2164453889f113a1b4429d84a50302226c39287270dfa1bcc3c987990afa38ac2788519114619ec33e8949114905b606281a7071e06742bc85770ae615b42c18581073e0bc40d280f1060e0c0415383b1128e05b418a43b1873e0e3c1d8800f011e23d21d8c307073e0e3c0bc8315890a19bc00842a7834a3a3c7428e871d1a0cfc1b3857a83af080c0248045008e031402182a706ee0dec18a81d7112a223406588990aee11cc0b0894b0022118c725804083af0c54153837f06f60ddc1b8839507220e341ae8203034e012402280f501ee069406280150026005c02186670aee05840b281d7120e23bc45d88dd128e23fc368868107621df42cb87a3120619243e447a38a0e140447d84a511f91df62af86d108ea11c448088f70bce14dc35a87db0dfa1df420a85d91cde22aa1d8c5550aae0ec20ebc4731296117423185c500221f1c0eb86130c01199e153819b008a080c153837b002e00540d280f506e239941bb8e8d06fe3a3c368835f1d0e0124749804307220c541ca819101e2004c0b081650cce13fc28585051d22198c3aa84111382061c05c87a3043e0fa46f48c7b190a324410884311c85270628284ff1cca2fb41f481b9092a30043d1821f18222fdc26782111185199e7478e8d01e203143338e8b137a24e423c86490ea924e63318ded0cc2187c00883cf09c51d563aa8c6d17b206e405f475582560eda333c679041619dc31c86310b6a079433483cf0932138a18ac2a706fe0dec1bb8371072a0d7410181a70092011402380f5034a00540098667112a21644538893112222343688339019605fc44c87250e4e15dc23986fd0de61d543ad838b05ea228c18a850b0d0219fc2cb889f0a9a2292333c2a706fe0dec1bb8371072a0e441c6835d0406012402280f5034a031400a80130086199c4e1893906fe0dec1bb8371072a0e441ae89c09387217c48388ef11ba1b4419c817f0e4a1c9c37e86f30eaa1d6c1c582f512060c5433d86810cfe23fc48286370a9a1a9a4e0c1a51d1a3a4c7478e651d0a1b4419c817f0e4e1bcc3ad838b05ea26f4106850b059219e24dec91301962322333c2a706fe0dec1bb83710722080c024804501ea069406280150026005c3338947127315dc49c4947928e241a49cc939137a11cc048896a937b1414239817912d225ae1f4845c92d3100c1db494b8796004249cc04312711bee23986fb07e524e62398e8b001e024422e86fb879207941054667834a3a347328e851d0e0d861798e6a854f080c0d38049008a011c07a80f7034a03c406280150026005c021819d0afe16042c185850ada15cc2bb857906c205840b1893906a60eac1538895114e227c44e88990da21294065889b111a04ac1488ea5031d0a9e1a983ab01e2031473482a105263a4c33386fb054e252c492cded0cbd1bee37d8679017e0fcc33b86370c6210742d986930c0e087c2e7859e8ccf0a4c7328e8f06a63a3446c8e910f91198e331859b0ccd1f2615887c90c361894340867f0d4e249249cc1a51272223c45388991126004436880cb06be223444881d912cb0bbc4abc621055d24e64ab89390e35255e0d2896512ae25124b2c1a51d160a4c7438e6506be3a344abc2af0c42252e00881d505dd24e633c86770c2a0aba1b0c0c5034e06742bc85730ada16142bf85590406011402380f7034a0054009836112722164453889f113a1b4429d84a50302226c39287270dfa1bcc3c987990afa38ac2788519114619ec340867d0c72224c45283490d4d24e600b8013002a03d4022820306c203c406281a7033a161473489290aee069449c82931d0a1e8c1a1817f0e561bdc3a68235002a004c00b85a71c2d24e602183ab127200540098017127b0b045e3493985a20832494c0830175236633c83f30cee18c4469c5b30cd11e8e45480cb115d1bee33c86291c2d0d8606281a7033a15e42b9856d0ab2080c022804701ee069400a8013002e010c49e871b06c2223c42c88a3113e227419f86fa8e371b4436a89288df714ec0bf84f10f211b8e37d87a286c3005c009801501e2080c06281a7033a161449c804301ee03d40238045127a15e42bb85730ada160c2c0857f032206940028003000204b40bc800f0106023c0488e7514c22f2c5e7822905320eac199835908460ecc46988f51d0a23640bf82d70e4e052c379871b0eb61b8c3a08215042e032c1b0891305ee0e2a47ac27b03a60f7c1f948d9834a3a347478e8505e60d7c1b38e1d11e9234e46c88d507ee234a49ec0c5034e06742bc85730ada16142bf8559034a24f44478859114e227c44e833f02fe1b4429d87250e4e129437e86f311361e4c3cc8e2b0a3219ec340867d112622941a789498c6a1a9a49ec0c5034e06742bb85730ada16142c185810afe03c449c893c928f) (ReplayFast.packedGroup 6 0xd8413d4667861a0c0418383a30742069407880c51252199c1b0c21b06c205da333c39f072e0e3c13d81f7048915ee0d282030af6031c1b2885710e21464442457b90de217445a88c90a83064c28cc33f0daa0e1a119c0cb019221ba0c0c17f061a0c1c096417f82c20124022804701ee069400a8013008605fc0c0889512fa2504723819509da142428789e113ce150436a87d6830305fc0b08045008e03d407b80f1018a005400980170086392443580c70192223444c81810466298c5e38a5f037e06f43768351052205dc1d3c36f075508ce0218e4910d622642398083017a08cc1c9839506de0dd40bb88910ad2152c0a4859709fe22721cec6170b3d08ce4948291010602f428c8172830339240c0812f0466023c1d68897025e04b442c84bf09820e9c1cd839d0f250e9e153888b037a0d0c2a18a670d562292153c291049108ce097850510d600444a581750f8e07642b4889109660524271889c830339240418667025d05fe0b08049008a03d40d280f1018a00540098017030205fc43b885f018e064c0ca80c9117623e433782a714c629845e38a5f04660e342bd4233852608cc1d383ab115608ec1a5827b039e2512337c85f025a0a9c1d3838d072a0df41b7837513850e9e1198e7311550a9e1498083125200440b9827786de19ba0bfc161018a0a9c1c9839502fe1bb4191817682ff05fc009801502c20a9c1d381810092011402182d906fa0dbc1ba8177090a05cc0078091179e09dc27f850b07d2198c5e68bd90862135448642778a22010c022804902c20b6400a8013072a0e4c1c880030002082c13b81d317aa251c21b83e7080237145e647a38eca0f0a1d3c083064605ca0bfc2a7072a0e4c0c0816100920114021812f0a0a0e9c00787a306de05dc2a4817f08e606162b4859682ff0a9c0218391041a06040978161054e010c0098045009205fc1d3800f01061e8c1b7817706ea023c738839507260e3407a8015002e0b4c0d2893d0ace252442b818510d924f625985490a0a06942cb83e709c624f44a4c0c911c20524486493d9cf2215a3d1c505072a0e4c16c84730f4605dc2b485490b2d1e8e282839106da1bea1d3c12f02e60dbc3d182d8854f05fc0c081610092011407880150026005c02182a7074e1a2c4948a6314be0b6449e8293075524f60bf8017054e004c00a80f10d1624a449e49478b2e0fcc2b383de8f93141426142d985b21c9a345c2990d150e9e153817f02c2011c07880c5002a004c00b80010f920e941d3829912522f1c0fa86ed179205dc189832b1796095470847c98d1624a45318a5f07561e4e1a481770ddb11cc376468b83720d443a942a782fe06040b08049008a03c40628013002e010c09787930f92251c0bb81730a92003c04780910d1615a4153468b825e0a4c062868b041923d62b385968d170a4c13d81d30502152428282d10b0a12cc29885c30b3e187434584e50bfe11fc47a49478526004c1a484c111ee0eac53c85a714fd23de53b85a714f9218e36f8e7a8f9303c40978793018a0b6439387c902ee05cc2a4856901220a9e1638a6714ca0a9a3e4c0f1025e1e4c28280c50f4602440b887c9074a0e9c1638be1096612fc2608be3054e19e42ba856f054a0cbc331820317de2fb428b8e91124d1f26163820c8b0b16142c383aa8f4711cc282879f92960fca3c9c0830ccf0eb405e43d18ad211cc20183d086c31e4c24280c906c211cc333436190c62354478836111c11e4e42b887310ea0d8443846138dbe184a333c5690ccd1df620182a68ddb15a424286678f260a9a28cc4110452005400b831306961d4c70c8aad1ca214641d5841d1565146620e8ab085b3032c0648e5882ff06040968161008a03d40d280150026005c021800302fe0b64127836f02ee05cc2888083011e024473a8bcb179e08a410a87450dda1de4333840085b30e541c9812d018a1464041809114c20b64191877d02ed14661ca8393018a05d40b983730a3211cc4a5856908ba147c3c9c9690a0a165a28cc2d90da23a3a0bfc181025a058402280f5034a031400a8013002e010c001817f049e0a4c15a8083011e02445318a611cea297c5e5827b179e08a41d581cf069608540bb87450a221bb43bc8401019221cc43a835f10e10ad6149851882ff04b406282b5010602445318e7514be0a641d5834b02ee05fc3bec569054e12162a4854b076d05fe5318a5f07560ccc0d28e8502fe3a1a15ac12d01e205d40b9848506960a6415a8a6314be0eaa3a9caa515460eaa15ac0c501e202f415a872988f2252c2b482b78806117215ac1a51d0a3a1c19f817f82fe1ca437a8753056a0adc17b8629137a1b7428586788e9b0df41b78375128d1c9e43d80c7117d199e0648ea910e10b661ae81a51d0a3a1c16c833f02fe142c39389bd0de60bdc3ad838a8af70df41b783751386251a28cc79f00210f46105827708c10d8e0a488e085b30e541c8835d034a3a14743833f02fe1c9c379875b07160bcc17b8e8d137a19dc176820a84670a4c1a1817f0e4a1c9c39586fd0de61bdc3ed875b0e9a08cc107827b0502073c2f185fd11ba241c3688e1f05b20e2a153c47312d6165a101c873018e22da0ebc3ad018506060218e4702db143428483b482c7058c06580c91329058e4ce80c7141105860248045008e03d407b81a5018a))) (q (q (ReplayFast.packedGroup 6 0x232c46483458c5614fc19bc57d0f1e129a179c473030a231425286d30daa232c46486370cf10ad60d280f1018a0cdc17984ff0a16141443f888510fa1b5415a42f38ab621cc1a2887b079621fc17988850c960e1c439887f110a192c36a847305260d4c0d483ab030a0df44408663094a0e9c43e43458ab621cc149835d0d9e1b6436d86dd0dbe22244438885110615941b382f50c92179470f87db0dfa1d641c583451cde21b21aec55b10e60a4c1a981a907560d741be836f111221d42b2864d0ab22214324866710fa13d432b857b1102153c47a457b8da214d4340857d0af61aca333c3530352155409583a7031e020c49c856702f5156636886790c7219dc314863710fa1914443833b867619fc29f85588c9b0d4c0d4829307560df444486d10ab621cc43f864d0682198c1d3887d056b129444081690569195e2b286d108f211fc43c88830a7a1794318c57d1c3e15ee74c8796874f0d4c0d485550256063c04183ad0ea90d0614986790c6219dc10581d30cd10cde0d280f1018a0b641a085810b2213fc285850510fe221443e86d5094a220419b83a70a3305a428c43a7910a21fc439864b074e15ea19bc87d06a606a41d58e69054221b4441816b02d221d439483370e9d15ee0b58380874f11cc0b4872912961d543608462868311cc1e5887f06820e9c44286d50abe21f42528881030a0e543a58ea110d9157e1a981a90aaa04ac0c780830a33252c00881d500810e9e23986dd0cf218e40c2863710fa220444386d309490d061e5887f10e60bcc442864b06820e1e36c86630bbd0d061e5887f05e6221436a847306a606a40c28881094a21f42aa812b0682063c1b5c68b01063a920c2c1a903090d0623981a90aaa165c2a08eaa85e711cc0d486dd0cf2236431c857505730edc2ab8596800b010c00b8013002a03dc07a8045009205840bf8339034a03140028193032a03241b5834109da164427f850b0a0a157c1b1855b052606a415c88e5123a246417986d50c5e0d7c16e88f306660e9a15cc2930352052447488e30daa0bdc15c862f094a0eac26988e70a7a0f4446f4363921a156c1b14341852615ec1a084730a320f2c2ad81a9070e239448e86d506be23cc1a6836f07561b64331891f0c92177a1c3c14911d20ae41c386d911da198c31ac6470bbf2b0c0c38a80870f06a41d5837d06de23b446d86470762239c0c2c54f03090ae617b86d506660d6c1c588eb0eb618b4379875105710d0614981a90ab6238417985df070e244c36a835f11e20d341d586db068224522efc37d06de245c75388f08af723541e5855f91ae05242ad88ce8a3311cc14986dd0cf20e1c1b0867707e618541be837511a50dae06381a9034a031416c88b506d613b42c085890b2213fc28585051186232446086d505ee18bc25284d3118a14f43be88bc86d711cc0638195032606941b588c90daa0bdc1e588c30292080c2af85190db6232c1a0c3411d0514660d485190b2d157e2a78555118a1294460451989e20bdc36a85690aea23144668647076222e428c8299054222a4463833d046b0e2c3ac875b0eba1bf437986f50fb61d243e28e1f046a14e6305867087630bdc36a83b0879711cc1e383f286d7031c0ca81930352069406286dd0cf20d8433b8629118619140a486ed0406231432b88cd0da2129446086350a72232a002c043002e005407b80f5008a01240b0817f06720694438836b049e0a4c754855b10e600141c38884800b05fc0d48161008a03d40d28015002e001400180010daa0bdc1af83cb10ea03641a6870f07561b9c36d871d110e05341a0862d09e20b722adc293039e082a1e5c2f70daa06a41af8875069a0eac36c86db0dbe2224443888306ce19241a085e5062b0c5435b438783521b742ef83aa86d721c40d280c505b239641b584ed09fe142c282887f110a21f436a82f70c5e129426988810a7a05a4394887886d721c474b847303520d8443f83cb06d6221436a838686d719e433b86290c8a195c376888911021b442af836b094a21f431a88870a730d0429c867d0ab31acc34e87db0fba1f522a0c47302ce1e7a1e5c47307e60f2c1e486fb03ca0a640e08208870f0e1c2ad8596870f0bdc36a85590ad215d444088890c8e0dac1c3851910ea0ec619a8681076114660d4834d06da0eaa1c3c36b05ee1b5414c82a110da220c19e85e71d390d8623981a90ade165c2aa8557076d0cfe2608130867306a40ac8e4902520ed20c0c375039e25920bfc1610092011402380f5034a0054009817f05e2060419c889512fa25041848311032626e428c89e686730bc4183830d061e234443b885f0a82240a0c0c17f073e0e3c1788161008a011c07a81a5018a00540098017008606041b0886b10b2031c0c980c9111a22641b2838706720cfc1a18893111e222c17f830b0436224413d8281029216c42fe889d03c613fc2b783c709d2003c49c436588e60e8c1cf86d10dae229c45085fd0c210d861d183a1073e0e3c17881a5018a0c24181831106c20d940c980c90af624fc37681748af726ec4f7851912850d96495894f12ed0d860d28361018e064c4d5893b0a3226d21b0c92b12ee26244bc8975067e1b541b28386830305fc1d183a1073e0e3c1788161008a03d40d280c5002a004c00b830706020c3418781810af6199c5e381f70382) (ReplayFast.packedGroup 6 0x59e0b3801082b30c3c180830707460bc40c08203046a05641ae88e511ae247427a862f05ba0cf44588277066a086c4794277873e0e5c1c7827b03ee1e041214235861e0c04183839f072e0e3c17888d511c2244c48586d509ea18bc1af82dd11e20cf411a88ae840706a4262814906ba238446788e909ea18bc26986d50a6614f41c388df0ad21df20c0c30f06020c1c1d1839f072e06a42aa850504ee080c23983cb0b2e239446b891d0aea1b54331891f06be19240c088f284070c3c180830711aa2384489890d0daa0d7c47881670406004213bc5050aaa0c3c180830707460e7c1cb81a9098a052447088cf11d211cc0c2859711ce15d433188ed0c8e0ec446d81818302061c0b38bed129600440fb804082b703141878301060e0e7c1cb838f05e2069443b887110e6221436a835f12f6056c43e84f50c5e0b7419e886d046b09dc10d827b03ee090c057801082b70c3c44280c502b6059c278801110fe080e1e782f2830315540d4818f02ce004413b8ea482b715541878885060221cc1838871018a0e8c1cf8397071e0bc40d2816700221f0c0e8886d04f60cf419882dd0c5218b4353888682530c04093823304061c9c09480c7029222ec461815989fe0f2a094c12704661c9c1808203061e0c1c1d181a510ee21c444286d506be25ec094887d02b213fc43f84a502d622020acc47306c2061443f84a5110104a611987270a0a1502093c3a3073e0e5c17881a9034a0c2418683030622049c0c08195019208d44dc89c713ce052436a89e306be140c4e9815b0252278427a862f05ba0cf40ac89a6846b0c44181830d06120e8c17881a90a1a056c09482b908e6061417b8235137e27d44f889f30daa13d43178535066d0bde0a489cf136e272c4e8853509ea18bc26942b9873e0e5c17889ef137627244f586d509ea18bc1af82dd13aa0cf40ac89a883030c44181830d06120e7c1cb82f1035225f44bb89791312143436a815b06be04a44bd898109ea18bc16e833d12e6056610d8187037e090a093c12712fa031c4d74127824e06a40d2850d02b604a40ac80c7135a052411a89b282b311cc0c289891302261411a86d5094a260a093c127018e03244d8412792ea032c4bf400582fe05840248045008e03d407b81a501e2031400a8013002e010c002812710d622540638193032a0324446889902b2060436786db0dba398445182b9068a226a15cc6df114204ac1d688970baa2aea0c0c1810572226c15a84ff113a05242528891113e05a400882d983b21f1a15cc35308e606a42aa85050256165c0c7856f010622740a4889106ea0eac1488ea482b3223c0ac86cf0db61b747308e9511450566447889508e606a40c0815911360ad4276858109fe142c44e88a30292129417b862f1122227c26983750a7e14f4452889706b6100c1d5845d08c20f242fa82670b3e188417742b5913611cc0c28235113e129444e4159912a14140ac423588e606a42b782b8830311cc36886d7114e22842fe82970c210566447889508e606a42aa85970aea15bc453889d0da20524448837502b20eac14882971116228419e818111460bdc32384f1046906062aa81a903020eb40c781bb810602fa0c0c4c10cf1056644a833306ae0d6c4458e610a860eb444b41278352069406281591c8e3924093812909da16042c785910a1e140c4be89b913c2279c4f180c7019218bc36a82f7029212944d789df09a6271c4f2853f0a7a0dd44f489dd06b6100c1d58461052217f41338169030e06ec1778beb0c362492002c17f03520584024804501ea03dc0d280c5002a005c0218339000a21dc0638193032a032445d88f9052606041a982d907560ad41be836f06ea13b448388ef11ba052447e84fd0a0223ec48186490af623fc0b4801105eb0f4c179c1d100810b6636786db0dba241448182d902560d1447d42d98dbe240436d8905072a1a2c45585d715750ad61a9829303520eac1ba88dd029223f42b783b5035215542cb84710765060614981a911a21d340c083ab0d9e1b6c36e89051d2a240a0c0c34d06b6241436981811289001602180170026005407b80f5008a01240b0817f067206a40d280f1018a00141a982b50326065406482f309da164427f850b0a0a0b64149836307560df41b783750cc60d7419d88e5123e23cc748857b12360f4417a433b86fa0dd4331871b052605241c388ed11d20f4432382f582d21d5216cc0c7034a031416c88c3119223040a486d50406129428c88c485e703240ca8193034a03c406282f305ea1b3c36d86dd06760dac1e58913122a242c1a2c4f506890dae2ad86dd0db2198c1b588e5123e3a442ef436b8dba1b640a488ed0c6a23a21aec8e30292246219dc39502560dac53142f585260d4c0d483ab06fa0dbc1ba833b0e360d741e5891711e22384489864905ea199c48584f50af6243c2a785670b2e11e423f8909122214f42be87970f321e6c37e86f30dea1f6c3bf87c51c3e14e420a435d86a606a414983ab06fa0dbc1ba833b0e360d8c239818506ba0e1c472891d123e23cc48c891b09ea3a442bd43878292238c25288e686bb0d4c0d485550256063c1a0c08302f50cee33c8639068219dc31486370796191448a891711e2242c369833a85e7065406381a5018a0b641e588c30292080c2af88c109de0bcc36786db0dba)) (q (ReplayFast.packedGroup 6 0x16a466d479d8c4a170c71b479b84aa0852243c41107ef0fdc1db849d090d1e661f183c28f2f079c0de47958b421d7c3b7873f0592169c6d04793805a10c46e383fc8f23054c00a80230f1f053c38f86ce8f17005400647898b8637aa3c1c5b107391e0618d82ae8eff16c43bec5c307391af61678e5a824f1164093450f8a1e04c2168c2d10381049e2e1812707b613fc43184e50d7a17fa3bcc5b104ce07d40f0442188420eda3b7c5c30b6237aa3b5c37703391d9600a8e008ebf1d7c3b1c5a10ec504762458e01023a053a3b1c5a91a051d7e2d0875e8ec30b2c39f475f8b8616c42d4875d8b4e167c30b8d048eb70b5c101475981ce099408547558dfe1d123a6c4fd07691cbe01080f3002619f436e80a88e331c64397874d0eaa32ea3abc22903811d5639f82c90e9d1d462e185af07391d3e2d18d328e9b1684397474b8696092237cc6f90fc51d26164873e8e5f1c6465c8d290e5e1cfe312832f055d1cbe16487268e5b0ff4323c3e10c8d1ca601883c28af715ec0d04717805a1c5a393c5a71a591c96041818702f11c8e1f5803900d51c8620983fc8e3316a42d28d288e2f10c41e2453b8ca6123c35685110d310e260d1838886bb14ec1ae468b80621a2a119c2330e4d199e048866680bf0c3402f46738daa19ca0c1c1a303051ad636886b481f7069407d469f8da61a7a006c75700191c2e3ab87228e0b1d5c38247098f2a1c82381c7950e311bfe3ca870a8ddf1e5438146e18f6a1e0a36fc7ad0e2d1b763dd87088db71f2c37f457d8f3a15f236cc7970af90e2e3af838a801b1bbc00641a18dc200320cbc1a1032d0ade2b482b689df1b6427742a78db60a9a36bc6dd1cfd13d60d684f4894f06b4253421b8696086a085c1ad021504160d68104820706b40814109835a0422083c1ad020d06760d3819c8c1f1b7c307428d8dae0a320aec1ab02b91aae36d86aa8cf31b7433c46cd8db21b3233bc6dd0ced1b2e36c86ca8d931b6436446c78db21b1a362c6d90d891aa636d86a88d4b1b6c352471d812638b2371c38b0afa1b8c3b0471b8b5235c238ac5a50e2716a46ba46f58dea33a228ac6ad00fe144428a86990d6a0c4c3ed82170fba08bc3ac838a8e230e2c3b187608e1f168c68646fd8b5e11641b5c03d07bd071e0e685c1038e007c015802519b6079c6168b6b01fa0daa19dc48d08220cea37dc5a50b4232ea37bc5a119ed1bd62d285a119d5117e266851708be001c00486f388021196720848e88bf133428b845f001637ca22fc4cd0a2e3722142c4650b06117a13fc27f07220a1207ac03301e91bae2e6809304da18b2374c02d1b911b9e3438e3f0ef11b96016843b1be51b3e374800c8d8303cc06b46b38c4e167a353ce3103991a763ca87108d1713541e2468993360324420467f8072004233ec6e5001919c620e840a8cdb19b4328466f83e2072a333c52b081d195e3d687bc8c9f1eb43e7464d806e0042325c3c50c9336ec3a0464788220eca31bc0331bee1702314c6290789184630887668c6b1eec3d4462f9bb61002316c32b044d16ee1e287670ed61eec3ca87a90e7a17b42dd81c88c570034375873c8ab700cc2ad46298ece1abc308c7bb0f5217ba306c22d042d181e26780310b7d181670483c48bcb1a1c3e6848e8bbf1e543c5848e8bab13542dfc3c50b2300343b287cb0dc115ee3e587a28acb19fc33e8e068ac31abc2f7455f8f961e9a2adcdfd0399156616f81cc830315642d085a3164a16940c08ad88ab32c742d38b210b52060456b454380fe393a2a0c2d7039914f670982168a7320e442480d3103514ce299882101a620f2299c0c90196266228cc163108913d614d810689e317b41fe8dcf0f5d13be2b586cc82bf17ac2df864e80bf017c0af42b788e20ada1c4c1970e5e1f74389872501f60e240c144ed88f2152c2cb44d38dae1832253c481020d0a9e31d85530d4d063e0d4818e8437086c15344a58536092223fc621093510562bf858308450f4e27f856f08e6165a1d4c39b0b1a0ea434486a887a3186425a849881eb03d40e543cb807a011a1e4c08500210ec620e808701790e9e1f583b287471e8439643958c2a167a1c3c3eb00dd0dae1f5806c86cb0d9440780a510690d9604f80a112a90d8e01a804686c300d413b435f830e04ba1aec1a30ac20d6e3c8818285e3023417843458dee1c5219ec7dd0e5d0cee24e83b686731f2c3db433783f206fa19ac4c1076d0cce041801085ef1bdc3d942f58f6a1dba179c3e107690bc601d801085bb024400842d98166004215cc6070b32181215ac627056109de0458010846b023c00842038c4a0cbc158418580fa0ff20c0c61b1ba505fe044817a82c3123c0adc00d0f121eb4374415982e20042094c32f02e5049e2d783de81ef08a40dd40f58e7e37ec1e1404781120042021c517091900160248045008e03d407b81a5018a00540098017008605840bf81a9000a0bc41d18127025221ac44a80c703260654064888d11320d940ac889b056a13b42c0858909fe142c44e88a302921294448889f05fe223c31784d30a7a1df444b415988e60e8c0d485550a0a165c0c285750ade227c453889d0292224418282ff1146223c32383b111260b640b34129824e069407880c5060e0c04187812902b6064c0ca80c902b2237447c890302921b5447e894505ea) (ReplayFast.packedGroup 6 0xa1e30b863b0d2d02ce3c484cd0012148c07485a10b4e0ee42e1807f041e06f40df822906a208543a08dbb1b6a1d8c38b85c107c20b6c1d980110166092414382fa8f2b380c10a47898f1216bc3c0874900111e062d385a11ac50fde1fb82a1076611ee23d86128e3310441d346e187d6082a358c5a70b42305233dc62505821e02328c23113f1148e3ca87188a2b135429144f98cae1cea216c301037d094601686b081d303a412880090e92049a128c25104a700242d385a10e923682128c7950e32094412a82530b86169c2d082fb808e30fc62784cd085a1d1417d442d9c12379c37083e1076a1274260848b021e307a17dc75b085a313c30b8033099a2a5c549867b0e7a1efc19981cb0ca619445e082fb082614546ea442d8066133433d87731b7636d419c86e1078a10b43ad84f88ec7133437046b5821e17b6012878a8bbb16846c241278b4e16846c340e98f2a1c6409380e88bb30c1c105412784aa16bc093455989a2148e16f879089270b2415644478b4e168462743f790c60a8414e81bc81d3095412780e9024f16840238c4c81d319142e187510b4e168462784590112049c30182a301d102a611880a88013002424985a907ee148c2d085a70ab2013c217843719b6188c01e8447150e30cc39e87a90962373c3da455984ae097465c803b1859148e291804f085e10dc66c803d1855148e12b825d196e00ec6154447803e156401f803d1845071e0e3877a87ef124c2d487b7088e17741fb44f187fa17642f6444789e216dc3db85a90926169c2d08447009e10941ed8ad70f51111e27885b70f6e16a42498645049e09740f081e5060216842d386230f7630b456b8ad31a0a111c1ed83df07d20f9c36b84db0b2e1a8431e444795a62b5c223852289e316843db85a9092617742788cb904ae30b42d08ad70f76169c311807f0f5236fc3da8be50ef608c40e345dd88221eec1db404f80fe013c2e885dd0bda085437887b089271d8c35a86231c9a124a335c0270cd5148e3118499092e135c29147a5888a1a523c8c10d0f211d961aa86aa8e5b1ecc05e46b5892600242d48cf90b8616c400487a48d6310c439644938b521d9435887b70c46168466d87bb092612642888dd50ce710441db44938c461dcc6dd852d092513e601985c10396094c329865109f21ad417d86728927124c26283b507c21b823ddc5a10b4e12c468247b78b4216a40048cf48e5b1cb41e047b589320ebc28884111ba91ece1ab82448ecb16a43b285a11c42340c3118e228f53188c1f483e71a0a2b4c258852309311e961ce87778b4e33ea3b2c0090b4233d23afc10d18b515f6257849887cb04343b242f587ca0bd42be45238a36148c2cb475d89620eda392c62309351b8e01180150d9d19ae0108c268bc310bc7138db289e310dc12e804e85fb0cbc39240098b521b8c00482fd07ef01fc2d08cdb085e0ff43b98dbb07ed0bf62d486e300120bf420885a70b42341466d83b3076e0f8424e84c1077a31943b4810f0f510fde66d842f0d1500262d48009007e0fdc11885a10ebd0fde26883f7001216dc37185a90b4e16843ae8d050b3a044401f85b7090601fc322875f012a17841fe8425086e0f7c1ed8c2d07d60f9c1f4808909e117863b987710eee1dec19c87a51bca1bc42458215093a093c0f282d70ca2194c33585e70bc218f23afc33317c90fde26880090dc616a42098411007e16dc2d083f7074e2f94127825d03c207946168301041a020414f8299017d1d662008e4109191b8e3af80088d371ab432945e18d361782289c5a719c113c627285730eb203ba0c6c175035206342cb44338946122a213ce41080108be34e8744823b056c245404f80fe08ba004c04f0d6216a43b182570012109c219811d0a261d0208ec25700fe085410c82310626174c278842f17be1b8c1ff85110e4a0b7c088802f18be073439e87091bce0472371c7730a2736d427bc2df005e0732219c25707ed109e00482fd899a096e2d08cda845f0ff4278877b0ba6071e37882148013095c26885a1038e1d143d98de7001200942458b6b093a08ae1f583b4838f168456a8ad109a2095c1fb807f042a08ac118822f0ba62f942788433084e0b7c088802f038e1cf439c873b0e12373c6f386350cae053c1ff848b04b6194427b851305fa1b8a34ac3e707b50fde03f84110bba174410a87410e8a157c6f383f70bd91a4e34a859d0d251ece3a08db50eb607323d6c25d04291ea66f2848a8d6316a435847a78df632e2358c5a11971096e12d86b10bd50ef621783bc8ce719cc4af87de8f43095401581cc8f3f36e410a46e180660f0a21ec43d0dc215f23c2c3b5076613f42a88596809f1c642d087a1003e18942e1879f0f3a16a42d38cdb1a0a080c39f832f05ae0b2c632810f009e38246f383c3091614ee1f0849d0769013e00f807f0e7a1efc2e081cb0a7609543c2878d185a36ec00680350786013c5b5479f899a38dc3cf47a18b421e823d1c31305ae0ac23d0c79d00fe16a42d38cdb1a0a00cc39f83330f420b2c5f28c65021e006470047a18f7e1d1439e85c30bc619ec3ce87a10b52169c68287a319b600cc56a8ad10c4a01fc101833305ae2f943298651039a072c209825304a20bec28a83fe8f4718943b9877706723794101873f065e0b5c165853b021e31923d0c4cd0f3f)))) (q (q (ReplayFast.packedGroup 6 0x266403f8af50b422bca4cccb0b0b422c224cac07310a1262603f807714dd2616535807915dd26061d0839b074a0e4c03b852b04a60d160d681a9076103ee0c1834501f525fe0f88ad292f7078c2c985870b6a16dc27449798c360ab2028c1ad0356079c0288071147d045608a811b091525de0638a5c81db0c1c17f81e281d703ac00780ec92d70c641d5496582e6257e2a7818e80df01a4037848109e9092e40f813b0fe9091e1238399049513ae01684310b7d134e17f81be88df01bc03484ff0902165a147c28f08de134a273c4eb0b02139a4aac5790339253e20e83b29293141427e83dc848315fc2c58460847f08fc12083aa928f0de42b8865d0d990a9e1aa82a6928b0234227840a92870f7c30182b90b8622ba4a0c5c508aa102a49fc4cf091524f614d81bc92771a94355857f0a9a1b3434c49398a9a1aa2492c6a90c8522961128227047608dc13583aa8fc708f41118225114a1f8a48fc56b0d1e1b2248ec50b0a0e0ed248cc5cd06ea0db4422490d8126173448381c1037a08941a4890c8bff15d41bc86c8852f17fc30482970c251d362b3859709fe1d3248ac3b7081a0ecc28285690a9211cc2cb490b8b9a23d438e83db07be13b62b384ec8fc708f43f18905121607023acc5170eb1244e047822492170d2448549118b8e088a486c5cd10be088c1b7890b85260eaa2abc557031d24262aa818e920f070418381bc840308040df4905847a1f8c18381c0919b00fc466490383f223ea480c03b0b6209e40f248fb837a0d440df48f9807e0f7a47ac093081523ce28b848e91e3198433488ef8a0219e2476c5750d9523ae06380568f1316dc3c448e982a60172379c5170de5239e1ac83aa91cb089c1a58222853b0984150829d03c2003c11148c99192053a276c4ff09d9238e21b84008f57195c3d548e188360fa42cb48df812617342db803f108a0784111836d11bb0c0446a48db86ee15cc0ce48d988021c3638680d891af0dc40ce485f8b9a217a46ac29906960eaa469c301075509b601d826c907706b40d58037107521460d381a9065605ca41dc1f900d120960d481ab1ca509b613680e48d1301ec0064055835a21440d3881f01a620ec467813b0d12033c0a9811100420e840d4839303560bbc0e781d903b620941ef804b00aa1b3c0068de50eda122c24e83c3025e2aba468c1a9035604ba467c1ad034e06ac48687f5019221fa3cbc627092d11d623a85f10f2d23362db83da919705441e288c98e161db2463c56f0b2d230e31282ae91830b2415548bd8c56072a45dc5010ced22e627e849109c922d61878678915f15c41bc865d0d9122ae30d82c505551d5611880a90eaa1eea319c63306aa167c2e186a8914f187471448a5810a088c1b782248183030405e829b021112be2578487826604bc1848e4683030604243478583021e120c6c181031913b60c084ec87a706041e946ed83021bb22cbc1810b2d0eae0c083aa914700b41e048a18a221094207489b8b8a167a44cc2310f75225e49a813b10c91cae26183b68a8708c42a140fd81fa01aa198c5cb066208921a2c3450e55224e1e086470f9922464bc89cd027a2242412c98313da0324412488f89660eda443c08f02f5221601f81e290fb3794246487380f6035a438c6af0bc921ae048852b0819218e11780d890bf024c11248458126089a338c0870ce120f61f08839886200b46e28184906b182c2178a32901f00fc1ee47e3847a06f21adc1a3068602941ad47df83f206f23eec5171c251f6e03f8e068faf00ec02341c780fe071c1fe47d580720f722b2c07f0ac91f3e041867e8f9b01fc1fe472f80ea1cba3e5c7050ed91f1e15281c08f8b0fcc1d947c383f21ef601b81e08f7701dc10a47b7860a19da3dac00f020e041414f806e8f67023400847a986ae09223cbc2970c1d1e2601f81e48f0709fc140803f0526078a3abc50509fa0f5a3a8c3e90769188e311852d09311a862c883c081df03bc0738295021517760128b8689e313443c840b38012004405982cf0b42169c0448749189d0b3e21b804f84ba013a074c6350eea1d0c03f843704ba13c410a40b381d202cc00486450b42188c1fa85a71b4212c42ee82cf076a0edc36b84790c7a1a84199842287cb008c1f247258a5a1c922fbc2290f2d0fde3ab821681d302cc2d087830012170c311859f0b5e01fc3a88789042a08641148231062606f40e082fb07ee17e42fb85a70ba61e04074843114251e2603f87410e8a36ec6e785a70f0209443d447518012188c32287508f07002432285a70b421e0c12a87890f53011c6274789801219142d385a10f06095416485a10b4e188c1078645037e070414c85dd189e1e246df82488f1307041ab834b0a5a02240bc45dd896217741da47838b86188c2cf85b11a5a1d4625883b5059217760df8641061e1b5a074cc151b7e313a059c0b301d21772243c35105220eaa16dc5af07b503a616d80b301d2002403f848703ce168409387511ab600cc0e487390e860854114852385920702243c009016606fc164812685f71a64348854d0ec90b6e05985a10b86049c3c18d2684a729cc53883aa8167094c07487890a4616842d38033099a170c004807f0166079c0e4873d0e7238246e78de70e861d8c1e2821504320f84243822904620c4c1da8dd50382144414383331829) (q (ReplayFast.packedGroup 6 0x18ac6ef4c7b85a20b341d54aad8a2e26f4556848e9873008c0a9814e8cdf00943374c1184ba086207bc0f101ed2fde03f840091fb01f447e4bcb8ae21b2a592cb250d9d28ce03d8a32950f2a1c32f4b258e3e0542590c65713792c762aa80c085a308ec16847c390761f0a589c07f00fa30e256bc2571c021cf43a28ad695eb0acc0924ad984ae2b5e10a85f703910d6632083590c7d2b563128e6c8f87240c3e181f90fbe078c0df829106ea03b41d54ad185be072a561c0ed030123a601188e895771dec6ea4a33805628ca21ec467087927be130826b13dd2ace0118b44946738045194aad9bce1efa552c37504f52a5e22789b112152a4e0148688950f19941bc88ec8807100c46684ed11f12a0601883e302a607c402e4a7f83e2072253ec4a309190c1618286788dd310c43744a1d97ce33345b68d0b143a30ba2c8c0310b221ca253ccdc507f929de118821694e71ae434c4a678e5237bc49f4a63894624fa036c3e100d929866fc80d481fb141428480fc946f14bc207406d81e201b251ac745042d28ce3a281a2946337c42454a2f899e38e43944a2d899a0f0a510c031144127564ea806c9457073c50cca1900d11e56017879494530bac3324a25899e00c41e2479584ae1e52511c6130c0528862678df1127d28761398dd88e53133c3944a1b84de079250cce6702ba14340364a138afe16242714585875616142c984e29423131447c4a0f87c210944664a0d861619e2505c26703bd28261a482b494070444500c4cf006237ca4ffc2eb03bd27f61ba82b493ef0dd40c049f589c211824f9c36d075527c61b6836f0f11231e2078969118d27be1d582e503fa078a1abc037066502fe05e8357017d27b61bd819c93d706ac0d4812c927f044449f49e985d60ab24f3c291050519b62a485510819110601782df039613e43364419810e110420c840a91430f14450848e93cb144410449e38ef60ffa4f0c32b055d277e208840c92d7056c246425180fa0942465c36d12d513ae03e84ea90c701ec43147658062232a3aac0770ea918ce319876486b715141ad418d810606324a2c087128910ce0878432928716bc4a148e187ce238248ac915081502a603b80a88dc70434371479380fa1e4a4eec47108e5134e18084d28a7b01fc29e48a78b86229a46fc8df0f110e7e26083b48413189c24d420784120e7c1034407810e101a181c30302b922e62b388b89183186c46049db80660722443c32b110d18b6047862c80bf06ac02f438780720e1a4e8c5cd13a11a3e1b9868e8537141c14d49af811626ba4d8c08d136123e62db88f890fb0dfc43e495586fe2552407c5b7101d2146047885093b3142c45a491f86e6247a422c5cd1089275e31382ae87ef186c16488c106260fda4eac30d02b9274e23b810693a3024c206435986b2154c354447388e60eca4e7c43b04be156a4e6c4d50785272e148827a93930a4c1ba81cf04f51a7e2cc8417076611cc205468f8d1e15ac36545478a8e1a7a4e3c087081927162da859e9347069c0d4817690a706b40d389a310a6031c50849c3805218ba1cac5ad0729270630f84df093526fe22a826c937b1abc329446588ca0ffa4ddc43704ba071a23fc6210562197423f49b985d6080a4a2c41d0ce210344a286ed076526de17f82ee8867133421943bd885e0ed41db83e10822389c1de48f59292165a3cdc29104990c5e18c82ae834b0c5c15741a380f61e6a053c1a3034a01dc05346398b9a23d214dc30b0c7219e2085c29b021526d625b84bd0b2d26be2e38273044d2656019800c91b310dc12f88d893030f7423983de90c7218c10c4969881a11c420749678a96108a3eac3eb0fa923f601084370c5d234e195808f058e0aa4157859d0c5a08940df829106ea08ec46948dd8656217a43ec5790d91211e164861b0c851d1e333852b04e3167424d426384e2098c1d54483855e0bfc1584407883a10221e0c36d038223740df426d8b8a103a028c03d01cd001e039858d0352069c2c3826d0906001c0948530800f101c136851100a210943a3849d0806002c00383b307c20f0443e87688e8f25a4028440780a2100c03984070e8e025442880968e8f06b40d480bd14d9101e0288403080e2514039874710a222523a3c1ad035201cc05e4051935e26542c9826d00e626044d881ad034e039c1d28747074200ec105859507e606a41d885930906161c2718097099e01441f18a3f00ee292204bcaed00ee29b2028c1ad035206ac42388fd12ce278c04b8050935f06b40d4899515e601dc4d74981835a06a44c08a9500ea26be1d88a74930326040d681a9076201d44cdc5a114ed26062d08a9892fb06b40d383a5072603ac073803b04f9225644a8a6b00f6297244ac07700ea2a2a3a3c1ad034e1d1a136c345133626042c98587074206b40d38595074a06ac03989ad00ea26bc4d8826d136a082c1f989b9136e14ac5728a531626138c0f889e3112a04f44be49b78a5626da4dcc52b15f926de52983e3162526d64c0899b068a26b403a8361135d26ce0d681ab00d126c60d681a7007a113c07349af8a562a424d5c3e100d50d161a2899a9303266c4c089aa935b0e841cd83a5072614ac12949ab933614ac57849a9935201fc03e8a8a93532bbc03d8a8e934f06b40d480bc930b26244c2499d8b522c524cdc9951333) (ReplayFast.packedGroup 6 0x39c2fd85f502ea069c0d481730d66214a109c0531d2206b40d381a915f62b8c109824f01d6039421280350786001c0ba43c3949e06a40d583c3156204bc24e8a2109662c1a1e1c033021a17b400a876d0b7e28942628b071c520d1658785a71615084e0298e9115f62b8c5778e9504261d043a28db513b6079c4128ab107860d144c443c3835a06ac1f28a4f006a01a2109c229042a08a400389a30626084a029caf7151e014c5718255135208a410a8af7151e014c57182551d222bec016839313961d046dd8db50f42276c0f383c31d36293a1e1c1ad034e06ac03883e1078605040a4886e95ef0e6c1d28af71d3f10444d382489d1f1d742d18a9c95ef014c114895b0a2214f41898adf834e06a40b949978a2205d24adc1a7035205d245fc1a70352256c06389328f3f0c4c0b940539d22161c2ca845d0726272c1d081ad034e06a41cd83a503562bbc56f8aed151610c4029881d0f3e1fca029c1a707360e940d58233049210c401981ad035206ac05e841110721e4c0c283e100a61dcc5248db500e2079c0a081ca8f3f3a7c05e8411027a1e4a0e3c5870b2a3a4422d897d074a0e4c13e8229035a069c0d4839b0356092405e841115ee1e7c0e38afb15c62c34547843b04be22fc09a8996838f071c54689bb16052bde1d2839304fa161c2ca845b15ee2bba3cfc79f16062c347478a9a8f3f161c2ca845b0f3e26ec0e38a8c8f3f069c0d58afb15c62a3c21d825f146622fc4cb813b0f3d3a461cd83a51d22092411485930b0e06b40d381a90b2a020c6e680bd031a05cc5458ea1151d3a4611485930b0e06b40d381a9073616541d28e9115c62b741248083017a3a940c64e91818a26a474a88250b26161c0d681a703520e6c2ca83a50356092404180bd031a1c8c20885111d222bbc5558a4907fe04342f6877a9d2308a47488a4f156200540868a329d2308a40d681a703520e6c1d28249010602f47488ea582e63a862088511062614f274fc39b074a092274eca9d0b462a52028c1ad034e11640284e9b83e22c2274cc0830491214e2c3858d065e14c2299c1ad034e14cc4294e97885e10dc5464e95874a0e6c1224ac583e607c45624e9394ca169453a43d58b0e16541ea85ad08c520de10b8a8a82c706b40d381628a3304440868ab482c7058c28c883701a6206228cc1ad034e146213cc587035a069c2ca803b01ca039c13c845a9d23164c2c381a70b2a063257bcaf716062a344dd8aec95ef0e840d3839b074a0e4c0d581c715ee2b7c545843704be1e4c45f813d132d071e7478a9b1512095c21781c69d1f10c44dd81c704aa2baa3cfc00300021e7a25fc4b9097e165a746c62105593a2e14c820a8f6700d43d944938c36124a744c55109853a1e0fb82bb037d239e0df81c103ea239a742c56f09c93a0e48e86769d0324e40f2837b075539360ff893d00e10dc631383711c99396672c815c91ab06fc46a81c094130bac5048e069cff15ac10449ff8b6a27fa477c2091cc213f42b784e88d4b16d417589388aa7077c0f082eb007e13a228dc6a50d56146c2a98e609177189c45d8e0705360b244778796917719dc45d8507092d250e21d85ee9273078c14981e4854300fc13381e10542250a1a7c34f06d31a9449c83690d5113be36684ef0ae2082273dc3091c8539662818509092d11b6310846d1cb214045064e798c4227a273bc37506de0e3c1c682d50c360ac273ac31b11850ae614a82b89ce7021c00847ef8fda1fac10887ee847b063c2ab8555076d05a60b48010810b021411e821e9ce308dc737c1ff037938c630d82c91c611ea614c87a89cdb16dc3e1493f927e14ec3944e6b854a0824730812b02ee05e404488da9cd30d4c0c74e2582ee12b61a9890886d312b4716419786d2065a4fbc077003206824f9c2ff13e50cc612b81c885c70bfc19889f71c490af617182bd0559399e30d82ae8c03189c3c886e305ae1b7c15682b31c550a762e385b1053a1802732c4d1099e338a47ac8f508c5398e2e68093064209ac1134e618c4e1262463c66d118d396e04985cd0445396631082eb0b6a19a24dbc2b5136e275a729c7731ca3157c2b046138c260ae2727c1731c9b0ddc1584e4b8b1213a2722c23b0582070271bc1f51c6d390e31382ac9c83188431286c69c7f0cac047821e9c7318847194e37846e06f2718c3c1055d38b630c849888ef02f423b80dd018138ae0a98015024938a630c84b1092d389e2cd8599081a126424d8551118f13f44634e238a9213f42b385969c3b38741da450f8a1e1902276c4ed08360f4c2074e1d876e13b424c46c19c5e1b0270bc2d3037d037e06f817a9c2701d45ee4e118eda1e3445049ef8b6a27ba540c01515011ba603e86e891b301f446c47c3806e1f0a474c01511d1286e2d88a1a9c0f187c4f44a37812228da20cc5c5083137ee01e87b29bef06440b94df1830e05ca6f7c0d90a220c4c6f54ded8a2205ea6f5c19102f5376601d82768fc702143f1436b889e0daa54bc03d152d374e2128a309b9300cc2458def078528de2e48a369b8f33342e68cea9b8b06fc0e081f7047d280628b842f140136e62e283949ae3185471949c58c2a27126b1c5f303c91a0e35786829a4f134469348c185d22302084c29f021134b62b886c49a4f0b7c5564d0d8c36167a1bfc37f0d99081614f820499f7))) (q (q (ReplayFast.packedGroup 6 0x25060468940828706b40d381a90356050c09b8ac9153921e60d681a7035206ac0a2813910f22b263f3809f10ad28160d681a7001a2ba43bd824f08021094075498d89a20582496c1ad034e06a44c6892d013e204a4b6c02900ee06b40d481ab01a603245748ac9026a2bcc3f54849835a06a44248a05013a25b2431c02900ee06a40d5821915d2218c3a081351bf221cc58280a1159d2c160d481ab10b6027c4564ae18b8a2b82581c99315f92bfe088899315c91c06107839b074a08a41218217104a1d144fc8e0081ab00a403b81ad035206ac38086db1c5e1d0c0d080d5042e2b2409a8af3814a1f92574ce011b792b9e52f882514c92b8e088899314e12b86048840a959f02744304ac9835a069c0d5881b026a1fc2562c02f00622b822a9c9a30b0e069c0d4858d0aa614c254ec1a70356050c09b88789537109431746c18d8219f254cc01d02c1296e0168e0093f3264c28c49e9835a06a44944993834e06a44c949ab834e06a44d549d98a560fda4ddc053125126ae0448172932714ac0488174809b06b40d381ab103201343f3472180f21c824c4c4b3092d25fe312832d056122de0d381ab132622dc09e855a92b3297c0798a8491ef2c2c02d48bf893a1e5a45dcacf104a2ad2425c0330c56276a1fbc1a703520fda41cc839158a2b9a41cc1ed12fd20d62888160905f17142d68e148a73202c41780a51095058e0d681a70352058c29c883513f202744ac4835818e032c4cf482d800e14446ea8401084a058a413c1ad035210440b180c314d5200e3b9877b1b6a1bc43d08e050f270b5c18982b48e57262470246e190762b242d28afe8c6f18dc5214651835206ac259812e8c6f004c52f45f5885e29e20e4c1ed039117ce2d18ab68aa702440b94069835a06ac4d580688787005400c8a3e8427014c10981bc8467161c0d681a70b2a11742fa80e4842708cc2d688a7034e161c2c681a902ea14c40b9859500a606b405d89670c42070416482a5042619944ec83b2846718842d68053001e07042cf82c904660bac6b1846c8467229c044805303820b24412858d0b2a06b40d489290b5a108c0de800f0b26161c119845d0e560e841d284df0dc20f721a2c019001908ce02981bd001e0e841d282330dc20f6a119c3a50726022413d805303820b24412858d0b2a06b40d48929084618840de81e70b26161c1d088f71d3a0d1426282330a62268c15286790cc90d1602981630be6014c2a98793068908ce2c6859500a606b40d489290846022424d817107660ad41f082d7046629a45378a5d14da29ac218863684670e941c9827b00a606b40d381ab1d3a00a40b1853904660f0c2f9cae315ba2ba45708431046228121e1c0530786154e5768b0104aa19421e1c0f51bc620e46da8aef156204e44fb4163835a069c0b183c30aa6029440980d3104d154e0d681a70352200c06987fe8787069c0d480a10192027c496416380aa027c45f4055835a06a441680a51011014e0b1805300aa16d474a85930b0e0e8445383c30c420bac45d8e1513d2199433081b90be6154a1e1c587034e06a42c68531078605d20b1c3a50726161c2ca8a5b08b62a741408e9500a620ec114859307e620d454c83b308222a6c4dd81629537293c5848afa906b3a54029883b0b2a296c2c3845b153a20d20b1cb0314b2058c58f4a99874a0e4c2c3859514b6116c54e82811d2a014c41d8a4915da058c57948358b2a0e94307859307e6161c22d8a8f14822a5454d8a99151a0f8c41a4a9d80a606b40d3803b0112039a52dc053007e01542da8e950c420bac0f181b913d1015602987d700a925be04481288867161c0d381a90b1a14c41fbc08902e9071e5478a4f0e5e29ba02ac05300aa00fc748411b886e09742b040559d2a209402981c70a32164c2c384e90b2a117441d81a914b600c45828055149e29045298a430862233c4b7811b146101565828031104a26a41fb8ab1150a2ad4218805487ef2c144d4815307ca1b8c3a28de5119e1e445458a9f15220b5c21983f715392c1626784d51635296e5258a8d160a2abc57e815309a2233a0e3c0531d2a26a441d822914b6292c5768afb00460f0c0e34a5b9d2a20942c980530b0e13a410489a90a2220ec748801f1d3213545888a5b153e2b04218810d002a18ba74cce95104a164c029858709d21e5c10489a90b2a1174288849d10763a6446786e91d37293c0a98ab09d3329045428e97821a1802748c3c300212c3e52087911509015602a80050b7d2c2658481638b26161c2ca83b907c611741f98162961b0054585c6db03412c1e208853c93570e840d683a50356079c10589ab01e92bde197852d1345272e4e58afb1d2e2c0a4e5c43108762c324d3c13d0b7d26660d189899b6e1e82029c3a50736092404180528c6f095431b43c387360e9474c421389220eda029ce9100a62b84018821315ba266474a82290742069c0d4839b074a0e4c4128aa9021a05cc0ba83130a22085c29e8745082238044d3801914d1014e7488053005e084c57689991d2a08a40e3c1a703522094557817302ea043418985110a7a085c2088745134e380400c8a6c80a7014c10989991d2a00cc0e3803512b60f0c52488251556043400a81a10db62a0457943c3834e06a40b983130a2208a41cd83a51d3e14f20e3c053038e06b40d381a901ca) (ReplayFast.packedGroup 6 0x2c52026c02915921c8c546404990a201240d381a912de01240d481ab1352013457b80a3151a2abc57e8029025e127424440a3935201140d681ab0e462b24051851902c22ad2051cac9135206a40d5812f093a13042448b190b5622ea026c10d1352012402281ad034e06a40d58129065e2bdc101800f0106268c16b8791009a1c8c5298ac902c10136029804515f62a345768a6d149600a434489b30ef627244164049808a06b40d480490ca2044c0268afb151a2abc014807d021a00343bd83ff0822214402980c314da104c580404d90a206ac0d68723009219442c985870742069c1cd8595074a0e4c029804d1556290c05189a3031a297c4ac882110621fdc09d822d10861f1c3a940a3809219440268ab1150a06ac0d6872314862aac02983a5072627a452f8959014605c408c827b0ca20ad40e78ab707420e6c1d283930b4a06f43a94119808a06b40d381ab105a1fbc3bd8a93026a205c40a82111025028e328805313d2297c5588adf062639745428aab07420e6c1d2839304f62aa44168dd11c0901364d48053035606b43918ac900921944086804d151e3a6c051811913d229ba08cc1ab035a1c8c52786511d36011407987f50342137c45c86db05e60162051c5930b0e06b40d381a90b2a06ac0c688670fee22cc04e8a6e809b04344d481ab035a1c8c5648049008a164c2c381a70b2a00343bd804d031a398424e8601149228fc08c8dd4809b043402281ab035a1c8c56489a9001a1dec0298049074a0e4c14681530f220134545840107fe10942088827014609ea026c04900a626a402281ab035a1c8c564800d0ef60a340d483a5072637542008411084a030c051827b07ee137c14782b711fa013454443f7835a06a40d588650fea22c446782f7813a2972147c5870b2a0e941c984df0d92184a051c0a311f222e41db428d835606b439181a91492375420880c3147e04662098a56822701244d5831307ee001c0448651008a0f2c57d8aaf04f204345628a0510a22bb2024c433022606ac0d685870b26046427187230b1a14c422081a703522b240248533022b01cc0ba4049835a06ac3fb81a711021c8c3228587074216541d2819503260324063890f118a0f1c23088ff0bc617c42fe8921124e387c3f082f7051e0a342de889f1246083432a8048822706ac0d685870b26046427187230b1a14c40d3859510a20fdc0c68053130a2b2408a811311a21274299848914e22bc452988bb01e608b44184489808a04440ad84888a67011454884e58222058208ac5870b1a14c422081ab035a164c08c84e30e4616540d3818d10a2261427283f7159206a40ba800f008a146474d800d0f1a1614305853315220454542460b90a218841d083a507260a0413d804905d608344bd4585835606b42c3859309c61c8c2c6853107ee2b242ca81a7031a21444c28045153513960d381a907ee21444d181ad074a24dc406813b12c60bac552806912ba031c58741198b0e163429881ab1236069c4d2813b144e06a44b881ad10aa268c2c985870b2a0462220c9a30b26161c0d681a7035216540d584e510aa246c4d289710276289c08cc2a510a206344f58a1f00a60464503809d14bd026656286e101310eee53b8b00828305041dd43d58c16295a1e1c83914aa29140f78a468777069c0d5889082830eec0a481411cbd0eee0d381ab113a04ec4c142b795d60b7c593424b8a2e0ffa109caed1baa2bea051c4df11f10266018802314950116428804480d30a944f54045835206b402283a500d20e6c122892880d301140d481ad076238644dd404d85be2a7a022c3a1035a0e6c1d2839303560264109804d008a1614412872300d101361098117013220940264045822e006404c80450146207a109c1170032194455b85a11571045e4cd8a7481333a4c0d481ab0032006c5518ad30b462b6c260812e80d30f0c31b404d8032004c521883b154e06ac0d68723155e164c2c383a107262ad427184cf022e026403482ef006a013454289cf157902660d681a912c202644204117835a069c0d481ab0292225c04c824a80e3127453340498b5a38cc024859e809b16b471c8e15009317141094045808a01240268825148501363ff83b5076606b40d58723107601c403581e7001e00d4026865109622adc5578aa7150a2afc15b8441103e2b042488117084a10c421d8ab104da2af208bc5870b2a045c1ea846308ba171470a42b78ca22abc26284d507762b0408b861f056e126a3ffc1ad034e06a440c8099125d045e0d681a7035224cc04c881c809b06ac0d687230b26161c271881f104a206a024c1ad0356297c51f86510e46045a022c1a703560134022804910ed045e1c983a107360e9412985930b0e138c53684cf022d028e00c801301460eb43ff481b955e133c55a47ff898a06bc0d681ab104a1e5c52188bb0e46133c55740a3835a069c0d480a30ffe026c49840a3835a069c05180991035045e0d781a7035206ac49a887f022e2b9a40fc1ad034e06a440f809912692c2637186df02412bce6ed83fa959f1fc442d892d813e22b605287ea90b706b40d481ab0fe2216c05087e48a8315041584861959e24b23f8c1a9035621840d681ab115a02743f84acf835a069c0d48acf1262027440d4acf835a069c0d480a501421ffa564c0230052290254ec4cf02c1)) (q (ReplayFast.packedGroup 6 0x6a40bb831300b20134003804501e6035409a81531556030e0618ae881ab06b40d587f1115a216a061c3b900921444051806900a6093c0b180510411016e1dc80490a22028c0298861034e06a40bb8313035606b4391804d008a161c2ca8af114a603cc4b680d500aa218c230824f04aa16bc572803f03c2079c6fa805a80d30ee40248511014606ac0d6872300b22974520809900d22a42051c09112b502660d381a90a2205dc5478517065e2a82034c1ad0356264c3288053150a054c567404d835a06ac018804c80b3069c0d4808902ea01644d5885300b2014c0d681ab0ca201a40868a5f10c204d4567406980b2144402489ab0ca201a401a83130062001c02281ad034e026421280eb049e028c5378a0514d5028e4d5831300a606b40d58861159e01240188007008a380439e8089077209e474d813b0b82281456e4099809200c40298007035a06ac04b886101322b3a04ec7f101422c1204cc045009200c400389a680ab06a442480550142027c4a8406980b2144402480890772161c0d681a70b2a039c072845b0bf608cc359805910a626aa02cc089034e06a40b9808912b614440248031128225f421289d9000e011418982dd0076038402c84cf135a2c5c5728af110f2095c5744059809200c400380450b7e044c4fc811102862bfc0348b1715e2095c45b4051878e0eca024c049000f001c0d381a902290126028804900b20264088810d15fa194455740998092014402c8045035a069c0d4867d0e862144576809907620244536817306260eea04cc04900a2016457d809d0996131c022800d0ef6026451e81ad035206ac109805308021044061846714da216c1ad809f0fd5027602880450092016436786df001a1dec04c84c5035a06a40d58afd1606194457d8aaf07fe1044428879700a612740618123125a29b204cc851035a06a404c83b113750266024805100b22bb409e8139008a0e6c1d28a6d013219f43a18249132601240288059034e2c04118821713220c4c29785528133012409e813900a20164022805315f62184006841113c501662628045035a06a40d587230146020c047809100a603e440788f9084a016409c813d012e218420883ad025e2bcc74d4097808a376c04b4059898a03e447c84250146024404780530112020c0d681a7035206ac02c885711021f9c4368171013a21d452e8a6b012e08443864059898a03e447c8425101e0f840518091011e014c04181ab035a1c8c02281a9028a02643f287eb001a06843bd86db012e016405283fb149d0266044809111f2109440783e1011e014c04181ab035a1c8c022809903ce04a451f809700ba1c143bd4129835606b439185950b1a04fa04cc59501120244212808f00a6020c0d581ad0e4616340de8099025204fe09f842310b504fe022809f013a2bcc0e34129947e29d40f98a648133014c02281a90356216404c888a81f3028c048808f00a613140078089010606ac0d68723074206a41d2839304f6082c0de83c302820bbc2d983df084a04a4048808f00a6020c02281ad034e06a409c813d102224ac04c8972814713140518139027a397407c814710a206ac0d68723034e06a4029817502e61a3c1d083a504160e4c13e81ad035224a40de813e828f39740d581ad0e4601141d081a703520e941c986fd10a2014c13d820b037a24a41e1881112ea24ac4b9800d013a1dec52e80cb012d03e626289b1028e214407c4147936206b409e81ab0e460e941c9828310a20e941d0820b035206b41d881a7073605d40b9868f027e09240de413f8b2a0e9430783a1041606b40d381a907360f0c121881112ea262c4958987027e25ca051c3cb10a2028c72e8053074a0e4c13d81ab035a1c8c1d081a9074a082c49481bd078604a642c87e91116223472f809d12ed04662d9865e814721441e584c5034e06a407c80a302e503e62ca83a5072616bc22685c511f209ec51140a38626264c0d481ad076221441e581ab0e4601140d3819f074a0e4c14080a30a5e1a3c08c886910ae1f9442e86d10ac60514063800d14822a44550819714ba1e343e980f9098e1a1419e848d0a7e1b6208cc68f074a0e4c1408313035206b41d881a7073616540d583a90492183c0948119110621b44378889027f02742f38a7a8233051408c41298b2a0e9430781ad03561fe43f587fd0fda1fec2f385d7164504661cd81a9035a0ec41d2824907260a0402281ab02320274454867d018e1d0c41b4119835206b41d8804514ba29ac0638ae8814706a40d683b1034e0e6c1d281ab0fee220443388c50492031c17b88b28133003404e877b012f10045374051809206b40d381ab003e008c0a3813f01321c8c5648a550112039c02880e508ea29641ea88828093028c04c804901462c0c08881a9035a0ec44288097008a0582051c851009202444c981a9035a0ec40d5872313622b2444a85330226046405180f302a606b40d381a907360e940d581290aa606345788ab5117604b4412822d054a090c414813b1025063602284e4823301142728a528227264c0d481ad076201141d0839b074a0e4c571816104a5028e4c989b1035606b43918ac903520ec444a853301e606a40d683b1136222540d58723159201143fb852f09ca264c2a98313035206ac0d683b1136222543918ac9008a2bc438087eb0462) (ReplayFast.packedGroup 6 0x39e42da82eb0d4a0ac41a181e487ef16cc26f849b092e0f7c4c085690a92252404b41438692050a1eac56f013d0f4e2d18d4a8787169466643039cb214241818e7a878301ec60841d9855e0764158413f801e12cc70d859d081a04fc1da435d8a56107420b841b012212cc254809706220d362b985770e8d0c460bd8175069a155a09fc3ad093212542ce813e82af0244295815705ba0c441d683cf09290c4620b841b076a12a404b84db08960f5a0b3c61b0c820e7c0988e6702660c441ae8166877f1eb421d86491145076e12b87ba83b30bfc422885f1232028a0c1c1d903b6060a1ddc5b711090eae186820a875303cc2098754874b1f2c02e43a382ea235c0bc43a1820202f20b1c20902c639821cdc1110c0d0e4e157848301450e2e312808f02ab080c0aa89e0824700dc0914281871a0e641404385886e01f44e1438386fa1b221b7c56b0a61001e003849286cb1f3403f8dda85730d1c2a342a385460ae21aec0611c9103ee1c2838301f5012623e804886b70244136434386920dbc034433d807e16dc0f08885037e06f40c1c37503050c5625480968193032411d8e371cc63a1c03442f9801e102c04c840c814b171420e80a485ef10bc12b87da85e70b7c26a814e85c7133437242b787320e34112821f0b8e0a0a147ccb9051b168c65f428b89020eca144c479084509ee294869684f316945c44263888a025a129c4db012d090e0f68017109508fe116801b1c061eea119c4b30319084e2db88f9130215a404b4211821a31ca0fec56d0ae608220fdc02f039a382c0a841f38b96171c36541c786560ac20d6c4371ca610020d5cde90ce212746e941a983f607f403441a785d60ac20cfc61d0b8629ca0ccc56f076611c404f41978c3212c40c6c18d092d06561db83b5082220f20c9cdfd13b5001e0038e30831b001c70e4183800e2b0a0c0c007097d05c600388e682c7001c4634157800e389a0aac00705c5051e0038e228287001c4f94141800e235209fc00709d904f600388f48277001c7404139800e371209ac00718f504be00387e28253001c2014123800e27ba08bc0071369045600389448227001c469410b800e08fa07cc007119503be00388a481cf001c23740e5800e098a070c00707810356003874c8193001c48640c7800e2382061c007121502de00388de814b001c48a40a3800e060204fc0070f09027600383d28133001c3764097800e165a034c0070755016e1f3841707650166003803d011a0f64711840e80ab145c23240538406189419782d70d361a62026c08d137d012605b810a808b02240cc80ee800f06a40d680070762020c05d885100a5001e00380910b1a01342ca8422800f001c088810d008a267445d4045834e06a40038173065605d42888313021a045c0268411132619445588053155614f41168aa303820b2455f8651021a17ca003c58d009a165421181a703521e7c4288993008a012401880071c021d1408b81a7035205d42888a9d000e2c5453b8af080a316d470a4049834e06a44cb8048809b214402c805100aa29740268e8f15290136546804d000e01142c985871522138c08884cf001a1dec02d80a30a2214ca02dca8b0352014c547809900b63754050809f12a501560288059008a015453680a5012e29c408884cf00d213ac537409794da29ac51d804d000e01142c381ad034e06a42ca81ab1326194422e8a6f14be10c408680971c02003428887450ef605dc3e6831315d2085c06387f3101202740ab834308d60d72052c05100aa29b45358a3b00b2013400380450b0e06b40d3819f035216540d580a513261944029845d14de297c218810d133e263c04b881d126619f414583430a6e38bc0c180d910f60e8c12c815507150296028805514da01642c98587034e165453884e3099e01a422e8a6f08622682034c05114da133c0888059009a001c0228835014501560288059009a164c2c3839b074a01544c980a309c614441248068813b001c0228135027a00343b683be80d30124003804510c2016c064809d026a269a02ac5930b0e06b40cf81a90b2a0e941c9805308ba218402a8163032a064c4e580c904f6178c06a813b00b613a432280691056200441484670a8a196432e883306ca1b5427d86f90d6d01a6322805b10c2035409d81ad033e06a40348807107e0d0c0e786590cba208c426884f05f20a2436a831480d306b40d480a505d6201202dc86101aa04f40d681a90a71014602c804d000e01140d381a90772012428881770626028c034805b0222030c0288ae90a22028c0d381a901c205da028c3b900921444051805310c201140268007022200343bd8e010e8a069c0d48177049e031c069816301aa04f402880e195de145c1978af880a3069c0d483b9009214440bb8313035606b43918007042e08b40288e9b104a2b32028c007035a06a41fe80a500a2202a061c1a703520ee4024851102ee29bc28b832f1505016e03483b9009214440d381a902ee0c4c0d581ad0e4601640268007008a016c5388a6b147e194452f8175021a054c371800f03422ba438f86db049e097412a8a7b14d216bc3c481e105ae079c475814a80b701a41dc80490a22069c0d48177062606ac0d6872300b20134003804500b619440708a431492043406140e18ca20ee402485110146014c4308069034e))))) (q (q (q (ReplayFast.packedGroup 6 0x154424a431584121e5c29283148f33189c0ec478780720f621aac3550d511e1625984948ee31074048813f0621122627e8488879f021c00883cf129d1d561f383b28e970a643a5444f8c42071a21fc44f087d1d4e20a83b68e9b108404b46f1883e0eca210c4ab08411b262c5858f0986194e1f383b48c070fbc04b44f784ae13da2b5c5a317e514061f783b289f32554280449b8c3e08ca109c5b7092e084c24d44d98b6a270426f8213092d11ee6ff86f10bfd113600c801b00262d2a1c1c5a918190d6e158834905590a5e1c18296818f11341ad865309f211342d785c50a96149c02d80c7012e0a5c1eb84d907070e0c3648603072211ea228c56b08a1194e2268ae089f3113451b44f785be13dc27c86528e8f08c4519472d80620434700436d84aa1802126c37506da0e441c6824d043d1c360fa81f700d11c1e1708a2a8ca3188400786508e0b0ed474483b28e0316a46c146f98ece1e1c49f46ed899a1c5a109c03f04251b9601486b68dc30abc15889b705fe1b661c682d48dab131445f46d18126058a35bc07d1c011a4e31282b10d2e1a4c2e189468a37146c1aa8e7482cf0b2c0b345ff9c0a1e8c3d043df915e17fc1ef464b82221bca161c2c3062d12b673082b513ae05e473584ac8c9300b421d864b078113fe218845e89c71334708430785620abc46d8e6b1c490c0632482ac83f70c041838e42835313fc2714049812601344a08455135e09cc0b78911009203aa069c1a90f7903460418df0817b01ec12a8dd7034102ee05d80bd04522c1a067c43704ba1f6a066c029019a07ec0a887650e3e034436740cd819a1db41e280d3019e18ac2e040cd9bfe265406685c086df21f40b9817b0a9e0dba336c02700662d82282c66d0a0a114e22980968d67104c118872e8d4b07c4198469b802a2d82347c01516dd1a1620e8940845f08bc4394663805e00a40118b46841b0e3c10646618ade143c230465d80ea00643674427884e29f2318c6e30dbe18c2321c63f0c86141c3db46598b6600fc32ace790ca30bac324c0ed05610736017814f1c160732109c5491292084a320c03f0b6e0f563ea83eb0a1e0f541ed450f93ba1a5211fc077047d12ee25d850e874b009c1d24585821a1612201c03108050ff600983fc8607189c18141ad80fa06b2179c02f05e501662278058808b160c022446d85d611b213bc03d04ed11de00784768b2304442c8463b822228ba0e7c38f039d0efe03d83be82cf13040b34213807e084a31bc3231c9d18c60868e2a854316c415045798056236209fc52b027d11660178ad0871301ec3d6429d8b5e1e92130c26105390b6e22c82da86ff15e41bf40fb81f60e2209ace37026915c633285710cc1184e03f862e8213091c14c872c80cb12040328108874b0f8c0f883a50f31051e29181468a0319a43308a130a4615cc28080968c1f2f4c03b8c748c1716a464646078b9a19c2300c02514fd081e20980790a2e37720c9c20d040e0c043c440e781ce01aa082c0330325039e04b8503020e041414f80e68bfb16a469445fb8b522ea22f9c5ab175917c62d28b368bcf107c0dd45d7801a2aea2eac5111b9516fe2d28d5a8b7b16cc26f83d689f712cc313818c89df12fc265c525012d11fe1f883b50a1201aa1c9ce0705d616d426542ed9c86189c1048797053613ea112c08f065618b41c9822485cb0bb41728068857f0afc1628068850f14b4311873f065e080c31d82870d260de42e1847f09dd16b6088898c8b2f0f0412e8e510e811656194806882670b4c09945938e42004c20980f30ee21c1c05442db807a0b6a228c5830b8a11422c6c32b0551068e12a81a30056383a2c3c01502a60434584458589aa008c0a983e3119227322b1c03f0b6e07822abc527080d154e0c389288933189419682ae887f14ac048886b08121674225843f0932126c1d184fd0aaa025a0edc3311b6e076a2a3c4d505be273a2a2c4cd1be514fe368863088a3114414b41ef83da07bc5bf453d83da07bc5d545398b4233a21e1c5390786351229cc5a90a6f1684665453389960ab2291c5830b1e138a28cc09d076513ee15a86650cc616b434744ed88762882272c1111401132e07682b4827f04fc16e44c7896238b21a1c6650cc20dcc5e540ed927207940768342897f126c24c848b89b61226255809685130a241da44758b522e02237c59b0c8111ae1f3809688cf0f7474283da81c715dc07189ec88af12cc1da40a5810e0292131c45704c50666407819911991176266848a88b70b2c4bc427d858e188413e82c712ad0df6156837d055d11061658e67055a0df618982d70e550d2e5c085a116fd0c6e16382af04fb0384156421b96da169c5b8420b86da0ddc0b941d3975616845d9412d830e04b2027c431009d073e1c882e70415028e05181cf06fa3a1c133806906960d0c0e040a38146086c0e981bc8437028c1be8e411d0e086c3658bcb0d8e160451485230cf1086e0e7837d04fa028c10d41cf86fa3a1c0e78e4101460abc160806904370a4c0de41cf86fa3a1c13380690582086c0e782a884373a1c13388fb00d1028e1be8e87052201a4085821b0146390415581cf11f509f618d832d00d23a1c13e44338576028a207ce091b9e0942201c10d0ba9100603e88e2848b0a4412243fd80ea00840798a6103410fee31082bd006e) (q (ReplayFast.packedGroup 6 0x13be4de87ab023511c62db803f0a660b5c10984d7098a1364313807f07da0f540cb8295053a11c444784ef0afa1a544de87b90b5618d408d8c4e8d2b2ec43c88ca28afb32843c88bae89df2eac3c88c9c87db084c26b803f0b6e189c34a829589de147425f40d38b6e00fc29982e705c2084c46d84db09ae189c1f680970a3a15f4730855502ee0c6407c80d3052a1c1a426c029156520e60c88340895f06242574833812e147424a87f78aaa0e8a37bc38b198917ce19783bc8a7b2da43e78be2877b18944194217807a1bda0f7c3bd093a28820dac5a319dd05162d08b6c80af054c02b403d850e1ffc0a28155007a169400b801d003605143fb8dc316ae1d842f9403d81be00f42d28713036a01fc42141b5805e044403f8e010c4a16a427b85a5028a06d46098dcd1abd06d63a2873300fe051411682170626230c15981b706c614f201ec111028a06d42d2803d1a76133c41c8bf51b8607bc421820305ae0fe2421c4cf022200bc3db4839805e044441c8144807b00bc08885a5028a00f46df8bf5107301e4700873d0112080c6e082d703de072a29ec1ed108614f23fbcbd30ec21fda291c52303411c0600e801716a5197e088863d899e1eda315c10d16a9177e08784f68ab710bc12b855a89ef18ac27b452997aa370c5ac4155811605521fccde30cbe1cf41fc85de8a3706446f642fd92ca05ea0a2c1450a3616941978203003a006c5e082fd183d146e2d2820305ae051400e801b0c7a0cbc101838b18ea2fd417ec2fd01a214a43b541458b920a1c2d2870101be080c16b85a50e26189442681450b52146c41c8d5e909b0e2c1e14145886201f401582550bfe156c353814503511a4e2d485ab1b4d146e03e81110f410a1e392852d050e0cbc28d8692819b044426780cc830b10dc0c2484b8c561162424c5a516ad210e3ce8b88908314442004737898a38a235cc4d505be1d92355c5a519011a4639b8458881f103c2ff41b581be169469f41b3836a06cc0d14205840a17fa0cfc6b90c3a170c0cf854d8d221534355483f8b4a301241ec5a5175d20ee2d18c0490731e746cc48378b5216ac6bc41558c4a055241ac5a9172520ce17d82ae8c0b16ac30248318b4a307a3f8c5ab0fe120b62d28c428fdf16946aa46058b4a361a2bac02b0c0914be37b8cf4813302644a740df8aea14bc51b808d065e037c0234605887618142ff45c98b4a1fba2bac0910a5e28dc2e485749057169469d45758c4a0cbc41585750d3120ae101832f0ed605ea414ce010bfd152e03d854a904f1344671482598ce168463248119022341a411cc330b4630b2410cb6d0b422daa40fc25b19b920764058cda903730b440cc5a1185d205e5f4801918d120562268b2d002a2f1a409cde71c12133445048118b42343a407c01317d920362d08cdc89ef095c27b8ae88a6f14dc66647c787c21f1a404c1671011202e2d18ce09013168c619480797be006462f480580562d122ffc73d0e8a17fa0c0c181076d20062d285a918251ffe2d287008ffb16945e947fb8b4a32523fcce091bce1f2a3fbc5ab18291fd62d58d468f971f2c22e47f38b4a2e723f8c5a5189d1fbe2d48c4a8fdb16ac2d48d668ce300bc2d641b18b4a2ff205ec02b146606c405e45058a0a19c23c3c02b017919c64a7841d0ce202644e345d58b4a1752282c087129e37a4338869f0a0917562d48d5e8a17169461f43878b4a3582155c5ab1b25087612f81ac840b373c5fb41fb807208ac1f584a906061e1c1c381fb0409079671485d5098d048e0878a98813f1e5c2ea8e6080a31884175850b006e07940f18051013e09ac091821d11560aac45a846d0b021b2a285c2eb1d1a0d0c14d83b5076e11e428583f2832700fc0c98a1a8fd713041cf83b707c2104453c45d5898a17523f4c42f146212741de47e7807636fa3f2c0550c8e18ea213c10f084d1f8e26888f28fc3008c2d647db8a2e18ba3cac62f0f4a058238bc0290b591b9e2e3859e8dc71b9c5fb466580622a722b8c4c51311158e13087168a83379437143438c420d0c15845238f2a36d40d8833082b701fc0ad804289ef0c4c2a041db845a076a22fc42f08bd0f5601c83d487bf1abc27b42618a22131410441a980561ada0c9c26f0b6200fc32083df0ac609840c9409f8b6a19942b885230352027a3e9cb210ed1195631086548f4b1094508415f83ce158c1dd824f05ae057a033c2d3073e019c19f43dd8b660fac01c83dc89c3133c3d243dd87ba143c270809e8f9b163c21147cb8a761d8a3e3c49d1b911ef608784d105be30e43ddce0b08b11ede08e853b0af51eb616386108f4b00540a983a485e7054c17947a1805633ea3cfc10d187114ce31385328d1b1a3408c46119c8603844eb44d98c3e1362301cdb3085e1842280c10f14f90fc61f886028913140424445f5876a10441f085f48d4b0094352478793aa01aa2b5c56b17e119a62d28d988cbf00cc6fe8de28c7b06d44cc454b84ba2ba228cc22d0345129e03f82188207040c25389d30f0d0c1632f83050cd1130e4fe8432896f12dc6f4427184e221aa229c4ab0a56082428c84068887110c229443f812214ac21f84088427189c10943e98afe160426143af87d20eba265c3b5075b152c23c83ad07d2132c24a446f8b360d5433b8397061624921aac59b08de0d5431e454b8a96) (ReplayFast.packedGroup 6 0x145c3ca450397ba2efc1678be881cf140c2c480e689b7085c01e8cf489af01fc0ab448b8916169c60a8019193d122e60980191935113610983d382320f3668085a71a090c0618085a10e4d0c063a78d2884c736642d18da680030f2c000420d80fe01dc60441fb8dce135a0abc1570ee235120abc5a107a500060ab81970002058e0b185a30b4e35d20b1cd770b4235e208cc5a10e1d034e6968e7f0d89032e295809102c502b60da8ce8815300fc16e409b92720eec10687828003189c245800103f61eb40c6861101a612ac2548e69079a046426d88b9001e0e8a000c0a9032e122c3138003000207ec3d6818d0c220c0c16080ad01960a1c13186530602113416f8497086e377c12f873d0e721a746e7863501ae06142b0800501362d0224bc497002a006459d43018b6e00fc180833d05ce1c32226c44d003215aa0fdc0a9091613ec1fb864103f516f615888db02ed122e3138421031a0f9c24583148a3b189c37044df8de2025a1f3c3e70de1125e5ea801316b111365e4801316990fde40a844d002e007459542638b66137c0cb861f07ee270424b800f0a3a14942548833060a0f9c2de82630d962a1c1c786788197032c3958b29002a2ef2395c01900262d0a391c723168a00745a14723802e005460e47078e0e005c00d8b288e0f2d140098bbe8df7353c2d38d508dbf2ec42d18bb88ca7194c59f801916b9194e009801517b1190e59b85a3167917de5ab85a316b515265b9801518d913be65185a3195912fe5eb834f8b462f4a17fccd10b46332a0e7c5a5176102a614382ff069e073c054434f81a602a605482ff069e124e2238c550b46312a1a7c627069d11f639e874515b10eb63838c5084a72f0c2d38bc481530a1c05441f3837e3a2c0e040a985fe094c05481cf800e0eb2054c2ff000e02a417f87ad04a6189c0c68303015a1eb4313802b039e07cc0868ca90b4232820f9c18d095201f4006877b03e60e140c2851108221d5425f41f39b52169c6d741cf8f5a189c16f81f3039e124a056c03907d60e9c391801108fa02b43da449380fa00ac35b87a10bfe13bc6a4425381a60bfc3138253069f124c1648643069e275a129c2ff015215242d787ad0c4e15f41ea81cf021a32a42d38caa839f18441598627031a127403e86270386043416f825313321cac1148313037a0ac40e789b684a731e412945498f5a189c03e802b0d6e17fc2d786270afa0f540c68611093a0acc12984ef8b421dc2129cc770c622e02065c2530195132e51985f70f0d11ae0df87a903810bfe14382ff09be034c71483ad89be16cc3cb8627075a12a454383050cf20e3c47642ff85fe0fb61f68c2d032e1bea1f6c5a50b56065c62743d7805e0f5a17fc19705fd0f5e08684f685ff0a5405481f309f6189c0e183c305be0df4395831305620bfc27741f3838607ca1e3c079177d0a761098822852b084c68c85a31a0d084e2d285a90b56366a054c0a904260fb41e3819884230cac0478113110e39144b24119853a0a5207cc2e105ce1de407c806905820aba074c0e90cf902a614380a881a7137c1e640a981a602a408c85a104210f362d782090f2e0eb42a484a904c50eb6104879707ae152429283cc8233034c3d68118851b171c11240d38152034c08687ad18e104662d2828c815302a42d785b30c4e166411286530232132c003802908d504662d785b30ca62c4c70085a30f5e04640cb8c3c823316cc2d783ad02323482329cc3b1a6234bc68f82c31a55132e06985a5198232f46118cc3058632c208ccd371a72046c69a40a98c4e02a426f83f713821e5c007801f0a22149408c8b130c5e10942de875707ce20ca054c4fb03e62c4c05480830cfe198c36786df0996194a36ec49d056618c2329c62701a631c45bb818d02a6184424e8af48153194c5898e01001a19f43a2877b0dba02a4265c5a10b46065c69940a998762fc468f80a91a5107ce31384fb065627840e384cb136e120c1ba808509dd046611289e1038e0a6c17481f30231132e313832b13c2023c26589b7095a0b044af86368ca70f5433144d389a60bba265c6270656071c12689b684a7166c11940cb87aa12cc44784af0ea2194c12984ca81531c842098899019602a23b8c5a71a8d1d760c880d08e0f168c62c46fb8b46169461946e78b46169466846d98b46346a368c5a30b4a344a258c5a71b4911ae2d18c3c879b1d5c23543ad89621d741da83cd0759111637d8444851b065c14642c38586097426289e503591a9e24e84c51d2d1a5601586a68883186c22042a18afe0a82257c589095d015e01180568ccb0444693465582221992261c4c313ad194620b83b6891712a424545fd8a561dc21fbc61f07ed14ce2da865480cf019c70b42718a5609c226cc5b50ca1124620d83b6887f173436841478922051a0abc157087d0af631082bc807b06bc01e40d381a613642998d1e8afb16bc37345338c4e0cac04789e1090613ec0cb82d506a20ada112c1c7044a0dd431644ef832e1b644db44d9807e065c11a84d78fea332a238c2d7038d034e06984458bfa32e2161c43709de1e4c2cb42a18a3a1fdc73040d38b6e00fc29982d70426135c26284d90c4e01fc2388d09185a341c2778d0301a6111414a40d38b6e00fc29982e705c20b5c10984c50c4e0f6c15080d300d22dac161879118c9))) (q (q (ReplayFast.packedGroup 6 0x331c217804f1962139408884cf144a33543b4876d0e3e37fc101832f05ae072c3cf8151029e31740c8804b01a21bc41cd404f885e139408884cf144a33543b4871f04060cbc4dc82d719a6054410c8545032201cc6f64045808a013c0388363032e1c3c035809f04121444153828e813f01fc393809f0bea065c26285e10822028426e84888143147441183130c9101ae018803706ae01fc2178197050e0d8c04f85f509560c0c05084c504120c5428883ef17ee01ac3b980f11bf2208c12e80d6814301fc2178db31b9617843b38e2f0e86208c12e864901ae0e2430180a10d022fba022c04f01a601fc31380450cda027c0f285f5056a144410484c505020984044808306260c1a15ac66d00fe10bc5fb877b054e2d8462d875f0f150a9e2178bf70ee636d417b879306890a0603f866d013e189c1dc84c5028e098418989d7090612b40bc818b05a9098603f866d013e12746d987670e86129c12b8b611d2e316a06dc2a714290116027828701a601fc01881e50bea01147038a090b6a0bac16a830b0685011602780d300fe00c404f849d0bea10bc0228b7318da00540868e9704c218ba022c0d3009e01fc018809f095212742fa8287085e0ee426a8dcb0a22082447784e9008a036c2018e970e460b0c5ba40db983a0b0c637404580760ccc02240d3877202640278071050e189c06983931c0e28242da82eb032e00ec1a182b518520c2c18982d50ae21922069c071009e0a1c6798b67004e189c1dc8cf101a61abc3eb8c29050a10ec12e85970c52285c18984c50502275c24184fb1c520b52027c0db0b761a7c1b1804e8c8f117c61b45bb81b616ec5b4802700fe10bc323872d18c5013e615804f19ed191e013807f021a0054323472d8fd60c7237cc80f16e51b1604186c48b771a7c06d4219899a1fa206dc07119ce036c10c807300f63704614421999ce0ee404c8ce9036a00dc267803102ce31842dd833317c1036e0388b670772036c03d807718522f846df803b0131036e013874f196a095c3aa8cef0a82318432f86f900261cb43a18be11852378410c8dbf04520c4c2a980db01a11d56013861b0bbe059c630474f804e197c0098be10e5a1f9c614472d804e10ec12e8005144a38f406b45418a82298a394c43b04ba18a22efc0150bbd0bfe0cb82fe8e4f00b40198c228beb12cc2fa83b68d83004c36046f180f22f72350c4cf0fd1191e1b286470d411a9603b8be08d3f01fc0f7c42f099e07ba2e0c01518dd161603b85850026380a2bdc0130af5161603b8a76898f13343db4481893a37a221fc4cd137905160a28d02852b01dc00c8294879b370c5ba43a38a56131a1a2c2570b810c661dc80988213133c084429b89aa0f7a14ace0311310a2e3968231146901c61dc83f50132151c03841df812210740c383b10516030205fc7430df101c618c80bf00e2204208cc3cd1a1102fe06f80910c4216d429982eb1cf200ec1a184f906b60a6c18582d5138a0edc6f48405062101c6048864d063202fc67a8ccb18ca2dac013811917ca253c6f483e100e10466266810980ee16ea05fc3190122193408c83c3052a107473984b7129e0bc41f083f31d461a7c2408407017e179c0848511045209140ef82d7068a161431d8c62868b2dbc1df8b44852b119c2668294863313ec150c0910a561bc42298e61041212b4150835d0632063c204856f074506ae2128a1c8133207c04c86f5088a10fc01981ab105e20441a2854782ce0f4a1a2c4cd1036013434287b30a220d1402483c2868b0fdc14a8c6517ca043c03b8160852b0fdc2d08be718ce2db403b810f0af506ae2e28295105e341c26681ab18ca34042d381671a0906ae019810f03562f9403a85ba852b0a5408c86a50b4233342208118852b20bc2d185a1006617142a38093052a0d143528c6a868b133408781ab1c222f9c03a8344852b20bc14a86a58c360a322a3c0910a8d16ee08780190f6d151e2d185a10786343c63384cd0066043c4098e11035617fc344861b00322faa21fc5c50196119a17cc2f907650266222843f0132335c6768ce90a8e331c2d08dc7044a186c0da454799d21a945b3854706c630a22a3c25719d210ec01984cf0b750f362d08d108133111421f809919b6151c66585cd079a08922a3cd030e521ecc61684cf0a8e1c9c2ba47299a061ca41e6c61b07991ca65b580330222133c3948be51bd21f1c4a7472980261d3a393c6211a0d026604c81458b42342a04cc80d0132051439385cd0eaa08920a2c1450d4b0f8c352873d1c121ca20a2c7b302891d3e03b84f681331d3c39385cd11ba18b41488283071a0dec3cd88870132181a3a7c8190e9e1d5630d81188e9f133c2ba472b8c3613da393c5a1199910fe297870f0a5e207c37880910a560824262843f08a6131c25683130232340c616864919951bc62958e61041213f404884ab06ba1bc2387cce90b46065c6774453883a114c6f445b98b72167a378c443081115ee01383e30af5010e02186e38a2e127437146e78b4a16a46ce46e39cae0eda2fdc5a50bf51b8628b86af10e21e9437146cb80f201fc597431d8eee33da0bac31d031e05d235bc0210d6d1b1603f8401086e09746f783c08cf301e401083fd0a3618ba329c31d043d187e00084678ffe14ba073c3eb007200043ea83db0ade119c2c780e68ad7) (ReplayFast.packedGroup 6 0x84357807501e619740618657016d025e6ec80970235057e047864d007e0ccc1fb8c6f186e2dd45f7810f080610dc33c414b8032005429e404f809e14ba06bc0391ce5013e141815f0236013c06b8c5d19aa3094658810f0a2e01f421b802b043a18bc66983dd01ed035e08d80d70a2e052c0be8c1d086e0874102862118d905f608d80d70296145c03f817d003206b421b821d040a109c310861b1a3106b639187cf177d05f6087811b01ae052c28b817d086e00ac309417d8236035c0a5807f02fa30d431083d682fb046c06b86650297145c62d8c23021e09740d68cc107ba0bdc1c240d798de330c08780d700320c1c3e78bee81af30dc015843701ae1c641b2404f8786057c141811b0522052c01781a7009e31846148cf100f618841eb85df00322d9c3e78be0809f069c017811102360d340278621104a00bc0be85df104105f603d881a809f30d42a48d0f00f6169c027413d827a20120a5c11b196a316c6118091069a043c03d8b6105ee00842a586cf06261c7c0a982810c42255c15882b305ae161c0a5817d1bed0a06367871f19820a0426885111bd60532148cc6f19e630dc661810f069a00ac03d834316ea177c739841d0b3a0be2141c3cb02350a0666087e116c1069e26883de82bf046c0af8047007e14cc0d38cd5184a334c0f2c07d086e134432541a7822200fc29985b700fe069c61a8d1d086e00a428b864b0f2a13143ea8548834f044401f85330b6e13440d386e1155a0c4c16b82a90f1239dc3c141a782220ccc07383f701ad057e023811b007e14cc08880a919e6318467886af185200a4663807b19e200fc2db833317c2039c0af801913ee2d9c212833901e602da054c0a90235011e08d803f008d046e08d838b056a079465981a7023633646628cd700fe095c3128c5f021e080c19782d70502309c21b87a1040a1a54403851110710a0666b807f0c4a317c120c36306ae0f5a0f2c2b502361bdc15a81a719ae046c15a89b919c6002466e41a781be046e15a8cd919ca046c0d38517056a32cc62f810f03ca309c03e8149886e15e420086f30ee636d40a48dde83cb0ad462f8cb303ca3314195810f06c62d941ab8025048218844ab81c709060ba466e820717be169c6708239858a0afc07282391c7d090615a8cb30cca338a0f2c51700fe07945b28363184e10dc10e82050c42338a0f2c0250bbe1ad430d878d0a0233820d3c11b013105461488283123239dc2c6411b856a33646728c5f021e054466b85170fae309c03e84370de6109c670861b019e331430d81c705d6209a067c4010ee6157c067811b0626069c6714151856a33940f28281056a1bac6138cd918be043c5b2866b02a2149c15a8b650dd6336462f810f078e0e645ef41e599ca33143eb81e5006e0b720f2cc2700f6097466c8c5f021e2d941ab866b0a961a2470083130e8a0e240f28ce30c42069a0f2c7b10d5e17ac2e98cdc83770b3c66e41758f920eda078c07f103610dc35b825d00421d140f281a106ca0e246fc8411045221cc07881750376140a0bac02104ba07940dd8be682bf30a45b38cc717c2008412e81e481a3023c00080d0827b00840128c22825321343ca40e380420792061c42504820ff40c880c30ad214c2061c08f02ea05ea05bc1a10abe23341f08ce902be23da04bc03f0b6e016c73980b70186112c07183110a3e04a404b813d075d0c46047831113a1100e01f85b7186e33cc5ba80211ce602dc0618bef049e10940f243c78c0e27742314399856a309c33581510a22173432e8de50c9e1234280849d19c227143288ce308c61a0c31c841119ba176c397415193a21c74208841d084a2f7c03a872f02a21b0207bcc5d002a2d8a06bc07f186e2dd4010843704ba1adc0d086c106ca1d146fc8bef08220e2407b80d686ff153c298405987d60f54115805b00b10d5e62f801516c90d3601c82dc8687335461b8c6f16ea2fbc12e8021052a344202cc59900b10c660a9810d0f1e1b54318430b99da173411243078b822dd217fc4fb0656065c28e42f78d36316a171cb67002a318215ac027051f065c1e941cb80fa0f1a068c5cd0a56199c435896908c60d342fe4027828a03441c5802681a30344233419589aa0b7c3e9868a81a3009c26780d1032a18840e5831909ca330c61b8471139d072e15a81950c4204442678031004e022c6e081cb085e13946d98b750ece1da43ba871f0656071c16b82e30f3e1d943ae8c6e8397034418c419581a20ad40888031004e06540e5842f09ca151466185110d72064444341cb8222133c6798cb505be26f43fc87be81a3009c068862105d6071a068c2b5004e37641dc84e7032a04442678027051e0a140e580d119e61444357888706fe28e2171ccf31a221c845f742b5804e17341e982a78c360892147c03109ca1a8403e8c368503023c326421799ea085c65b42618b9a024c1c68399050623920f2c0750d81072e217843b1851065668e84e519e1054612782291cb5034617180d081b71d64069c49d032903463238c28814310bc3ed409f88f608143b6856280e300dc299404f99821cac68c404b81b63982013c0270289011626781110a2e1f92013c0450096009c0388045198e0d8c612802d009e32c427284cf19aa1d6c4e7406b89ba0c52013c045004e012e17f8cc8804f01145b1802700e2)) (q (ReplayFast.packedGroup 6 0x85c0b386d08597151c02342a7807e08d2025c04b032e084a14bc61b05962782141c10d192d01d62e682a68097012c00e828280971ffc02580750b9200b41e1807b0cbd09b62e2826d0816114420b8296859f186c16742f7805a1ca2141c21302ce0bfa03ac04b07720144073807507161b9c02582830b4a0bdc6214283899a0444275871480eb012c1dc828300ea024c1ccc1670425024e08782fe80eb1b9c2e680930b9200b427180750019012e02585d480a316d471c8ad500a1012e320804b002e17ea137c39d0ede064a12fc1110fc5012e02585c882d715b40ce40c18b8a107420c840d02d60302025c04b0ba9039e13785c70c59012e3ff80e70096079603e8029022215aa025c04b018e1c52073c25f019d012e2ea803f0a661ffc37380e704be1c5406781e50095039e1cc87ff0b6e083c1ce803f1ce6039c04d86e705ae00a403d81111c021d14048813d06260f0402780d887330e641e1439d807e14ca1ccc5b71c6a186c109425f87321e7412f43998baa0e6410987610c821ffc107809b05ae26e403d85a90b4a326c6ce84f117510e662db8213073a172c1e143898a22277c397438580fe00c21b2c4130a850d0e6748cf51a120c66218831886832f8400c8c6086732dac00a8c64862310c401683108633133c3794311899a034c51842ff8b52169464d407580ea200215fc76d0f1a0afa17cc4cf0c950bde6288c4708be3132128c1a10cfa36ec3ba8250852316ac148422f805a10ec12e822f07110b3e2d8889a857f28b429d845c8543166428242918b522ed2142c01d002e2d42141c5cd010e1074303864d1ce6271c23b856902d60f1c1378844850314341f942618b4a3142079c02100ea03ca12fc77f0fd909062858c2681e703cc47b409b807e16dc04d87888473011c3478216843b2ff42d08bfe842f011c63441d98b42329a0e5c1970fd9013e00d804e835b16ac2d48c18832310bc2b0417d8b5616a46d6415f808e337a0a8c01d002e2d52029c51100a5052e0138cc4825301fc38d411b808e345a08ac077006103c603f804481d3006c00e8bcc81b316a460b40318062197a027c0771c06013a068ce650c95033e2d485a51b3d030e2d58cac815320ac662409780ee20fa027c0770c19012e2d48668808f011c14380470002178c15a804f184e025c659825f0096189c08a81c719ae0b5c03e84371bbe1a5439e81911b9e210444340978096011c00085e3056a013c6138ce518be189c068832b011e071c66b828509060b9c17584371cb21b1c67186af0c9a245c0a98b648097011c00085e3056a013c6138627198a025c659827f08f60df440187b1015200042f182b5184e09746728cd7050a10dc20085ef0a22159402540a98542011a04bc097008e00042f182b5009e309c6628ce500e2338c16182a119ad025e02380010bc60ad40278c27198a01ec6728c5f0c4e0d5c04b83d71965025e00085e3056a309c5b28cc50152025c66b40a980f6189c00085e3056a0b0c0678ce30a22381c36e8e60812f00045b28c27198a01ec29582090d4e3982027c04f06c2013c3eb80470002178c15a8b65196600941ab8c5f0c4e0cac0e389e10f320b5c1598cd719ba0c6403c8bdf012e338c05b8512812f011c32282fe809f178c15a8047000233143eb8cb3009e01fc2f182b5008e000462f86270481013e02380010131011e0278097196e136c02780a919ce33fc04b8cb718c6011c2f1811b029603a4615810d086e01f412f81a90f421ebc16b8561089e33f2054c0970bc6046c02380c30229025e02385e3023616dc56a804f0bc6046c0238c6319fe025c6738dd9185610dc03e803f029614cc086802919fa1b9400686af0f5e1dec2f481850ba233da04bc5e30151013e023838b0bc6025a023c5370bc6046c09480e901b20544023804f01e2057c0be86250bfe373c38c818482fb30d40048c2e82bf04a437a40f181e232d20a8c3eb007216cc3ea850f13ea0f6a078c03901e1036602385e3009e085c2f180e9008e04a4027811101b232c461280f7198e01f43ad87a081b3178c088804701d2198c027812902be05f40a883f70e4610dc03f82570c4a17fc102869d0a2203640c8832f068105f6094804701d2178c02786630222057c3128c2918c22d9c03d85de82bf308c65a8b6105ee2c4c65d8437001a19f42c9877b1c5e1d0c3628bda82a301fc31284f681e333040598cba81d3178c14140478252178c027811b008e05440788b6918c633246158ce719ee008400a807f021a03a20a8c03f0b6e0fac3ea8661119903c61e1803f0bc616dc4dc833301ce0fdc08886f501e22082023c5e3008d052603f86a4827b1344592851b0b5904a62f180df009d045619588dd02a2211205bc32b0c42255c0e3848305d208e204bc04f022a025c0e1811b07960f5405b812902be145c088813d00060524391413d822a0f540e1813d0252145c088817d00fa206a0bec62f086e206a0afc11b012e013c1e581c3016e1bd2094cc6f186e0c1c5ba8cf3021e06a412f873d0c02342208ac5990b360892061c32b03b2166c54b4097812e1e9a05bc32b04c2173446e8845022a1e6a04bc04f011e0cac08d803f0c9a376419983f702be025c28b81cb022204a204bc04f023600fc299832b1bb2057c04b808f0c9a0ccc1fb8c6118522d9c6788be1021e) (ReplayFast.packedGroup 6 0x357a031c1c300ce018c0a2406782be09f416381bf0386019c0a281931b86077c0da80f31a7a350c0fd8d40836b312462081b5188907ee27f8d4c83cb004c02141df875a03cc37d415f8386057a0ddc5171ba906ae6c185a31b19068e6d685a31b3d012607e804b0352068c1e58049056a33720d1c1a9041e03f40d181bb009603146808cf719d6337428b863b09ca011450183e300f206aa0ddc04b04ee06a60b381a302960c740fd81c3013201fc022881c8347344407ec1c301fa068c03381a90226070c03181c3028904562d385a11b41018e13e82c700c606fa05dc0130229019e03380ba8353044c09381a901ee1e040b181b589ae01120d4c3cb088d068e0a581a3089a0cd420d839f0982012c046825b056a36e422a826d06aa11bc33a86d680930d8402441a38296113406784670a720e7c1f085170c76096a0a5c3cb009503f6062804b0226031402580fd0296019c0ab40638326253c0318e72832707fc16381c10e960924154838d09a5052e0e180c5009603f40a5415f858e05140e081bf00720e9c1ea82d90b361d2c157414b82ae02ee7068e1701760a641d54145858e07040df81f305320c341cb812d0491046e11b8119864e01a207ec2c701e503de2d084b081e707040df822903ce068a038c5cb00e103a600086c8819f033c08c40e78522086a06dc01301e5015e00a805681af03a440340d1856a057a065c03501f902ee169833e815b12ac248409f8fae001202ac00b07f1012e40d828f00aa012c30f8cd880ab0014222804b103e015404f80470289027e04f876107a5027e02a83d3013e186c0568297008e0c2a056c02b00fa0a5c0568239007208d2056c04718d2043c021811a813f01541e9809f02ce011c6348ced199e043c023861b015a08e406b8816815b01ec0158828813f01541e9861b02ce011c1fa85cf0b3e342c2d08e2080ab015404d83d2808700343bd878d0085026e30d857c80ab16bc1e9877d07a6026c0638cc700aa0954063802b0c3633ac2208c61021e0a545f080830cfe2d9c00a88288137151c06380550b5e027c04d83d507ed026e01583d50176145c056810f001a1e343bd809a815b31745e38b4b015a319a05dccd517de2dd468880ad84aa0ea204fc3d30c36151c0638055010619fc04f80f7067216842ff8c6707ca2db204fc0c700aa020c33f802b022206a4006873d0f1a1dec04d851719aa2dd41b68d0881370cec1ff404b851e14bc02580050889012e1e9809b0096027c056810f0176133437687690cae0ad42e180530dd102ee3b08c6c815b0e2c30b8311081e334a04fc3d30136012c15a85c3072a0f4a025c09f0c36012c056810f0176032c66a40bb886213fc28b820519a502b618880ba8097186c025409f813e02b2065c44118dd02b630a807d086200b43f580ad021e317463780c18a2e081205dc07d0862036c68e40ad80fa0c6408c409f9ae20ad204dc3b9000a0262038c32d0779015603d807d198d0146310822480970a3415a40298862189c04f40278b8a032a002c0050096206a002c04b015a01541ce8071000a01440a54005815a015431082eb073a012c038802702be0ac418983fb16ca00a404d811119be09741e0854b0e8200140098df910e62f7c21b81df19ad01c605680551c720f0c02580ad00aa18844dc85e305d60e743228e790a6601c4158835b0566136400f83130646034466c8cdd19ca2d94088858517be030466b851701ce0af40c380690176099c14f89fe81cf145c0888b65158e01ec62f835707ca18c43098ae90fa2127c25084350852096429f868681a302b402a804b105e0bac31082b106460c4c299801f06b601c473c807b1372034422d82bd08da01a4356826713fe0a7c14c855301ce339c5b38ceb17c204442c240e780f610c4073836517c62fbc08884cf0a2e1792068c0d119ce2d9c6748c6107c600542c840e799ee0be468840d18232011423340ad80960a3a04dc6210cb2336202ac09b0096015461581e518521dbc61b80ad184e039c0788c24815b012c02a81e51852026c615876f186e145c3208193184a01fc0258b45007e30d43f083330e0d015623380ad0136012c02a8ce301ce334c03d81b519e210c43b780d11a3906d602580e719a6338c2e282cf012234643268d0f16e6024403d81110a8231b40ef8bed0df208c41c4865480ab02b404d804b03ca1dbc0738055006e0ccc0dd8e65022209bc188803106860d040b381b484df044466d8ce519ae145c2328717082209bc40340558ede039c732811100aa0c4437a40558222336c6628ce519ae01ec28b80550e2e10441ab826f866a202a0f2c09b00960b3c1e940ad88ce012c04d80c704de190401f80ad19e2334c5b9833317da04443598d0e815b012c04d826f0c8200fc19982a702ce06ec06380ad0f3a079416585a316e2004c5f542cb96d6004c5f241e58e2e079436c82ca854f00fc19981bb07ee031c38b8511054e0b2c2d08ceb03ca0462165cd090a2e33a2153c5b10c4a080c19785c30e7e1dfc170869705aa1a8c319409b8096026c6188047101230b20ddc07b1c25026e02582b5013600dc32082dd0376337a04dc09b054d06ee66b843700fa338c66c84d102221bcc672838b03763312153c04b056a057c0b3881c8137012c15383c3013601ec16b82cb16de345467c8d0309e2)))) (q (q (ReplayFast.packedGroup 6 0xbc10182d70c4a01fc0bf810f002a22f427b81f10446368205ac02f01fe1b2c04e834b009205fc0158625021e02d427b81d2816b012424b8019028a2cc204ec02b04060cbc15d82c10386170c0cf85f30d7e0bba040c20305760b0404080b507220bba040c5b31c2a0cbc1608625010203a40ec823d013a148406a868c805700ac06e81590592186c7388103038208ec1ac8069020e0c84460867682b30374164861b038607040ac81be810b15fc2b6818f010904be19589128227163c0ae410987d60e9c11587050aa21f3206ec02b00b2037472285cd04222374316823706f601a4219842d0b1903760158059005601040248081017203740e082c101950376015823b0082012404080b9019708f4042c32b011e05e202cc12f0b3a0212015c007005500e60128b788057055c00380cb0056010402482a100b20f5406e402b800e032c0208049005600e4024817f0212044a015c04903e606ec1e5820102f600ac0128b42840301ec03b8bbc82f7032c08981f303760f2c063817b009208040888ad6840330845ea81110e8e32920ddc1f30226032c06381c31bf606ec331820900f60802104c10f15ae0816265813e840301dc12941f38226012408485f7017703cc05d8060821300bc079810900c10796202848502eb05d41d941d9923a28320bdc04902f6122a0ddc019002a190a0b7c00d0eda1e3403087cb00c5041e2c485070d52211a06ec0871bd2016c1e782a1083a253c3e4836b1639016602080491bd202944a783e90f92162c2428555080e0ec423180dd05b900e601c805b07d60164115870508fe14247268106828f00cc2ee410385760802065c00702ae001c0208049028e040c1f380cb02de058a065c03907aa0fac11585af0e0a0fa406584fd08c20f620b7c11302de03da0c6c025026d05be024816f02ff05ec64d85a7193d05ee2d181d882df00bc09b816d82da2eb42d38ba882db168c2d08bb48207058c0a38113008201240b7803907d608ac382816d08fe13f472683cb020505be024816f09de01fc02485f7022200940bd85a303ca2f5a0bdc1e517a505be0b7810f0dbe005426583cb075905be017810f00fe04dc0b78b3d0032010a0b7c10f0946168c0ad8019166d051e030800702ae001c0a3415986b20c3c0f941478226058c07880f6826f043c03f80150d6a06ea089c00701ff010409340f588d60d4c11e40b9890a14c204ec621056205e40bb82e901120672040c3e90ea501060248627010208c404e80410656023c108848306e20814034409d8c4e0cbc311852d0e4a12b4484825e80d701dc5fc4041800e0964313818d09560104295809106ba08241d9809d081101060fe862700d600040e180b9008203fa05cc00706c602e2020c06b0c4e063425484ab0c2208c40408001038602d407a800109d2010207ac583082a1f12020c391136e00041048315123e05bc0ac817b008101ae0248627031a0c0c07a86270462184415d817f00d206342558e4d07de01ac1f840f58c4e08c430880810092063448480070566127401980f505ae0a940a382090a2204dc08982250492099c3188c8e84cf18c464f8ca7082619bc71d8dd4849309bc5cb8bb516b6104c124422597ae18c459e4137826e01dc13385a70c6208920a3c6270002051c256825f811216f209bc25f107601fc318834e81eb127431382b105da0c4c2628269022609b4137827d050207c41f1857b074a04dc07a42819d2e327a13ec26f176a0a2c5ad426f8032004c5ad426d97ae3a5c59e426982c601fc13385a70b463a5c64d42678b4e168c5d4425f8b4e2ce2124c10d0bad05ee224817a84630b0418b42258b46326a0bdc269054603aa05ac2490449020631381c301060634210861109520b0415d808104720dc4191817b0a4a0fc426f4081810202d2042c0830656391448281c7010a08141ba806883fb001c0ab417f8c4e0ba411840ff8b9e16e205cc1630052124a05ac00100820cca040c61105760b04313818d095210840408069021603fc0de85e705261d3418a81fd0ade03aa040c611072217640de83710102189c0c684a90c6e0c8c0bf80b50172130c3a6847301d505fe1b883230a4a05fa12dc07f172509660008060847301a40858e6e84630c8c15841bb82b61dec24e86730375089e01a8a18844b17640de42238b4e366210dc07f00ee2f3a079c6b101e505a621b80e282672a04605405f896a0b4c70b83d10266186425d813100be05a2089c07f0225081611b81bd0526087a0fdc38102f605cc361837e8237089c08d822283bf1a4412f4133896a04ca0dac6bf035106be08581bc835718742e583290d7606a62a68698834712e43a8406380c6169c2d08da2824f049c0d540618f02019a024c06100921d84226406180c201220c9c081083e0e820b3c07f00ee300a089c077180d018e6d585a31b390186312831a80930124447811309660ed423c84b306660d7c030806281ef03dc0d1413f98ae168c6264113809212cc1da888f08f2126c09f800102ce044a09fc13f0091044e22b888f08f2044a0b3c4151c96108a089c88f12ce1e12031c0010502115a024c0490226018a024c1670426012207ecdcd1b860fca031c193035e03f40314193873206a20afcd850b46364a0a2c07f006611f42178e091b9e224a079cc190b46304a033cd670b46) (q (ReplayFast.packedGroup 6 0xc4142804103da011c3de8c7d03be321a023c0491ada35640c68c8480832e145c68b8f00fe145c3384031807a012401881ed0082011c026c11108b237fc15f4047992203c46574041802e07b42d487bd070a35ea018c03d009200c45a980f116bd00c601e8031003a043c2d4825b008100c65cc80f1177500ae6e180310d0a16fc024803d008e16a46c88d8f053600ac64b4047974a2e9c14d8ba08063012402380310ff5011e0a8802f1aba354c5c380df00fe07b4425403180621fca015c067005500c6086802b83da169406e8d88801b0124015800d0062037c3d9800d006201342d28077009200643d983f7005e011a026c04918022cc40298bcc806301243d98033100201dc018804d009e076c0f68848809f16940248c9c809b012400c83f7009a144432a4031900201dc01980490f6600641fb810f132a148c2d480310d262ecc30d81ed010100c604685c5099e3842006c5bf0f660e0c03b8049001900ae1b1802b009200c4355806b00320fdc08781b1005e1694023c0470c361fb2023c08103da2e22018c049005600c43fe85a51942015c2cd859d0c36012410d81110066012400c83f7047e013c291804680af086c019801907ee0224088823f009e020418981c5027900c6015803100fe083403b8b3300a707b43de4047849e0c4c024801907ee00f4044836f01d21824212839a806300ac0878033009200641fb863c80570d8c02485bf02ce00363f985a51b12145464a4009801601240598019038603440068dc30d0a00bc01581110062026403f809d0012014c0248019057e319c35a8b6c806300bc00c80491cca00c46718c5f19ae2d9403f855880630064024811101ae015c15f809305be1c2c03f814f16ce054c630402b8032339c03f802a801b002c05980b506c600c400c81490092011c0068ce300a7317c2ac8b64801b006402483f7029200cc00c80d10b86044400687c1013a13340298160813b006406a8b72808f012400c83f70292011c062809d19c6317c5658ac719ae2d94672810f0d6a145c01287db0ef625ac0b0824b0942127c264843c813b006402483f70292024e01980190222131c02bccf101e23472018c019029201241b1802b803233f46318cd90a2a2da2005c0490166083c00c802b016a002c01884b71bd2253c25e8443080e03f40c981010bce062c0b2824501d500c66df87b3083a0a846f48e1502ea07942aa8477080d002e04e8077036202743d980311b72024c01780c500ee002c024801907ee188410784cf020e07b406c82570662041439e843908561bbc381870900ae1694307405782a6073416b82ad00ae053415981250242128407d410780ee17c204ec7b3006236e400c8093005e01241fb8621013a037c27b8386813b1ecc04e4093828e0124049807717a22cd45fd8c0f03da0cc439e86ef0265024e0a381090b7d00c63d980490c0a00c403b81ac806300bc00c83f70c42024c27b882f0d2500ae059802b020e36fc6e1801f022e00c403f87ef00fe0124305807f106a13843894031807a012401885a91aae320c6b5818d171500c601e80490062047e00b801d0e0201145af41178b7e04a4084c049021216a41414109809205442d481a1173e325c36d8a811b05041e08385bf06c616a4024802f007a320c6ab8b8b026e35aa083c3630ffe021c04ec04900320fdc4214081809e1e8c45e402b8092006406888a7010236fc6e1801f0056336462f8cd719ca04dc5b2402b8032012406888a7038600ac06b809d0cbd035e18380f105c500ae024801918c6339c5b4807f0055020600c804901a2229c0838cd901ae2f7c66b8cdd01be0204672410786c600cc00c81490092034445381c307ee041c088800d0f1a133c04c88f3019d041e00c814900922da4631802b805633d207fcb69002a318a074c03d0b5636c40228d7c81bf04440868c7e80d701fc03540dd8f760bca06ac01919c631b40158d06816b00641fa81c3013102ce0cb8096813b01fc04c409780321132043c019029201fc04b405b810e37a44a7805b1296155c08b4081805e081a02ec11f00b901c6295835d092900ae00a8025021a2c2c54040198032037c01540418066131a00cc02b00320cb402082c91ccd010601586250032172c040832d0352027402080710d9a24ec13d4071805600640388ad48083010456a409d86f225fa020c5cb065a189404081a90bf2126411082bb046e0102040c2c103490106020806880e301c432d897e807300cc01c4067821a326200cc02b0e9200ac00c873e8083170c0da401980560aec04082c1003208e405a80ff0406020c1bc867f0be6170c6e1815702c601240bf807f005e043c03080630622086409f401982ae027407f808105760b0401580490166058c015820305ae0104024810902fe043c03f806301aa087400c816f003e019a06ac10f00fe00cc266816f0ab6098c2d38019183502ce19782030c4a0ba403481ff1cde12941138a19001e0bf446d89550ed617cc2c085990609019e0598066816b0c9431282e90d7623c42cc82fa810301240bf816d010203fc0b18015021e00ac10182d7004a189405a815700fe13dc10285ed117a37343c681f100c2298c6d040b58056080c16b82bb0b8617cc35f810b037a079c26b88bc8103058c01580410092070c04080ff016a02740ab80490056) (ReplayFast.packedGroup 6 0x48c5a7406586c6006441e8b7280c713340198e091bce1d8c1e2845d091e13cc234855d0a6a0bd200dc01b05e20fd403185a50131018e00c80268037006c3d9804d16fd006e1fa80c5001a0bc400d4023813e0cf40cc81e707c2008a02fc09f058e0cda02bc3bb03ce1e2412780e3141e036a029c15500a500ee2358e54800b1f9c19e819900ca068c72e803f059a1f0c002809d0076075c243403b825602c41db4005838202bc72a400181020004313800505ce0b8404980f9046207543d68057054a06bc01d40578c22024a002c0010c4e2404721835b000a0aec02f8901000a16c43868a0b00d1000600080a3050e015a02dc22f00da0efa02bc08100ae065c05680a700b6018c07b849305ee0b0c262807102c502b63eb808181660202053c197010f0454131405f8646017a02bc39305d6381c02b8086812f1c340d7405b80b6065c0ab408984ca09d4034406b8b5616940248c9e80b702cc00740598092003a012c0250391013603a8097001d0046007801905fe085a007c0c10186004411a805900b6013411d800f071e00ea007c0c300b6013411d80c1046a38dc0078069014e167402fc2e70561016e06180c11d0e030402d80c3047638dc08c405b8182030c71b81c1120e0d2408c404f82860382026c235001e030c06081bd03a2087a008c0c301820b3406080c3026a09ac02d81c1011e013402780bd011216740088163097619dc1ac40118182030c02d81bf011e04d41358089002207542ce8599064e013472e87d7017a01ac02f80d480d7023c06180c1026a09ac044859d0fae08cc056405b809e030c05e82d302c5013e03580c10fae030406180cf00b602f40478e5d009e383435e8e17026a01341358327011216642ce83590976004433b81d501ab13e40fd404f8182030c047864d1cba033c02d80bd015a04d416681bf04d60c9c026836f002239540ea81890702066c24980d50b1e013c098849d00c2035e2188a21024d03562118180815b03042da80c3011e397471b80bd05a204d416682e504d60c9c056808903f6167427c40cf858e030a064c0f3002605b202dc235018200dc05e805a8187027c060c301000e111205ec0bd0192027a05ec07506010226044811a80470434011402b80a600aa05ac15101fd02b61c681aa814f03bc04f4089811e0222041c38f010500c604f80308147065c030409d8372078c0c181e08127065c226404d9c6e172c026408d8aee15cc47c40898476194a033c2df09aa26f2011c023161a23a201dc00f00760bf4033819d0afe063a043c03b0009020e1c68377027502060cb830080ff0d441a482b680d701ac024844500d61f9c002407180e209c2027c04f1c8d01de12e816880df171c139862c80d7020c0c382c7037e04b40e0830d02160c8c10582a880cf05e40b58172805f019c73c8067000a124c30d8e871d0600bc31f8e7d02e1015e16082c90c4211b402b82b080cf0014164849280bb3a1c173893d00d1016e44784b3095e0a22023ce8703f200dc19b87df058e011a02bc0a306e61c344ff4053803200f4025404f86120c340df404d81de0c7c2ca4047943201bc08984f4805700640674009805600642d7804700120f0a023c59b051900ae01585b1088900c669185a5196500be1ac81c0805716c4013c0070601006e6928c3b0f662dda006c009001a009c00d87cf07960444024802b017a1694024803d0fe22d246288c1f00b60634621402b803206cc391401b804e0034004802b00920f2c2d283d5074e166c2d78411006201dc00d822d005e0d34023402f807a31440178ca2808f011c05e847b021e1dec64e81851915011e6268c430fba3782018c03103662f02018cbd3005e2f02015c031005616942d48c1303da00940ed8d988063169400c804907ee0f2c5ab802f169100ae2d285a9003201241fb8ba903da00ac40085190b9100ae0f68025018e012416d86fd07c21314043880105fe08b40878e0113ee047439986db00ba06da013c027001100a600c8466804f006430f400d801200640a5400b80960f345f74009801a002400580270032012c01885a5009204340888c94804f006402581cb015a189c12a80490032012c01e820f038611ec2ff837d0f621bfc0d985a90b56009c229827f048e39a4014822d0a32029c4cc894d03d607a416b835b06d227ec15c83470fb200ac369871080570d9c4a183a30d2500a63138c1718321cdc2ba400d801200340158028805f043c05e40298052012400c804b0d56012400c804b003a037c05e402b8032072c025402980320902006c009001a00a403d80190096169403f8c4280530064025802b005200c42d28049007a00bc0878c93081e186c061402f807a362a015c019009600ac0188049005e188430d8605021e16ac65584ff191d00c60d980bc805f06cc2d280490bfe296c0178031191610c406040318092103c644402f821e103c6b7402b80920064025883100660064025801d0b4a311c08789950ef6310c371815a80530064025803d04c1003600c804b001a00a40cb8836801b00641f6400b8032172402540098166002c004803d001a00bc01580310d0a011c2d48d691aca069c6b54047808e07b402686e6808f1a146e18095007a012441e804716be0a6c2944047821e0afc6ff82df068a01062d48bb28063370c017803d0092))) (q (q (ReplayFast.packedGroup 5 0xac00e801b0792007c012804300fa1722012c00f00321c54025401b8002003c024804d00a6070c047805d003602e403f80ca8037003c0e1808f0656017403f808505f9005e0278003001e09dc04d80190426012a005c01b009d000e02780030016186c03a828d002e006e0008029001d005e00780190096005c416800f0032012c00b8031001e0064025801b0b521394629401b801e0064025805304c1005e00780490022007401881c705ae0334007400b809e000c005800f0032012c02688368017013c0018031001e006414e804b0066006c00e807d021a0942001c031009e003c00c8003009a002c00b85c7056a20dc000800f0032005c2e382b500a61a4c0be84e50c09005e000800f00920134029801906560144097862d135e08a412782b5002200942d5801703da1cd439c873b0e6218d432b81b70566163416b8039008a0aac6ca81911b2d01160f6810f0486133c02a4039800236046be8d73087e35fa00dc06b001d002e00780310032186c14682b503da005c30d800f065627840e3848305660b1416b80e51bc638fc39a82290e6206da001c00306c2013a001c04f001e0124018801b0016000c027804d003600c402280010072044431540398002003c0198053003238e415a85a9173e2ce45db80391765011600780190089002e005804e808b20d45b3400b801e006405b80e68007013c007805306c2002c0248001001e000c00c80b5009a047c5b3400b8002013c007836100c20254001805300320fd402c80b5023e0114005405980b2013a030c01900920fda02ec08f001e00640e1858d13c209342ce812f13ce18b2027c1fd078500fe19e81f703ea00fc2db89f1009e03b40a04047807e16dc0468083033900e603c80a0806300e402e8030806b00d4023405d800e0182020ca1901561f7a01ece8702720b0404b4039801a00e400c80a88073003c02480190baa012c03780d0803700e400d80c28073006c3eb8026806b027c081803503f2017c4818a19011201740ee401b8002003401c801b06c62df200dc0390036000401e805300320d845b48041174200242e385ab1a1a2e8a020c001174e2e1c5d2842f032900f6000808b1b822e4201cc01b00ca00e401e808b003201246e08b53170a29445268b67021e01045ca80670b4a018a033c05317361efc033404180322d9c00485c70b5634345cb403d8036019401c803d00a6022c00c832b135e0ad4036845f1b820102036cdc1039d00f600d80650072022c6e0801904f22d9201cc00d003200e46e1847516c500e60068019007200f41b18b628073003400c836316f200e45b18b8316f6012426685170d96) (ReplayFast.packedGroup 3 0x2ea008c001024e04443eb84930022021c00480050062034c06b40058fae124c005809f000a015c07940118002000c09381110fae124c03d809f00ee07bc07980310b6e0012005c7d70016027c0088e6d067a07d40fb82e7007a005c034804701ea19ec000809f1cba00fc04881770172159c2b488f88023004c04f805f0021004e0018031013e004c017800700f600b400cc0010cbe049a009c013002f002c04f82cd058e0b9c01e803a8027005c04f816d00260054173803d097d005e003809e80233a1c01b81f9006a0104326400f80b6000a005c20f0007000c027800b002e09dc00780490022043c02680190096)) (q (ReplayFast.packedGroup 2 0x1cc004849303ba08a4127800f042a02fc0af4005800600143eb849302da05fc03d8021002a004400c80308023000c002817f0fae124c03d802302d9001600087d7092605b409381110022058c00980310b6e0012009c001000605b40098087004201ec093801909da120406440138002000c09380a5018e) (ReplayFast.packedGroup 1 0x2000c00680c28003000c000800d004d000604f800700060004005809f0fae0014320864d0f8600dc0fc87df0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25651 : (runProg 6 (evenMask 217) (s25651,get4 s25651 0) p25651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h75 h77 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4753,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z5467,Z1029,Z1029⟩,⟨(R (R Z1897 u33 33) u53 53),Z7007,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2835⟩,⟨⟨(R u65 Z221 65),Z4932,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1198,Z6096,Z1198,Z1198⟩,⟨(R u112 Z2074 112),(R Z7259 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3121⟩,⟨⟨Z383,Z5017,Z383,Z383⟩,⟨(R u96 Z1444 96),(R Z6582 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),(R (R Z7552 u116 116) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3353⟩,⟨⟨(R Z693 u13 13),Z5201,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1624,(R Z6824 u118 118),Z1624,Z1624⟩,⟨(R u112 Z2473 112),Z7816,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4779,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1090 u81 81),Z5665,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1968 98),Z7049,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z263,Z4948,Z263,Z263⟩,⟨(R u96 Z1245 96),Z6166,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2143,(R Z7281 u116 116),Z2143,Z2143⟩,Z3190⟩,⟨⟨Z480,Z5047,Z480,Z480⟩,⟨(R u89 Z1503 89),(R Z6664 u116 116),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u77 Z2331 77),Z7575,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3428⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5286,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z6865,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z7837 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3763⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4843,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1138,Z5958,Z1138,Z1138⟩,⟨Z2006,(R Z7140 u118 118),Z2006,Z2006⟩,(R Z2996 u114 114)⟩,⟨⟨(R Z298 u66 66),Z4972,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u89 Z1338 89),Z6226,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u98 Z2182 98),Z7499,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3255⟩,⟨⟨(R u11 Z522 11),Z5078,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1532 32),Z6730,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R Z7662 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3519⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5347,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6895 u116 116),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2647,Z3857⟩⟩,⟨⟨⟨Z176,Z4912,Z176,Z176⟩,⟨Z1175,Z6035,Z1175,Z1175⟩,⟨Z2027,Z7207,Z2027,Z2027⟩,Z3047⟩,⟨⟨Z345,Z4994,Z345,Z345⟩,⟨(R u89 Z1388 89),Z6414,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2232,Z7536,Z2232,Z2232⟩,Z3319⟩,⟨⟨(R u77 Z646 77),Z5132,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1574 32),Z6793,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R Z7783 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3619⟩,⟨⟨(R Z985 u81 81),Z5375,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1818,Z6951,Z1818,Z1818⟩,(R Z2758 u53 53),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1039 u116 116),Z5543,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1919 u97 97),Z7014,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2839⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z4936,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1212 32),Z6118,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2105 u33 33),Z7265,(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3141⟩,⟨⟨Z404,Z5021,Z404,Z404⟩,⟨(R u96 Z1451 96),(R Z6606 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R Z7556 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3375⟩,⟨⟨(R u77 Z704 77),Z5205,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u32 Z1633 32),(R Z6850 u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),(R Z7821 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3703⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4801,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z1095,Z5710,Z1095,Z1095⟩,⟨Z1981,Z7087,Z1981,Z1981⟩,Z2946⟩,⟨⟨Z270,Z4952,Z270,Z270⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6184,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u98 Z2164 98),(R Z7285 u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3208 u118 118)⟩,⟨⟨Z498,Z5055,Z498,Z498⟩,⟨Z1507,Z6713,Z1507,Z1507⟩,⟨(R u77 Z2337 77),(R (R Z7618 u116 116) u118 118),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3454⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5319,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),(R (R Z6869 u116 116) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7844 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3821⟩⟩,⟨⟨⟨Z154,Z4868,Z154,Z154⟩,⟨(R Z1145 u118 118),Z5982,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2013,(R Z7153 u118 118),Z2013,Z2013⟩,Z3006⟩,⟨⟨Z309,Z4976,Z309,Z309⟩,⟨(R u89 Z1342 89),Z6366,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2201,Z7505,Z2201,Z2201⟩,Z3260⟩,⟨⟨(R u11 Z531 11),Z5086,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1546 96),(R Z6742 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z7678 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3528⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5355,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1797,Z6904,Z1797,Z1797⟩,(R u113 Z2724 113),Z3866⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4920,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1184,Z6050,Z1184,Z1184⟩,⟨(R u48 Z2035 48),Z7211,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3051⟩,⟨⟨Z349,Z4999,Z349,Z349⟩,⟨(R u89 Z1399 89),(R Z6430 u118 118),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2240 u75 75),(R Z7540 u116 116),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3323⟩,⟨⟨(R u77 Z653 77),Z5154,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1580 32),Z6799,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),(R Z7789 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3647⟩,⟨⟨Z990,Z5380,Z990,Z990⟩,⟨(R u98 Z1846 98),Z6955,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R Z2808 u51 51) u53 53),Z4735⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4768,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1044,Z5561,Z1044,Z1044⟩,⟨Z1924,Z7020,Z1924,Z1924⟩,(R Z2891 u116 116)⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z4940,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1229 96),Z6142,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z7270,Z2110,Z2110⟩,Z3153⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z5032,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u96 Z1458 96),Z6622,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R Z7560 u118 118),Z2295,Z2295⟩,Z3388⟩,⟨⟨Z724,Z5217,Z724,Z724⟩,⟨(R u96 Z1645 96),Z6856,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),(R Z7826 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3710⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4808,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨Z1105,Z5715,Z1105,Z1105⟩,⟨Z1990,Z7091,Z1990,Z1990⟩,Z2976⟩,⟨⟨Z282,Z4960,Z282,Z282⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6202,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u98 Z2170 98),Z7489,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3229⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5064,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u77 Z1512 77),Z6722,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2342,(R Z7622 u116 116),Z2342,Z2342⟩,Z3488⟩,⟨⟨(R u50 Z896 50),Z5332,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6873 u116 116),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2614 113),Z7850,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3825⟩⟩,⟨⟨⟨Z158,Z4877,Z158,Z158⟩,⟨Z1149,Z5999,Z1149,Z1149⟩,⟨Z2017,(R Z7162 u116 116),Z2017,Z2017⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z316,Z4981,Z316,Z316⟩,⟨Z1350,(R Z6377 u116 116),Z1350,Z1350⟩,⟨(R u11 Z2205 11),Z7509,(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u11 Z538 11),Z5094,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u96 Z1556 96),Z6755,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),Z7686,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3564⟩,⟨⟨Z968,Z5360,Z968,Z968⟩,⟨Z1801,Z6910,Z1801,Z1801⟩,(R u50 Z2746 50),Z3871⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4924,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1188,Z6074,Z1188,Z1188⟩,⟨(R u112 Z2058 112),(R Z7221 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3077⟩,⟨⟨Z353,Z5004,Z353,Z353⟩,⟨Z1413,Z6466,Z1413,Z1413⟩,⟨(R u48 Z2248 48),Z7544,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3328⟩,⟨⟨(R u77 Z664 77),Z5178,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1601 96),Z6803,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),(R Z7798 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3661⟩,⟨⟨Z999,Z5397,Z999,Z999⟩,⟨(R u98 Z1859 98),(R Z6965 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2823,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5610,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1954,(R Z7028 u118 118),Z1954,Z1954⟩,(R u113 Z2927 113)⟩,⟨⟨Z258,Z4944,Z258,Z258⟩,⟨(R u96 Z1238 96),(R Z6150 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7274,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3157⟩,⟨⟨Z471,Z5036,Z471,Z471⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6642,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R Z2318 u13 13),Z7564,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3418⟩,⟨⟨(R u77 Z765 77),Z5230,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1649 96),Z6861,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2511 113),(R (R Z7833 u116 116) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1124,Z5827,Z1124,Z1124⟩,⟨Z1994,Z7095,Z1994,Z1994⟩,Z2988⟩,⟨⟨Z293,Z4968,Z293,Z293⟩,⟨Z1333,(R Z6214 u118 118),Z1333,Z1333⟩,⟨(R u98 Z2177 98),(R Z7495 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3248⟩,⟨⟨(R u11 Z516 11),Z5073,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u32 Z1522 32),(R Z6726 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z7631,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3501⟩,⟨⟨Z920,Z5342,Z920,Z920⟩,⟨Z1765,Z6882,Z1765,Z1765⟩,(R Z2626 u116 116),Z3853⟩⟩,⟨⟨⟨Z163,Z4905,Z163,Z163⟩,⟨Z1162,Z6014,Z1162,Z1162⟩,⟨Z2022,Z7171,Z2022,Z2022⟩,Z3035⟩,⟨⟨Z326,Z4986,Z326,Z326⟩,⟨(R u11 Z1370 11),(R Z6384 u118 118),(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2223,Z7532,Z2223,Z2223⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z612 u75 75),Z5106,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1560 96),Z6760,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,Z7774,Z2401,Z2401⟩,Z3614⟩,⟨⟨Z979,Z5367,Z979,Z979⟩,⟨(R Z1813 u97 97),Z6915,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2750,Z3879⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4928,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1193,(R Z6084 u118 118),Z1193,Z1193⟩,⟨(R u112 Z2067 112),Z7235,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3104 u116 116)⟩,⟨⟨Z366,Z5013,Z366,Z366⟩,⟨(R u32 Z1430 32),Z6490,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z7548,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3337⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5196,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1605 96),Z6820,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),(R Z7809 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3668⟩,⟨⟨Z1018,Z5422,Z1018,Z1018⟩,⟨Z1886,Z7001,Z1886,Z1886⟩,Z2831,Z4747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1036,Z5470,Z1036,Z1036⟩,⟨Z1899,Z7009,Z1899,Z1899⟩,Z2836⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z4933,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1199,Z6098,Z1199,Z1199⟩,⟨Z2083,(R Z7260 u118 118),Z2083,Z2083⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z400,Z5018,Z400,Z400⟩,⟨(R u96 Z1445 96),Z6586,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),(R Z7553 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3357⟩,⟨⟨(R Z695 u13 13),Z5202,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1627 32),Z6828,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),(R (R Z7818 u116 116) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3684⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4790,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R Z1091 u81 81),Z5666,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1974 u118 118),Z7082,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2936 113)⟩,⟨⟨Z265,Z4949,Z265,Z265⟩,⟨(R u96 Z1247 96),Z6178,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,(R Z7282 u116 116),Z2146,Z2146⟩,Z3194⟩,⟨⟨Z481,Z5048,Z481,Z481⟩,⟨(R u89 (R u77 Z1504 77) 89),(R Z6674 u118 118),(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨Z2333,(R Z7599 u116 116),Z2333,Z2333⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5287,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z6866,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7840 u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4844,Z141,Z141⟩,⟨Z1142,Z5962,Z1142,Z1142⟩,⟨Z2007,(R Z7146 u116 116),Z2007,Z2007⟩,(R Z2997 u114 114)⟩,⟨⟨(R Z299 u66 66),Z4973,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1339 89),Z6228,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2185,Z7500,Z2185,Z2185⟩,Z3256⟩,⟨⟨(R u11 Z524 11),Z5080,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u32 Z1533 32),Z6731,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R Z7668 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3521⟩,⟨⟨Z936,Z5349,Z936,Z936⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6896 u118 118),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2718 113),Z3859⟩⟩,⟨⟨⟨Z177,Z4913,Z177,Z177⟩,⟨Z1177,Z6036,Z1177,Z1177⟩,⟨Z2028,Z7208,Z2028,Z2028⟩,Z3048⟩,⟨⟨Z346,Z4995,Z346,Z346⟩,⟨(R u89 Z1390 89),Z6418,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2237 u75 75),Z7537,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3320⟩,⟨⟨(R u77 Z647 77),Z5133,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1576 32),Z6794,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R Z7784 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3620⟩,⟨⟨(R Z986 u81 81),Z5376,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1828,Z6952,Z1828,Z1828⟩,Z2787,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1040 u116 116),Z5544,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1920 u97 97),(R Z7016 u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2841⟩,⟨⟨(R u65 Z232 65),Z4937,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1215 32),Z6122,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7266 u116 116),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3143⟩,⟨⟨Z405,Z5029,Z405,Z405⟩,⟨(R u96 Z1452 96),(R Z6610 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R Z7557 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3378⟩,⟨⟨(R u77 Z705 77),Z5207,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1642 32),(R Z6851 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),(R Z7822 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4804,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,Z5711,Z1099,Z1099⟩,⟨Z1983,Z7088,Z1983,Z1983⟩,Z2958⟩,⟨⟨Z276,Z4956,Z276,Z276⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6186,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u98 Z2167 98),Z7290,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R Z3210 u118 118)⟩,⟨⟨Z504,Z5057,Z504,Z504⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6714,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u77 Z2339 77),(R Z7619 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3455⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5327,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),(R Z6870 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7846 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3822⟩⟩,⟨⟨⟨Z155,Z4870,Z155,Z155⟩,⟨(R Z1146 u118 118),Z5994,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2014,(R (R Z7158 u116 116) u118 118),Z2014,Z2014⟩,Z3009⟩,⟨⟨Z310,Z4977,Z310,Z310⟩,⟨(R u89 Z1343 89),Z6367,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u11 Z2202 11),(R Z7506 u116 116),(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3261⟩,⟨⟨(R u11 Z533 11),Z5087,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R u96 Z1547 96),Z6750,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R Z7679 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3530⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5356,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1798,Z6905,Z1798,Z1798⟩,(R u113 Z2725 113),Z3868⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4921,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1185,Z6054,Z1185,Z1185⟩,⟨(R u48 Z2041 48),Z7212,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3052⟩,⟨⟨Z350,Z5000,Z350,Z350⟩,⟨(R u89 Z1401 89),Z6434,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2241 u75 75),(R Z7541 u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3325⟩,⟨⟨(R u77 Z654 77),Z5156,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1581 32),(R Z6800 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),(R Z7790 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3649⟩,⟨⟨Z991,Z5390,Z991,Z991⟩,⟨(R u98 Z1848 98),Z6956,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z2809 u51 51) u53 53),Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5562,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1934,(R (R Z7022 u116 116) u118 118),Z1934,Z1934⟩,(R (R Z2892 u116 116) u118 118)⟩,⟨⟨(R u65 Z239 65),Z4941,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1232 96),(R Z6145 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2130 u97 97),Z7271,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3154⟩,⟨⟨Z459,Z5033,Z459,Z459⟩,⟨Z1466,(R Z6630 u116 116),Z1466,Z1466⟩,⟨Z2300,Z7561,Z2300,Z2300⟩,Z3392⟩,⟨⟨(R u11 Z741 11),Z5223,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1646 96),(R Z6858 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),Z7827,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1116,Z5764,Z1116,Z1116⟩,⟨Z1991,Z7092,Z1991,Z1991⟩,Z2979⟩,⟨⟨Z283,Z4961,Z283,Z283⟩,⟨Z1307,Z6204,Z1307,Z1307⟩,⟨(R u98 Z2171 98),Z7492,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3234⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5065,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1519,Z6723,Z1519,Z1519⟩,⟨Z2348,(R Z7624 u118 118),Z2348,Z2348⟩,Z3495⟩,⟨⟨(R u50 Z899 50),Z5334,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6874 u118 118),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2615 113),Z3829⟩⟩,⟨⟨⟨Z159,Z4878,Z159,Z159⟩,⟨Z1159,Z6002,Z1159,Z1159⟩,⟨Z2018,(R Z7163 u118 118),Z2018,Z2018⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z320,Z4982,Z320,Z320⟩,⟨Z1353,(R Z6378 u116 116),Z1353,Z1353⟩,⟨(R u11 Z2208 11),Z7510,(R u11 Z2208 11),(R u11 Z2208 11)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u11 Z567 11),Z5096,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u96 Z1557 96),Z6756,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z7769,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3566⟩,⟨⟨Z969,Z5363,Z969,Z969⟩,⟨Z1809,(R Z6911 u116 116),Z1809,Z1809⟩,(R u50 Z2747 50),Z3872⟩⟩,⟨⟨⟨Z194,Z4925,Z194,Z194⟩,⟨Z1190,Z6076,Z1190,Z1190⟩,⟨(R u112 Z2061 112),(R Z7222 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3078⟩,⟨⟨Z354,Z5006,Z354,Z354⟩,⟨(R u32 Z1414 32),(R Z6470 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),Z7545,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3331⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5193,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1602 96),Z6804,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),Z7800,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3663⟩,⟨⟨Z1005,Z5403,Z1005,Z1005⟩,⟨(R Z1869 u116 116),Z6968,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2828,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,Z5611,Z1070,Z1070⟩,⟨(R u98 Z1955 98),Z7031,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z260,Z4945,Z260,Z260⟩,⟨(R u96 Z1241 96),Z6154,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7278 u116 116) u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3158⟩,⟨⟨Z472,Z5042,Z472,Z472⟩,⟨(R u89 Z1499 89),Z6646,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2327,Z7565,Z2327,Z2327⟩,Z3424⟩,⟨⟨(R u77 Z766 77),Z5252,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1650 96),Z6862,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2512 113),(R (R Z7834 u116 116) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1126,Z5879,Z1126,Z1126⟩,⟨Z1996,(R Z7101 u116 116),Z1996,Z1996⟩,Z2991⟩,⟨⟨(R Z294 u66 66),Z4969,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1335 89),(R Z6216 u118 118),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2178,(R Z7496 u118 118),Z2178,Z2178⟩,Z3250⟩,⟨⟨(R u11 Z518 11),Z5074,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1523 32),Z6727,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R Z7654 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3503⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5344,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1770,Z6883,Z1770,Z1770⟩,(R u50 Z2641 50),Z3854⟩⟩,⟨⟨⟨Z164,Z4906,Z164,Z164⟩,⟨Z1163,Z6022,Z1163,Z1163⟩,⟨Z2024,Z7202,Z2024,Z2024⟩,Z3043⟩,⟨⟨Z331,Z4991,Z331,Z331⟩,⟨Z1378,Z6390,Z1378,Z1378⟩,⟨Z2226,(R Z7533 u116 116),Z2226,Z2226⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z613 u75 75),Z5107,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1561 96),Z6761,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R Z7776 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3615⟩,⟨⟨Z980,Z5368,Z980,Z980⟩,⟨(R Z1814 u97 97),Z6946,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u50 Z2752 50),Z3880⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4929,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1195,Z6086,Z1195,Z1195⟩,⟨(R u112 Z2070 112),Z7236,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3105⟩,⟨⟨Z377,Z5014,Z377,Z377⟩,⟨(R u32 Z1431 32),Z6570,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z7549,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5197,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1606 96),Z6821,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2463 48),(R Z7810 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3670⟩,⟨⟨Z1021,Z5429,Z1021,Z1021⟩,⟨(R Z1893 u33 33),Z7002,(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2832,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),Z5473,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1905,(R Z7010 u116 116),Z1905,Z1905⟩,Z2837⟩,⟨⟨(R u65 Z226 65),Z4934,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,Z6102,Z1200,Z1200⟩,⟨Z2084,Z7263,Z2084,Z2084⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z401,Z5019,Z401,Z401⟩,⟨(R u96 Z1446 96),Z6594,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R Z7554 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3359⟩,⟨⟨Z697,Z5203,Z697,Z697⟩,⟨(R u32 Z1629 32),Z6848,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2475 112),(R Z7819 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1093 u81 81),Z5667,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1977,Z7083,Z1977,Z1977⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z267,Z4950,Z267,Z267⟩,⟨(R u89 Z1281 89),Z6180,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2158 u34 34),(R Z7283 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z3206 u118 118)⟩,⟨⟨Z483,Z5049,Z483,Z483⟩,⟨(R u89 Z1505 89),(R Z6680 u118 118),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u77 Z2334 77),(R Z7606 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5298,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z6867,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7841 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3810⟩⟩,⟨⟨⟨Z152,Z4860,Z152,Z152⟩,⟨(R Z1143 u118 118),Z5974,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2009,(R Z7147 u118 118),Z2009,Z2009⟩,Z2999⟩,⟨⟨Z300,Z4974,Z300,Z300⟩,⟨(R u89 Z1340 89),Z6350,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2189,Z7503,Z2189,Z2189⟩,Z3258⟩,⟨⟨(R u11 Z525 11),Z5082,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u32 Z1534 32),Z6734,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R (R Z7673 u116 116) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3524⟩,⟨⟨Z941,Z5351,Z941,Z941⟩,⟨(R (R Z1791 u33 33) u51 51),Z6898,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2719 113),Z3860⟩⟩,⟨⟨⟨Z186,Z4915,Z186,Z186⟩,⟨Z1180,Z6046,Z1180,Z1180⟩,⟨Z2029,(R Z7209 u116 116),Z2029,Z2029⟩,Z3049⟩,⟨⟨Z347,Z4996,Z347,Z347⟩,⟨Z1395,Z6422,Z1395,Z1395⟩,⟨(R Z2238 u75 75),Z7538,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3321⟩,⟨⟨(R u77 Z648 77),Z5138,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1577 32),Z6797,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R Z7787 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3644⟩,⟨⟨(R Z988 u81 81),Z5377,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1844 u34 34),(R Z6953 u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2795,Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4763,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1041 u116 116),Z5548,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1922 u97 97),(R Z7017 u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2865⟩,⟨⟨(R u65 Z233 65),Z4938,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z6134,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7267 u118 118),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3145⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z5030,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R u96 Z1456 96),Z6614,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),(R Z7558 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384⟩,⟨⟨(R u77 Z706 77),Z5213,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1643 96),Z6854,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R Z7824 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4805,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,Z5712,Z1101,Z1101⟩,⟨Z1988,(R Z7089 u116 116),Z1988,Z1988⟩,Z2959⟩,⟨⟨Z277,Z4957,Z277,Z277⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6188,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2168,Z7291,Z2168,Z2168⟩,Z3211⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5058,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u89 Z1510 89),Z6717,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u77 Z2340 77),(R Z7620 u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5328,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1749 98),(R Z6871 u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2612 113),(R Z7847 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3823⟩⟩,⟨⟨⟨Z156,Z4873,Z156,Z156⟩,⟨(R Z1147 u118 118),Z5997,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2015,(R Z7159 u116 116),Z2015,Z2015⟩,Z3018⟩,⟨⟨Z314,Z4978,Z314,Z314⟩,⟨Z1347,Z6370,Z1347,Z1347⟩,⟨Z2203,(R Z7507 u118 118),Z2203,Z2203⟩,Z3262⟩,⟨⟨(R u11 Z534 11),Z5088,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R u96 Z1548 96),Z6751,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R Z7680 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3531⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5357,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1799,Z6908,Z1799,Z1799⟩,(R u113 Z2726 113),Z3869⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4922,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1186,Z6066,Z1186,Z1186⟩,⟨(R u48 Z2047 48),Z7213,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3054⟩,⟨⟨Z351,Z5001,Z351,Z351⟩,⟨Z1404,Z6458,Z1404,Z1404⟩,⟨Z2242,Z7542,Z2242,Z2242⟩,Z3326⟩,⟨⟨(R u77 Z658 77),Z5157,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1599 96),(R Z6801 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),Z7796,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651⟩,⟨⟨Z992,Z5391,Z992,Z992⟩,⟨Z1851,Z6957,Z1851,Z1851⟩,(R (R Z2810 u51 51) u53 53),Z4737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4770,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5564,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1950 u34 34),(R Z7024 u116 116),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z4942,Z247,Z247⟩,⟨(R u96 Z1235 96),(R Z6146 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7272 u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3155⟩,⟨⟨Z460,Z5034,Z460,Z460⟩,⟨(R (R Z1489 u13 13) u25 25),(R Z6634 u118 118),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2306,Z7562,Z2306,Z2306⟩,Z3395⟩,⟨⟨(R u11 Z742 11),Z5225,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u96 Z1647 96),Z6859,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2485 112),Z7830,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4812,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1121,Z5771,Z1121,Z1121⟩,⟨Z1992,Z7093,Z1992,Z1992⟩,Z2984⟩,⟨⟨Z287,Z4966,Z287,Z287⟩,⟨(R Z1328 u25 25),Z6206,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2172,Z7493,Z2172,Z2172⟩,Z3235⟩,⟨⟨(R u11 Z513 11),Z5067,(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u32 Z1520 32),Z6724,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z7627,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3498⟩,⟨⟨(R u50 Z902 50),Z5337,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6875 u118 118),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2616 113),Z3830⟩⟩,⟨⟨⟨Z161,Z4889,Z161,Z161⟩,⟨Z1160,(R Z6006 u116 116),Z1160,Z1160⟩,⟨Z2019,(R Z7164 u118 118),Z2019,Z2019⟩,Z3028⟩,⟨⟨Z322,Z4983,Z322,Z322⟩,⟨Z1359,(R Z6379 u116 116),Z1359,Z1359⟩,⟨(R u11 Z2209 11),Z7511,(R u11 Z2209 11),(R u11 Z2209 11)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u11 Z568 11),Z5101,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u96 Z1558 96),Z6757,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R Z7770 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3589⟩,⟨⟨Z970,Z5365,Z970,Z970⟩,⟨Z1810,Z6913,Z1810,Z1810⟩,Z2748,Z3873⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4926,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,(R Z6078 u116 116),Z1191,Z1191⟩,⟨(R u112 Z2064 112),(R Z7232 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3094⟩,⟨⟨Z359,Z5010,Z359,Z359⟩,⟨(R u32 Z1420 32),(R Z6474 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),(R Z7546 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5194,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1603 96),Z6805,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R (R Z7803 u116 116) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3665⟩,⟨⟨Z1016,Z5405,Z1016,Z1016⟩,⟨Z1871,(R Z6976 u116 116),Z1871,Z1871⟩,Z2829,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,Z5612,Z1083,Z1083⟩,⟨(R u98 Z1957 98),Z7039,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2930 113)⟩,⟨⟨Z261,Z4946,Z261,Z261⟩,⟨(R u96 Z1242 96),Z6158,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z7279 u116 116),Z2136,Z2136⟩,Z3181⟩,⟨⟨Z474,Z5044,Z474,Z474⟩,⟨(R u77 Z1500 77),(R (R Z6656 u116 116) u118 118),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u77 Z2328 77),Z7566,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3425⟩,⟨⟨(R Z775 u75 75),Z5269,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1651 96),(R Z6863 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2515 113),(R (R Z7835 u116 116) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5919,Z1127,Z1127⟩,⟨Z2002,Z7104,Z2002,Z2002⟩,(R Z2993 u114 114)⟩,⟨⟨(R Z295 u66 66),Z4970,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 Z1336 89),Z6218,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u98 Z2179 98),Z7497,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3251⟩,⟨⟨(R u11 Z519 11),Z5075,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1530 32),Z6728,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R Z7655 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3505⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5345,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6884,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2645,Z3855⟩⟩,⟨⟨⟨Z165,Z4907,Z165,Z165⟩,⟨Z1164,Z6030,Z1164,Z1164⟩,⟨Z2025,Z7203,Z2025,Z2025⟩,Z3044⟩,⟨⟨Z333,Z4992,Z333,Z333⟩,⟨(R u11 Z1379 11),Z6402,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2227,(R Z7534 u118 118),Z2227,Z2227⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z614 u75 75),Z5110,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1572,Z6762,Z1572,Z1572⟩,⟨(R u48 Z2403 48),Z7780,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3616⟩,⟨⟨(R Z983 u81 81),Z5373,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1815 u97 97),Z6947,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u50 Z2753 50),Z3881⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4930,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1196,Z6090,Z1196,Z1196⟩,⟨(R u112 Z2071 112),Z7257,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3108⟩,⟨⟨Z380,Z5015,Z380,Z380⟩,⟨(R u32 Z1432 32),Z6574,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z7550,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3341⟩,⟨⟨Z671,Z5198,Z671,Z671⟩,⟨(R u96 Z1607 96),Z6822,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),Z7812,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3671⟩,⟨⟨Z1023,Z5454,Z1023,Z1023⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7003 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2833,Z4750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1038 u116 116),Z5494,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1911,Z7013,Z1911,Z1911⟩,Z2838⟩,⟨⟨(R u65 Z227 65),Z4935,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,Z6116,Z1201,Z1201⟩,⟨(R (R Z2104 u33 33) u57 57),Z7264,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z403,Z5020,Z403,Z403⟩,⟨(R u96 Z1450 96),Z6602,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R Z7555 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3372⟩,⟨⟨(R u77 Z702 77),Z5204,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u32 Z1632 32),Z6849,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2476 112),(R Z7820 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1094 u81 81),Z5693,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1980,Z7086,Z1980,Z1980⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z268,Z4951,Z268,Z268⟩,⟨(R u89 Z1284 89),Z6182,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2162 u34 34),(R Z7284 u118 118),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3207⟩,⟨⟨Z497,Z5050,Z497,Z497⟩,⟨(R u77 Z1506 77),Z6694,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u77 Z2336 77),(R Z7612 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3452⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5317,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z6868,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7843 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3820⟩⟩,⟨⟨⟨Z153,Z4862,Z153,Z153⟩,⟨(R Z1144 u118 118),Z5978,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2010,(R Z7152 u116 116),Z2010,Z2010⟩,Z3005⟩,⟨⟨Z308,Z4975,Z308,Z308⟩,⟨(R u89 Z1341 89),Z6365,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u11 Z2193 11),Z7504,(R u11 Z2193 11),(R u11 Z2193 11)⟩,Z3259⟩,⟨⟨(R u11 Z530 11),Z5085,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1535 32),Z6735,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z7675 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3525⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5353,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,Z6903,Z1796,Z1796⟩,(R u113 Z2720 113),Z3861⟩⟩,⟨⟨⟨Z187,Z4916,Z187,Z187⟩,⟨Z1181,Z6048,Z1181,Z1181⟩,⟨(R u48 Z2032 48),(R Z7210 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3050⟩,⟨⟨Z348,Z4997,Z348,Z348⟩,⟨(R u89 Z1397 89),(R Z6426 u116 116),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2239 u75 75),Z7539,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3322⟩,⟨⟨(R u77 Z652 77),Z5151,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1579 32),Z6798,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),(R Z7788 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3645⟩,⟨⟨Z989,Z5379,Z989,Z989⟩,⟨(R u98 Z1845 98),(R Z6954 u118 118),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2796,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5549,Z1042,Z1042⟩,⟨(R Z1923 u97 97),Z7018,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2890 u118 118)⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z4939,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u32 Z1221 32),Z6138,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7269,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3147⟩,⟨⟨(R u1 Z415 1),Z5031,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1457 96),Z6618,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z7559 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3385⟩,⟨⟨Z723,Z5214,Z723,Z723⟩,⟨(R u96 Z1644 96),Z6855,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),(R Z7825 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4807,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨Z1104,Z5714,Z1104,Z1104⟩,⟨Z1989,(R Z7090 u118 118),Z1989,Z1989⟩,Z2962⟩,⟨⟨Z281,Z4958,Z281,Z281⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6198,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2169,Z7292,Z2169,Z2169⟩,Z3222⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5063,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6719,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨(R u77 Z2341 77),(R Z7621 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3460⟩,⟨⟨Z883,Z5330,Z883,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6872 u116 116),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2613 113),Z7849,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3824⟩⟩,⟨⟨⟨Z157,Z4875,Z157,Z157⟩,⟨Z1148,Z5998,Z1148,Z1148⟩,⟨Z2016,(R Z7160 u116 116),Z2016,Z2016⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z315,Z4979,Z315,Z315⟩,⟨Z1348,Z6374,Z1348,Z1348⟩,⟨(R u11 Z2204 11),Z7508,(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3264⟩,⟨⟨(R u11 Z536 11),Z5092,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u96 Z1549 96),Z6752,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R Z7681 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3533⟩,⟨⟨Z967,Z5358,Z967,Z967⟩,⟨Z1800,Z6909,Z1800,Z1800⟩,(R Z2731 u118 118),Z3870⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4923,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1187,Z6070,Z1187,Z1187⟩,⟨(R u48 Z2050 48),Z7214,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3075⟩,⟨⟨Z352,Z5002,Z352,Z352⟩,⟨(R Z1411 u75 75),Z6462,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2243 48),Z7543,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3327⟩,⟨⟨(R u77 Z660 77),Z5166,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1600 96),Z6802,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R Z7797 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3656⟩,⟨⟨Z993,Z5394,Z993,Z993⟩,⟨(R u98 Z1857 98),Z6958,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R Z2813 u51 51) u53 53),Z4740⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5565,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u98 Z1951 98),(R Z7027 u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2924 113)⟩,⟨⟨Z249,Z4943,Z249,Z249⟩,⟨(R u96 Z1236 96),(R Z6147 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7273 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3156⟩,⟨⟨Z470,Z5035,Z470,Z470⟩,⟨(R u89 Z1497 89),Z6638,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2312,Z7563,Z2312,Z2312⟩,Z3417⟩,⟨⟨(R Z748 u13 13),Z5227,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1648 96),Z6860,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2487 112),Z7831,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1122,Z5787,Z1122,Z1122⟩,⟨Z1993,Z7094,Z1993,Z1993⟩,Z2985⟩,⟨⟨Z289,Z4967,Z289,Z289⟩,⟨(R Z1332 u25 25),(R Z6210 u116 116),(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u98 Z2176 98),Z7494,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3236⟩,⟨⟨(R u11 Z515 11),Z5068,(R u11 Z515 11),(R u11 Z515 11)⟩,⟨(R u32 Z1521 32),(R Z6725 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z7630,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3500⟩,⟨⟨(R Z904 u17 17),Z5340,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6877 u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2617 113),Z3852⟩⟩,⟨⟨⟨Z162,Z4904,Z162,Z162⟩,⟨Z1161,(R Z6010 u118 118),Z1161,Z1161⟩,⟨Z2020,Z7167,Z2020,Z2020⟩,Z3032⟩,⟨⟨Z323,Z4985,Z323,Z323⟩,⟨Z1360,(R Z6380 u116 116),Z1360,Z1360⟩,⟨Z2217,Z7531,Z2217,Z2217⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u11 Z569 11),Z5105,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u96 Z1559 96),(R Z6758 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R Z7771 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3613⟩,⟨⟨Z972,Z5366,Z972,Z972⟩,⟨(R Z1812 u97 97),Z6914,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2749,Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4927,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1192,(R Z6082 u118 118),Z1192,Z1192⟩,⟨(R u112 Z2065 112),(R Z7233 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3103 u116 116)⟩,⟨⟨Z360,Z5012,Z360,Z360⟩,⟨(R u32 Z1426 32),Z6478,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),(R Z7547 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3335⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5195,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1604 96),(R Z6812 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),(R Z7805 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3666⟩,⟨⟨Z1017,Z5416,Z1017,Z1017⟩,⟨Z1873,Z6980,Z1873,Z1873⟩,Z2830,Z4746⟩⟩⟩,⟨⟨⟨⟨Z88,Z4778,Z88,Z88⟩,⟨(R Z1089 u81 81),Z5638,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u98 Z1963 98),(R Z7047 u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2933 113)⟩,⟨⟨Z262,Z4947,Z262,Z262⟩,⟨(R u96 Z1244 96),Z6162,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2140,(R Z7280 u116 116),Z2140,Z2140⟩,Z3184⟩,⟨⟨Z475,Z5046,Z475,Z475⟩,⟨Z1501,(R Z6658 u116 116),Z1501,Z1501⟩,⟨(R u77 Z2330 77),(R Z7572 u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3427⟩,⟨⟨Z777,Z5277,Z777,Z777⟩,⟨(R u96 Z1652 96),(R Z6864 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7836 u116 116) u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4840,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z5954,Z1133,Z1133⟩,⟨Z2004,(R Z7139 u116 116),Z2004,Z2004⟩,(R Z2994 u114 114)⟩,⟨⟨(R Z296 u66 66),Z4971,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1337 89),Z6222,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u98 Z2180 98),Z7498,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3252⟩,⟨⟨(R u11 Z521 11),Z5076,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R u32 Z1531 32),Z6729,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R Z7661 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3506⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5346,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1787 u33 33),Z6887,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2646,Z3856⟩⟩,⟨⟨⟨Z175,Z4911,Z175,Z175⟩,⟨Z1167,Z6034,Z1167,Z1167⟩,⟨Z2026,Z7206,Z2026,Z2026⟩,Z3046⟩,⟨⟨Z344,Z4993,Z344,Z344⟩,⟨(R u11 Z1380 11),Z6404,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2229,Z7535,Z2229,Z2229⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z616 u75 75),Z5128,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1573 32),Z6763,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R (R Z7782 u116 116) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3618⟩,⟨⟨(R Z984 u81 81),Z5374,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1817 u97 97),Z6950,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2754,Z3883⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4931,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1197,Z6092,Z1197,Z1197⟩,⟨(R u112 Z2073 112),Z7258,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3109⟩,⟨⟨Z382,Z5016,Z382,Z382⟩,⟨(R u96 Z1440 96),(R Z6578 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z7551,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3352⟩,⟨⟨(R Z692 u13 13),Z5200,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1608 96),(R Z6823 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),Z7815,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3672⟩,⟨⟨Z1027,Z5466,Z1027,Z1027⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7004 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2834,Z4751⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25651 ok25651)
