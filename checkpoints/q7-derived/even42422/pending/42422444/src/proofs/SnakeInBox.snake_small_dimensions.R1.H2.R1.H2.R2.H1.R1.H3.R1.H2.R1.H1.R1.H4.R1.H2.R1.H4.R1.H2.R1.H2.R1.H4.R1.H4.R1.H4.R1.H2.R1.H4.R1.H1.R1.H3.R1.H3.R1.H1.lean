import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s34354 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 98967590600869) (lf 7895918118056491204636) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325151) (lf 1125988426924900364) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 9076743917160580661260) (lf 14966972575) (lf 14966972575))) (node (node (lf 95117487743109) (lf 3522881) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 7379535385880762466334) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871693) (lf 10805788698) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 9224110709665224228886) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (node (lf 12550856885) (lf 9150566940944269787182) (lf 12550856885) (lf 12550856885)) (node (lf 8043744303020015894674) (lf 945864784204152902) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320629) (lf 8781397866791225835556) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6862900449933387776138) (lf 6862891436130552741904) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416524441) (lf 9372081013107238862932) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 9076536749378697986056) (lf 52232909905947) (lf 52232909905947)) (node (lf 138004481663163) (lf 8707773023381373927466) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 319503) (lf 3408153) (lf 319503) (lf 319503)) (node (lf 89462576903014139050622984) (lf 7600842270470639566876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 2105533) (lf 1157536164438687758) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 111060204470286) (lf 1810649) (lf 1810649))) (node (node (lf 2080514063) (lf 3391829) (lf 2080514063) (lf 2080514063)) (node (lf 61026049810471) (lf 8043735266125826129950) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 1157554857613033508) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648379043718479918) (lf 130851950936086) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 87421443301523) (lf 927848736091652124) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363716799950966136868) (lf 9371873831031705026614) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134155184308437) (lf 1098989370558283850) (lf 134155184308437) (lf 134155184308437)) (node (lf 1684415537923154006) (lf 7748524313849688014884) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 103914386186381) (lf 8043564121643404345360) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325099) (lf 88520216551438) (lf 12819325099) (lf 12819325099)) (node (lf 138003676356763) (lf 130851011411976) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 137452242026566) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92919001391241) (lf 3490079) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 9297996768450533867548) (lf 11342749833) (lf 11342749833)) (node (lf 14027399367) (lf 2105364) (lf 14027399367) (lf 14027399367)) (node (lf 958501) (lf 11140382740) (lf 958501) (lf 958501))) (node (node (lf 783713206245908618) (lf 3285391) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403384971407) (lf 9372080988917983051816) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491791) (lf 1071947981584711718) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144045712696787118) (lf 9003074039953478221846) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84628054252200188107210772) (lf 981891932828155950) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639143) (lf 8043744288718243676218) (lf 12416639143) (lf 12416639143)) (node (lf 135804116164759) (lf 1157559260625666158) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280234678) (lf 9076563787469136674854) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86441664369572614550798358) (lf 9372080975723843518480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107765) (lf 10805641224) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9076861008551869251592) (lf 6241820749) (lf 6241820749)) (node (lf 69827243729007) (lf 134156391448686) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 11476885643) (lf 3391789) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578930204810) (lf 6862945487022662680606) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410282221707) (lf 909815645481811990) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 1126010965704917012) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288702993) (lf 9371765740242601426990) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 1157560355573907498) (lf 16174948559) (lf 16174948559)) (node (lf 2007283) (lf 108861986488346) (lf 2007283) (lf 2007283))) (node (node (lf 1270064574955225115) (lf 981901280086278228) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1515577) (lf 9371927886321861476428) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 891787497707831304) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 9224281855247157641254) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 7896134288639582126104) (lf 270367) (lf 270367)) (node (lf 4228341791) (lf 725162012774154252) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 108861046964236) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099733975230) (lf 9003083073541012045894) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9297870667660967264284) (lf 1368103) (lf 1368103)) (node (lf 499769) (lf 1157507577135939598) (lf 499769) (lf 499769)) (node (lf 778321) (lf 82472901722126) (lf 778321) (lf 778321))) (node (node (lf 112711552868493) (lf 3244363) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 7896044219945569435678) (lf 130304007577765) (lf 130304007577765)) (node (lf 990906280989769868) (lf 1157536165243994138) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507057627309) (lf 7748380190965030502422) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190542357) (lf 3473791) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308986037) (lf 9298239972726016966702) (lf 16308986037) (lf 16308986037)) (node (lf 1744981) (lf 1071965573770756166) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 8781415881189735350308) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8043618171440365453450) (lf 6346391609265000529936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624059232299) (lf 9371927891819419615318) (lf 67624059232299) (lf 67624059232299)) (node (lf 50033349713947) (lf 7453232278088559411208) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034554964132026) (lf 9224281857446180896810) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 581671) (lf 3522841) (lf 581671) (lf 581671)) (node (lf 97318121824421) (lf 8043591149838238384156) (lf 97318121824421) (lf 97318121824421)) (node (lf 1450145) (lf 1071945231530573838) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 134149948997646) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3424599) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943849737030778894) (lf 9298140884738121613342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 765703206922960934) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090799) (lf 7453376400973216923670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 963877533244899358) (lf 118209782161559) (lf 118209782161559)) (node (lf 16443187381) (lf 9372026953419035902006) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003799) (lf 1157562556744679498) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 9076707901557701165092) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 990879889489084556) (lf 9371765723749927010320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001528610971) (lf 137449759055994) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407790235) (lf 7453376393276635529224) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 134153975529546) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 756688309946753156) (lf 3211559) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1400875) (lf 9371864809538799108124) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 141303619682324) (lf 13490512009) (lf 13490512009)) (node (lf 16711753897) (lf 13288128532) (lf 16711753897) (lf 16711753897))) (node (node (lf 927837191354310794) (lf 3441009) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131404458745999) (lf 9371729710346070769708) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 1107976778603741222) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132188794928) (lf 9224480004834669281302) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 119307280507017) (lf 927848737836482614) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669479) (lf 8855419042361449857082) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1157560360539963508) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 115459861659686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218076311) (lf 7526974227183351070744) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107381) (lf 909815644542287880) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 78074720927756) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227999) (lf 137455329034356) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 24740957921293) (lf 3440943) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898341) (lf 8043555122140730982430) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058123378647646346) (lf 1157554856673509398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234301610) (lf 1126015363751493652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015049) (lf 3187075) (lf 97316511015049) (lf 97316511015049)) (node (lf 7583703057) (lf 9297996778346138517550) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 17248632906) (lf 14027432081) (lf 14027432081)) (node (lf 16846315731) (lf 130852219371546) (lf 16846315731) (lf 16846315731))) (node (node (lf 102815008792731) (lf 1144034165206794330) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 8043744299713359953998) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 82472499068936) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936701104186) (lf 108863060230186) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319071) (lf 9372026936926361485336) (lf 1319071) (lf 1319071)) (node (lf 4228243487) (lf 765700456734605324) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 130851279847436) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 9002956974950468698186) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 11074084997) (lf 3375377) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564861) (lf 1157516373229092878) (lf 1564861) (lf 1564861)) (node (lf 1056857) (lf 90169483231246) (lf 1056857) (lf 1056857))) (node (node (lf 112711552966797) (lf 3391821) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 9297996769550045495326) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298815628) (lf 1157560354500165658) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1080994218401956012) (lf 7305676347593705472022) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237015) (lf 963877532305375248) (lf 1237015) (lf 1237015)) (node (lf 16308953235) (lf 9371765743541136310324) (lf 16308953235) (lf 16308953235)) (node (lf 12544308438262711230484) (lf 1157560357452955718) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135043461982863540) (lf 111061680865316) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 33537051025429) (lf 8043492064049366286352) (lf 33537051025429) (lf 33537051025429)) (node (lf 67623924883483) (lf 9372081014206750490710) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139091) (lf 7748398197666958622728) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 9224317886243199926314) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40133852274697) (lf 3326235) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 7379535384781250838556) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 1107974028549603342) (lf 1630403) (lf 1630403)) (node (lf 1712289) (lf 10066509844) (lf 1712289) (lf 1712289))) (node (node (lf 96216999387275) (lf 3408225) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 7527046293573482151976) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717255) (lf 891803996489564198) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 9076689879462610255894) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118209782210711) (lf 963877533915988008) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025317) (lf 8043699252721969889338) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1157560358258262098) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775308983) (lf 8781713118765142343716) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302559) (lf 9371864802941729341456) (lf 1302559) (lf 1302559)) (node (lf 138001260044443) (lf 88519813005320) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029609626) (lf 9224263824355973709832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 130855977467986) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 900812294652559497) (lf 3506473) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 163831125229611) (lf 8855419025868775440412) (lf 163831125229611) (lf 163831125229611)) (node (lf 1663051) (lf 747686058896179222) (lf 1663051) (lf 1663051)) (node (lf 16644636840) (lf 909835981346619412) (lf 16644636840) (lf 16644636840))) (node (node (lf 26939175854089) (lf 3539313) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715651726) (lf 7822347323339725979692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 11409825834) (lf 5436465169) (lf 5436465169)) (node (lf 16175194289) (lf 7748371185964799000602) (lf 16175194289) (lf 16175194289))) (node (node (lf 7969822190145161576584) (lf 954870335869190202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282290327) (lf 9298239979323086733370) (lf 12282290327) (lf 12282290327)) (node (lf 9076770979996205891734) (lf 76974940848136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130777) (lf 135251071254566) (lf 16712130777) (lf 16712130777))) (node (node (lf 122606218043535) (lf 7895918115857467949080) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 1157554855733985288) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 82472767504396) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711701987074490430) (lf 8781560015069509140550) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1207006484530069517) (lf 3359031) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 90673421238059478307651596) (lf 8043564129339985739806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59929625469003) (lf 1157559254720086038) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194605) (lf 84672461881366) (lf 7584194605) (lf 7584194605))) (node (node (lf 114908697043081) (lf 3309947) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686383) (lf 7896134300734210031662) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 17248927854) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 7453376403172240179226) (lf 8389599349) (lf 8389599349))) (node (node (lf 102814874558603) (lf 5756068777307456864272) (lf 102814874558603) (lf 102814874558603)) (node (lf 8120639513) (lf 9298140911126400680014) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 9002686722688942260232) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140459) (lf 130853293113386) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1351717) (lf 6420178592157042720796) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 909815644810723340) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 7453376395475658784780) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 9224471046013926146158) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 188425) (lf 3490065) (lf 188425) (lf 188425)) (node (lf 12215238823) (lf 9297933718055750565916) (lf 12215238823) (lf 12215238823)) (node (lf 2105535) (lf 17248141326) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 91268994875406) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980976582794) (lf 3227987) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 8043699237328807100446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197556295) (lf 11006148641) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 108861718052886) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3691192343) (lf 954870333587488792) (lf 3691192343) (lf 3691192343)) (node (lf 133053122248850) (lf 9372080995515052818484) (lf 133053122248850) (lf 133053122248850)) (node (lf 120960776315090) (lf 1157540566511796298) (lf 120960776315090) (lf 120960776315090)) (node (lf 2023543) (lf 134151425392676) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569883) (lf 7600833256674315042832) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845873339) (lf 9372063014101892137072) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066955) (lf 108860778528776) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727329366109) (lf 129755660517446) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 110510650499205) (lf 3473693) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121808009) (lf 7896044218846057807900) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393167559) (lf 141297310679060) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 1107967979624251412) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3514795) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 8043618178033072422952) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 945847192018108454) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 9002920917566147346454) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 963870386419859607) (lf 981891932693938220) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 65424633159703) (lf 8855364999165921312826) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 1157559260491448428) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822294) (lf 9224471005331995918372) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 34636696870927) (lf 9371909838938003128336) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124077) (lf 725164211529007112) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 9076707886164538376200) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345000124) (lf 130857722298476) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13624254603) (lf 3260715) (lf 13624254603) (lf 13624254603)) (node (lf 129205167038635) (lf 9372026939125384740892) (lf 129205167038635) (lf 129205167038635)) (node (lf 181425459003467) (lf 10067386390) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726091) (lf 1126008766681628692) (lf 15906726091) (lf 15906726091))) (node (node (lf 82208726765350394861289480) (lf 3309943) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288719405) (lf 8043591159733843034158) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1062942981353209898) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464107209818288) (lf 7453232287984164061210) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50029859676187) (lf 981897981551394894) (lf 50029859676187) (lf 50029859676187)) (node (lf 135802505322663) (lf 9372026963314640552008) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 78074452492296) (lf 8120901719) (lf 8120901719)) (node (lf 16712114361) (lf 8781541983078813581350) (lf 16712114361) (lf 16712114361))) (node (node (lf 8191210140627843104918) (lf 9371729699350954491928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 1125988426656464904) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 8781388846397831544844) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388927) (lf 9224317901636362715206) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 95118293049483) (lf 3408193) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577771) (lf 8043591150937750011934) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 1157515274522755098) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501005) (lf 90170020102166) (lf 8389501005) (lf 8389501005))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879653521) (lf 9371873826633658515502) (lf 11879653521) (lf 11879653521)) (node (lf 185823505596499) (lf 16778535034) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528305913909) (lf 91270471270436) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008776331) (lf 9371630615761105649680) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622839) (lf 9372026966613175435342) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 90169080578056) (lf 16711884953) (lf 16711884953)) (node (lf 139105067032763) (lf 7453376411968333201450) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99517413531813) (lf 7379409283991684235292) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 1071945231396356108) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 9224263826554996965388) (lf 14967038159) (lf 14967038159)) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 94569275629700) (lf 8043492070646436053020) (lf 94569275629700) (lf 94569275629700)) (node (lf 9371806279240076607646) (lf 88520215658510) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587295) (lf 9076870017950147264524) (lf 17114587295) (lf 17114587295))) (node (node (lf 112709673787525) (lf 3547567) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884139) (lf 7527109338470707314718) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323533) (lf 891801247240732698) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 6272640665065582018582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 12282405011) (lf 9298140893534214635566) (lf 12282405011) (lf 12282405011)) (node (lf 8929188018558074372242) (lf 1157540566243360838) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 93469494558756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8043492070650799079562) (lf 7600761199080276983824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622825) (lf 8855419057754612645974) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 9224110701968642834440) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134042) (lf 8781559999676346351658) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 581647) (lf 3424537) (lf 581647) (lf 581647)) (node (lf 10920688686960707141640) (lf 8043564128240474112028) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1515697) (lf 945844441963970574) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 115458251046926) (lf 1810641) (lf 1810641))) (node (node (lf 3154255887) (lf 3424597) (lf 3154255887) (lf 3154255887)) (node (lf 61026049810447) (lf 8043744273325080887326) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300615) (lf 1157559255659610148) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 134150485868566) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118207768879251) (lf 981891931620196380) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363716799950966136852) (lf 9371900852629469298742) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1761367) (lf 1157559258209747018) (lf 1761367) (lf 1761367)) (node (lf 1684415537923153974) (lf 8781541981979301953572) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 121506572230797) (lf 8855220860888101011472) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325083) (lf 10805583892) (lf 12819325083) (lf 12819325083)) (node (lf 138003407855819) (lf 134149546344456) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 115462277578826) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653513) (lf 9371783744745506291740) (lf 11879653513) (lf 11879653513)) (node (lf 114912455614601) (lf 108862456250388) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712081609) (lf 1071947978161569812) (lf 16712081609) (lf 16712081609))) (node (node (lf 927828394321764490) (lf 3309935) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015105872015) (lf 6715398563727063498796) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 1157555957258895398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 9076861016248450646038) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 1080971124630487086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639127) (lf 9150548933142830039098) (lf 12416639127) (lf 12416639127)) (node (lf 135804653068487) (lf 1126030759531855982) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 9224137740059081523238) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 5829873772398985314328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094009373) (lf 9127862280) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 9224443968341068857352) (lf 8389369941) (lf 8389369941)) (node (lf 69827243728959) (lf 135255903092846) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 13624369291) (lf 3457325) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422538) (lf 8043537107742221467678) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8634058124478226456770) (lf 1157536164975558678) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250187) (lf 1071972167417741332) (lf 16846250187) (lf 16846250187))) (node (node (lf 79724190736521) (lf 3473785) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703085) (lf 7600896323561772761134) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 13288874054) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 111061009776666) (lf 16846348531) (lf 16846348531))) (node (node (lf 1270064576834273307) (lf 1117009268907638868) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 3825655849) (lf 9372026965513663807564) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 1107960283042840584) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 9076743931454231822374) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 8043744270026546003992) (lf 270365) (lf 270365)) (node (lf 8523341883) (lf 1157507577001721868) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 111060070252556) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099197104318) (lf 9076897071433748742214) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 9371657643955939688476) (lf 30239724216359) (lf 30239724216359)) (node (lf 499761) (lf 725164211931660302) (lf 499761) (lf 499761)) (node (lf 761945) (lf 7305586271203111387150) (lf 761945) (lf 761945))) (node (node (lf 95118293049477) (lf 3260747) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8043618172535514284062) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 1157540563290570778) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127393965) (lf 8781397859094644441110) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936851) (lf 9372026949020989390894) (lf 16308936851) (lf 16308936851)) (node (lf 48933972369429) (lf 1157555959406379078) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641074869) (lf 9076563786369625047076) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8043618172539877081226) (lf 6862900443329807499280) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 67624059232283) (lf 9372026971011221946454) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694811) (lf 8707610875103090622472) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 8781596028473365381162) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 6863008536317934354460) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105521) (lf 1157555955648282638) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 135249460641806) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3539287) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510375) (lf 9371927861033094037534) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 1157518573862993958) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 8707754997987748134934) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985488019) (lf 981891931754414110) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058213) (lf 9372062982216054931510) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 1157554860700041298) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 9224281854147646013476) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 990895282853224602) (lf 8043618164838932889616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12550758555) (lf 725156514947497992) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029675210) (lf 8781541966586139164680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 135253487173706) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 900803498022609028) (lf 3375401) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32438747504683) (lf 8043708243428550230044) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399305) (lf 137449758998548) (lf 14027399305) (lf 14027399305)) (node (lf 16644964552) (lf 14093533204) (lf 16644964552) (lf 16644964552))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 9371765739143089799212) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125265038) (lf 1157560355305472038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194349) (lf 90170288537626) (lf 16175194349) (lf 16175194349))) (node (node (lf 119309428007049) (lf 963877534855512118) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292327) (lf 9150566947541339553850) (lf 12819292327) (lf 12819292327)) (node (lf 9076798002144061571270) (lf 1126034058066739316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259286072) (lf 129753513033766) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 105014032031887) (lf 8043483061248158040088) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107373) (lf 945844441561317384) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 1071933684510261260) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634747966) (lf 137455463252086) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 42333143965709) (lf 3522863) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 9297933719155262193694) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1071945232067444758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 1108016358136594452) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 3219847) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702701) (lf 9371783754641110941742) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 14094180434) (lf 16174948553) (lf 16174948553)) (node (lf 2056435) (lf 134150754304026) (lf 2056435) (lf 2056435))) (node (node (lf 120407194837147) (lf 1135039060579942512) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 8855401038958056620110) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 7305586267904576503816) (lf 16711885015) (lf 16711885015)) (node (lf 1702428837122097210) (lf 111062083518506) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319069) (lf 9372080980121890029592) (lf 1319069) (lf 1319069)) (node (lf 8523341871) (lf 10805673996) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 134149814779916) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 9003083075740035301450) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 11074117765) (lf 3408145) (lf 11074117765) (lf 11074117765)) (node (lf 100067236446375) (lf 6420241642551826022428) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564857) (lf 765700456868823054) (lf 1564857) (lf 1564857)) (node (lf 729121) (lf 8781388847497343172622) (lf 729121) (lf 729121))) (node (node (lf 6346382602072256233604) (lf 3490125) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 9371783745845017919518) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1157562553523453978) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 7453250300183650320406) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2080579607) (lf 981891930814890000) (lf 2080579607) (lf 2080579607)) (node (lf 16308986003) (lf 8043618184630142189620) (lf 16308986003) (lf 16308986003)) (node (lf 134704738771155) (lf 1126008769299300422) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027414004367540) (lf 115459727441956) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 51129237069845) (lf 6346436645261274316816) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104751533025091626) (lf 9298239996915272777818) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 121510733439131) (lf 8781415865796572561416) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084829) (lf 9076897056040585953322) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 40134926082057) (lf 3375389) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653543) (lf 7527109337371195686940) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 1157560353694859278) (lf 1663171) (lf 1663171)) (node (lf 9445732885817342951584) (lf 891795194289242132) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113809185431691) (lf 3440993) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403519221927) (lf 8043555127638289121320) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 1157533967026012198) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 9224263832052555104278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003801809042) (lf 981891932425502760) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 134702859460773) (lf 9371864826031473524794) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 1157562557281550418) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 9224434976534976888868) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 17044242358287) (lf 8043708236831480463376) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 141296371138568) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 7748542312855034740744) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139104664527037) (lf 134154512400466) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597722763) (lf 3162411) (lf 9597722763) (lf 9597722763)) (node (lf 102816082665643) (lf 9150566931048665137180) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 765700457405693974) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549610152) (lf 1062958370958917652) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 26939175837705) (lf 3211639) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 9298140892434703007788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 17248370730) (lf 7583965261) (lf 7583965261)) (node (lf 16175177937) (lf 9076536759274302636058) (lf 16175177937) (lf 16175177937))) (node (node (lf 972878685320454280) (lf 981891933633462330) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16577388711) (lf 9372026955618059157562) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061472918) (lf 5534662808028219293704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130745) (lf 137450094542886) (lf 16712130745) (lf 16712130745))) (node (node (lf 122608365592727) (lf 8043492068447412797464) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685058205) (lf 1071945231127920648) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 7305586270103599759372) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889967) (lf 9002920943954426413126) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1207006484530167821) (lf 3359035) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 90673421238059478307602444) (lf 8855220868584682405918) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 1107974029086474262) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 7305604289999667413014) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674566190327676371080) (lf 3342715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879686313) (lf 8043708253324154880046) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 16375881844) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 7748524308352129875994) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073885339) (lf 6346364587667236257808) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 9371927887421373104206) (lf 12416639157) (lf 12416639157)) (node (lf 14564368537) (lf 9076473698983914684424) (lf 14564368537) (lf 14564368537)) (node (lf 139105067229403) (lf 134151828045866) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 29140078370853) (lf 6641539521041959993372) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 945844441829752844) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 8707754992490189996044) (lf 14967070927) (lf 14967070927)) (lf 2105597)))) (node (node (node (node (lf 319497) (lf 3522833) (lf 319497) (lf 319497)) (node (lf 1384489) (lf 6715398554930970476572) (lf 1384489) (lf 1384489)) (node (lf 1548473) (lf 891801246435426318) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 93468018163726) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980775231620) (lf 3277139) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 9371864810638310735902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43435743043599) (lf 11007172644) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 111060741341206) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447000599) (lf 963877532842246168) (lf 47832447000599) (lf 47832447000599)) (node (lf 133053390684306) (lf 8043618185729653817398) (lf 133053390684306) (lf 133053390684306)) (node (lf 1098999269854716114) (lf 1157554860163170378) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511223) (lf 135250937036836) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280084) (lf 7527055287578597376016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 9372081028500401651824) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003676356819) (lf 111059801817096) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366077) (lf 130855172161606) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 92919001325701) (lf 3490077) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653541) (lf 8043618171436002656284) (lf 11879653541) (lf 11879653541)) (node (lf 113263121064130) (lf 141297579147284) (lf 113263121064130) (lf 113263121064130)) (node (lf 16242262210) (lf 11006148628) (lf 16242262210) (lf 16242262210))) (node (node (lf 96217938911371) (lf 3539297) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 9371864816135868874792) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491847) (lf 1157540564095877158) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788374702) (lf 9076707893861119770646) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 963870386419851410) (lf 927848737299611694) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11437260579666835849238) (lf 9298086856935755857978) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 122609976631447) (lf 1157560360003092588) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050661371822262) (lf 9224480012531250675748) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52228882915343) (lf 9371927853336512643088) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094124061) (lf 738678858701897736) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 9224281838754483224584) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513899808129212) (lf 134156257230956) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10403045515) (lf 3309867) (lf 10403045515) (lf 10403045515)) (node (lf 129205167055019) (lf 9372062967922403770396) (lf 129205167055019) (lf 129205167055019)) (node (lf 181425459019851) (lf 17248206870) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726059) (lf 945866977925742612) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907356971112272592904) (lf 3375481) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3288719401) (lf 9371756733043346669614) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 1157554858015686698) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 7748380193164053757978) (lf 16577896691) (lf 16577896691))) (node (node (lf 50031738724379) (lf 1117005970372755534) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322647) (lf 9372081006510169096264) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401625) (lf 7305550239107557474312) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 9076689888258703278118) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843104910) (lf 9371765728147973521432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 725157614727577612) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 91268860657676) (lf 14832738461) (lf 14832738461)) (node (lf 140203773386943) (lf 9003074066341757288518) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 112710479093899) (lf 3440961) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915460059301) (lf 6863008537417445982238) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 747686059164614682) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 7453223278585886048278) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 9371900848231422787630) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 17249026170) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566549) (lf 7305658340891777351716) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407194820747) (lf 5829873768000938803216) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416622761) (lf 9372062995410194464846) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 140204578791611) (lf 8707755008982864412714) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 95119098552453) (lf 7526983236581629083676) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 1098966829160628236) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 8781559983183671934988) (lf 17114587351) (lf 17114587351)) (lf 3318163))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 98967322140804) (lf 8855148809891132719132) (lf 98967322140804) (lf 98967322140804)) (node (lf 516153) (lf 141296773791758) (lf 516153) (lf 516153)) (node (lf 778333) (lf 6051207674188580175886) (lf 778333) (lf 778333))) (node (node (lf 95118293082253) (lf 3162443) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 7600896314765679738910) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 1157533966220705818) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 91269531746326) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1728659) (lf 3383707) (lf 1728659) (lf 1728659)) (node (lf 16308953269) (lf 9371927869829187059758) (lf 16308953269) (lf 16308953269)) (node (lf 8929206032956583854226) (lf 1062958374515998790) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576181) (lf 7305676355290286866468) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8043618172539944263826) (lf 8043483056850111528976) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16711622809) (lf 9150566962934502342742) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 6272640657369000624136) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134010) (lf 9002920928561263624234) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 319511) (lf 3473689) (lf 319511) (lf 319511)) (node (lf 10920724719606218145800) (lf 9371729701549977747484) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1515681) (lf 1062938032275816462) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 129751902421006) (lf 2105565) (lf 2105565))) (node (node (lf 5301739535) (lf 3539285) (lf 5301739535) (lf 5301739535)) (node (lf 61026049777679) (lf 8855419026968287068190) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 1125990077601628196) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 135249997512726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985504407) (lf 878304192522305566) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025198314593222676) (lf 9371909859828724056118) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003847) (lf 1107996569813041226) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684412239320891446) (lf 7748542328248197529636) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 121508719730843) (lf 9371729694952907980816) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845889723) (lf 141303082745889) (lf 16845889723) (lf 16845889723)) (node (lf 120410684874907) (lf 135249057988616) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 129755928952906) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 110512261177481) (lf 3178789) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416524425) (lf 8043681221830785957916) (lf 12416524425) (lf 12416524425)) (node (lf 14564270279) (lf 111061479538708) (lf 14564270279) (lf 14564270279)) (node (lf 16712081577) (lf 11408850964) (lf 16712081577) (lf 16712081577))) (node (node (lf 927837190414786698) (lf 3342703) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 131404458746023) (lf 7527055302971760164908) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 1098969579348983846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323242032) (lf 9076870023447705403414) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 84628054252200188107194376) (lf 963877534721294388) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16577405111) (lf 9298122885732774887482) (lf 16577405111) (lf 16577405111)) (node (lf 122609976533143) (lf 1157562559160598638) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393817) (lf 108862791794726) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421577519247) (lf 6346382606463792283672) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107757) (lf 17248092168) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9076897037348888281096) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663455) (lf 137454926381166) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 13624500363) (lf 3359023) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 6862963501421172195358) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 1157540563022135318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250155) (lf 1098993765584617492) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015053) (lf 3506553) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288670225) (lf 8043618181331607306286) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 17248600134) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 115459056353306) (lf 16577880275) (lf 16577880275))) (node (node (lf 1270064576834289691) (lf 981902379597906006) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 3825655833) (lf 9372062994310682837068) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 6051207670890045292552) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 9224317884044176670758) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 9371909843336049639448) (lf 270361) (lf 270361)) (node (lf 4228309039) (lf 1157509776025010188) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 115458116829196) (lf 6376087583) (lf 6376087583)) (node (lf 9445881518900173848766) (lf 9224471024023693590598) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 106662426919044) (lf 3293453) (lf 106662426919044) (lf 106662426919044)) (node (lf 3154452519) (lf 6346436651858344083484) (lf 3154452519) (lf 3154452519)) (node (lf 466993) (lf 1157509776159227918) (lf 466993) (lf 466993)) (node (lf 761937) (lf 84671925010446) (lf 761937) (lf 761937))) (node (node (lf 112710479093893) (lf 3293515) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 8855274911780210950174) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 1157554856941944858) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399416012) (lf 9076545764274534137878) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856851) (lf 9372062977818008420398) (lf 12550856851) (lf 12550856851)) (node (lf 64327135158293) (lf 1157559257941311558) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 9224137738959569895460) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 7526983229984559317008) (lf 1286173) (lf 1286173)) (node (lf 67624193450027) (lf 9298276023513268551766) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626072629275) (lf 93467615510536) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372076526007534436538) (lf 9002956957358282653738) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 1677860873) (lf 3277083) (lf 1677860873) (lf 1677860873)) (node (lf 92919941079177) (lf 8043600157037493141532) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105505) (lf 1098966829294845966) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 137448483930126) (lf 1777825) (lf 1777825))) (node (node (lf 3154370575) (lf 3318163) (lf 3154370575) (lf 3154370575)) (node (lf 97318524510351) (lf 9372026940224896368670) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 11141390374) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 8781541974282720559126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171532435) (lf 927848736896958504) (lf 118208171532435) (lf 118208171532435)) (node (lf 16443220149) (lf 9372080996614564446262) (lf 16443220149) (lf 16443220149)) (node (lf 103367511432038939215151126) (lf 1098993768604794962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672215) (lf 8781596025174830497828) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8117414157133615939724) (lf 8043681215233716191248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16845856939) (lf 1157502079175065608) (lf 16845856939) (lf 16845856939)) (node (lf 8191345281055680184474) (lf 9002902895471056437256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 137452510462026) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 900812294115631236) (lf 3424553) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 163830319906859) (lf 8043735265026314502172) (lf 163830319906859) (lf 163830319906859)) (node (lf 14564270217) (lf 1157509776696098838) (lf 14564270217) (lf 14564270217)) (node (lf 16644964520) (lf 15972810772) (lf 16644964520) (lf 16644964520))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 8043618180232095678508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092016033906830) (lf 1125991177113255974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107185) (lf 7305649328194964455450) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 828750302635278472) (lf 1080971125167358006) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292311) (lf 9298140900131284402234) (lf 12819292311) (lf 12819292311)) (node (lf 8191327264458147414166) (lf 1126035157578367094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710125068344) (lf 130853024677926) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 122606218076303) (lf 9371648634557661675544) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107357) (lf 1157540562082611208) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 1107962482066096140) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 7748542346939895201862) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42334217707533) (lf 3391797) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 6862972508620426952734) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 1157555956185153558) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 6051225692985136201750) (lf 8389533805) (lf 8389533805))) (node (node (lf 114910844559503) (lf 3244411) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702697) (lf 9371864819434403758126) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 17248911468) (lf 14027399313) (lf 14027399313)) (node (lf 1990867) (lf 135250265948186) (lf 1990867) (lf 1990867))) (node (node (lf 102814874558611) (lf 1144046259834699888) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825541145) (lf 9298122896727891165262) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 7453160220494521352200) (lf 14564384921) (lf 14564384921)) (node (lf 1702429936633724986) (lf 115460130095146) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319065) (lf 6198817663272125448220) (lf 1319065) (lf 1319065)) (node (lf 8523341855) (lf 17248124940) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 135249326424076) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 9076897073632771997770) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 90169349832837) (lf 3440913) (lf 90169349832837) (lf 90169349832837)) (node (lf 11678318759) (lf 6862963500321660567580) (lf 11678318759) (lf 11678318759)) (node (lf 1564849) (lf 1157518572252381198) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 9076536752677232869390) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7526974222789667537028) (lf 3162451) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 8043681222930297585694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028331806795) (lf 747687708901818404) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135039063399170220) (lf 7748398205363540017174) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 30238650343447) (lf 1135014318145765392) (lf 30238650343447) (lf 30238650343447)) (node (lf 102266796671122) (lf 9371864822732938641460) (lf 102266796671122) (lf 102266796671122)) (node (lf 134705007206611) (lf 1157562556476244038) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513849524) (lf 129753378816036) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 33537051025421) (lf 6420241635954756255760) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107371) (lf 9372026973210245202010) (lf 12685107371) (lf 12685107371)) (node (lf 121510733373595) (lf 9002776794681489833992) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 111063962566726) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 84122371432581) (lf 3391773) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416524455) (lf 7600896313666168111132) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 1125988427059118094) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 909809593067159572) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3473761) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 7600842277067709333544) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491851) (lf 909818394999078950) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407411798191) (lf 7748542320551616135190) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 963857191877664914) (lf 1080971124227833896) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1098981675520925860) (lf 7822347331036307374138) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441649815) (lf 1157555961956515948) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 9076870031144286797860) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 34636696870935) (lf 9371873810140984098832) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548349) (lf 725162012505718792) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 8781559980984648679432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 135254024044626) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10403029131) (lf 3195179) (lf 10403029131) (lf 10403029131)) (node (lf 96218878664843) (lf 9298140883638609985564) (lf 96218878664843) (lf 96218878664843)) (node (lf 181424653697099) (lf 1157518572789252118) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 1071965570347876372) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 9372026947921477763116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 891806195512819754) (lf 5436448785) (lf 5436448785)) (node (lf 16175177905) (lf 9224110711864247484442) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 1144026468625399884) (lf 1269787) (lf 1269787)) (node (lf 16577388695) (lf 9372062984415078187066) (lf 16577388695) (lf 16577388695)) (node (lf 9076798001593970114710) (lf 6051171642093026263048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 7453376409769309945894) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7010483411371519295630) (lf 7527046284777389129752) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091061) (lf 1157559253780561928) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 6125012663782550487052) (lf 16980353237) (lf 16980353237)) (node (lf 140204578824415) (lf 9076707920249398837318) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 95117487743115) (lf 3350935) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292645) (lf 9371729702649489375262) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 1157560354231730198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 6125057705276382412822) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 9150512897748741242926) (lf 11879686289) (lf 11879686289)) (node (lf 185823237144659) (lf 17248977012) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 8707755000186771390490) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008776339) (lf 7526956208386795044880) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639145) (lf 9150666037728258162766) (lf 12416639145) (lf 12416639145)) (node (lf 16711885001) (lf 84671522357256) (lf 16711885001) (lf 16711885001)) (node (lf 139105067229371) (lf 135251339690026) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 3557105701) (lf 6715326497336932417564) (lf 3557105701) (lf 3557105701)) (node (lf 17114325179) (lf 1062938032141598732) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 8781541968785162420236) (lf 17114587355) (lf 17114587355)) (lf 2105593)))) (node (node (node (node (lf 581641) (lf 3178773) (lf 581641) (lf 581641)) (node (lf 31338833174565) (lf 6862972507520915324956) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548465) (lf 1157533965415399438) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 7305676343195658960910) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980976582788) (lf 3293523) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 8043708244528061857822) (lf 1433647) (lf 1433647)) (node (lf 61029271330891) (lf 11006910500) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129856700463) (lf 115458787917846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5838725143) (lf 878288799225069596) (lf 5838725143) (lf 5838725143)) (node (lf 133053390700690) (lf 9371846809433940754486) (lf 133053390700690) (lf 133053390700690)) (node (lf 134154915848402) (lf 1071967772794011722) (lf 134154915848402) (lf 134154915848402)) (node (lf 66528440148023) (lf 137449960325156) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 7600842263873569800208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393259) (lf 9372081032898448162936) (lf 138001394393259) (lf 138001394393259)) (node (lf 122610245066907) (lf 115457848393736) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658419804) (lf 134153707094086) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 110511187370117) (lf 3359007) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 8855274910680699322396) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661167575234) (lf 91270269943828) (lf 117661167575234) (lf 117661167575234)) (node (lf 958573) (lf 945846087204503572) (lf 958573) (lf 958573))) (node (node (lf 113810124955787) (lf 3211631) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 9371927866530652176424) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 1062940782329954342) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080995317913600174) (lf 9224281846451064619030) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 13745439023113) (lf 954870335063883822) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544570728470) (lf 9371873833230728282170) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804116164807) (lf 1126029660020228204) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 93469628776486) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52231030431771) (lf 9372026932528314974224) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107771) (lf 747686057956655112) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 9076743914961557405704) (lf 8389369947) (lf 8389369947)) (node (lf 9445872510601273245884) (lf 135255768875116) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11476787339) (lf 3326251) (lf 11476787339) (lf 11476787339)) (node (lf 837765199746654346) (lf 9372080982320913285148) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129206509478091) (lf 891801246972297238) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846282987) (lf 1071967769371164692) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288719377) (lf 7600878309163263246382) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1098971778372239402) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 9224119719063502241818) (lf 16846332147) (lf 16846332147))) (node (node (lf 50031738740763) (lf 1144027568137027662) (lf 50031738740763) (lf 50031738740763)) (node (lf 135801968320663) (lf 9371873843126332932172) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 9224011622776840503304) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 7748542329347709157414) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 8043618169236979400728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341815) (lf 88520081440780) (lf 4228341815) (lf 4228341815)) (node (lf 9298154428528259072156) (lf 8781397853597086302220) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099734106334) (lf 9076861042636729712710) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 112711552835723) (lf 3473729) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 8043600158137004769310) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629963) (lf 1157516374034399258) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 8781388851895389683734) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237139) (lf 3473789) (lf 1237139) (lf 1237139)) (node (lf 16174686353) (lf 8043744282121173909550) (lf 16174686353) (lf 16174686353)) (node (lf 118211795902611) (lf 909835987185123398) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389566517) (lf 7453232293481722200100) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073901723) (lf 6346382602065745772560) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 9372081009808703979598) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978075) (lf 8707601867903835865096) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578660539) (lf 9002902914162754109482) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 99517145063557) (lf 7600770212876601507868) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 1157559254048997388) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 9076707888363561631756) (lf 14967038111) (lf 14967038111)) (lf 3350935))))) (node (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 98967590576260) (lf 9150296715071022415900) (lf 98967590576260) (lf 98967590576260)) (node (lf 516145) (lf 725162012908371982) (lf 516145) (lf 516145)) (node (lf 778329) (lf 6124994650483552600078) (lf 778329) (lf 778329))) (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 7822257243650597011486) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472298815690) (lf 909815645750247450) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091565) (lf 7305658333195195957270) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840467) (lf 9150666020136072118318) (lf 12550840467) (lf 12550840467)) (node (lf 8929206034056095482002) (lf 1157554859894734918) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 7748398213060121411620) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8043618172539944263818) (lf 9371648630159615164432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 9298140915524447191126) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 91268592222216) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501002938) (lf 9076707904856236048426) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 581655) (lf 3490073) (lf 581655) (lf 581655)) (node (lf 10920724719606218129416) (lf 6862999529118679597084) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 2105529) (lf 1157554856136638478) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 130851414065166) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3359063) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 9150566932148176764958) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 1157562554194542628) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 137449020801046) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 118208171548823) (lf 927848736225869854) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622757) (lf 9371927874227233570870) (lf 12416622757) (lf 12416622757)) (node (lf 47834326425623) (lf 1157560357721391178) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537855774774) (lf 8781559996377811468324) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 846764701413228684) (lf 9371756716550672252944) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001528610987) (lf 134151224172660) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003407855771) (lf 137448081276936) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245805) (lf 130855440597066) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 8043699236229295472668) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125705) (lf 141303082745876) (lf 119310502125705) (lf 119310502125705)) (node (lf 16174882985) (lf 945849385739436052) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837191354318991) (lf 3408241) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131403384938639) (lf 9150368781461153497132) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 1157559255793827878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132323012656) (lf 9224470997635414523926) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 101715094462601) (lf 981891933230809140) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 9371909862027747311674) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 1108019659557224564) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440393785) (lf 111061815083046) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 105014032031895) (lf 6862891440528599253016) (lf 105014032031895) (lf 105014032031895)) (node (lf 8389107741) (lf 891801246032773128) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 9224479997138087886856) (lf 8389369933) (lf 8389369933)) (node (lf 69827243663423) (lf 135256305746036) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1155085) (lf 3408175) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 7527046288075924013086) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 1062938032812687382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1108000964973576212) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 3539321) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583703081) (lf 8855274920576303972398) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 13557309514) (lf 16174948557) (lf 16174948557)) (node (lf 2023667) (lf 129752707727386) (lf 2023667) (lf 2023667))) (node (node (lf 87421711769747) (lf 1144031966183538774) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639543) (lf 9372081008709192351820) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 6124994647185017716744) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936701104218) (lf 9076870032243798425638) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 270353) (lf 9371927857734559154200) (lf 270353) (lf 270353)) (node (lf 4228309023) (lf 747686058225090572) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 129751768203276) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 9224480031222948347974) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 9463472261) (lf 3326221) (lf 9463472261) (lf 9463472261)) (node (lf 1324087980348211239) (lf 6862945485923151052828) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 96718788214909369626001440) (lf 747686058359308302) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 6272631653468280750094) (lf 729169) (lf 729169))) (node (node (lf 112711552835717) (lf 3342667) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884133) (lf 9150422816960100646942) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 1157559254988521498) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135039063399415980) (lf 93468555034646) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1243039680132513813) (lf 927848735286345744) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16308986039) (lf 9372080992216517935150) (lf 16308986039) (lf 16308986039)) (node (lf 102762974726248130400632852) (lf 1107994370789785670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863572) (lf 108862657576996) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 15944730714125) (lf 7600770206279531741200) (lf 15944730714125) (lf 15944730714125)) (node (lf 67624193450011) (lf 9372062999808240975958) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439179) (lf 7453250292487068925960) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 9076743933653255077930) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666230281) (lf 3293467) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766245) (lf 9371765730346996776988) (lf 11342766245) (lf 11342766245)) (node (lf 9445588753034933305504) (lf 1157559254183215118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 747680004065902612) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221931) (lf 9372080983420424912926) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439695047) (lf 17248337958) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 9002902903167637831702) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118209782145171) (lf 954870334661230632) (lf 118209782145171) (lf 118209782145171)) (node (lf 16443154597) (lf 8043681238323460374586) (lf 16443154597) (lf 16443154597)) (node (lf 119311441748167) (lf 1157559258746617938) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 9224317882944665042980) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 990895282853224588) (lf 7600977371862391160848) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16845856923) (lf 725157614459142152) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675162) (lf 9076689871766028861448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 129756465823826) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 900812294652502148) (lf 3457321) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 163831125213227) (lf 8043744272225569259548) (lf 163831125213227) (lf 163831125213227)) (node (lf 972891882211819656) (lf 738678859641421846) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16107765928) (lf 16778215444) (lf 16107765928) (lf 16107765928))) (node (node (lf 26939175854093) (lf 3506545) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 9371864818334892130348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965263) (lf 1157562554328760358) (lf 7583965263) (lf 7583965263)) (node (lf 16175194321) (lf 7453223280784909303834) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878685320454294) (lf 1144021519950659638) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16577454263) (lf 9371927876426256826426) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571222) (lf 1157562559697469558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130805) (lf 134151559610406) (lf 16712130805) (lf 16712130805))) (node (node (lf 105014031999119) (lf 6862900447727854010392) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091067) (lf 1062938031873163272) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 6124994649384040972300) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186097745982) (lf 8707773038774536716358) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217805837) (lf 3424565) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 7600842271570151194654) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162635) (lf 1098966829831716886) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 6125012669280108625942) (lf 7584194637) (lf 7584194637))) (node (node (lf 97316510998665) (lf 3277179) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702673) (lf 7822347324439237607470) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 15973228654) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 137449289236506) (lf 2007157) (lf 2007157))) (node (node (lf 120407060603027) (lf 1144052856904466556) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639529) (lf 9371909873022863589454) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 8781325793804024987656) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140467) (lf 129753781469226) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319057) (lf 6346391615862070296604) (lf 1319057) (lf 1319057)) (node (lf 12819325111) (lf 891801246301208588) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 137448349712396) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 9224480033421971603530) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 122889) (lf 3457297) (lf 122889) (lf 122889)) (node (lf 12215189671) (lf 8043555121041219354652) (lf 12215189671) (lf 12215189671)) (node (lf 1564833) (lf 10805690382) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 9224110705267177717774) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 3195219) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 7600977379558972555294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104534087) (lf 765702107411333156) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 9076563778673043652630) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 927848735823216664) (lf 47830836387863) (lf 47830836387863)) (node (lf 133053390700724) (lf 9372026952319524274228) (lf 133053390700724) (lf 133053390700724)) (node (lf 1098999269854716114) (lf 945866983227408458) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982617780) (lf 130852890460196) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 51129237069837) (lf 7527046280379342618640) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107355) (lf 9372081016405773746266) (lf 12685107355) (lf 12685107355)) (node (lf 138003542139035) (lf 9076563770976462258184) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019261) (lf 115462009143366) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 92918464454789) (lf 3440925) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 7822257242551085383708) (lf 11342766217) (lf 11342766217)) (node (lf 1630279) (lf 1157562552718147598) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1071939182068416532) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904807) (lf 9371765736944066543656) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 1157536166049300518) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 8707773012386257649686) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963870386017198226) (lf 954870334929666092) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1499191) (lf 8043708259921224646714) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1099008062255956076) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 9224443983734231646244) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882915351) (lf 9371900831738748370960) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094124085) (lf 1157507576733286408) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 9002920909869565952008) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 137453047332946) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11476770955) (lf 3244331) (lf 11476770955) (lf 11476770955)) (node (lf 129204361732267) (lf 9371927859933582409756) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486237360290627659) (lf 10805755926) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846266603) (lf 1107994367903711252) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398537) (lf 3277175) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 909820594022334506) (lf 7583965257) (lf 7583965257)) (node (lf 16174948529) (lf 91269800181786) (lf 16174948529) (lf 16174948529))) (node (node (lf 32437673631771) (lf 963883583041880142) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642742935) (lf 9372080998813587701818) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 6124958618387998687240) (lf 1777753) (lf 1777753)) (node (lf 16712114393) (lf 7748524314949199642662) (lf 16712114393) (lf 16712114393))) (node (node (lf 8191075032088930599054) (lf 7600842268271616311320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12684992669) (lf 1107974028146950152) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 90169349013516) (lf 14832803997) (lf 14832803997)) (node (lf 140204578693311) (lf 9224281872839343685702) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 112709673787531) (lf 3375425) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 6862999530218191224862) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285802504204) (lf 1125988427595989014) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129722466349) (lf 6272631657866327261206) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686381) (lf 9298086850338686091310) (lf 16174686381) (lf 16174686381)) (node (lf 185823505580115) (lf 17248993398) (lf 185823505580115) (lf 185823505580115)) (node (lf 8121131093) (lf 9224263834251578359834) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194820755) (lf 7895891089861657165840) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639129) (lf 9298239990318203011150) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 7305604282303086018568) (lf 14564270233) (lf 14564270233)) (node (lf 139105067163835) (lf 137450362978346) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1315079681447624741) (lf 6862900449926877265948) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12819292335) (lf 1157554856002420748) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 9076689873965052117004) (lf 14967070879) (lf 14967070879)) (lf 2105585)))) (node (node (node (node (lf 188431) (lf 3375385) (lf 188431) (lf 188431)) (node (lf 22542605918217) (lf 7527055294175667142684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548449) (lf 909815644944941070) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 108861181181966) (lf 1826977) (lf 1826977))) (node (node (lf 1171471) (lf 3342675) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 9371873817837565493278) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 17248321572) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 129752439291926) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 878304192388087836) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 9371864823832450269238) (lf 1482805) (lf 1482805)) (node (lf 134155184283858) (lf 1157555959674814538) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826975031351) (lf 7453376408669798318116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736230924) (lf 7895990169053459496976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001394393243) (lf 141296371245064) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245001371) (lf 129751499767816) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672658419772) (lf 135253218738246) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110512261111941) (lf 3408159) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524453) (lf 9150422815860589019164) (lf 12416524453) (lf 12416524453)) (node (lf 117661570228418) (lf 141298384551956) (lf 117661570228418) (lf 117661570228418)) (node (lf 892965) (lf 1071946878649925652) (lf 892965) (lf 892965))) (node (node (lf 113811198828687) (lf 3260783) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458746027) (lf 9372026945722454507560) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 1157554857747251238) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788145326) (lf 9224317875248083648534) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 31337759301641) (lf 963877534318641198) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 8043735281518988918842) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1099009161767583854) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371592886) (lf 7305676356389798494246) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664234464075638292494) (lf 9372062961325334003728) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094074909) (lf 765700456466169864) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 9224317867551502254088) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 137454792163436) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 6346436652957855711262) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 113813212455051) (lf 1157533965952270358) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943819) (lf 1107996566926999572) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703087) (lf 8855256906177794457646) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1157559256062263338) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 93468823470106) (lf 16443662547) (lf 16443662547))) (node (node (lf 1270046982769180699) (lf 963886881576763476) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9076653869361651826838) (lf 9371900864724097204300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 9126969352) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 8781559997477323096102) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 9371864807339775852568) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 141296639574028) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 9076545758776975998988) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106302) (lf 9224434995226674561094) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 86321394720901) (lf 3506497) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 9371765731446508404766) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 1157518573057687578) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873101) (lf 9076536757075279380502) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 8855234388183685070992) (lf 8855419035764380090414) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 120410819158163) (lf 1157536168196784198) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329169461) (lf 8707610890496253411364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120409073868939) (lf 6420169578360718196752) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622837) (lf 9372026969911710318676) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905995) (lf 8781388844198808289288) (lf 52232909905995) (lf 52232909905995)) (node (lf 138005018534075) (lf 7748542331546732412970) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 99517413499013) (lf 7822131141761518780444) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1107974028415385612) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 8781596011980690964492) (lf 17114587343) (lf 17114587343)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p34354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18942158421052a427a650ccdb17ee09ac650509f8d1e1a5432c8488a1371fc42108625085a06bc5178bfd1892063c84d8c8ea13b18942168421035d426e3f8894f0c4a10b42138421189206bc517909b001a427c19a909d21430eac18a509f8fe218ac21684271a6a004459181530212276a84eccdf17fa1fc42158421213e328a84dcbfd0fe218bc216842b08424274030805b01ea426c10b89a9045a01a414a8acaa13f0a541358acaa13b331c3f8842b0832018402d8cdf185e0b2c14f8ae0a13730bc3f8862f085a10ac5ea80f7019a26a284cc6eb075e040418e50979a2a12646a24b018dc22c0284ac05b0315424e3fb87f30caa1a32848c3af0301423e0e28182a11b215c44c508b80aa4226080800ca10f14fc83d50858206016c00650838b0e13da840c7f70fe6196c346507f8fe217fc319417987e605e40ed4a19a0fe0ef41dc8a18a0ff28541e28a40a0fb1fb42ac85df0c2941ee218843ea0f313942274171883218740ed416d82e205b4006507783d606aa82bc61520ae22ca83ac6150f9a240c457507387a607ac0b781aa830f07ac2e88186a0e307ac1e683ef085d41be36e863aa0db0bac14c41878be618ca0c2c187000e06125f6cbeb17da10ba835c5d3091141a643c840ea0cf140428186e90b61419610c82469e5f3cbc207506388620032830c23306bd417e373831aa0bb0154049505b8dc61ce282cc8071175415e3a590559002237a829c8f9114122de40288b70c29414630c84c4912722e44494f2f90ee240e48289029e573cbc2c48f2aa09f23e4436504d82ca235644c882b91aa20aa825cc9f193610ba824c3a50dd60d2c18b50478cae1a4a822c3a50696329e375831c994b0bcc1e881f9052921be6528ca7085d20de0f690370c5610ba192c19f064a20dc470886ea0871b8c31d50418cca18ea81fc3d105e610ba0a6c1ed029907560f481d4a07b195c31d4c3f987a30fc2174cab995232ac2174f3982ca40ec1274f339e7218f4799503b905a230442c503988aa1fe4127503783da054281ac4592067222444c5031915a23c2817c6670c7540b6330863aa05710cc333846aa05319948144873920a21ca814c3ad04c5409e32e863aa04b1f4c3a047d18fd21f42811c8f9106940863f786c7203f103c46588cd10f9407647c88c6a0372264476c8d511d94066373863a914f241445350178ff2116260ac2a1054a305280ac62f0c4a0034424c00f0921115e10487f70fe61fc4312861d0856106422b865d0dd61e0c3c283ad0d721aec16584b9109216b23fec7fd10b9404e22d90118ff209427ffc7f70fe21ae2444c8d51111115e3f987f108ae3ffc3758782a01f33d4806c641193d402e28d8b229fff115c312861d1ffe16b4804c43320071bac31d48e98fee1fcc801481d91d22072803c18f02c54016456889c9137230444d500384fe1a3a800c2a104993ffe22b8ffd8dd2212269dc10b189134d631586250a4134ae0c7810e9a3700840148c1c908b23a4422480b91d2202a674c05301892c063fa87f3065e1c4256fc4ff08b5212621a863a8ff3216c27fc8ad1119115e3f987f10c6a195c331866508ae1e1c67486250c3a16b42bd8209083210ac16686370c6a1fdc3fa84ff19b634d41508adf08b6221c3fc8849020a2c0418e4adf84121fdc3f884270832124c24c8d0718c610fc69d853f18d20d7c19c8adf0d322b8227fccd319d2082420c842b059a13fc6784c638fea1fc429e8738976f014c07180c48ff7041418e44ff8c4a18742d6857b0c6e18d43fa87f30ff62edc0148ffd0e1e13fc18e4bb78c4a18742d680bd18aa112400d8025176d31563fb87f50c9502f6317862b0c3a10b421380ff0a7e10f421f81370276132405e800d007a054a3fdc2a10ff61fe442487f70fea2c0619b8b01041d1fee42a8887049a11643fb87f30cee19f458444578cca198c32b86350fea1fcc3c084571a3618f46918711065e2b1a22bc635070e318c22b8d2b0ff631527fcc4990d4131567fc8d408ff7082420c842b059a0a847fa885b0ff6223401280291ffe31540828ffd1fee31c431e8c689ffb3ff46864fff8fee1fc457f8b050d32116a695cd2b19bd2b0e07e800c88af18d43fa84570fe61c441978307158534be0c780729587108421582970c6a1fc43fa873b041210641668637158e336c69a8d3b19420a84561826b003600845fb8bd1184e31e60078ac980a60032563c63f193d2b0e3fa87f1158e2b2438d8ac298c71fd43f98c8d0c7a323c388832f0c7e31e222bc02508ad2c0610d864c88af0e1c20c830d0c6a1fcc3fa83010e22115c6978209084e3ffc580835f1fee318c31e8c8c90af235442b4c6398c631562c48c549fff00a47fec63d1a0d34be6388c8f1a4616246978ff7005234327fdc73906aa153222bc6350fe61fd438884569fef18dc31a8ad98a7e141a22bcc630412106421582cd0fee1fcc3f88ad919be350469c8ff50542216c57f8b03160a1fec3398699111a115a56cc209083210ac1668ad91fee3fe631e8d349fef0a84695c63d19b52b663fa87f315b1318e691863d1a353156697863d1a552c06104841908560b343fa87f30fe21ce41aa853d18e231346318c5518ca162456ccb0116061bd456c4c6d91d6212262acc6d0542315215dc7f70fe20aec35d4ff5854209427f9c49908b5) (ReplayFast.packedGroup 6 0x200446f874ca1771fd43f88b6506d642e63f390b391ba1d3215dc661057542be317842d0856011407c4b2b8fe218942168421214a2cac0d78a48a14b1fdc3fa864ca13f054c4ef4b2b8fe22cac58a8b270fe62d9c3fb8b630c5e10b421581f903fa090456780f9156e26c26a0c7f70fea08bc3264b2b964e1fd43f88b650fe62d9c37a8b2b160234e2595c7f10fe62d9c3fb866d16c52c9e5938b2b0fe61fdc34a87f521522c92593cb2b164e1fcc3fb86950fe21fd45b28b67162a427c37a8b2504fe424c102822f1a82337c3f8842b08320b3466382a115d92c963f987f7164a1a5284fc7f70fea1fcc38886350d1940563fa87f116ca1fcc5b3842708421bbc37a8b61866a2c525aec83511f22082595c7f50fe22d943f98b6716ba1bd45958b1496bb1fcc3fb8695050a019c33587f116c61f9c317861d0856106434690930cae19645b08a49010a26c40f382e909b61b2446788051032037404f82d109922bb40558b5c96c31fc43f98b670fce189430e84210832078c2e483c70f4a23fc402883b033a05541d985b11666056c5b04bd59006232a595c7f30fee1a54148842708422ca63778334964f1fcc3fb86950cd61fd43f88b6516ce1f9c315842d084e1084593808b1492003c0a98b2913be2c542b2837121561bbc009833496531fd43f88b6506d61fcc5b386f50cd61f9c315842d084e2c9c0458a4902a642ac2b289de964f19ac3fa87f116ca1fcc5b387e70c561894216842708422c9400881ff162a054c0d786f506d6277c524856521552c96215842121020a5258fc42b08422c7c0ff8b23801e0a6a58fc62f085a10ac210800d159607e4026807501ea017414c4acb8856108414d8057052d2ade0c682650cea01a404e8bf694ff1fdc3fa864d008e192a4edc7f50fe21cea4d4c1f10669253e315842d084e2b0c0a7417398aa05cc3f887f516561fdc59487f3165a26a458f8673129e2c8c3798d390fea1fcc370870e929f253c015862b0c5e113c3f887f716521fcc59689a9163e19cc0b98625085a109c62381530a32276c09e8c6901fe28be29f8136935342e44a7802b02e61fc43fb8b290fe62cb4317862b0c4a19d455b8acb213e26a42488067012228bc5928b23164e42d453f4b27929e00ac3f887f5165618ac21684270aca429253fc7f30fe22cb41e385c90fee2ca426d82e903ce1fd459587e7085a29fa592c7f30fe22cb41e385c90fee2ca426d82e903ce1fd459587e7085a1bcc2ae8a7f8e9a237446f87ff100220d440a88b3033a037430a81550376027c0b88a7e929f05cc3f887f516561fdc59487f3165a253c317862b0c4a42e433a867315962c7c55b8bd5090e124402c8067011202444d48a2f03ce0ba42e483c7164e204c3ff8835033a067c85785190ab2159459289db09fa40548584ab78fe21fd4595862b085a109c1b88ab721492f563f887f516562c8c2ae87f3165a1bcc3fb8b29217219cc58f8675159605cc3f3842b08421d3446f8801102a42cc84f8bd513520ba438b8b2721520a6a859c7f10fea2cac591855d0fe62cb437987e70e9a237c40088150fee2ca485c8673163e19d456581730c5e18948598491164f019c04489a903ce2c9a85cc17319d92ade1b78371156e011c4ed50b78e9a42d63778520a1670b9c1748ab7008a26a2858c62b085a109c0a950af82aa05cc3f887f516561fdc59487f3165a1f9c317862b0c4a10b4210852103561bbc517874d2156063c46f86750ce620045658b1f102a124404489a9215b0ba4593c4db01c105ce3f887f5165618ac3128b2702e6157428c8b229a33163468c500b85d2136c3644b1d87821e920b9cb270fee1fcc0b9868d0d1e1fc4312842d0842402c58e8a2f012206ba58ec66b0fe21fd459587f716521fcc59687e70c5610b421385c9078e1e9485588f7081a0dbc1b887ff156e276c46381530d92011c26b8b1ca0171fc43fa8b2b0fe62cb431586250dde1bcc80550ab878e17243a687a511ba429e47c88f6a14b054c4ed509f8c5e10b4215808901f1426e0148ce4964f05cc3f8894f16231bb431d48298dbe18ea205c807105105ce84d8b110fea18d43f9865b0cae4294387866b0fee18ac312864d0c96146403386ef0fe2253c2108419020a0c741d9805502e600fe01f800c82e705543f887f516561fcc59687e70c5e18ac216842702a6113c4ed81e506e215943a688dd11be1ffc400883511ee23242058173145e2c862e483c70339102e3f887f716521fcc596894f0fce2c9c28385bd08721e94590840b099e1b2284dc65b213e2c463f887f516561fcc59686f121362c445808c48a13707c433587f10fee2ca43f98b2d0fce019c1488acb05c60f14139886110c61ffc40188c711fa1e9430686c896232c4432c86350cd61fc43fa87f716521fcc59687e70c5e18942168421035e28bc2e483c70f4a23dc3ff88c721361c3c8358695163e07e42698ab705ce1b2284dc7f108421894216909a962318d43f887f516561fcc5968625085a108458887110dea429c624909b97fa06bc84d8a2f0202063c64750a983f21932853c6570cb618d4033866b0fe21fd459587f716521fcc59687e70c56189485281f105222b2c17183c504e6218c2908803164623f437985c30f494296213842108320cd418c831702020eca851d0890355427e3f987f70c5e)) (q (ReplayFast.packedGroup 6 0x3124083810118fb06ac52c480588c2316c3f887f713d2311c22b896d186e003463887f50fe61c443fb87f10c56187421384190db61b7c1af854f100931c63fb87f10c3a10b420c8303020205cc0ec8115155931a62138421066930de3fb87f50856109c009800f048e1932430c521066a2dfc4308b1688af1fcc3f887f71736189430e84210832015c029805500b2304422b83b30b6230dc5a987631729311e62d87f10fee11844f4896d0c5e18ac30e842d0856109c20c809f03ba2ab408b811503662e2c0b98c4718d20034009800f048e03dc4ef89bd089e02a421c8b7898d3015c02a8c7f17a231f2623c7f70fe2189421684210606040458b81ab1876041c52c4c0d8892192a185c30b040d2f463fb87f10856106404f829f05962c2a41dc1e5028a0384419c82311c22052402cb8b023605ca230c45f01fa2e9422f811100ce1fdc3f8896d0fea1fcc312861d085a003402b805300aa0164230817114b22ab45e88c0d188e05cc0948b8b0bd220140ac8157172a2d4c2d683010dda1c42402c7f30fe21fdc5cd83c70b92078c3f3842108320674419883b1012201441e88ff03821e841f0875d07662d4a623c7f30fe21fdc5cd83c70b92078c3f386250c3a0f9c623819d106620ec4048805107a23fc0e087a10bca1d742d88b94988f0f9c3f887f50fee2e641b387f317360f1c2e487e70c4a18740ac8b950b621d7422b87a1067623d4617c90510e130363f987f10fee2e6c1e385c9085a05c455681110fea2e643f386250c3a323c617815903722e542d8875d08ae1e8466388f506a220240b9887106ce0cea5e8c7f10fee10b40b88aad0fe62e6c4b687f5173218ac312861d0dde1bcc37a8b7f162e146c3768bd10276141c1a883010b622d4c22b815718f92f463f887f7085a05c4556862f0c3a13ec29f8b95098a05645bc8c0d1912126c6424ba58c5610b4213800f02a51186312842d084242fa22fc42d084e18ac0a741ad8fee1fc43178625085a10ac210848908c2017c031845f172a03d40d6817116f226f452c8aad015205646064b9f91ca2d9645c882696c7334c67882a1195d2d8602f800c833f0f1c0cf4b1d8dea2c725afccc718e2109c20c835f1a920ce40b94b338fee1fd43f9870f0c6a1a3a595c7f70fe61a3a593cb15115d205e41188e11165200e4018816962b241441e46f78fe61fc469c87f5173a1bdc5c04aed828a2d740cf48d391d6234a567c05502e1292603a800c93631fdc3f987f1136229245cd4acb81f226f255dc7f70fe61fc45cd89b11596003238ec7f50fe61fc45ce871d17212ade30a874d20aa22ca524c67715ad26c63fb87f11361277e3fb87f50ca526c6339867d15a925563fb87f50c5e18ac227864a90c31bd469d481b8dea0f04191874d10da23e446e46058fee1fc45b187f316ce19b45938cec86431fdc3fa82370c99095e12b8321164e1fdc3f88b630fe62d9c210842b05362b3c30289b1156e4274524460586422c9c3fb87f116c61fcc5b3842108560a6c56786751942095c4aa862f085a03d402e800d0fe242745248b270fee2d8c3f98b67084210ac190829b159e19d45fb8c47031e0404646425786422c9c3f887f316ce1fdc5b187f50c4a10b4215842104ae181414d8acf0cea2fdc5e881af149201a44d880370072194a302c25706422c9c3fa87f116ca1fcc5b387f716c61f9c315842d084e019c007901517a22e7c0a9867513be2b3c2b2837101021d344d888e705d2136c07083c5900e206a12bc321164e1fd43f88b650fe62d9c3fb8b630fce18ac2168427084200ac1e2815313be15941b882571362020403f8acf149219d462390ab020e1bbc5b042578fea1fc45b2842d084e00ac31583c502a6277c1b8856503ca2c9c3f98b670fee2d8c1748605159e022c52483c704ae2c5417186f5020e312212bc421164e10ac19082970fe225543fa8b650fce109c19a86ef0dc21d3431d88df04ae09644008aed166621ec1ef840e8c0b19d467643c58056109c21583210fe20c9455d824700022c9c3f98b670fee2d8c3178625085a108414d80f9159e26c433a8ca117ee01a40668a49184e06b415c825d02d20302192c7f504360c92190c32121490c963fb864c86431fd43fb83210c950b8e3fa87f30c56189438887170dbe1462139c2e30cea0f1413986c9203a2182190cb2b00ce07c43f887f316ce1fdc5b18325005601144d881e705d2136c07088130ffe21841908b1503f22b3c33a83c504e50c863f88325008e277c3fa8b650fe62d9c37a8320864b2cac00987f112aa1fd45b287f316ce18ac312842d08420c9437786f50de62c545af81f90c0a06ac28d8a9b80aa217e082800c8c0b18bc216842b013a026c02980f6864b2cac009806703e21fd43f88b650fe62d9c317862b085a10ac21390bb136203dc02986051492026c2e483c703f22c541b58325020e427a192c1e306491816317842b085a03dc04f8b2b00ce07c459387f10fe62d9c3fb8b630fce18ac31284270842021456782e30cea0f145d28bd104e6217c4318809100620f447e8153188e06ac3d289df027a05543028c69037e071454d50bb9656004c312842d0842032c85d81f9013a025c85fc055035542ee3f8862b085a109c58a909f06431fd43f88b6506d61fcc5b383c103e2159485d87ff10da0c8285ec40f10f6) (ReplayFast.packedGroup 6 0x53c4f4811510c205cc180871682db1fc43fb84190c3a044421681d9155a18ac3128427029e27a408b8b8b09f60eb42d740d3819e04443fb87f10c56189421684270022053c4f481171716034c5bf84fb0a31034e3f887f50fee2e642168427019e0444315814f13d20dc4317842b00ea03e44de87f317360f1c0f187e702e205b43ff8bdf176621e4069840e824304443fb87f10c5610b4213830d02e6053c090419f884210643338663076505ee39a863a824304544f440cf8fe61fc43fb8b9b078e17243fa8b990fce109c21080cf0ffe23dc090817b0cd62c743d28b29162d05ee0bd80750c5e1894248417b824201d43fb87f108561084302817b05362b544d8806f17ed05ee0908075164904863fb87f10fe62e6c3fa8b99078e033c3ff88f70b921f9c090866b0f4a1bcc5bf86ef1a69048603a862f0c4a12440bd81210022033c3ff862b0c4a18140cf880906ce146407f81031872063c626480980ea10ac213842108322fb2230c06500190d9e03a87f70fe225b4317842d08561084035806f137a2b5407a8299035b0174006419f8c0a1fcc3f887f717361fd45cc8b7f0de615740cf88a10b9214420cfc0750fee1fc421584270842106408489e9008626f40358bec82f7048412089de82f334d45bf41218fee1fc406787ff02e204845bf41718fe21fdc317842b085a01d407c89bd11ee20d43f98b9b078e17240f187f517321f9c31286f30f4a19ac0b6819f00d6124412b416d8fee1fc4315842d084e04240a989e8824318ac3128b010a41033e3f887f703c61fd45cc87e70c56189441088dd019e27a42b283710282042485b8b7e81a31f9c213842102f1033e315842d084e053c03a87f10fea1fdc317842d0856033c4de80f90082010c32940cf8fe21fd43fb8b9901a22e2c0678b1702da05c41b78121157d05c63f887f7019e2c5c0688b8b10f2078c3f987f10fee2e6c1e387e711ba1fd45cc855902da103c458862b085a109c210815302e200440bcc3350dde1d320b8c7f10fee25b44a787f10fea1fdc5cc85590fe62e6c2e481e300ea1f9c0b88aad0bd2185426a81ad04ad05c63fb87f10c3a10b4092817307ba0f945a98b0b017605e2090c42d084e18ac0a9802b0fe21fd43fb8b990ab222c440987f3173617240f1896d0fce011c01d8b5909b2185483e80df0bd22e5404f8aad024205c40bd800c82db01d43fb87f112da18ac216842705ca0b8416e8abf15aa2c2c652825502a600ec4a740d18fe21fdc43c87f317360f1c0f187f517321f9c093812302522ab40b9836707ce103c3f887f7019e2c5c3fa862b085a109c0a980d102da26f4020865282db01d43fb87f112da0b9417082dd157e2b54585803b194a095400640d18fee1fc40218047137a0b9455f40cf90f220fc41087f30fe21fdc5cd83c703c601d43fa8b990fce18bc216842b06d605b44f484610c0e15642b08b8b16b2117c0938129155a05cc1f3840f0386027c07a89bd01a21fdc3f8862b084e101c17280cf157e070c0238aad024e40da068c7f10fee1fd45cc84610ac22d642ac8b8b0c0e20840b689e906d621e441f87f317360f1c0f180750fce2f8c0938129155a05cc1f3840f03860b940688abf008e2eb2230c7f10fee1fd45cc836b0fe62e6c37a90b883831f9c3a6416d86d6078c2b28107028101d63f987f10fee2e6c3fa8b9900ce11844f481e50aca0dc455d8b1700ea2b3c03a88710fe21fdc5178aad08c227a40f2896d0c4a10b421081ab02aa01540b68c7d001a2d4c47a816f07c220245ca883d0bca070263ec7f30fe21fdc5cd87f517322aec58b86f5078221c44b687e700aa05b40068b5302de2e542de87630f4131c60f285c9020e067a03ac7f70fe211844f48a2f155a045c5c5811115762c5c438807512da18ac312861d085a1084623854f020a0034029805518fa041c61d81b31809311e3fa87f106a61b9c39d4abb80ea109c2108d41066a1fd43f986ef0dc21c3c03a8d4110e21fc43fa87f7173211844f483710aca1fcc5cd896d0fce18bc3158625085a108428c8105001a015402c81ab14b242ac3358abb090e1812427c8cd109d2bb60f28aec986f03ec5e8c05500192c86470882290e31fc43fa87f7173211844f4801310c21bbc1b885650fce42943a688df100221ec46d880910e20b8c5178aad00ea08245e88173022a0f9c19d48618fe61fc43fb8b9b0fea2e643158625084e10844304a2f88ae1fc43fb896d16420034009846113d21fcc5cd87f5173218ac3128427084228bc4304b218c3a10b420c80fd02020762517c2e30dc21bbc3f887f50fee2e6423089e906e215943f987e70c56189430e842d0832000c00790a50e9a1c3c4aa88dd11be14643ff8801106a21ec5e8831d164228bc0ec4b218fe21fdc23089e903ca019c3f98b9b02aa05a45908a5897a301d43f887f50fee2e6423089e906e207943f98b9b0fce0c041088b5316160ef41ef840f05ba0b644de808115a92b3e52c85c9020e067c5ae8140900b21ec2074457885a014c56740758fee1fc44b68c37100a01d456140778ffe42ca03ac7f70fe61fc4216842b0832015c029805508ae0b2c0b88b0b155a029c4de807700ea181434a89b119b62f4465f48058fe21fdc23089e918b6311c22b896d186e00343f98b9b0fea2e64312842d084231c458b86f5100a))) (q (q (ReplayFast.packedGroup 6 0x4401586ef0fea2e7403a87e7085600f401c89eb13820dc42b282e909b61d3446f88e1102a2324070900b08af01a4335829b15ad048637787f30fe21fd45ce87e7085a18bc31586250856109c0a989eb18aa04840888835089e033c85284570006004c12386e106a21c3c09b853f0a31115e3f887f313d625bc216862b0c4a108461b81ab14ba04245c0851901fe14fc00684570269048662a862f0c56113c41f8c550fe61fc43fa8b9d0dde10b4213862b02a627ac1b887e70aca1d3446f88e110f622cc0f280750856033c852801305c6091c3708c470e1e0484421871d165a0c041088b57161e0b7c1ef840f07760ee452e808b15ad210e03a87f30fe21f9c21c84fb16fa2e5c26785e10c2a16fc2dd8a5d011a2d9a41fcc550fe61fc43fa8b9d0dde10b4213862b02a627ac1b887e70aca1d3446f88e1116607944b780750c4a10844aa80cf107e10e45be84cf0dc21c3c28c84fb09fa2e5c00685e100aa18540d585bf14b920fe4aa80cf0fe21fcc315896f0fea18bc312861d20f61b84387863b0a320414006850700b2015402985b10cba132241ec62b0c5e113a41bc36f06e22b0402389ea9027091c85242578a7e04d20bcc7f70fe605e430240cf819e1fdc3f988130c0a1a5412b48138c5e189424484910cb22caa38ec7f30fe21c744098b90906b07941b8856502822e7c3a648218db618ea067cb01019d204e08d8c74819f1084218842b019e0a6c404c683100f1b8431d40d381a6295c521815d1415034e0698a9302b22d3a400c6df0fff10c431d47358cb2124238bc43101fe1b7c56c455d8fe61fc4312861d0b6216b432b86e90f09117e403884286cf122434a4257936233b20cdc7f70fe6196c347417ba03e1b22069c15b02ae2aaa067c42b08422c9414d40778722093a03ac7f70fe21894216842100ea01dc0d78a5880ef01d43f887f70c5e10b4215842708421064067811101a603e441b89bd13d201dc302806b175a04f45ef41798d2a26c45fb4117a1020a6a03bc62f00ea01dc312848881a701dc3f987f10fee2e6c03a87f517321f9c317862508be27a42b2837102f21bbc0698257091a19ac85540d382f2078c3f987f10fee2e6c2e483c70056034c5bf811702f6067403a842b084201bc56a819b16020a6a0e0c2b90429066e03a846d02f22c0459241798fe21fdc01580d302f105ee3f887f70056034c5bf862b0c4a42d441a87ff11ba1fc43fb845f13d21fd45cc856506e2070208bc077019e04443fb87f10c56189430e842d084e10640aa81d9155a055c0ac8b53172a16c43c0880881a701dc06781110fe61fc43fb8b9b078e17243fa8b990fce18ac312861d085a109c20c86f30aba034c0aa81d9155a05645ca85b10b5a1d7427887a111f62004451850f02121c5a069c7f10fea1fdc5cc87f31736033c08883c70b9218ac216842702f501de06781110fe61fc43fb8b9b078e17243fa8b990c5610b421380d302aa01dc015811716fe05ee38b855d03c60dc4084814516ba066a0b8c0a9184d01de3fb87f100ee045c5bf40778fe21fd43fb8b99085610642108427019e044441b89e906e215943f98b9b0fce1bcc03b8170822f1fc43fb80d3022e2e542d281218c56189428c411781a6018c06781110fe61fc43fb8b9b078e06344b687f517321f9c315861d085a10ac2138421083215ec08b86070c1217842f285df16f22ab45c581dd013e02dc05f84b3137a2c2c2a6855305ba040c372871903121414090883713d20dc43a5873b11ba0c043ff8b1710da1bd408383228243033c08881e30fe21fd43fb8b990fce18ac312842d084e00ac06f814f0a4220544f486ef10020dc446f8748822f15ec0698063031a045c0808188822f15ec069806302aa033c088818d00ea1fdc3f8896d0fe618ac312861d085a10ac2138421083204041d5818303ba053c08b89e9020e042458b8b7f06020c240b9811b171605ec09085211602067e14a868e82f71fd43f8862f0c56189430e86590e76154c259849108c90486069806300ea1fdc3f8896d0c5e18942488468822f033c08880750fee1fc4315842d084e053c5ef811713d1034e067811100ea1fdc3f987f10c3a10b420c81d9155a034c5ca81590bca2f9422f89e9022a05cc08b8107162e0484649866306021e22090c7f30fe21fdc5cd876306022d4a08bc7f10fea1fdc5cc83710aca1fcc5cd83c70b92078c03a87e70c5e10b4215819b106a1ffc41088b1028a185401580d51595034e06781110fe21fdc315842d084e1c5c06987f10fee106430e80cf022210b40ec8aad0fe618ac3128117022a2e2c0b9817b02422dfc27d85af0a9e198c39a878482f71fc43fb80d3033e05ec5bf8121821230ea069c7f10fee106430e80cf022210b40ec8aad12da10840ab8b530242204c5bf845f13d204241b3875d07660194069800c88bf033c088845e90271fc43fb84190c3a033c088842d03b22ab40ab8b53033e18ac213880982f61c5e0a789e882f71fc43fb84190c3a033c088842d03b22ab44b6862b022e04545c5817309f605ec2a741218fe21fdc20c861d019e044421681d9155a055c0908b5286cf1fcc3f887f717360f1c2e487f517321f9c379855d0f4223ec0b6c80111461442069c7f10fee106430e80cf022210b40ec8aad02ae2d4c0da87f30fea18ac21380d302da) (ReplayFast.packedGroup 6 0x13b407a46538e1a17543dc460d8fe60dfc384875a8b8707ac0d7456184a641b228dc42f064e0a52279c6e7020a141a26bc3c70f450dbe371903c864b04a41bb80e885cf15a42fc84df0c650b7e32a86c0833f185459381c282f305e44d282df137905e617482dd161505c63f585c30dfe1e920a8c3710aca185440b8140822f016423240e98ada053a021c0e90472013201ec421084e1894315842d0fe21fcc4b7803d008605e402e811702a227ac290819f18822e040d78a5d021a2c6419a8011129d0546620803d0fe61fc4216862b0c4a1084290819f02a1045e01e87f30fe21fd45ce842d0c5e18ac312842b0842067c07c89c103ce045c08890b113d60dc42b2817111c2208c0a0852102a306bc19241178fe21fcc317842b085a067c07c89c10c56109c0a889eb022e2d6c0188bc4822f1fd43fb864d0fe21fcc317842d033e109c315815113d6113c02187f5173a1f9c2b2837102e2238446f874d02f2017408b82e709ad045e317842b085a03e402e86250c3a109c2108419048e0ae406080c503b212cc1d58489022e0972173c03d0fe61fc43fa8b9d03fa34d432941718fe21fcc317842b085a067c07c89c100ea079c021809f0fce2054464812102e2402a0bcc179033f1fcc3f8819f0086014c1b784210fe21fcc312842d033e010c029896f2145067e007801305cd05e601e87f30fe210ac210819f02f2004414a86f915ae328c5fe826b19bd05e6312862f02f21224021805f0fe61fc426bd09d06df297401e87f30fe225bc31586250a422e046208109129e27aa0bcc7f30fe210ac2108b6706de0a6456b817900de427452e436f8fe6067c3fb842b08421a5414a82412149067e3f987f1085a18bc215842101f227040cf84d706de0a6226bc7f10fe62d9c56b806d02f10dbe3f887f3033e10ac3fb842108321a5414a90931a820b345b18b0e833f18bc215842d01f2010c3f987f70c4a108420c84890922017c32c8955096603147ff82cd1a82067a1b3c2b904c50c965c0810914b901e614a8366808701e40218c5508920b9e01e87f30fe210b43158625084e108419a81530df2148458c89eb1892042c5c041ab8cb623a20b8c0670fe61fc431786250cd642742488a5d00d62d9a0b7c36f044d01e602187f30fe21fd43fb842d0c5e10ac03c89c1181a03da03cc04300f2112403c8011019601ee120804c80f301ec00980791881021e3728c6280f31fcc3f8842d084e18ac0a989eb007a1894043807880f71fc43f9842d084e18ac0a989eb007a189421081af02de01e641a8a5c808701e43f887f30c5e10ac216804301ee27043128421035e01ec52e416f97be2ecc0668c0480f31fcc3f8807914ba18bc215842d008603dc4e0807b8fe21fcc21684270c56054c4f5803d0c5e1894227852116b62e040188109176501e601e87f30fe225bc315862500f605c4557807902de00320b8c03d0fe61fc44b7842d0c56189430e841903ba076c61b816f811a022c29086f715ad01ee3f987f105ce2d6c317842b085a010c07b89c1000600f43f987f112de10b431586250c3a109c2108153035627ac61b810302de00c428d854d172e2f345c084f3172101e63f887f30c5e10ac216804301ee270403a87f70c3a016403c807b098a2b5c34a8b6716fa19dc0b842e7808620f2043c7f30fe225bc21686250842422c0d540438fe61fc43fa8b9d18aa20dc62a82e70c1a1fc43f980431382079c01580871172206406f84d71196233447187f5173a1f9c1928ac1008e09044f585650df21d3226bc0750fce1b1c38e8ce4810f1fc43f980431382315430682e700561fd45ce80750fce214446786c70d2e135c104823715820dbc112404398aa0b9c015803d0fe61fc43fa8b9d085a18bc21580f5008a010c0338ac113d60dbc0f28565010e15845c086f715ae021452e8109107e05141df8827163222e4634885103e2089a37bc7f10fe62d9c01e80750fee099433b86950ded158601e8d34810f1fcc3f887f5173a1594033803d0c561894044808715ae29741e18561107f04242e28aec8c1b00ac01e87f30fe21fd45ce8075085a18bc31586250856183c30684db09a627045b380f5008a010c044808700ce2b044f58ad714ba0dbc1e18aed106b04242b042e780ea1fcc3f882e705d22b0402289c08e3b1fcc3f8862f0c3a1a5c25084cb16f9135e317861d0856106426b46f9807a1fcc3f887f5173a18ac312842708420cd4290865396321be45c045618a422e0226bc4cb05a61fcc3f88b7d00ea2c3c34e87f30fe22df43fb8b0f0d7e02ac6154457919e0b8e45c881882430ba426d80dc807b1bbc3f987f10fea2e743fb87e7085a18942108121007a315417181af14ba135c4f583710aca1d3446f88e1102a232422b90af0c99115e0f1802b00ea1fcc3f887e7085610844e0804905d2136c805824108ae038226bca7f02410b8e09087f30fe20b8c53f89ea85c7019c090802b0dde1fcc3f887f5173a01d43f381e506e215943a688df11c2205417190ad13810b8e3fa812118aa1fdc022864c807b048401586ef0fe61fc43fa8b9d12de01d43fb87e7085a18942108003001e0b8c0d78a5d03c600f45ad865309ae158401d803713d627041b882e90e9a237c47088151192038480580690cd62c7c56b403d8fe61fc42108625085a003c0d78a5d03c6)) (q (ReplayFast.packedGroup 6 0x233443148a991c222a2448c8f9112120b6460882c8c2b22ec30a48b1916a1852457c8b30c2921fe458861490fb22bc30a440f90fe103a411c87d081d06fe0f081be81bf079c06f41c383c2070a40cc08b10451c763f8871c8ca71fcc329467783de20622b0c1ef0ced13ce21a84f281d307b407441178866045a1e0c3cb0ac105c61e0817080870044021412183ce0482549c7ef201529fe272906a81f307bc07c40f383de03ca07bc1ef01ed03d60f780f4835307ac0d441a783d6069a233c43308cd07760f481dc83b307a40ec46d98fee1b62281c4350a05140621a8500887b10c421e443b886210ea282c4350a09141e21a850688c710cc231446b886611aa0a9c1ed02a5053e0f6814e88cb10cc2324469886611a23dec7f30f791f963f887e48eb71fd43ad4a7381fe3fda0ebc1e903ad076e0f481da8fc71fc43f147e18fe21f823efc7f10fbd1f763f887dc8f771fcc3dd47b98fe61ee23dbc7f30f6d282e02b8b18864b07b419249eb8ba241ca4d8c065205521ee112840f10f62136470884c9103103c30a9059110121de43b840e9343103c441888092d30714061490580a6038c04b443f886210fa47bc0fb038a425221fc4bf087d23ae02d88ea91931494432c587099b116c263d03309f10b56266861b098d0b3e167841505a906be46481af0cb6341c31e88651a19232619081af0cb600a465f863d198e21965808ac6885b241443241af962206ba15dc2110c9906be5558ad506420aec0d78d151a1634443e088c901fa10b403284330fee1fd459548c99a22109c20c835f152605ca216c1af057634546858d110f8218ac30e854b1a061fdc3fa87f10c5e18942618cff0b5629cc2c38b89183a25a44d0805d167106be56a83210c3a189421686670b5618bc15d84c30c6e18d40d788c9141627aa216cad5085a0c863fb87f50c5e18ac3258321089d10b621682bb083210ac169861d0c5e132c31288f7086601942358b0b04c523de21682bb083210ac169861d0c5e132c315854b1362351453f8aaf11ed26c659488c8885b10b4317842b00ba2bb421989b105722c5c1b3825f042a0c345938237001a030404080f8936326c44648aed086601743fb87f5161e2ce607e8b2ba14a192c317862b007e113a587c61d0c56152c4d08b0f086618ec3708b2b165b1f0467b4b2b807a1bc45af4aed857618bc30e84c315da2c5c1b38b25164f10b430e8419164d2bb6312861d0b5618bc15d84c300ba18ac2a588c9165229fc69489eb212e0eac4ab8aed04c12ca630e862f0576130c505c029141529ce68a8d030fe2189430e8cff0b5629cc2c38b72964f0eac1a881d8964b017415c80c886cf01741b349af886626bc2354ad58fea1fc4315861d15a92c7e3328b1e93d718bc30e84c31a52425c4f54aab8cca2aaa4f5c61d0c4a16b4315854b1a5234cc53f89eb19252c7e374863a962310d4588488d8eda40c44464b198cb60a141304aaf94e612646104a0b8c4a18743ae85ab0c56152c5578cb70932282a58bc2b904312c3e3ae87f50fe61fc4312861d171a2e3c3b0875f16862e14585c3ab0b5d25be15c863b061e0862464c2bb12dd228e45188cb11912bee03a87f70fe62bea464c7f30fe2232257dcb390ec22dda578c05d019106be030842d0c4a10ac213842108320eac080831d031606241af81c5001a0b4c12e808b035d2bb60808625084206240068ae78116170a556c00f186d0aee3f887f70cc21aec16082bb15ce2ab46084ae78fe21fdc33086bb0582346a56cc58b09ed2b5e219863a95ab1b9c7fd873a95571fcc3f886eb15552a7e2c584f8936b2a7c05389b495a700ec099494f9a4e353c4a78ce0959f10b4317842b01ee003c07a4acb8e221482560c5a508d52afe3798afa91af230446b48ef918223ba55dc9a5015229d253fcd1514fe353a557caaf19952ab60118cb294e72ab45398d0a955f32cc2928cba955b127c2508cfe95570eb43c24a9399660ce462f4a7f8a4a34ca539c49b1a3d25b609a896d01812976040829a94b3296468c8c8a94b3162c2c38c8894af189430e85b1020616aa517c7f70fe601d45c987611691282e3f987f116da2dbc3af8b6891bf1fcc3f888df11962d1c3af8b4493d716245b449e98f821db24efc58d08b5237e3f987f111be2d024b6cba5085a18bc215896c936300a466749af82fa03224d0c9a1136234424d0c9af134127065bd8af50d362dd247bc7f70fe223dc57849bd84d6093a4d8cd030a52317a4d7c5250a5631924d1c35102752686698852718e9266e3b6901b09f125be0148cc291e703ec0e2813a90bb21743b6887511e525b601a80f8913b22b444e84f892ab2b9c3b08b08929f1fcc3f88af915ee1d843af901291f71f0435148f796de1a6c5b548eb838a032245ec8eb117923a6249845a91bf2e1c3b08b8891971d943b1803c9193228c5b9876116e1228e3f987f1166e2cf43af8b3a91431fc401e8b050ec62baa43cc699134602a4539487188e609bc421486d959a1d845694861870e15ec421d017049d20fe34f869d00e920f64cd89af015e263241bc835132202bc4d04835815202ac538482783c604241b681448e071c0c31d482387ae170a40cc2f501e9205e350845509fe230a38ec5f50fc91bfe2fd854a8df30d3418e83f302651bde27285cd0c651b1e3f786c68cef) (q (ReplayFast.packedGroup 6 0xc6a644c63d013a0a74620865d18ea3e747a286dd20de0a7c002800b1c3e2b547708589191e322422c849308e637845db8c9380363662647c88f0ffa30ae1978c2a991b41543a64c8988b616247704c8583960d7a63fc79b0b7a220263ec63d1f6531d604e829d188219ac5c38f4d053e389c0218c6980363682021c44909fa010c36c8c6589c210ea631c0c90bfa04b42a74c5f80323a8262acb1d189318f47a74c41845e085261dcf2f0f9d30e607e8ea09857081c18d8b7384ca2dca613c32f06310cc61988204902f11cc6ed8e190f0f004c564467184de01c227ec2410892193a04ec63f013a3c3c61584990cde0a8477c829d042a08dc0df446f8f0e223a0dfc01d1af102760df863f1856027431e866f1936327c78c84930876041440b409d88de06fc374863f18560a7415182150c7a326c64f8e111e32027421d907b0ad2205c22086490a7213f4338409d897a12ac082809c8cf3006473c409d993e326c613809d0ace19e2338c6330f521c3a237c1bf0c7e30ac77c82a10cde124c843843b08de39e2337c6710cde19ec350824d118b1ff44624c2b8c7e30ac78b4c378a7e421c21e84df013930ae45d81be813b10f424e84450b35026604e80010131309e64d8c9f18431ba428285030a5e166a606c78b0f0a0fec38e4bad86f21d6a5ccc4a9172f110421d4b67820a0c6a0dfc1bf0c7e3c4a45dc65d1ff9205e3748441088a166c24e85050a7219e628a86328b3716442cd8632893b1ba42834471846a08520dfc1bf175a18fc40b849d117639e433c8e7908e2124c21d846f889211ba238c4710ce122ee5ab8b291d95127631f849d1cf2309c33cc0271e1d127640b863f1e2e2f9432e8bad037e2d5c7658c9f1936309c7878023093a384422a82c7110e222c10a821911a6226c6108375066e18e45ba88ba88e30a7423841bf8c7e06fc7878bad102e19e476588cd1132009c42b8c0d1cf119e631f81bf1e1e19e459dc0271cf119e65948816868f08d41a38216893b124c24d8b3b1c2106fe5d68817184e06fc2c488cd112e226446988571112116c33d8b67049906fe31f8817175a309c0df8e790cf619bc238829d172d11c610a823708df00646bc41bf8c7e11cc6eb8431102e3b2c71d8055175a309c64f8c9b08de11c461b80fb001e35e433d8679173230ac24e81bf10ae093c1268387053a0a8c10a82191c220dd41198357038a10bc535c1a1030106fe0078d791d9603ec08880551932327444c84f509f2005c285857b1c2221f447b81c5162a1ddc0c181bf011629aa615c88b111e226c3fe84f9049e005c2bd838711ee38425d6c63f102e148c2928529175a30ac787907b092639e460e8670984f18fc6134bad8a521494291863f102e11447878e7920f610f424984df18561a5c2248445175a3b2c2c4845b111e1ff4606c67b181a093a5d6c0fb175a0d1c0a98135038a07242644c2b8c7e14947878c278862308678b865d17312bb602d80fb15da07140c1885b031a20340394c1d853a2ce2606c3871655301627086d896cf1a7c14e8b670e4d2ff622d8bf7a06613da5f2c2b317c708cc10a4bdf802e38225e6c18303d6068c3194bb38a1a13d25d6c217026e08d40a94b598b122d625cdd03308b5205e5cd8b8d0c7e3c5c1508bad0ce2124c24c8f0f102e10ea5d6cb8d173618fc78b82a1175a19ec3378b97849a215442d88bd200a2e5c3504bad8a461494787843d102f11243c4c01b1af119c622a8817111e19c43c3c7fd049915fe3c486350f0d12762bf849d08b52e7e00e8d6697372e6c5c644c7898e1162420c841081d2e7624988ea973700a431f8f0f0cba10c45ccc63d20de3c62555caab11b12e5e22984f89727193c3258383172315ac3ad4b8f802e361a5c6c63f1df12e2e2c48ed6970f1bac32e87fe970b038c0264b818a4614a483d849308b611542c484731dd237a447c8ea096ff0fdc2174b7d80b62dee0e280c096f30e6418d4b75873e2dd25bbc331045608125bac3a9085d2dce1c3824e96e3237485387a096df0acc5b6c22904292dae32e900296d303340384b67866e08625afc45b16bb148c249907a96b7162421d843d0926148c5acc45b206623325abc589206a23325a9c2c704292d1e14e824c968b0a7410c4b43892610ea59ec6dd0f521e2a59dc2c711d52ce61a8821896571bac07e835106392ca61a89098964f09941034b1d8cba2c66218906e961f22dc4854b0b866e1c92576c8eb11ee0a741c3825095ab0cbc56048f9886223e2560c6eb075e2abe080831a9557401427a49af80b603ec00648f9802630da470c6eb01fa0c72466c58909f123065ea88b091771c9c27c87bf0af61e3205ec4350179146e1e8851a9173018c4d748798d3e21e20a8c1e502a1206e3f5881a916b1fac85548b3886a419a139c7eb04e522b60318ac0904f157c41346f981fa1be226bc7eb09ad220e3f68b1c90eb0dec81f474d8fda1d323a5c7ed0e9506760f1819c8f9b1fa43e647cf8fd21f3a3e5c7e90f9503660f380d881b7079c06d47498fda1d223cfc7eb0f3d03860f380e081bb079c06e46c58fde1b12364c7ef0d9105160f28144828307940a0414383ca050a3d0c7eb0f411e963f587a48f3b1fac3ce47a38fd61e8a435c88310d5210645c8840906321d4418480f90ea203a417c8ad105d2036456880c90c7) (ReplayFast.packedGroup 6 0x21c1a985ab16c62282581c69b16052b7e56f885a93832c1c3fb87f50fe2270255fcb0d0fee1fcc31a868f0d1a18bc3128abf09120a448064abf8642338410a8b0d157e318c3fb87f30c6a1a3c346862f0c56189430e8481182a1ea41518cd304fe4032670cabf18c61fdc3f986350d1e1a341908b8b0c5e18ac312861d16c632bc14282a509121ea403284b319c12c363708cf4957f33943fa87f1161a00f431586250dc21bb467a8517157d33963758ce499ef01841d8826299cb33ec63186e716592c0e3b08b02982b017c25980c5215e10ea571c42b084e108420c8c1515c632aa670c6ed0c3a18ac373832120f6153c07e86eb0fe61fdc31a868d09021a3c218862508561084235800d0b5e32fc14a8cdf83f6429265fc3ab04c5318e5c58cf095ef1fdc3fa84390c952b8e15182a118210c8684d8321195d24265ea890894af1fcc57b87f115f2108420c87610ebe2b8c57983b314ae05fc0064b07907e1fdc3fa87f1160e1a645864c2b8cae41ba03cc7f70fe618bc312842b084201e260cc65900b2120423341af8cb206bc3fb87f50fe618bc315842b0842192c347868d0c9a113c240824105292e2e3fb87f10caa1aea576c6550d712ac635b87e4881b079c45888af10062c8406f840d0289265e2e585b091f30bc436c489d859e0b441768216902f0ff40ed4047808e0e040a947a9982e3064319466f8036205a263c6e90b4e040c2824043814a0274021822f042e310414e84c7197e19bc00884991b3200641a88e98898f3104117821707ee0a7434b8719185632fc337800100260044249843b20f611042228325098e0ac407c80c30bfa04c42a744c78cd6114424582491ab20b446e480f305d609bc239899713aa00bc5584043814a1a5c04e866b1856131c7a48e23054219bc24c8f970086333a263c0a50c7a02743d4866f0932131c7a28f9d192619ee00882411931131e05287a90cde124c83d843b0a461124263867b16ae227400d8d74913b027405287a90cde124c83d852308761124263867b088a11046158b8b08b215ec63188f900b61c6444e806715da153c2fe8cdb8192030c634c2ef01f1318e00d8d589717027444787fd049a23e6137889d8036354447c8817804a35a2263c431014a19bc2498c2b013a38646c3867b16ae3b5c263857b102e09bc6ed801319b5205e00c8e8511f22bb46ed467b8cf6114c126889d10b51ea6052863d013a0a847a787a91e8a149424c8b5915aa3b5a405c0271d091ea60528c2b0542386414e8697013a1c6421887a91716124c83d843b0a4611144058b571dae016c47580c9039a153a405ce1908e6205c6348c628f530294150866b013a30ac70c86970086361c218863d1e9e1b74656824916c60a74442888b1016226c66f8ce11dae16244668b5b09ee148c22084450a1241ec25e86330f520cbc38a4ce180b6006474288f9038a376c060826f019601c266fc88b113602946158e19013a205c0018cdb1dae233407e85291d09336e4d78cc6999f006c6ce4cb3803600946b54b8b88aa32240098b8b0cd632cc47c8ccb9b0e331e00c8e84998703f418d4b8b9716116a65fc6970cd609241178d411882085c1018205053a0bac1b983f707a219bc168842f0532124c0f481ef00a6030a65dc05b211132de2ff84c2901f203c4474c7d8dba309a615c49f054619ba5c0c1330ada054a585c7a1214e41a2052c09d014a31f458580030022368400e8da119e233bc7cd8c3718bd2c2e04e8c7d014a1ba421a863b0c7a2e047e081050f021ddc615832f0e22127442a83190e86148c4698b0a97032e047e04cb38482112427e820308760bdc6024c7d9176029263ac5a702061272634cddb00a63862615c10518552e061978b66953710d454d4b7f886a4212338c1d90191029605286711f612c761e882eb085d19c6052867118fa2c745bbc0291f2d19c632e80a5013a19ac22882491e922f9462082c516ee31f2052cc75013a02943388b7f002231a25bfc09d0c7a3f0464c824118d119c604e8671002600446f48da104de093442d84ff200a2dfc00e8f9a96ff37a4137809d17022dfa338cf4d045e33c4102867104052dfe4668ee91bd23684239801709f2115471380190af6124c5768ea08ce30f446778f4d1882085c175837316fd029633880290149323e36e870d0f1502963388c75013a18f40528c8f045e0904651c01d1b0d029632e8005002641bc6f58f4f08e6310416380a4991f18f404e85250046323c64c8f4f058e38a2650c2c7188119c632e809d0ce22e1c31e8f9d20de001464c824119253276218900298ab006c6d146718cba31d404e866b08a209246508c5517ca08bc6a082c7058a2ddc64e8013002219c264ec20504060c9c1e886eb20da10bc31d86270c6207ac0f7800919392dde6a0822f20de0024002820504062ddc1e8906d085e189c31881eb03de327624380948ce33274052cca304de093442d880d09fe19c422a863d014a38a2651c63d1bd5328604e8c4118ab31547a24c9d88e6372400b8d50991311cc6ed4b798dd60cac5bc4c75991231d464e4c9f85ee1b6264ec29d1f2e00a404e8c411e91322604e829d18ea32247cd802918823d3264cc32f04093226644829d0a4a00a4647c63d013a310432e8f4f0dba41bc0058ad51dae23345ab88990cf6215c1278387065e))))) (q (q (q (ReplayFast.packedGroup 6 0x15e40a749db8d021aa436c49d98db227363dd865d138341bc3de49bf8a9241ea382c70507aa18ec32e87ba9373015c12f83f104c126de36589b507fe1ae24dac6cb0d79269e2e685d30a09261e32a848512f31b2c348496d846a0d2410b403d807a2c724aac03d186d253e01e8bcc921300f4610459b807a166a482c03d16e91bde01e86f685cf00f4173451b807a146a0c3c03d030d21d601e887491bf00f48384633807a18ca217c03d085d232e13c825e914700f412f8215043209e41ba842e9143198c80448938c1e2aa2441c1591481217632f863a908f2ba4575875f15c920fe854829690732424363481b896611aa404c5ef07da41d23fbc6e320811fd65238a9902ae2cc23f9c26f20711fc64f78a6902b629923f3c4fb0b591c86071804a8d9319941d88260807b1b24563803c8d9300f4580863d19e900f601e8cec8cfb23b442b824f0cfa1daa317c39104a118ae326864b0482113a312c05b12d118763328cf68c1f2d340ab8a548c0b0184080818a8abb14fc28344d38b1a0e4480944cf86a204ca23bc00f120911be27f884688ab162427b44538f82266a215c0630b4a11a2213ca8914f6046c4e7442180ca098220cc08301f11026032826286431e6c440419b84fa004c10140bd802202f20b8c7c10e4104ae8088454817b08b4101403d8642066c21881711a8210248068cf5101204ac3fb87f50c9611245e2864d007a05c410887f30c5618943478b330caa146405e801918b510260cd81711a82403c0cd803d21261fcc3fb868d0c6a1fd432681710422192c224812b0c5618943878519017a316c00c8bc48337196c09587f70fe618bc312819b0d1a0a1424441af8762282a0d5c6550c7505e6237845482e300f43fb87f10856106416682cb0caa12fc35c412b835e196401e842b083205e409581ab02e104ae806812a833b12cc60c41798fee1fc425886b8825704ac67a417390ba09420b8cd41059904ae37080798cb22b5a01ec03d0cb201e201ecabf064210c401e810d8cb618ea068c65b050a015c12f4087820a141a01ec03d0cae01e655f87ff064100f601e8cfa80eb04ac0ec403d971633c40688075007a2b8c6238078807b0c8401e862f171618740688075099205c4080810d0f821d743fb87f30c4a05cc34c8b090ebe2bfc2d5817d010e21e46194173864218bc5c5861d01a201d42648101007a1f043ae8abf0862295c4a7845313b60d4c20441718f821d74312861d02e205cc34c88a3129e021c2d541738fee1fcc4aa4171907e1a6c57d40d1807a1d743fb87f3084210641d9855d01a2232c3af8b510d362ba2068c7f3145e1a6c5818ae4819f000c0ff831a80eb2afc19084310fea1fc4080805b001a01d4062807915ee1ce203ccb2d007901d6317842b00f100f63ae8abf06422e2c317842b0842106406883b3007a01d45bf80cf00f305c403c801101f105c63fb87f31071033e3ae8419084203441d9832117162afc01e807500b6040406080c502fa2bdc2834075810e1d7420c842107660404317861d0992421c0ee8075060208640b9810d019e3044619833918110436218862f085603d45678bd080eb187420c81dd0c5e10ac213831906be085421d8075019e011407b40cf8fe2033c55d8af8819f1fc441f89b480eb18bc31586250c3a1ea201ec75d0832108406883b3033a0c04312861d0b56040401e8075064210c433587f70fea1fc431580cf013e016c006845300ce146423b8083011a05e40b886c91526183c4db89a7137e261c086836b103505c646788c705c6429c09089b702e2269a23bc067007a01d433587f70fe61fc434a86050102171c26981790d92233c449847688a71fdc3f9862f0c4a122403c8cdf0d29079601c80f8819f040401e8321171619ac3f8862f0c56189430e84c9138241ec0f2854f06a62b8c2048b0515b62be424480cf0dea18142298d2283cb270401e80750fe21f9c1a8812902622b8c4ec8a75160a2b6c57c81e50aca17b42de8883099e204e853887e833b1d7420c842101a20ecc0808abf0642086418c8409033a4292204c4310856109c02a800d0026003c40940d1957e1fd43f88cd301a21cec18e87fb020203f445040d199a61d7455f832108622e2c3fb87f30c5e18ac312861d160e25b410a835101a216ac2a7907b09922284080805b063600340c4840903392286312875d0c3a16ac315854f11be1fc452c8b4f072232446458529189903464b68351064208546698abf08622e2c3fb87f30c5e187420c810516ce0674068855d03b2228441f88a30992014c060800d107302042acc0830d29034610a819d0fee1fcc54d80d10813022c046869481a308540ce80550c3a10640c4818101a207720cec7f70fe618bc3128489194a1a52068c6250eba18742d881550642085403a8abf0cd61fd43f987f1084e108404f8b7f03fa01e40338ba5066a1c3c27d907b161a02dc0b5819d01a226e454984570241067601e80750fea1fc45aa8a5b137e0e240ce40d1807a01d43f8855901a210241b889cd12f206762e4819d15262f5441c40d1884e108419a86ef007a01d43f888b501a2261c4718bd515252c3602d818100fe03024b6cb0719a61d741908b8b0c5e189430e842708320d7c07e8caf054222842d885ab210e14fc264805b038a25b45bf4b0797161d7419086250c3a) (ReplayFast.packedGroup 6 0x7ac31881ed01a61fa43b0875f151626ac5a68a3b13ba17bc2e4813f10820b8417482e505ba21b45a48ab9108e327c32286470d5e2d2c5978b370aca00c426c80a911621034401818f01b521060f58a3b0c4e107c3ae87bb169a17241e381e9151617bc1f681ed13ba07bc4d587e903be21044d088e710f62d2458a8b4b0c862cbc26c856311012c56313841f0eba1eec5a681ed13ba1594378874c90f7077c4d088d103de20cc4d5484183d22a2c2f781ed13ba07bc4d587e903be0db41b88ab9169619145a484db0c921b1c59788cf0ac622da09fc627083e1d743dd81e903d6034c3b0875f14762d342e483c7151617bc1f681ed13ba07bc4d587e90c3e077c31884290d2e1b645a4869b05d2136c34c8847166e210443d84c30992027c86788b110fa22044018b1501be04fc0e150cf8ab6158c5a08439165d21060f689dd03de26ac0f48a8b03be10a420b82cd05a2027c4208b1b04222ae4017836d1a0b037c401882290f7189c20f875d0f761d843af863108521a5c36c8b490d3207bc4d582e90f8207a454581eb14762d341e383ed03da27743f481df082e3414169820910f62ae41088b1b022a0d9443b8c2f067d21ee174802f06da21ea682cb370d2e433431884290db22d2481f82b90cda34140148cbc908304541b2884103851d860f481eb0eca1d84449475f83d207ac3af888391062a42866c61f0c62017403284c8a197002c31d4bb38a4a2eca864cd330c652cf62e68b3ca18f174454d50c582020e5c18d50c3872a0c6c003826082c320ac0b050c186fa15cc0a950bf8cc21af285dc7e114ea1f9285cc131216f17f40ec4c158cce305285ac2f501f142ce33082c104c542c621e84df20f542be1ec82eb052942b637186570f19413654f858b209942ae23484dd08d542a632b86dd0f4e1e2a852c0990b9a121a414c4351051423e0018001211d428e1d58420a13f180c3f0509d865e1b8438a509b802206b284bc6350a0d424e15e82ad085d4246080908b86360dcc18e4b5587de081c5aa820495d3137437489a70dd212745748504a10b197c235501b89ee406c3b550818dba410283ec101212141d60f781eb083e18c43138429090e02648358296a0e7000c04a5071859a0302835c1ef03d6004c04a50678a52114a82cc1ef03d2030a81fc1ef03d240de25980c296030404580425783d207b407f8256a06b1d3c38850318dca18ea3d4c62d0c3e18c431387a8a0572c84402501f878e1e8280ec01918ad405e3a78650a02b1b8418c50118ef61f8a807c02917dd40361bb82169a07138c681500b86f60dcc10b500980260a4410347e78b9617c43f34fff872e10ba7fec05b038a23dc07d8ffb83023fde2e885c29e5f112421d47018c9a193c2ba837f0e021b9c3ad4e3b8092013c27686769baf32d419c8c609b9303f409d81330ada152c376831907921fea6b5c3730409353e17682f10c9920ce17484db0d8d15561b88565028620cc06f45518aaa18642a84d49886a10c421985f9098a18a42a54d45886210cc26f84c48b8313542e088ae9a83180c0ee4921924e25640ac89209a771c2c3254d398c6a34d610c821706320c741f882ed06f60cb42174d338ade159c21e4d318b6616c42f98d298a7241ea693c6170c461322144c28f051210ba143c287051a10ba329c3d50ca5348e02982c301820fe410c4d1f80be12cc2334d1ba0f61af435f865d14c9346632f84b908cd0d5e1ab82189a2b08b40088c41040a02f4688c21707ee0dcc01e4d0d8b9e1eea685c1fd0429341e1178379042d066e13e825f04c226e40cd4d0385de02e407a4cff8cce0fdc1f7840895630ffc5584cfb8afe1e3436e87bc99ef17fc1fd87e099eb0fd43f04cf18cce30544d88ced887641ec37bc5f10ded339627480f899a717f440b419b802609f40cd8c4f19a6081a5fec58717f93386030826099bf204c3d04cd387920bb42174caf8bb6170a648c5d70b85322e103837b0405318e008823d0405316e008823d0409313e13e801303360dec1034c4d8ace154a623c5fd03b530f6418888e986f0b1c10c4c3384060f441024c21845e085a60ac06508cd30462c384f8891f1374264448b891e188c2454c098bfe1f8a558c5ff15612d8e02e82b90cc22d8c1b34bcd8a4a2d625e2c2630796097a5d2c23704291bde2b486f691af127c22d48bf91ae22fa1cec283073a09825c5c5cd09112dd6032866708122d8e10a825f07de2d561ba8b1c96a3098c58e825e969f0fe409885fd03b92cce1fc860105aa13240ee84df026210f2596c6010c061b02210c66708412c7617983cb085d2c2e2c6876c961308bc3284b07989e2ed457fc1ef03da2bfa581cc7b031e30f257fc01115fd133e0f481ed099d2c060f481eb0756060257fc22d009127860f781e913a30ae4060497783de07a40f689e112ee02a44e84afb8dda140a57bc68f0d220f54575c5d90f712ba62b38ae38bf218ca56dc5a308d12b3e375831a958f0fcc2fb817d03b1297617a8a5c957f1bac18c4abb80a6038c0078477012a2a6e1eb907694f71cc45d64a758cba41ba3a4c3d107962d9c2a746138c161844309876107c62c2a1b5c36b0dea1d22532c5fb14c929a606380c50bfa04c41fc805b03b129961fd87370fc1296e333826304be0f2c17a829a94b315e41c2815294af15a42bb8136945f)) (q (ReplayFast.packedGroup 6 0x55c0f7899112560eec42080d7084a077c0f5841f0726298c01782e506da101406984f3154a1fbc26d852d07ba29f42138aa70bce20ec0708107102a29e482a884d0e9a05bc37789a88bcf0db4172802f03d207ac20f842900ce01a40c787f1028a0a6c41281f1109e05ba296c36d05ca00bc207852d05c61cda279c1ef03d226440ef863108521b6435585eb153a031c53884d1106a0f7c5d08d04880b21041b681ef03d2055c4c882e5005e0eec0ef863108521fa41f1852d1342103c0c7890d05c6038430484db0f9e2a9434b86d8872707a406d815703de2644495884101ae077c0f5841f0c4e13cc1c9840506ca0dc41b48a7d154e29e43228aa509b6109c06986ad0e321cc455185e70f9a242c45b88470d671c243de46ad83d207ac0ab892b084e034c0f7899109b60eec31681df0c1a2eb44238aa90afe1bbc6a687a111fa23fc5ea88b70f9220ca213c62d0c3e105c39790bb17590e4e06d815703d224ac06b81eb07260f7c1ee83e314e229f406982110bd62a943fa8aa90d5a1acc41f861f082e109c3f0483f8fa619b63368d3c8d5b187c21484170d591fd620f86270f761f2e19e87bc8d5b1f943f182cd0dc619943c545eb8c6210a435686d88727036c0ab84f303de07a44c880d703be07ac20f86310c4e10a41c982e105ba0ba43f88a71154a276c36c86470d2e1abc3568a95153a034c67d84d90bd61eec3e78847161d0e4e06d815709e607bc0f48991077621040ef8805081e2c841718793152a0e4c3248aa68f331e84554439381b6055c0f4884103de26440ef84f307762014590840f05c61e4c54a8647154a21dc43989a11202239c20f862707261ef43cbc6ef0e990e4e06d83bb02ae035c0f481eb083e10a44238aa909ae1e8437a867514f21fc40fc829704920e4a3c9c03109b21e460a28737831e0382279c1e90fde1fb45528645154d036e42081ef03d2077c0f5841f0c4e280c4c283e101b629543de84f30e121c1c5148a4d076e0da4085855f174614b4508864514a20ba44028b21028a00c43248a448a5b00bc172902b028913ce0f580db14aa210452983710aca07ac52987ed0c4e107c3dd87bd0dba1bbc0f48a0307c207bc4c2892303be18c42148a750e9a1b644738a5105d226841dc83b7142e28a419e878d0cca20fa19ec61f082e1dc441090ba81b707a40f58a0307c207bc4c288410c621e3c1de80db14a60dc42b2833d0afe13cc17082dd05d2285c5118a510d5a327a279c78f0afe15941b887eb0c3e077c20b89a111ce1d2c38c87e50cba109e375878a867b07ac0f480d70c3e105c69e833d0fc2034c0f481eb140617bc3f581ef130a077c2138a5105d2136c4d0888111ce1e643a6442783d207ac50185ef0fd607bc4c281df0c6210a436c86970f9e241c485890d20aa26843a682dd0f32288c45b86af09a2292a19ec7eb03d607bc4c280d703d2077c31887190e96236c473890313420b8416e82e9142e288c5288c9f0d5a1a5c3e580d2823f1b9c082831d0e6e13ca06dc78f1082036c2bf80d71a7a07ac0f7898503d2047c52886730cea1fd450b813f17b200c40178a450c92284209fc1ef0c62189c0f6813f0c922124024413f83de107c21481ed00a2012c1208b22823f07ac0f7898503da19143218a11023701440178bd881b71e3c316861f084a105c06d87e50fc21d6c32e86dd0f15036e1de87eb03d207ac50183e103de261442080d703be18c421481ed0e321cbc3968a2d027204541b28c770fa61b6452882e910ee30bc19e40d78c3e07a40f5841703da1d7406d87e10fc604fc394872f0e5a04e406b84270722210408d81571246293c516811f0a59046e0f481ed027224ac53e8aa3023614b68168c52884f07a40f681390c4e107c3ae87bb15162d345a08b1b023e319c3c8874f18dd035e3ae861f082e1f8438c87e30c4e107c3dd81e903be07b42be858b0b0a1d8c43d88830fd6035c0ac89c7084e2a242ad88af115214b206bc7eb03d207b409c81ef03be07ac4fb8981145628e408a836507ce156c2968c671156229c3cb840b10ee21f406b81428ec707a40f58762827f036c313841f0eba1eec0f481eb027e1e4c3b1c15d02b61d8c50447938eba187c20b87e10e321f8c0f781eb139e1e4c4e381591302136c2688a3d0d5628d23c9c79310f5274e0f781e913160ba454649cf83d207ac5478159147d220e0f481eb1105271e0f781e91316136c2688a8d0d562a1243dc1e903d607b44e38159139d1e4e2c2857d0bd3077c206438f8242063c0a0413f8eba187c20b80db0fc21c643f18627083e1eec0f481eb027e0e2c1c787930bd21e565298157154d17a6420871903de077c0f587ed06e215943a588db11c6239c6178bd513421e54206887b02ae17b42f481b7130a292c527833d05ba1adc39b8a1a90f71a5c0f781e9132220cc16e8aa50d5a29c23cac69703de07a43ca8157132220cc2688aa50d562a723cac69703de07ac4c2883309a229443558a4a8f270e44313841f0eba1eec0f481eb108e248c52a87930f2a34dc66c86611041211e0ab85c9155121060f481eb03da274c0ab89ca881b1fb41b8856520ad04fe34b81ef03d2077c0f581ed151626ac5a68a3b13ba2d2c3f585c906e215943a588e311ca2f544198b490d562cdc2f684d1116d036e313841f0eba1eec0f781e903be) (q (ReplayFast.packedGroup 6 0x2a3406d887b0272273c2b2837103d627dc2df81ef1316249406b8697037620cc44188cf118e0f1c17190a7037a135c37786f50ce619d453b8a83027e1fc20dac63108521aac36c4139864207a408d892501b607ac0da82250272177c2f18a890a5a034a190c1e90236249406b81eb083e189c3f487eb1752034c3e58a90844b07a408d81eb124a036c43d80d70ab6158c5448a810a5a034c0dc864313a607a454689250a5a06d40f7898b0c3e107c31886270852105c0f6864914c200bc1b680e1102a0b8c42688cf044a089c363820903e21a5c34d869914da2a141668439219a130c333842119f611a414d8bd9011e01220dcc1e903de262c0f589f70c62189c033806b09222a0a0dac1e903de262c26d84d9151a190c540413981b607a40f5811b13ee16fc0f7898b10f6077c45b887f0c2a23fc8119053078a102c09c8a8d0c8a190c5308a8105ca0db43c9413981b607a40f5811b13ee16fc0f7898b10f6035c20f86310c4e0ba409c86ef0f7a220c26b86730cea2a0c3f8813f14ee31c40338490827f07a40f7898b084a107c09f806701c200bc19a81f914c104fe3188627092104e60f481eb13ee107c313901f15221ef43838a870212144208dc0db10f607bc0f481df03d6107c31381590bca260409c80d30fd2046c51e84db027e1eec3de8cfb0dde198c0da89cf0e0e1c2451b8a270b72157c085887f188a414c2c4850e836b07ac06d8159023617940f4813901a61fa4313841f027e1ef437787bb19f6198c43d83710aca07bc0f58981147a136c0ef86310c4e1d3447288b70b76121c519413f83de07ac06d81591302046c51e84db05d207a409c80d30fd206d42f2887b01ae077c441857f0b7a34f433a8673142a28cc09f89cf06e2159444088b70f3623943a6413f83de07ac4c0813f17b200c40178a310c92283a0dbc8390f9d046e0f481eb0272034c3f481b503de036c0ac8981123e179443d80d70c6210a40f686d90d2e06ec3e788830afe241c485890d0b7a34f482a81b7139e1914321811b141d06de0f781eb1302077c1b885650e9a22dc3cd84d1134228d416e86af143904e60da81ef03d6036c0ac8981123e179406b862d084a07a40ef8631085204e451e86d90bd61aac35281bb143a28d406381b911060b7405384d1184a30d43f587d314ea30c43ad8c2d139e1d143a38320827307ac06d8159123e21ec06b862d0c3e10940f4841703da0cf40db89cf084e14b45158139022a31dc3e984f2836f1a5c0f781eb02b2260426d82e90fde179443d81df0aca06dc0f5891f0b7a06ec520433d81b605640f581b50c3e105c3f287e30e320cf44e7838f0b7a29043b881b8871f036c43d81ef03d605644c084db0bca17a219ec61f082e1f940f781eb02b2260426d82e90fde247c2f2887b03d2077c20f862703da109c2968a2b027228e408a836518ce156c3a787bd18de31fc44141b983d6247c20f86270b7a16e45208a370e061ef20dbc8b7119e1b1a0dac1ef03d6036c0ac8981123e21ec0f4840707da06e40da83e907ce034c50e8a2b0bd6109c51e89cf09b600b42aa40db83d207ac06d8a8b036e2d2419e83ed07d2034c2f58ae4867b07ac06d8a3b03d22a2c4a98631085206dc5a486d90376183c1e385c90d2e07b44ee8393169615941b8840503de26ac06b81df067a034c2f787cf1216243445b89a109a20b7459b86af15c90cf631884290db207bc4d581e91516077c2f586ab15ca2cdc16e85ed09a222020decb710e9906ee20f8627139906de0f680db13ba0e4c5a5856506e210144a981eb147607bc4d581e91516077c20f862708520ba426d81510c1e1eec3de86dd036e05041df83c3032206545898acd107600bc55c81f920820a5a0dbc95303d22a2c0f583ed067a034a0a0c1b709b60ba4440840f0326065c1718b65024206cc0a041b785d206da0a8c2e90aca0dc41e38151036f06f40dd81b7081e0b8c5b2838e82a30f1c2e484db05d215941b888810c2a06e40da83c50242063c0a84393880a036c4a981ed13ba07ac51d81ef135607a454580d70c5a10940ef841f0c4e182c1c9836d06ca0da455c8b1b162619142138b4901a6136c2f785c50f7a1d6c324860f0e322cbc2e48563101117160f689dd03d628ec0f48a8b03be1bbc3858709167e183c2e2855f19bd101606d895303d22a2c06b81eb083e189c3f487eb1752034c307877113810e4e06d86110c160e4c0f689dd03d628ec0f789ab03d22a2c06b81df083e189c214840f20d220141718b650bce429c4268b2f0c0e2ae40178827167e10143de860f0c86172426b8227169207c426d867501c22b34033829a8c0f036c308860b0726181a308c95303d22a2c0f583ed07ce034c2138b1a8c1707ac06d8a3b03d22a2c20f8627077e0f1c58986b30c1d181e0f689dd03d628ec0f789ab03be103c2f38649165d179e5b282e30ac61e4a202c6ef0e0e183c2e487a0872707bc4d582e505d22ae43228b4881b7035c0f781e903be07ac42080db02ae0eec49589910726181c308860b0abe156c2b1856515422a8c54a8aa7080a14b406985e70d5a268417282e914c6191c55246ad83d20db43248a628bcf18b421281e9121a24043e687190eb61bbc38387988a5b18b430f8425082e1cb4279d0bb0eb510160f4892b03d60f741f18a7d084e034a1c9c1e901b6) (ReplayFast.packedGroup 6 0x19fc436809900d22fea0a8c3931a96107c31387b90372187c0f481eb082e05443f18d3f01a61d843e0875f1a8e254c80c41519a962e9c20f86270f7206e406b862d0c3e10940f781e903be07ac20b81ed0d961a3c34683df0dce1bb43f0875b1a5a034c2c5876116922d2c5458a3b13ba26ac0a88b4c87bf109420f86310c4e18ec219800b09120c6c148833487270e4c67943dd89322f321c9c4250c5a0e4c3ad864107ba035c32b861f082e1bac3c687e50c5a18c431d86cb086218aa1eec425083e10a420b904a878b07a40f587948727035c85687d30dc606e40f481eb0c6240f467784330862339c65b8ce3093224821c7c1e903da000c09a436b884a107c18b831d000e098413f8334867b07bc0f48a9d1366029c57943218caa1b2c35d4225897242120dec6e7035506ee46286a2837307a40f58185190106de3e08726836b19640b7c059090211a209fc6590c7504e631886270866121a090c2410405035e0f481eb030a035c640411b8e9e192a06ec74f0c99036e24f82a302f1035e0f781e903d6035c06d80dd02ba056c4bd811b140a0ba426d813902421a5c09f80d307c606da09fc1210d2e04e40f580db01ba05740f781e902b625ec08d8a0509b61fbc48e81df083e189c0b78833119e22dc2de85b9141227fc3dd87bd0ee21c0a090c13903d6036c06e815d03de07a40ad897b0236281426d82e90fde24740f689c301ae18b4212841f0c62189c09087bd141216f41de813f01a615fc1f18d3d1a8619cc34c89fb13fa06d42ad85651402281c3ad872b090e117431d41b583d207b40f589c30c5a077c43e888112060d941b887cd13ea281c38c8bac827f07ac06d80dd02ba07a40ad813f13e6189c20f87bd14120ef42de813903de25ec08d8a0509b60ba43f781ed1386035c30f81df0c6210a420b87e50fc605bc371878b10fe22c43318665214e200c3d186730cea27ec3f8848d052e019c0fc80e1005e27b209fc0dd03d2036c0ae815b03d6189c20f87bd14120ef42de813903de25ec08d8a0509b60ba43f7891d03da270c30f81df082e0da409f87e50e3205bc457888120aa0f741b589f5084e281a0b7c1eb03d224740f689c30ab61594500852d140d04fe06d80dd02ba07a40f5815b0c4e107c3de8a090236281406b857f0cd9048609c81eb01b603740ae81ef03d2056c4bd811b140a136c17487ef123a07b44e180d703be1bbc0908a090b7a0ef43d088ff116e157c2ad856513fe2804503870b0a5a27cc06983690c250486377813903d6036c06e815d03de07a40ad897b0236281426d87ef03da270c0ef81210e121c3450389ff06e215942dc8ab68243189c20f87bb027207ac06d80dd02ba07bc0f4815b12f6046c50282e90fde07b44e180d703be18c4214841713e60edc1b4813f01a633ec1f186630cca103c4d082e3121a1f3c34d89f105a2027c0908067091a0a644fd806d0fe104fe0f581e90c4e107c3dd86dd123a1dc431d413981b603740ae81eb03d2056c48e861f082e177c2f185830b02178450080d313fa06f40f580db01ba056c0ae81e9123a107c3138139077a0edc50489f30e0a1ef209cc0dd01b605740ad81e903d6178c06985e113fa1adc4f883df0d2e07b44e1891d0bbe28042968a0706e207bc4bd811b140a136c17481df2041046e06d80dd02b605740f481eb0c6210a436c811b0bc6178406986ab13f9046e06d80dd02ba056c09c811b03d207ac48e863108521b640dd8a09077a16f43f581ef12f607b44e180d70c5a10940ef88b711fe21443d086ef027e27e4018816f140e19143ad805117b21f4c2bf416f8dde07a40f5862d0c4e1bcc29089fe827f1bbc0f481eb123a18c421486d9037628240f7897b03da270c212841f0c86191c50389ed0dea00bc172816f135227ca09cc1e903da07ac4e185630aca27e43218a06823703740f480db02ba056c0f5891d0c6210a436c81bb14120ef43f5869703de25ec0f689c301ae077c30484d109b227f44fc81b50d5e190c06989f1140e0f8c16e83711875037606d80d703de07a40ef81eb083e18c4313842910f6046c49289f713160c8409c89cf06e2037430484db09a22a3454286d9036a1abc4ec869701a629b444183eb05ba0f1c61d40dd81b621ec09c89cf0aca0dc419081e903d6046c4fb85bf03de262c06b81df0c6210a406e80d30bc622dc30a890b078a102c09f86d90d2e1f3c2038793044a2a04017864714c104fe06d887b0272273c2b281df03d207ac08d89f70b7e0c8406e80d30bc622dc46788e506e207bc4c58a8d0e9a18f454940dd81b621ec09c89cf03d207ac08d89f70b7e187c0ef8417027e03743f287190819037619080db10f604e44e7856503d207ac08d89f70b7e077c09f8615078a07bc4c5838f150a0cf42f58a6d05ba02ac0dc80dc867b07a408d86970642036c43d8139139e15940f589f70b7e077c09f88b7119e0cf21c7c6970642036c43d8139139e15940f481eb023627dc2df81df027e22dc46781b5067b2a344e986c6844b102c1e28790837b1f943f18733037a198c31d41bd8c3e18c4261853d1a2d04fe08d81e901b6178454281b513a6177c544887b0272273c2b2837103de262c0f589f7124a187c20f86310c4e105c09f87e50fc61c64399874b11ca179c5408439196e198c41087bd0f1504fe08d89d303d2)))) (q (q (ReplayFast.packedGroup 6 0x7a40ab899103d60544854892b06d6034c1f1810901c21fb4342868715321fc404c806b05c23004411839110c609c2084c7ed020f0ba426d817a81ab00c401982730fda035c0a890a90dde06e40f781e903be07ac0f68923147626144e58a030aca0dc41b580d30bde03541dc83bd076e285c52a8a290d161c345238a4d191a170206ac10703d207ac0198a030372035c0a890a912460dac06985ef14760f84018827303da272c1b8856503de26143f686ef0cd6077c08482e105d2035450b80e107ce1a243cf8a47214e13542e3887e82131fb40ef90bc820f07a40f581b901ae0544854803312460dac0698a3b14060f84018827303da272c1b885650fda1bbc0ef838b0ec242f406ac1eb03de261451d81b901ae0b841748a170d0e0382019c0d702a242a40dc861f03d207ac20b803302b6057448e80d50eca0b9406940d5837200cc0ad81e903da07ac0ae89c30062281c1b885650fda07bc4bd80d702a242a4377866b0c3e077c20b80d513f613542dd874d11c623945ea88b71526178c50280d30d961f8a06ac1e903da07ac4e18a0706e21594377874d03d607bc0f4897b0cd6237447190a717aa0424504868515262812019c03101ae054437781b90cd607bc0f5887b139e15941b88033130203540838a330e9a237447190a717aa2a4c51e8685110604262de879c820f07a40f589f70bca07bc4c0887b06e215943f681df09aa16ec55b40d583d207ac01989f70bca07bc4c081b910f600c44e783710aca1fb40a886ef03be15f406a8a3309aa2ada06ac1b90afa07a40f5803313ee17940f7898110f600c44e785650fda054437780d70cd6077c06a88dd11ca429c45b84db147a1a14344888314321e9206ac1b910f600c44e783710aca1e5c0a84033837221ec01889cf06e215943f680d70cd607bc0f481df02b216fc4c58033110603542c68585020e2a0c3428a8d09b62304549410789aa01ac43f889108e903560f481ef1316035c0a890a90dde06e433581eb0e9a238c5ea8a93151a1a14343809915061fc40368c00806706e443d8031139e0dc42b280d702a21bbc33588b48063035c0a890a9037207a40f58031006621ec0858159124a0dac06980d50ebe041c54381091895041e0f4870b14ee041c62540d583d207ac0dc80d7215200cc0858159124a0dac06985e30fd207bc4c585bf10f61bbc0ef87070e122a1c53b855f02120da406a410b837200cc43d80d721521bbc33581ef03d2077c0f5891f130227dc1b585e501a61fa40ca87070e1228dc51385b90abe0da408580d5989616342c58c450a1e19640b788a520a62f74205887f01aa05120cac1e903d627dc1f685e503de260443d81ed11061d7c2de879d11ea23f44818bd50f9a1f3c38c8697152628f43228643078a283a019c0d721521bbc0dc866b03de07a40f581ed02b605744bd891d13860dac06987650bc60f8c0198a09077a1e7c47a88fd12062f543e687cf0e321a5c5498a050c8a190c1e289ec806707a40f681eb13861c1c38489ff13e6042c625403181ae054485481b90cd6187c0f781e903d6105c0188841006603843f782270fc2034c1f18323130a0ba4549819511a2231c85382e3077a0edc0cb8a5486471fbc0dc88410dde035c33581ef03d2077c0ab83bb13220ba454988d1118e2684853836914f21c241f388470f490b8e37781df03d61e7c4d08a5506d2065e3848a28832b07a40f581b901ae42a4491836b01a6280c1f088410dde077c1c587610e0e1c245268a2906d2042c834904f064500ce01880d702a242a43a7803281c307a40f58a5102ae2a92019c1e903d606e430f84170fc2034c42080d703de07b436586450c8601440708393005e00cc4d640e183d207ac508815714c500c606b8151215206e40f481eb12a60dac069803116921d3c1ef403183d22a2c0f581b901ae0544854895306d6034c2f787e90c2207bc4d581ed13ba28ec33581df05d2136c54988cf11a20b8c0ca8ab90c922cbc018856301c2065c45b4195805e0db4070819513410f7e0f789ab03da277406b86cb0c8a190c55c83c580a200bc1c9cbd917ae1f045e9436b8c3e105c172c7e30fc2195441042278e9e0546212841f0c4e10a420b83930f72054432083df07ce1bc437e8273044e21bc172833516250b96212862d0eb606e406b81e903d61d841c880d3192e1cbc394865b06d509ce0dc83c51695089e0a8841f0c4e0e4c3dc83df07ce1bec37e87eb0c8206e406b81ef03d2077c0f581ed080e034c2028a3b13ba26ac3088b13078e089c55c8649048209cc597803117b1089e172802f06da208c427822684e707bc4d581eb14760f9c324864503f22cbc5a4886d09b201a4139440583d207ac0dc80d707260f7c0a8841f0c4e1ee41f386fb080e034c3b08404880f1094316875b0c3e189c20b87e30e52195431d84350a2e2582202c39319f10f9e0dc81e903d6224a1efc41f0c4e0e4c3dc81b907be1d8c67c43df82a2190420f862707261ee40dc862d084a220c37889cf0eb633e40dc80d70c3e10940f481eb083e10a420b875f01a61f8c39486550d961a3c346904b0c62189c31d8291086612220a8c3931a96107c31387b90372035c335861f03de07a40f5841702a2196432d86551a4233743f1858d0722034c51d89ab169a0f1c2e487a511fa2f545498b490d02) (ReplayFast.packedGroup 6 0x14a419c430b8016196c13f830b0c7521de32d828307360982439c58908b5179e0da84810522179c804486f8bf61f722cac6590b291d1636d874f0e890ce619c860690db196440348638542213e2c5884d872221263e08172908f0cbc8044841853a18ba41fc6cb0c9d20263d387150e2214b4404483b8032360a41cc2a30c5d20d60058c2a904f2354803479f8f4e1e7c85447cb8f4e1c52303c587036e1d8c27c41238f96145c12081230c0d20965de8021175d1dc636d8770904709fc101481f850a261a40cc1b302c920562c48bf70b05165625184af0c6611f42ca846886df002c1b748138ffa1e42407c5891ec120262b885188feb17ec3f147718e9e1fd438885d50a311d1e31a874f20b61dc438847398e8e1ce2402c74f0236194417d8c049007005c6b347d18c46186c27285af08c9117e36d87f483871f440e1845f12191fee33190428feb1d3c38947f18cca098a3e5c24108921f2c303412f825e085a3f6c003045e085c18182048fd71d3c10381998e2606643884281850209723e6c6eb20811f2e17186508f9312fc79747bd89663cba3d1cc41045e081468882028f43402c01e47458e7a1ce43a2907a8f3f1e0c3cdc3f50fc905d625f82c71a3630da096c12d02e91e66001800704fa313c10383070656424c12e457d8cbe15f23cbc7430e211ade1ff86b718111d7e2918a9e825b12fc160843f025a2bc20bac1750ebd183e241860e897b12f425586328a87150c25e907a8f2b17f4061479384ca2d1a3c8c589113e223c5af88cc821f0634087477d8b5211a23bcc0191aa9010e27880428eeb038c04a417587720b0425f817515e11d962248b5a8ec7401446c44478a66111c21e44f3876e13ca3b0c4b3076e33c23afc007097e0ee421f82c101920fcc85b446b800e12e4235474b958e2bc23a3c73d0e8b0fec60444f39a3e12cc21d84f320f51ab608286ac8e6f03f474f472f81fa38c2395c1051c951ca628684f68e43203c22c470987e60762345c0fd0d151c1607e8e9a88ef11b423b46fd8926032237ac23716a510b621682a680e709bc03946f38c0207621ebc3d704c11bc61dc82c1097222e2364c01d0d8f009c6b446b3803a009c6b846ad81fa3a72355c02300523862345c1011ce111ae345846a8d47038c049469b86920862345c3b905822b1c0644687875a09820efc1df00991a1630b8623098519fe31580488ceb0bbc217467386a62c5a336c3530e79190e1fe81d88c5705340a78577009918562b385188c27185c310854c8c23024c04b85db20ed183e24286328c1717cc4cb46098a7e10f2303c0030892013a2f0c1eb03de024a07bc3d307a2178420e83d307a203dc04946058ace14822f6c3f7056517ae1aa90988bd30fdc01e45e793d6026a2f2c6290aa5178e1ff873a8bc3026c27480928bbf0fbc217447f88f611fa2e3c4af1a51171611b82168b832a6c04b45bb87de16ea2dfc779079e1ee22dec46b21562b8a2ddc3f1043116e630b86190a4116d631186290a4116ce1bb814e8b47140c2d1850683bb0ff40ee45a38b9614822c2c52f088a10f2149c293051610ba2c0c1050b01160e2c484588b030d4c18c457d8962158e2358ced08cd05b61a8816c8abf041418c455d87223fd22adc4450a6a10f22aac2eb05a514b62e585d308d1147e298850287cf168c1f38ae908d514762bd840e8a2f112421e451187562aba287c51f0c42147223fc47f0c6513ce37b846a89b30634132809a83cf196c451410783ce041a26bc3ef1ffd135602a894e89a3019452d44cf86ea35aa246c2b7042911d65ba821888bb0aac5b64427801e1c82207c6ed010d0c2e001830a881b017c81b440b81fe1572204c6551369101e5b18c36880b0bac4ed43ed8caa26da1cec66507390f9e3318ada87c701744f043e181fa133a1efc05d13a10f16371902487870eac30243bf80c232fa1dec435115906e633381b882a303f40a840d587ea03521ddc3f921710ee602e90b2876f017c81f43938802427a1c5c4011a810db657f8d1486d7018458043698ad629ea191c0610d910b960828afa85c70e1451742e18cce1022023c577008d0ace37687fa84e71bb45b342718bae2062113c433205d077e1c0814e83730194234419987b2065e2ea87ba832b1b2c326419186a20644805816c83230d4407e816d063a05ee1e4833482df0e54849416d81fa0c620aec5b50c2e16ca0adc2b30431055e1ae821882a31b9c1aa8318828b1b8438941418b9e1ee2085c2eb059504261e787750f71038600982910405035e0a1833f185e207a06ac77d0bea1f8a069c7bd207a1ee2019c5c90f4900c60dc80d703de07a40ef81eb03da054437790a9006200cc13987ed01aa03844a98a8b13ba26ac1b5856501a617bc08483c3077e06640c883c7159a2c4c5a6870d0d162cfc598816d0b81042601981e901c22a2c0f581b901ae0544854895306d6034c1f6803104e607b44ee83710aca07bc4d587ed0dde077c0848acd05c242f2084c03301c2077c0dc81e9151607bc4d580d503da277401882730fda0dc40f580d702a242a44a9836b01a60fb42b28141169217bc377866b0d0e1a241f38b310b921e9426a881281c30354018803304e6035c0a886ef037219ac420856506e2038445a83e681c306e401981df01ae19ac018827301aa0eec420837103de)) (q (ReplayFast.packedGroup 6 0x7b41af887913ae26745108a6f15f22b7408a8c61154a31cc236806b0e361f045f08af518ee20dc63e875a956b109420f8429082e2ad2550c61f0c621a5c04f84c90852105c1668425083e335c5df8cab093e0a945504879884a105c1af81ef03d2127c43c8d251bae2b8255ac2a3054a32aa550c1ef03da275c4ce802f156920de0f781eb000e41ca19ec1ef03d220dc19e46838932127c60d446f95be0932047c0050c7501f603e8429083e0a5414b826508de002402a808f0cae2a8431d446f99ce33440f781e903d602540018005154218ec32b86551552023c677857b03020e1c127885b09fe116c249849f15c9023e30f86270b622aa203ec429083e0a5414b826508da1a0c047807d19362a8456d8bc115c632b410f8ae90ffe11ba574c429083e0a540478adb178203f480e446f9542339c574838700620c6c2bd831f08b211bc0fb4ae999c6334467381ef03d240e4249849b15cb030c60b4ae38852107c14a808f15b62f041f0901c95b707bc0f68adb046e012256dccad03de07b40258449159b00a46714ac98042007c6284ab9804a301a55bc01700422ef2557c4b905992aa6018862d0c3e07a420f8631082e0ecc08084d4954f187c0f781e90c62030406182c709852a966358c5301b6301a551c61f03d207ac31385ad0b561dfc0c04aa18c5a187c0f4841f0c62189c20b86eb0dda16ac018831309aa0eca54eca9d1a12306c06d8cd4953b2a6454dc02318252a6654a8c29181e0a8424c8178952b126c06d8179053e3302549d00509fe2d7c27c4a918dce0c62547c3f507652a363708c26951708ac10b4a898bf2153a543ca7704320ff42174145865e05124f0c6ed020a0fcc4f04a5b94b6053a542cd0300a12a0e2fa840e9503103c50485670bf2154a53ec35314ed29ee2a985a294f3017c0644a77842e0bb410c4a718cae3032536c23114c70ac410a4a618f6e343451987ba8e3b1f9438e85fb081d296e2b685730a05295617c80f894a707e438a4a518ace17543194a4f8cae19746024a4d80aa01642d84a4b87ee0fc42098411066a1b8418e41d787f204dc0eb4a4787aa1ee22ecc4dd0912122c2ec868e948b0e64567487d948a3bc443e8fcc948b29147ec858d1de529162c485871ded290617786be947f01640064a3d8022080a33ac3f70ce90bd617a829494770fbc1af4a3981ea19dc177825c93a313bc4e84a3784ea08e410149cd8dc20cbc4e6416182c2226251ac3d3192128ce28a89ca8bbf0dcc2ef4a318dc2002c69a468785622db22f4c3730d0e17a48144a2f8f4e195c85487850bea172c2d642c5858a0d5a516c00b0c720c6418d837511bd28ae1ae8216825b0174096800c94531b8418d4a2785120f02511c351042d0afe2e585f50c650abe15f82ae9437286c50eca1d0b12162c7d64a1d9f6e16347d14a1b9dde3b942c38ee29433286476a8ed10b0e3b3a50ccf2b0b1a162c7924a179666180440b821892df0d2c1a881d886cf199c219896f06cd285686484ca9423199c03283a1056e098a302c6051411283e1a58212901f203c7b28edb0b1a3d72407c80f0b16161c76c480f901e3b72504c6ed020a14124dac52d136923e627086af11f1281e032866704bd28161978200940704142a08a0186aa04ea4f6c9ed02b927fe007800c93f31b9c1a98740934703f44d149f7910e22f447d43d780c20f5c0c049f59e923d3c2868e4093e70d0c1be813293e315442a78569087527b62d785cd182927ae080818113c30fe418e427b84f60cac1308635040e000c18d46f381821bcc062455f8dda157a14dc29b0cb6098a4eec6e706391f7e37386eb0fbd276e1a8821293b30eac030825c93a7018484449d185fa03d24e7c1d9018d27365aa831a93971b7c28249c787ee0bc42174405845e08042028c40938714d44e0c153026526de36586910d1a0f642ea87b8936b159c2de49b38b96159c2f88632935b329432749ab804e3a0a4d4c37306f21c424c8c44118ca192a4c5cf71054a3cf23f7c08d195d1f4626f87d08b2b018c2ca41078fde041a4c3c003161922b602e88ac8de3197c37843e78cc60f9a34dc05d0d3521de21a8b1e8b031b942c046878cca1a1a3bec0630ef9101e030887687c70f8c2034981801e2e12230c43308c1253e2188ac8924b038c029843f097e030c5db85fd0c85248e02c857c8ff710cc3fd42af855e10ba490c7a70f05234624884648d370ae41f1869b11a1247e258907a923b1124328490d845e0382485c4eb193d241e00c8d5c92033cbc28b8449046e17e4328856b0a9d22b633288ac8337015c0cd48ff8482004410248e59e5e112440248e380ba098246ec0050f4523460e082b9114e2d42467c6cb08120fb408582cb15ee0bb410048c788662d82462c4b320f513ce02f84f291831e9c82348b98d96192a2f3c003000e179a45bc00b0f9922d60108e0a9163190475748098cc62022457c7a70d1d202636e8808915b0f8c15c83670382097c1d3823516391f2e36e87ca8efb198c3be48ab8cae002c80148a9863e34aa453c35905860862452c8a51ef6199c7e748a58cb619647bc48a38ca20bec36c446b8cce11aa449c52508a5224636d903491071b6c3a7870e90d7196432f86d88f4b1e94153886b1201220612080e090ff1954349487d8b163f5a43dc7a70d191d9e3e087668673) (q (ReplayFast.packedGroup 6 0x2fb2051c0a301b601f4184c3531841036e03e80a315fe07bc0f481eb01b61a0419e886100b6040c06080c30302060c1f0829d09260e1c2bd86af20260c2462946af83d207ac06d833d10c2016c3408103030615ec0c08387014607bc060829d154e2b6c66b8d251f5a212468e433d8d0210d406d807d083e10a4374810506791a0605180db02fe1bac03e86810fda1aba340c0db02fe028c375841f08522a9c00480530d011abe20f842908620cf63c3868082ff187c0f481eb0c4e21842d581010213016c0c140db80fa028c57f82650c5a187c20f86310c4e10a41f0817f0862036c2a7907b092613244678031070e2dac3d4829915c606ac32a82190dc20424357868d08da25dc81c833c92ef307c00b8bc8919f187c3138b870b55036e051817f086201f420f8429082e041437688cf042a0b440d582990026036c00648cf814608bc03e4683893e0a8c47d417f81460f8403e81f102fe2c1c00e8c5c82ff01f405183e102fe18b430f85530c62131457f8027178e306c6878c431a0204f4294897682ff01f431680a307c2187c2a9840f0d061bb40828435001a05fc2148417042a036c168417f8dda10d403e81f904e605fc31d46838dda10d420f8429082e004c14c81ab05a2310219ecc13002e2efa06dc00901b50c2600c8bbe81b72a6c31d40a38146036c341833d0012000403e861f083e189c214820516d61ea42d5829900620c240d5433d80fa028c53480db0012001c19e861f083e18c421481f913ae29bc5b58aa910c20a6402d8655098a233a534c0090dc22a6c4034a4d86aa04ca43cc46d1085029665a8ca9197a02946644683867a28840f781e90c3e18c42618429082e0b3406389fc81b71bb403e80a3000e000419e81ef03d207b406d8133063207e4024868318a200645de46838052317400c8bc682ff05fc3c0886081b707bc0f4861f0c620cf405186ed01b62a6c2618429082e0b34063800704ca29a42838683082e028c0f681e9000e04d40f7861f0c620cf42618429059a031c3138a4d0f022b3c54e8c0f10f2330254ec1ef03d2187c318833d098610a420b82cd018e2ae443c80291a112a6e004861f083e189c21481ab0cba0a645268aa88d072a6c014861f0c62130c65a8ca90d06330254dc61f0c62130c66a8cfd0d063422534c1ef0852105c166861f0c620cf42618a6913fa288601080231961036e37680a3001218ea051c33d0c5a187c0f781e903da036c0518a210182416435a80fd026604d41aa8b110a95288619e8a21152b32c40138c5094430cf4014802518b9028e0518c1f067a008c67e40a380fa0cf420b810b0c3e18c42628a95014627f660780291835028e051849b131f008465840a384ca263c4fe80a302f127f64ce846d20d62a724cec1e903d6288405389fc931f07bc0f4899d015a263a54ac33d1529036e19e861f0c62130c82c80db152b2a6c66a40db80fa2a54148861f0c620cf426190590852105c166826503de07ac41b80db0d0634246608c2917f2126c14f8ab48d07036c2148417059a07bc0f58683154a303c5ed82a1156b2884035899c954b10a420b82cd03de07ac55a8a21133a2a760358a99a01e2f9a06dca991836036c6844a9580fa107c2148299002607bc0f5809508da187c318833d098641641328a95153a335a54acaa51a12347454a8c28954b20dc06d8a99183520de65a8021183d0cf60f781e9083e10a420b8aa505320cf40298adb20e10cf641b8861067a2e1c56e8c28954b20dc4308aa1886213d2430c61f083e189c20b8aa4906f0cf421881e9083e10a40f6810115c22b2443082990caa06ac5b590190dda1b8457188370266016c5508c1f180630d46118ae51859218603e82650c5a187c0f781e903d618c40098055129e025426a81811826218460f4ae182020cf4218807d04ca18b430f81ef03d207ac20f86310852105c04f810b004232d46548cc115d20a640098055012a2b8426a4ae9882e107c2148425187e187c32a81ab16d6406437686e10fc2333465c8cc505be2b96286849317f92b8e218861f0c4e2dac0d585ab061e00c2570c18110c311b44304adf870e210a56ec02119812b6e0f781e9097e030a564c1ef03d210a420b82cd1852016c06048378c3e07a40f58627030616ac551903c8f53187c31385ab15510cf6218861f083e189c21484170f520cf4029805b053220dc376863b0cae2a961d985b1006120de3d4833d00b610a420b841f00a60a64218861f0c4e16b401883b309eb1bac81e433d8f52001c132833d00fa1a5c30f81e90c6207b42648c13181e300c1508025049a301c42a885b04ae26fc09a813311a640146118c310a460cdc27a87250a1214343a1814518591ea619e8429082e1a5c16681ef03d203043d4433d8c3e1a5c318809f09920cf44df8ac88d0340f414c433d8c3e18c434b809f099210c419e8837193e1a0431d8aa18c5a187c376854f20f50cf630f86310d2e027c2648429082e0b340f481ed04ae03f4099887913ae29bc19e8aa1075e008465a8cb90b0e3332550c021196a32e42c48c7a94df187c31385ad075e16aa4ebc61f0c4e00c456785aa90f32ad403e826503de07b40ff81f900922a84126885b09fe0c040108031196a15ec46b4837882e187c34b87e5156a18c404f84c908520b3403e82650c5a10940f781e903d6) (ReplayFast.packedGroup 6 0xedc12b438f871e00ba214c0310c3e07a40f586270b5e16ac080897e884b00946564417882e107e01783b7004e338a20bc01f182d0f8600f802e871f007c60983b7004e33521b5c6590d25095e0138d12843f1b7c0d5420d84d609320bfc6e1021900be0178c5682b307a40f5805b030104e6371873c821310c43e640db805e305c00f8c56814302840f781e907be00bc54a8acd0143199421890430cca10c4837862d014207bc0f4851707be00bc30f854f0dd240f4656802f004a31bc31e8c66814307bc0f483df0142006c017801918a102ae37583ad063902860178bb503de07a41ef8025177900be05083e101b61abc055843101fa00bc02e81390019036e00b80a1814204240078bc081430284055c0ab19c5028607e802f06d6187c21281e9083e189c0f6843104ae04d429180db0272305c0ac8011014200c42d78acf21020cd2050c02f06d6187c3138387075a16bc675802f06d63204017836b07c207bc0f58cf90b1641340508021130a2c0c5f3415987c22ada09cc00103d207b407e813304ae10c401781ef01820edc3d4830f1339036e06d802f01fa10c4006805d07c22092084c0fd005e07bc0f58057012a178414281390019036e22489d681570f840148cac805f20f41f080ab005e014c41b81ef03d620f4051802f013211b405580530c62187c2d6862d03d203f426a81ed026a148c1f080db18f6303c0118cb104ae2d5c65c40db83de07ac41e80a3005e026423680ab00a618c430f85ad0c5a07a407e84d503da04d429183e101b6095c014898281b700846058b57184500be1f0802f17ce288401780ab07c22f9c41e80fd0b5a00c40f481ed026600a45f78257061e1a04004817f207a287a055c0fd0d0203f4316861f03d207b405580db026a003421a854a81b702ac41e81e903d603f42d6818307c200bc316861f071e152c5048a99000a2184316862720ea30ac29040ab815620f40f481eb01fa16b40c183e1005e028c0f781ed04ae04d42918ce701b62f9c65c809908da042206dc1ef03d6036c04c846d12ee04265ab8c8081b7006c5d540ab805e109420f8429082e02ac2188ac3001e2fb2055c1ed03d203f409a868107c200bc316861f0a9610d4561800f153100be41e80fd0b5a00c4316861f03de07a43138429082e07b405581350266029443083e10d020c3c017905901822ac4166865d15b61e0c2a5843514121c0c290402f8b5a00c441e80fd015602941f0802f03d207b4099830f06021a0443081350c5a187c0f78627000200244eb8049089218ec324854b0eee2b2c50440a583d207ac084402f83d207b441e80fd015604cc2d680310852105c01782cd01b602945e48bbd0d020c3c5eb8029178e10c412b81ab179605fc0218bce814b10a420b802f059a07b40f4883d01fa02ac09985ad0062006c340830f014a2b6c00e8cb0814b1a5c004805b0356029443040db8852105c212841f02b100be0f4883d0156036c05185ad084a07bc20f8429082e030402d802f02b332ac00d8bbe805f07bc0f480c7092610a42128247005e325400d8bba805f07ac1358159005e2ef45dc8bb1031e0834509402f83de07ac0f6821f160625f401789c482b300c41c381ef03d207ac5598a5f141a264c03581592072321a357c01b181d02ae06d883d014610a420b83e1059602ac60b81ef19a232b45e08c9b053e1aba055cc1703da07a441e80fd026a10a420b83e10596189c31880670912028c30f80ab098a132421c88cf13ad036e1f086310c5a07a40f5883d01fa16b44c781830d6a10dc20b88610146187c0f78627085207b409a86810a9610d4006801309122dac06d82cd0986030405589fc931f20f405180fd0b5a00c40f481ed0002265235ac98f0b5a00c420b883d10c21bac0a880a3070e187c0f781e90c62189c2148207000200140098b6b09120b3406084c91306095c81e8a1f0156307c61186b50b12302a50fcbf317e22ffc5f4804317e9263e2d6803101fa07a40f6898e932b081c4c7c301026520f62d68031082e107c41e8063076607a40f680fd02660c3c3318ad6907b16b40188417083e07a40f580fd03060ecc331843303da04cc187863a8b5b07bc0f48429082e0f842d6883d00be030455780c29307263c60d483d87c2260a357c0cd04d6265219ec4330cbe4062055c1ef03d207ac19e883d01562b140348a1e8157029c0558a968b5b0f8430f81e903d6189c35785ad0b5641f402d8982944300845ed4983995a008460b46af9442095c376843507c207bc0f48429082e260c06080c30d5e0b324c1c1e914421bb421a83e10c3e07bc3138429082e016c2d88983018e409c166498384ae1bb421a861f0c62260a357c6af0c75293619b8387056528861f0825713fa0f8412b8a2093af07bc0f6804a933b096c31d49998c3e189c03084610b61260e81384c292ff018c0c0497780362f2a467c0050006000430f81e903d6189c12b88cf03062a8c81385aa919f2e1c43047a98006000430f81e903d6189c01881810b591ad660f8c1310e23092357c61f03de07a431884c50d6a0302352c73b0d4a192a340c1e903da293219ec1ef03d20cf434086af00de262405789948d5f07bc0f481eb12fe02bc4bd468183d207ac03680a900d627ba19ec33d00d6267219ec1ef03d62664037898281b7109420f8429082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a661af822903d12a5e74c801f1c3d2a2e1a08a8a952b0c9c01e4a878c524142537c5f714de16bc0ae805f017e17342334a6f8bee205a40dc05f103529ae02981c501f629bc0f482e714d529be02982b501ca0302534c00314cf14f452fc50714a3140c83d90b10be6172c69981ea8d6318d483d87410bfe0fd435890109197196c46545df8792177a524c5f309ba07aa402c5750eb51ce63a786db0e7210e44024a418e9e1b6c22f85d50e21183e307863a94630ac41094a27813a367a510c89911122d0c22d4a1f8822107416549fd863627f418e4a158366149c8264a138316060c1e68cae941b138c0f54a018962105a4fec37305c2108467f803c860b0c041828c0c93f7196c13f882304c2097c1038c8b05da26224bfc0c112fe0322277c4ef09d21a524f7c6bd138e1ae2138c061098e169c19183b104e20622319c40f0c6628224eec31d062a18d40f6826093af040418d9091007927563758061213217a428849938802264a2f7c2fb06ea07a219fc36304160cfa0e1c5ef015e1a7c0e149cd874a1e341fd831c85a3104420e82d0939317cc26449c787fe1f824e2c68d215e1a424dac01b1b5115ce2b98520906715a40f5441f87de107a22bc5f50b55037e419845701bd25a60048968805f00bc54643c7870607a2019c3c7006526ce17e8a4093331d5c0f5499599860d7a092c1251327180c0ec498fa11e26ba4c6c5d309b713940f540db89d2036a1c2c579070a1d6a06fc4db01bd1dce136826b1be5034e0698773028126261e483f103d126161a886e108521bdc31d49838d962bb24bfc4e314a925f620e841104c2097433082d28c4f42ac29f8521096612bc280852d0c4d25ee3b682510f7e0a7416f4977838a04ca4bac5fd0a9525ce7438e8d0a4a3a224b8c56b117112a625481ea92ab137404b41d783ae076a491cf6d0a1a3912484c85b105e058a482c2f30d1d2376320874c919f0bac16642e9882a0a5206fc2e901bd22162f9907a8ae70024813406f826a04ec2b9806e90eb071409a417d940615040ac817d081d1cfe843840b0a7e0f7c2ad85f30c1642c42c981ea86bb17dc2fe840e82730d742a481388d371cfc30184010d360f8c3f248619a8a102239fc60308021ade33286610fc50f5e1d5831c87370e6c1eb4139a0f610f410c82170c9204e435b873e906f127c4fb845a8f631f041c882a102e51d161c8817282e3190477586e102e106ee15187c1037609420b8c63f1dce1904775883709260024003903d0c7606ac77786591dd23b8c3a28ee50c16148c2fc853f0a7a14bc7388eed10c214142bd85b108b61ec4443870f11a61d0c0b848618a2a12f441ec01f1c19182e281860b0a0d1d1631f8ee7001218ec32c8ee303563ba40868edf207a3bbc3208eeb106e124c003858708b6221c442888b117a2114477883d0e8a3bb43e088fb0eda0a74150824b070e3b5c10a831b04360c7c0fb483d8a46219241bc63f106e3b94773883d0c821b84775483da0f6148c7978d750012001c81e863b03563bbc32c8ee91dc6286c00c8e71107a26fc776483d88a6181c1c38337063920de7978d75210e00647384825886a1ba481e47a98862003c0908241024629243d1c44900991e8633184f28f330f240f4402f805e273237bc02f14611ad601787a08ceb00bc33a42af805e0aba357c02f14a11a0601789c68c6700bc4da45bd805e16f22f4c02f0bd10afe01782be8c6300bc4d9462d805e289a2efc02f0bbd189e0178a148c3f00bc543460f805e23722f0c02f0c1d16b601787a28b2b00bc2ca419b805e066a2cdc02f0f31158e0178562897b00bc25e43e7805e0f9a23fc02f08fd15f601789228a4300bc2be4293805e0a4a28dc02f19d905be017816e850f00bc14344d7805e135a144c02f05111356017909288eb00bc37b442f805e2d52214c02f1a7110960178b50883f00bc58e4417805e33c21f0c02f08e9079e01781e6807b00bc01e43df805e25521dbc02f12110e3e017859a85cf00bc4824257805e0b9a112c02f0a3507be017907e83db00bc43a41eb805e18ca0f4c02f085d05661aa89dc8227017c11240db811242d2051c05b039a336a050c00f17a1026607e8a0080fb0714479813500df0ddc0a9406d8932277a035c58708b101a637087fe806319642199018805f00c401781ef03d218c43138025004e006400f8cad19c62f0460b8aff076e0f7c03e8489001e014c2f0403181b6107c018802f03de07ac0f683e1182e0284051809902b22fac089806900da01ac037897280db07bc0f581ed00d22714036897082b307bc0f5809917d6056412b406983d607b44e481ef03da2754034897482b307bc0f481eb02b227ec034898c82b307bc0f481eb00de01b44bd412180220482052c05f1a3100c60188cd1005e07bc0f480db07be1092018c249006207bc0f4815910c2339c08083e1014a305a12bc1ef03d207ac53389ef00d626220acc417005d029602d80a5018603042bd8493053a404a018c38708520414018815901b500c61c38429020a00c412b80011332320467c839119a1095e30f8627070e00c40f481eb085204140c085b104ae1bb41134257870e10a40f481eb020a060430f8627006216c40178257004e007c64183b71815095e1c3842903d207ac08281810c3e189c01885b1005e0e3c1c8801f186a) (ReplayFast.packedGroup 6 0x63c0394a45948a2afc51bc34103d1115e1c981810316174422b4a2f896e07aa4f9c0291d9927ae33c8d78939b007c708414d938605324e0c2f90de5200e40180251381200e4018e070036354a401c021003e200a4e1c3812019270600f80191aad26e624f8b58936f204c31749ad80323a624cccb9b0e5126364098076931703f475149738b121ca24b5c0fd1d31253607e8e8e9147001c0718af307e70fcc0604795800e41ec3ca86428677228c325429f853e0cec70c429f93160a7c1518f4c9287163c0f54935958a0c72490c9c302752456199823f047607a215fc56f057d01d61fc8074848f0bb4108824691fb0bac177861091eb0ac41a48aa491070c6c2178a9090eb13ac22740d38b9e034a313c0ff0c4d0d96517808881af0d9406b40db8cc2036a3f8c375153101f607d807c8147186c05147d78caa26da1acc0fd06b11f5637589cc8e7f03fc39f47cb81fa27ca3cfc3a313d518b61f8862c8bcf10cc2f3441989ca106205bc601016d1e7608090a082fb03f40be43d782020f5a3cdc0fb10e91e660088a3684f70e5413d43df81fe0f7a20fc375083d1cb625f843a8e1f1b9453446ef8b9a2922362c56f131916fe2e785be82b303f40ac466b8e7a17ec39d433386661ecc448463180221182309cb8d1e95177e31f8ee68b6f2b6c31845798e821cec3098adb0bfa15ac0f545758c7e3892299c2cf05de26e4169452b87fa0fdc09944859382154a1d4c5f90bf61b021d3c5f90bf61ae21b1c5f903d614cc261433b9c4e0a8470d428b8186130414542f58da607aa07ac0f500950b9e20e82cc85c725cc1718f5b0a4e3d8a171c5290a563d5a16bc6411f810a2e25681ea84170ffc1f8878483df17ec3cd4089811230aa092c78b0bea1e1206fc3f10079024631086290911022636e87a70f961c3c1bf879907a2022417b81e9074a022436e87a70d96220c0058657181a0c72044c6dd0f4e1f2c387837f0f32002404884330cae1a340448a530512038432784e50912173459e83f5124102461e8865704f207a41d3878516021fc2044c7a70cae1a3436e870f0eae220c04884330f321f2c1bf80df024a07bc327844b01120a4c24486170b9a1e7a044c6dd0f4e1c3c32b868d086a10c43e5837f0f321d5c09281ef0c9e112c396800b000a0f4420a8295090a02242f080490af21f5c3c285df05c507be3cc87a70cae1a3436e870f0eae10d40058431000a1f2c1bf864905e63294242848301121784396804b0af22bec17141258cae1a34092864f03da0bcc65282470bc216ec3eb8784824b10c483c40df8f4e195c346843108660f4409282f5194a037c2ba412585260a2c2f083ed0be615e206fc02b0d2e1e9c32b800500120f4433586ef0eba0a54652841505ae0bac32780490d76102426f87d51a8a07bc04f80c10de616dc06f812502221e7447a88fd185e2f54362894d126a250c1b1820b07ca0cea048c4330f961e641e886dd0f4e1c3c1bf865705ce1a344cc83a9160218740fc89ad01220a4c24483af1679037e4b580df122907e61e881ed03f20242580c3ff007926b600580090512038465783f508020602048c00b001210541fa8401052a02440c0433f985e0f9419f43a98866195c3d386dd0f0a24841d485cd052612224ccc7a70cae1b7438787cb06fe1e641e882e70d1a120c27289990f0a0ec44d649998cae1a342728483133207b4327499987fe18744d642e78cae1e9c36e82f705ce07a43c587850fae165c36989988e5b15ac57f89210e5a1bfa57fc5cd0be207aa3ccc8c10cae1e9c34784e70dba1c3c3cc88830d961d5c3cf85cd03d51e6632b87a70d1e1b7438787cb06fe1b542bc85f50f0a0e943864579924242a43eb879885c715e4171813b0bee07aa57dc6570f4e1b7457d85f506021e1257dc30121511cd61378b6881ab04141aa81590a82035457d45818b020d4c39a4afb8dda1d0238ec5f10aa618842d846b180c20eac1df89d704c10d6621883550dce0564358863a86930d641a481e88e1b0ca419681e88aff003c4a7411f8b4e131c56083af21321c34647857f07f6197408f871c95f3017c29048278b16209c56c490980ee0e444844af584ca04822f3c0590026179c00640db8582017412f80db01892bce02980e30de52bc617683f704220b322bac48b107e06542728575089d1dfe089877f0771190e061864301892bb621a86e5035509c621a806104e20032574cea31d3a1434718439f873e1e1205bc431086602dc26241c387d2070a572c3f903d1248e4918f72883300e420c47ef87a61fba571c101005d2b8607f86ed06a22b7639a831892e315a44b84adb8c3618a42a64acd800217cc2fb80c892431b7432b89209597157c39acac505650ef603185990c36185c1de873508c923462cc861b0c2e18cc20786590bf22342564c73d0e760fd43fa4ac594ee0864805898885f7108c5c88b9305f6194255cc05f07cd2ade04a90c7012d2ad61a990989567137c27680c29563129c2334aaf88923632544c43d151210ea0eec601017e0772554c0ff0a62052409b4985931e23dc1e685c2897703f44c244a981fa1b9c09b8a590e79078e25d84a8825f04bc21e416183c607842c4816111992a9e2a4891e954b229c53b81e886af0b0c1ab436b89020daa551c105005d2a7647981330a6e054a54dc23b0405)) (q (ReplayFast.packedGroup 6 0x2ac55f831d074a2454501c6411dd5245632b808906521c3438586d5115e19341498ca4881714fc20580ff14a120fe41f8eeb0c823b2a41fcee3086241bc3328c2b1dda3b9c04e8ede8fdf142404447a98266334c09b46a5845e308462083f715160a2450241579456055c0a8815904662a92336c74f0db60d4c25d866d0cd62b6c2a686a5067502c682280b086930d240f485e304311dee373835312691dc611b8449107d1ade3868a2887eb19ac1fa43598a920d62338c2ad04c513f60b783a10fdd111e223874f08921dc432882430e190cce006801104823cbc3d484fd0f4602cc4e840dd866624540f486d501b918b61178a8b065e2a8c5028273002618b462043c5881e0b9406a835514060f1433843f58e760fd43bd86b7151d1c5e36f80ff14a21c5a25ec4bd08752cde08286ed0a7e29442054add8dda2b72599c5b9132d10be2af842f04e5299e3728a66966316445194b2f958a0c620efc1df00952c6e83081e889f713ec30a45018a7e03fc28048338be220ca587c1cd01852bfe314814e94ef3fec0c5475f9ff6425225ec52f09790dbe5878f46861b17fc3ee41d789c21aea09ac1d702690c1e58d8f9c84b70d4c37382170b02367412d831d06de367c31f822f1af1096e1a9825b158a2a4212dc1011aea03f46b4830d06260e1c00583071b4e162c10c863b053a096c6c6875f0ae6368461b8d58860f0c34183831320920e64005821714ee18ec11481e90eee35e41c186410e22368a3afc58b20ce369410c829d04a205cc42d87bf200a1d7c4fc48e384fe238a57cd03321052ac6291849310c92a9e1f882cc945f110c0f5467186ba265a2f6c5ed152910ae338842a85cf0fc417383b29447040c84b842a832f0f3c0cb44a7894e28ba500c6910d1a0f640a049ef8dda041452f499b8ade15a417244a58cbe119c23484a5128522ce2e685d30a0113a60f5856b0ae222ca01bc2f909d2020c01b80f8923f27840ec4819831e2422399c5070a021b7c2dc46d185422122338c6350a0916f602f894303d6119423f89a70206190c07c8c69082a19c2290c0630a4215f632c80630b2a119a2b9c3910c5e40ec40c45218cb211f423c8aff0b7912c602f8ab088eb0a745d241e5935e016c47580c305de07921c7c6e903d60e3c29d850688c719544bc84090d960fb41608289138911161c8891e867b03f40e2805b11ee060418a83d31fed05c68588b330879057e57c865f09621ccc450815f067a10ec2908aa70afa280403184750ae6191c36889ef088a05c47654445a0f6148c21d8445058a266c2318e1b002e2aba4cdce2d00423d4a222d07b0a8a288c222433d8afa0cf248fc58b133521061c3831c907b20f473847e1870e05ca231c58b10810cf60af84f10962197c219833d08c6247c2f887e090830e4454f899b11321efc42b88410d810cf60af84f109622cbc30b891f067a27c2597c4b1165e10ec2b4891e965f12c432f843b123e13942b98b3693df080c6198b2e8fc340644f84735863a0f2418c4475914212c432f86bd0d722cc44e344458fc20b2c360415f82be11d425884450876186c45084b10cbe13ac35e86b920f614f44e344458e6a282422289438b32250a39ac4b10875057e2b984b10cbe057c23188a108ce15ec0318059182a3ebc7db8de51eda3b941378391049e216c41790071c95057e0af846d114212c457c85210afa28040318f6d1f5e388c7db8de51dca09bc1c8824f10b6203439a8f2f1b39057e0af84b108fa3a7483d853509b5057e2b9815e8d8b11f423c81ea88eb12c432f843b123e14e427d86c508c5057e0af88a10962197c23a846708c601642cc858f0876247c2b4853d166e13ac4f74475923e12c421d853908ea1b14504451b803e38920afc8a109622be47d7851b1362421402c80631dca388c7db8f6d1bca06cc1c8826f049e216c417815f031e392a28dc4b10a363ebc45084b10cbe2be460a846708c60164031857b1dca388c7db8f6d1bca06cc1c8826f1e712cf631e863f1e312cde0f584910be2118a54dc6b502151dbe54d81e889b710ec83d854509b51cce00085208ae712c432f840913061b2c5988733138e15cc3b7868d08f211f421d8b33888a07aa399c4b1130610cc48f873303552cc632f83a7123d2cbe836829905ee1af214dc3f707de1054208829b04b908a6114822b03d12c8e07e835108512c86370842917ca0d041a581e90e1a0c6c58fc3cf0e290e163ad83850ad604da58ec6dd0f561c4258dc6411e1d0f1e17983c6962b05440ac83270b5f0e840f441d180be029408984b90b9a23ac06481d10b5d2c4e07e80251ba12ae60828ab8933b1bb408284310432267418e4b0f9ea6161c7a442ad855a0af401e898911c51c261ae8708961b0aac1ca81e8960f15c41724b038bf2030a580c545110928c626e84888fdf0e5402e877d919607a22b0c5390a2a07aa058c70d1489013e000804f009202c417785608b53000c00083af15821df42d487ef031108c61188a3094cb299467b907a946b28240818273146a062257dc49b119121e60078878835306a42e88a32926b24d418c4aa586f6262254cc37d007929a61be815294a7016c0644a3f86ea0dec2af424786ea091a2a6c5690a99270620a89c092f319544bc4879886628fa049c093012a099443c4a49893e0a8c809407388e6) (ReplayFast.packedGroup 6 0x263c2eb898482731f247978449027107960e281e4830f061c014801b1b322a8458243b78036366a1c7c05b0b4207340c1420d8ba614620c3c02902f22d7c1068b5f02f2061c1c7857f12610e3e6f08aa116e9061e84c8ac106e6016c0e2834d041629ac05080e3030e2bc4060420d80ce082c31f80251d322a8474f418781c6003c84c8ac106e60ebc02d89810cfe113422581c511ee25a40c3907c84170ebc560805b038a3ff41e9907c83df42645608373069a29aa0bcc029041621dc0f7820b0dd2297c29e882502f22e3400d8d8d144e3692105c179041a333a0f7cc9302f32e341068b5f071e10c43e48f2f0892145c2bf8493027205e4332820a827312ac374843d0a7a0edc2c88a330baa07bc09c8b9283df1e0c0f7878a82f310c47b68fb11bca09ac150817908e63ebc6158b3e871f22840838b8d041a2d7c7cb8ba916be10d463c8de10dd210d41c78f9b166306ac501438f84d600948008e9910b63924406864100e634bc7ce8f9908da2cc404487a70cae144c34686d3071d2e3610688a11f4620945b64b738c7e3f72557c63f1f7129c63208c5486cb14945e688cd16ae124c44c846d10ae0d923c9cd9f00863692106c02904190d96204879312f108365d788a1020e08341b28583804a2d1a1b2c3651542324a1b2c765126108365578baf0b0608341b28359168602743f7c01b1b3d160e55083659926083610688a1020e1d94501420d9142041c3758aa11c920834365858909e20d94802897309ee1fbc7ce43658cae216c3208f9d06ca2dcc457420d95423e6c4508107154239245af85890dd613c4106885b105e13fc802858312e611b47ce836501120e1c2849007171a3782106c2a10dd63fd4800820d070e09946f0831d02b229c4029800f01c61ebc3084bab80362eaa5d7c8a100523e545508b6c975700946b64b8d80a6003c0718c7915762adc04a85d712c12abe5c68b5f1142041c01480ab17562d6c00d8aae97572d7c5d4c0ab1ed12e365af88a1015600a45c64ba78e9e0cd2055c05d01552e8e0148e1e97430b5449d420ba0de2cfa092c7a70dba195c1d8861d024a1e143f286570dba1e9c105470b8e1602225c6cf7915422e323fbc00b0fed21ce24c887280df01bc2814b9b8c823a8a367c6bb0d820ea43674b998c823ae25afc02916bd2d3632b8b4c971b18fc7c04b878c823fa23d1c00f1e5e145c3d185f901e213225c2c431035502ae37580aa96bf2d7c55f4b758c7e379a5b8c6411f752db631f8fa496bf008470f84310cae2d7a5b4c6411f5102364d7808d131d2d9e31f8f7a8b53018c08085a896c700840128e0a96bf19048378e288b5310cc2d4800c96ab009473c40db8972036c0524b51803635f21cec39d03d213544654b4d8e1a1b344574b4b804e38225a4c63f1f5d2d1e31f8e9e968718fc7de4b3f8c823eca597c6411f192cae31f8f6e964319047b945338a66097a582c63f1b3d2b6e00d80211ab12afe0108574957b00940108e08951f19046d14a7f8c8238a2532c0211c35294600d8d5a8eff198c219877e949f190431f8fda94571e9c19a4a038c7e3e624a2c0211c3d24c60128e98907b19047ce477f8efe18ea41ac34306310a961528836871f03fc1c74801873207a2338c03d04c5111e02e84fd0ce209ca17dc29d106d08ce3ad8bad06fe0c620f3c6cb0d1d04e617d8a4e820f079c08381391dc2009c0ab8e708273079c0838ecb100204e473884f10c82007c7758e0d0032229c2238d7483eb127c4ac41e79002041c771883d1d963bb40f38eef15f605cc4648e0d1dd2124c16384090bbd079e0838801107a3b2c7768525086e13c44f985510dd619042ef8eeb18560d9441a80b10dee0c04119894503ea24c2068c65b0572017458b80d1178a0a6c0f349ff85622f8a41ececb107a3b823dcc3950f7120f64008107107a12ec501483d89e239c4480883c91f308dc5d284491e5e23e432741758e5a05d43238b528d9f1b3c26249f381fa1bac1a88b2f1655247602b89fe90033b9440081071dc22b840138e70900320047724915846e2472400cecb020e2004501483d803235d2400c6df0e7e39c4400810508520d0452d80191aea08dc5d284491e5e014405c883c911b02041ca825c8ac32e644008585020a27bc2b08b2087131bac8658388907f223422d44bd83d6110421e4107820e3b5a055c4bd0155041e41f81069083148c608483f883e0d6441f45fb82b20d5456445e9886a1b94086441f80523b821e2c025005239ca1c6c54107890e262f480aa843b1054832417389322322083cee3083e3b2c76b891509e2057431f8ee70c823bac77785871dda1b840838ee11192149424984991dd206ac204898312ca17ec4e341078c823bac370863f1dce3bbc2c38eed086206ac0bf8ee91dbe1f041508173071a0e2408380250d15041e1c386e110820c6c5328373065a2c1433a868115e226ec5ca8abd043a041a48aced71d963b9448a8ee100523b5a48ac6411dd61b7c39f883f804a39c2190c40919ee0c823e6c6e10355133628b8f2f0a46124c26647178a7e1c5a2f4c8b70bd1107e41f8ecb0bbe107c50145e98dd612f400487cc897b0eb42f4831a883f195c41286dd01121e9c1b283ef13520e640f486d5115e1a3420f829314fe193a21ec4bd087920fe41f8ed713e6177c32b86eb2196))) (q (q (ReplayFast.packedGroup 6 0x171a21cc1ab026904e621c81390cdd171e0128d64887310e409c8cca887304e406986ed020a297c25e8623087224d41a5852f0b7a171a0d2c10500b6164c1cb81a50311171e4f58a8f00322e6a2dec6ed0a2a0cb438a452f926a0d044418a6303d1102e158885f042904e62058517020a034c797849302721f2429785bd004a3a6c7508ea7120e0a8428084d3020d16f60128e8e88170414069857f0dda145c2058139064a376c29781051e7a3be47a9826b0c823d3c2808a331c82041c2bd8818864b1124797851701a62b2c05cc237174a0c9405c44098812271c4c1430d90de0c3483d45498f822c2a11cc239147914fe575868e8a5f161406984b309e623143ee8f2f0c6a14e42de450182061c1c069440b8816297a21ec65909e5102e29c852f01a628bc21e415582aa038c3ca8d2309262bcc14e84d2817302e4028413596563c0a069c0d30a921c5a069c0d30c4e03fc29f87170246156c20590b10c12171c4a181350a02430402382048c4f16940318a730c4d152609185491005034e4e080d31c41270601087170a92034c09180171b1126467d2863d1f51263e0088aa28e2f1c5c08286ed13de14bc29c89790fba238c0f58943146525e632c87fe8fbb128c5cb463390de2a0c3ee451d8b4a018c319440b8006000429f840b216218248438635095e189c2d2851d128525ae0128ea6900b2014326471781a63c44069896b1d361c5c5b4496b81a6007c71040e9938603a24b4c31d169e061247cc3190e6a0cd420983b2916718f47a545a1881e2ccc17242bb9b3e18f46d140d38576034c47c84510b423822069c2bb11f222cc45d8b850dbe19540698e08916723e415d88b30e2e3822459c2bb0faf389431e8e288d1b3a8c31e8e9e87b3424419a41e396863c6a069d0870ab603fc29f84310d96078c45989790fae1a341ec80d30a01241e5cd8e7891fb29fc70842bb80420aea47cc0250575238e59e8b711e2922fe00c8dc0915f0d041a5877103d20f54182488588ba07a4195839504e51c3e1d58061078609ec7fd46b186820d2c5b784d703d20cac18d451d8aee04d228dc6b11e390aee15d85490a3506ee0dd82a30a46147441b4549886208bc2c28c21042a16b438786ed0c5a2a2c31d854913221934202832b0d01146e15d8123166e200a1efc013005d0cce24989de8247048c218801106650aee15d83df0a3639e44e6851b910a18fc412851a910b20941ef8b4687eb18d41fa47eb8db61faa2fdc6e70bf5220e1ba8b1a90bf0bb44e04833883a23f23c1c6e71105189e31390868873185c21c44478cb6111a1c4c665071117b62f682728ef30adc5864771a08a29123afc5f11109172e32d88e289f7172c27d438d82fa0e323a4c5a51445087e21a821e8e7f10d442f47338cae22ba0f0c2ed154902de27180b6811707c4045419f83c2067a254c35509511c1e36f825f14be12f629784bc8103198404046dd802e35e2358c6411f911aa631f8fbe8d4f007c5a3461d9ee618f47b745d79d1e00646c645cf87ae1ac41fb83be8ac300646c242bb857615822dbc63f1e95158622886ed0e7e15842bac9cd1cf115862b086ed086a386c08685748ac3007c22886ed0e7e10d4747810d168d06ee24f861d149a06ea15dc4510dda1cfc15d839c891f00646c342bb88a216dc15d81068873173c3578a08857704145338add13de14bc376848f0ac208cc15d843917261a9c3ff42bb88760aec32387ff0d52085215dc2bb1a35123e0828add06960d044f785390a5e299c57086ed0492114421a86dd08721324693848f09c234c450485d7100e264432786690e0e2c6c3a486948baf04144f7852f14ce1bb42eb46dd9e5e2b8436e8ea7003e241a36ecae10722163436e8a490e5b382400c8d588dbb317c6d0461d836e22fc34145d7846626422eac2a3106d16de0828add06960d044f78b4f0a7214bc5338ae10dda16dc21d844103d6164c12f8a090466175c0c2839716360854340864c8b6f041456e834b068227bc5a785390a5e299c57086ed08a210e42db84e113222eb43278b1b0ba70cb486245b7899207ac5f2859309ae07a40d281848b4314fc858908701fe272439984c88b2f007c3bc45498eb62eb411a821687632f7c6b4425f8206097a1cece85071f007c70c425f8b2628ca096c77111f10206218812d097e1cb402e82c1217e031412f84eb0072020485a432381fa39e215ecd630afe3732138c46d15bd09166da8fd10afe37ea0d7cfd51b7215fc6fe417180363582045c08b02e2061e01286ac82e3022c45b802502e2022c320898a82f31d9453841718052022c5d78171004a002c53a868b129a30e42c482a1003625ac615873704da11bc2498f2f20f636942a48d6882e30094045800b175e253404e8c2b0e6d04960128704811705c40bc8187064618745af83b1024a0afc02d808a824b09c433286dd0ffe091433286dd0ffe187415e83b10772016c0d784070f4e0224854839d024a3ff44d485b70eb21cf20b8c179030e2d7c1d8861d0cca16440b882bf805220f20b8c3b10cca18742c88171048b00a450141718dba0ec433287a7011242a40b8878508960afa0b8c61d057a0ec41dc805b073a04941229016811710c4006801501160e3c0c481810b2e02fc0b8843b088220ca2c8c05b1e5e15fc05f839b0ebd12f629c84bc8a7b) (ReplayFast.packedGroup 6 0xce477c804580ba0ae420581c1162e2d6c238834b03d21bcc1ca84ed008a0a0452a4339907e3be2155c2ab067a00d4155820900c20eac0808a6b086232ec3b088851e223c741cd8015079a238c4728338879b0eac080865b0b220efa19cce7906723c6a1cdc3ab0202282c471839b0dc228a419683d7212213541af81cb130d0e6e1d581010dce417c1eb9091069e29c2155c03514d63be408081ed0ef60f3415585830b2d0aae1e6810107c2199c50890a3082e0aac35a81dd0f3a0e6c51b43cd80c20eac08083511672085c15b89dc806b00d4789424d8dc224d41a585d30a5d00d612680351df20cf60108e10806b09345358035067a3c0c22881071e3a3be4409855c867b00d41268f03092a29ac1e68ef91e3a15cc78e80fd067a11fc3de868688ff162c765433d9e3a11fc19e8eca88ff15ec50c88c50966017c46385450a6a119423f80148d0f041c3d88f288ae739b44318e7e867b1ec453340359e06093424a8a6b079a3c7473c8a6b0862093419e8ef90542161c22881010ae600d4249845b13ee3c6a2b9c2a10ae60e1c4248a668ae7071402d88f703021d7c295433d849a0cf424ac0251df10f361ac8e78867b39e4535824d1e2212cc08089ef0679093653583cd08a21f1424a8a191e061144083824d0d0e0d4c10c829d1e3a15cc708468788a2041c3c887fd0d0e20e479d46878f8e14a44dc8e16892b04043bd84950d0e3c347078f0b1cee127c29488648d0f040424a877b0d0e385400f8e7e8d0f040424a86870a521fd42298607070e0cdc18a8219149622723faca450d0f381474082a30d0d1f161e687c51e06114450c810714d609343fa8f1b06a63c7410c829d136d1fd678e87c78722419a126c451020e0c8c3bd824d1d0239fc1c88452849b1e443fe8b5b06a22ce410b8935053a191c31a86e10c5e0944126838704ca0c5457b8f328f8b0f3453581010ef60c343e28f1b0b3e04043bd85290f8e161c3e088650c0e124c08c907b13e203a42f889e68f8f02e441d47c58b3e39e23b1c6e1145224d4196834b0a5d167e2188cbb02021d4c1a881c515a6085a1e6c763079a167c78183231c223c7476582a30b1615ca2cfc3cd0b3d1d8e1e681010b3f29ac24a877b1202165a234c65908d1165e2cb8e78892b0d4459c889d0b76292c18a43cd94d61254788850b079a3c0a285c4b3087613cc31a88c506a6229c10b87f50c921cea1e6c8c50a460f3478e44198ef6231c27988c50966017c31a843b126a15a41a883bb0a9e102c20685f10832119224ac07f1e2106de3b181b680ff04043bd805b086232ec27988c5096618d421d8585126a15a401c83510a9e167c0e680a300fe060a0cfc3d51455064e2c382a1072215743a284d31492216c3e387c5092a20bc802816302ca2b640c9850b004a067a538c32d0e1a135413b89d894d706fc78741ed857207b431a83be94cf006c6c04a6381a63c3a4f6c8310f21206e33384b310361d7c4f64a278be616aa295c5d10b5500d607d89af11d6189417780350a560b322a0c54111d527ae4f58d7e8963104c51341ed85720f5c28889d9069607b40e0447b88f612c252fc43501fe2d82526c59d0985291600f8e16947b006473d4a2788460d0c51949c991b2277a41fc351162d1d2637085ce8c33188430c85aa8acf199c0328411083a0b4c5e243cd9e362724765408d886a2d8404683cc8a3f1b7c289851e8aa71f042c6883e8a0f2824626840e877b169428285070ace154c2fc83bc8a7b009c483442b886a14f428243cd80be10d42d281c5142614f42154117879a0eca046c4350b4a423c04681a30e92045c29884a6837f2cec51381be94671c3480a4a23838a288a513ca27145f0d442e24a2780523be2511c1330276052401a8b030a950cf60e28a790c4a0bbc16683a307ee0cf24f7c433135e07140318a790c4a01fc0728aa70301247e0008acd123e03224f5c0191cf920fe1c8883e93bf14940db48f991f20c724e6c1010ea70d1c1a881c5170223ca2fdc74f159105ee2fd815102b21d4c3a7817a90733b4c41c8e1493931f04222477d8756282a362c2af0ef9129636284a4938316fc3494609868a18224cec10102a20d540e287cb15391506634862481ab0414376854101aa141a4b7cd59003e0ec248ac9af1d09221647b81c516022212446c0171c35110629183370c0d079622081e488a7161c3e0845316ba20fa442c5ab0ba20602401c3a708111f7600b8d9c8f4707144bf44bd8b9a12f238bc51715623cba383c1231df11a1e2c388368c4f160c2e6c5170b8a1cc448a458580b6034c312907b018607344f84583817212f229cc0530b9a17443ba40b98a2e112479780b90b8912f6069851708923cbc09689010b8a08dc5d281290f462a12069cb3701a6041453341399b72006475d40d3827212f406945019d3600646cd44bd824619ba202c01b1ad1034e069810502721bb42c2812314be1ffc25e862319962a2c1178c410d0e18b43ad864d058607a4195840487b32a2c1a58884864b16341c89006827304e421886ed021a160c09c89ef01a612f419286ed01a60eac2888501034a0f62192c325027227bc06984bd0c4610c4376810d0a72184c069805d0e7e0ae44ce81c112de03041a58883111a2952192c4310dda04e408683250c26160e2c18b548c130ca418c45c78036)) (q (ReplayFast.packedGroup 6 0x1dec03f8f270b0e029408383910f2220c43fe90070c5e376414e857f167227aa052c58702ea3cd4218859f197639f42948865003230442498d7f144200e42c2407f80fe1062021c77b014a3e5c0528f69014a010c5358139058e30dc0b0810702ba21f41a88551022e395c72c8e511c6614a416f4117986e0d2c1a88107058e19040c883910ae609a474c82df0a5237dc08b837085bf0e446088b5716b2111482688990cfa124c3df81b105be0324029847a84d33aa46f8801915e636a20c8cfe71fca3acc29489650f9a18fc7ef4161827230dc1638471008602945358191186e0d2c1a882c708e2058432082691d623f8c26b8a6d06e300646d74269986e0d2c02d82c708e209a42948865092618fc52980c5072626cc16f84d71fb509a661b834b06a20b1c2388eaf17ca135a0c8c34b06a23acc00c86411b623f9453684d68273010c0528a6b02720644083815d10fa0e441348e551cae1f1c4248c1d1c6509a61c885731f2a09a41a883710aba045c6fa43719f3e1f1c74c426987223e7c7cd8b451091064609c8043014a29ac0c881610aa21904134837105b23e6a1b8c5451fc50b662c3805b0f8214a4833860702320e1c19b84570d6a085c4b389e500760032134c5451161058632085451fa504e67d080a58ef604e40528f07004e190474a84bb1f19029602180a50272041c0ae81bf02c209a41638ba5003a3672134c26905b20e442c6811706e20aa473385731c010dc673185731bfd045e63c805301c6003c4a980930b76045a16cc269004e28bc75f426984d20b6400e8dbc85b33ec4154c4990aa509a600e8dbe82c300740138eb5145e36ca09cc0a5008604e408381610dea3dac7ba8bcd038712647b841618086029409c8107037e05740b08269038630dc19b82c70d2e162404f82090a4a233444b88d30e4e1c941a88551029a2bf44f183eb0aca0dc4154886920aa23720e1c1c304d300746cb41c3979a126400e8d9282c300746c74139808602940ae81bf04d20b1c0838ba5186e0d442a88b5306960b1c0a681390aa2058416c81c30a4e00746b941c3872216245ac8b57119a2bf4222904d092622643df81c30cfa0b7c45f42d99b8e006476441618b120cdc34b8525179a05844668afd13c6124c24b88971132234c42b87270e4a19043df87e907d615941b886bf0e9a17bc46d88e7076a240c4d087cf05b201da09cc1390a4a16442c5802712ca1a1a134c043014a06fc13485c9020e162437b8fcb08ea39ac2b980271c063b1463c83510c7224d223ac49908ea134a37bc525179a233424c889910ae3f1423a862e8b933b8c2e48fef1cbe162c2b98641004e37f47f68ebb18f20d4437b45c98b92162c1c888931f4d17260138a2f1d7909a63a98107013e0824134801d004e19046b984bb1b8909a62c48525179a233424c88991056215c47686410c7e1dcc1c884450c5e01dc3b581630f8609a413385c90f491dce00e8dc28ea73b8c7d585910b160e44449801d1b691ad60a68219126a279416187de8d231514763468797321f3431f8eb68cf3009c74e4647967e15164ff84288323016c3a98351144632ec31c86f7032102964ff80a50a7a10a621485450ded171e071800f0cfd16ce071800f0091165e0138ea68b2300746dd447b8ee611ea021c77b008515ce1358818896f37b47e5826b00ed010e0218a6b086612dc29ac6590a5f201c41e44b7940629aa23dce531ef637cc77a8fdf0817063c2b94043886614bc021840b18f206fc219864108f614d40df440b837e102c2198b4910da2cfa205c8c7002a2e9414e8037037e10cc2058659100e160c16b447b8cb2201c359404393fe14bc463803700be0d1c1ab81e906a212ec2e28219126a0e1400a863508f6010c19d81b5183229bc25b8dc88087295c02145838c82146c7e38eeb109e3dca2bac18f04d615ce2c589088ac7191c10a452f8a5e29ac21989ff107a10a640385450851157675680191b5515161a5834109ad14be29784330cb2201c052853c89af135c35b452f814a06fc219852f18f214d631f8d9f00323a7a297c8c7002a2e942e28a6d05860d0426b86b711c512be402864e814b0d442e28752806f017c25c82c7006e029223fc9ad1b3108c611881e8889718a422580eb0b660142205c63f004e3a7a19ec0270c8218fc760433990d6193a01bc0c5006e0852140c2890d2104260c588df0305010e3e8844e806b06fc5318f1314d600d4084869705020cf402142ab8862201c12dc02111f9010e34b8281055629ac19c8ef908a2041c34b8e11093e2d64291907b2162285c26489a30bfe39e44fc85291e3500d67898f030d2e29ac01a80430dd610c412d903d11ca238a12dc69714d600d437583cd095e3c42021c25b14d6010c1ac85c680873c0c34b8a6b006a0f3412d8f111542082400d840b0086360212dc47f0d2e00d45358ef906b219e412d447f9e061a5c01a83cd08fe1a5c53580350dd612be218903d1e36027478a4495865a238a23fcefd1af627cc51e440b96a23bfa1e6c69714d600d43318c9c86730a04155803514d63c4419c8574873710c480c43399df203f423080650cce0f842b183510f5212bc10b803b01fa0f841a887a9102e270c4904281855600d4535881b020e0a04788801b0eca35e20dbc529036e2a7a140c2ab14d600d440d81071e22) (q (ReplayFast.packedGroup 6 0x5520dacea91d620274755415581d200b453589ff0162293a074c0e902aa22ac01641af86a6086410b839907ea0e0c47a4155805a03a437590cb01fa29ac0d786410c7e05541a9866d0b8a1aca0d7c02d01fa149419e814d93fe1bac0d782c30e1a06d410b8337068205320dac6eb042208d44008316835f1bac10c8471066e0d2c181814d83d21eac58e87150e861424555872481d300b40a680e9032327cc32e8b53186e1dec82289ff0d96220c3b887af07a21a3a0a6c02d01d2047632b811c81d329ac01680e9029905560138ec2829b27cc19e411d8ef61bac4ff88af126903a605d802c81a3197405887a70d9a241205dc9ff016102d60138ea280ff00d479140458f5e0e7a01fc24b126d00b601f802d07c60114016803f01a22d22016c03f1eda01fc016803f02ea011405d8101020e040407e8fb71f461cac50d85731bca055405a40bb807e01fc0ba802d020203f4003843d0966231421d87950fa2142c4f886170be2119424880e3016b1ab400c8d9c80ff00b401f8f9701fa19e2022c0351e5900fe016807f02ea00fc3b080fd020205840838045032100fe03f8175017602d40838161007e150c45383530dce1f8c10b873b0e9e19245ad8b68807f00b403f8175017602d407e810702ba0c340d780e91ed63dc401f8f7481d300b403f80b502ea02ec0838a1b01fa06bc0b0811d029a1e440aa87fd01d105367d38fab0f8e1c1208ec39102c203f40da8b5b0f222a4c41887fd11e20594074862f029a1dac14e846d0f1e085410c8b57102a19241888303023a1c4457441b59b36006438241af9d4e006405c8da682c300d478b40b5817601fc0ba802d000e10f425988c50876148c2b487d101fa02d43ca850b0a9e185c2f885fd08ca0324248829d01c61aa42ef8a9f113e1ff431785d68177040401640b5879a3c5a03fc02d017603f4080815d143602d41f186730aa201fc7d08f951d323e6c0da8f9e80ff00b405a83e30ce602ec07e807f0b2d02d601680bb0202286c0ae80fd016a3c3c7d08f691f2a392474c8107072215cc6f081611f3e154429487c700322d047cd8d99058e228a0b0c353168a06ba05ac02d0176002c05a8c37062218ec32a816114d502d60808a1b01fa041c05a835304320a742cb8027129a06bc38240b5816a01fe013807e836b14a43e088651712124c34d8b24835f18bc3a2885b0f7e401442089f8832303445b6417788ee116209ec4ff11d102ee1b3802d00ea29ac08080fd001602ec09e8f691f363a6477083910b16419c7cf90190cb2280a09ec075027a040407e8003000e05840da8481156e038c364413d820204f47748de91ee215d4726413d81fa002c09e858b02ee0e440b08893004e196480c8ea482ef009c4a641618c7e009c39b40bb81fa02ea0a6c003000e0e4403b84d902c504f6013868a82732b6484680768233009c7474075858e30dc08984b90cbe29e40bb8b2d00e9045e199897a81d30e4425b8453137a37a205dc5971f4102d67d08fad1f8a0f747e540a58c823f9201bc037118d01fe74d8ea102e63a92021c1bf1e4100e63428a26805b00b4019c83f03da017415c8b17038211c41a5885f084a07a431a839506360f4412e402d808605d4016877b00fe0c340198e3d1cd2391c7318e671cb60294083815d0071029632085451cc900ce02181750ef60c3403f802d00663c1c7c88f8b1f1e3dfc3e08647020e05742c680a50c4e3a546c8814d027a279a052cb3906a20d5c1588a33165d00ce0218175005a3ec4021817500fe00b401a8647020e05743bd830d00663edc7da80398b1a0e443e085531092124c34e829d0876158c5ca403380fe00cc75a80190c4e36ca019c07f16720d441ab82b114662e1a016c04302ea029403f8039020e00b4722877b006616247278391131a1e4413588310ffa059431781b1053a2ce405a84531c6e372c29480530dfa2d6205ace3900320af2019ce5f1cba39843e0858b0e8a1f1c14e8b391c6900b6021807f0072041c0ae81750ef60c340528033022e3ddc7b8858916b61dec016803f1d2e00643138d96807f16243e08e8f0a52181c5c4811901d2279a016c77b08622ce41a883570562085c51980470c8204cc7c980bb016a1f0401f89bb13ce00b46ca41178ef63e0c7c38f890c823e143708935066e0d440db8e9280670824083877b02ea027c08b858902720e444c6879104da099c41887fd02ca058c317829d07d22ce43208161054e219c85380330ed623c48028ea1023a23320b0c7910ffa18bc1c884531d4a0474222869f16b104e609c81611d4d04e63bd817516720d441ab829d056228cc32085831fe1045e3bd84371f5a162c2b981171d3604e43e38019048904e600c81ae822f0e442c5877b16720d441ab829d056228cc31788590c8223bc7f689e91fd500e602180a502ea045c2188cbb0ef604e40c88019049a00e42948fc28073161c60888651442124c2c280391b41093608b801900fe0934313877b1b4909362c3859f0ef60c3403f85290f820b64303886501d2046424989e70ebe27c20c8c59f02ea3a840c8859f0ef63a920c8c59f0ef6114c32083870ec63a8a09cc07f0272058600c86271b4d04e62cf86410d21045e03f862700fe045c2cf80190ef619041268db6822f167c3bd8641049a3ae2052c04302ea00d47848f371c7e) (ReplayFast.packedGroup 6 0xe8c22982b3069a2dfc08286ed14b610942ce84190c52266c07a417d883e0f9c06981050dda3e547d080251d3205f47cf82991c3e016c15381c500de16742c9823285331bb40698435037611aa0adc15b131e11120adc6ed020a00a4069841f0922298414c909d02b50a6601480d3083e0f9c08286ed0532251415381c509f601ba14cc6ed083e12441f38c91020a2984104844515462a34197800111221e7c14c415b85f6034c7ce413180b625a2046c5a51412103c28e865f00c6041437680d3011a04c4546815b0b6a269c2658464896b2a3419787310e21125e1538ffd0af61f82119c531046607ac3698ab30c950a66441835f0402108c14c44918656431223dc34d027504fe21a813e88af09d411d8a04883f107c22b847a8903142484e4457931e041437680d311fe21dc3cc832b064e07a41d082b313fa0d341a785a10e3a109220fc41f01a60f3220fc0d3083e00a423d83e701a604146f084811f42115c7ca8ab91289115e08280d307ce37842408fa1020a2de40698e4907ce3784008843511fe04845b5832704ca3e6c800802510b63a64406845700e60b647cc4481802212047ca88c712891206724818f0b1a2bd4484447d83d20a2411c447b8052034c64944758052324a235c1ab1f3511660698cb288af0414376834d074a0c7222ac3f10819114e08286ed069e0fa21f3c3e71102004c551844581a610e6014830288571094069871d0b41109650485b904d110660698a7a881b07a4143823887d7014c56143e7886a034c08283e687d30e8c18e43e78f0e0ae21f1d00711aa11521f0c05b0182071433f43cd80523da21dac5870e51011e45c804703290e7e0af84b3081a03141fe88ce86e3000400183e6841b2be40354091812208321b3c55b0afa165423e84da86af0904411427d84fa04821a9c49b093e3e6a1a4c27504060bb412e434784fe048219ec0291369070e0e18f6a86670a1c10143118f1e1e5a186c2c9039e0302183c0250d190c0e7ce82fb8c7a3e6216fc64d1216194216cc2890edd0b5e0148b6285a3017483142b980420ae2162c31914760c6a15ec5871fe50ae60148a50835b11ac0d642a781f610aa136c0d31511027607d809c84d3034c283426780a61dd2126c7b50b79091632b887a846b04043874219955e3c5a10bc0d31501023607d808c83eb1b6c30441ed801e14e2052c1f1014900b6016805083c7015c29940e9886a03a20e0c5f512c906de708805100423be20dac663163106be21a865f206104b625a89b081d31bb40d5407f8cbe1472028c0a51c22008c02880a51e1e04b436e4051814a014401a8e1280a302940df807f00a2029407480a5006905560df807e814b05540528a7f09763822052c0a502aa034c0138e1e82b7181420741578dda10d421c4155804602940698ae1152d029605281550046388a0aac1af014a05540ad8e2b02ae2d2a0adce21036a389c0138e0901fa0d44162815b146623f20dac49902e62f347168e0d16522d2a0d7c1550866064631f8a7f10da38920bac0310269055601180a480a3014425e40a5814a387c052815502ae1734396415594fe12ec480872c814b029441e84bb02e904765a487cd167d02960528431025a007c32081af0f9a0472052c1911f2e078c05283530dce29f44b681b6814b06440aa81e30382029432081b51fc212ec00f8eac836b3e542c3801f11ae221c45e81b509763df43418fe2836b3ac42ea8e90814b06d425d80a483c706447cb81c1032205540f1815702e9078e16a86410c7e3e6c7d081e30c6e18e42e78f9502ba21f40fa41e38492078c2c3801f03da0d4425d821905f63f8a0f6ceaf02fe3aaa0f1cfd3114a201a0e0c191086614d450141b5803e3aca0c8c43103221b9c1a9896d14fa08640da810d0ef20adc18b870d11c506460c884bd0fba05540c884bd03c6070400f81ed042e161c11a8ea109760b5a11ac5d5106e307474742178a3612ec75341ed9d3612ec5b441e38862007c32081af02fe04720e0c0171b4906460aa81c103222d244bc86e1167d0706373839b06a625b453e8667036f08640dac89d05a216ec1a48ba7062d06460da8191003e25e43708b21120e0b5c59c8351068e156c15182d10c3e160c29089a2832325e43708a1100ca0f840c8801f120d06d600f81af968e12ec471419181fa0d441a382170ef227720aac9f302aa05d600f8e9882ab2a844f986a6829b11cc3f9412f8a4e2a7a094c43310b9047600b8da2822f163480340e9802e35fa028c0d30b9a145c11b85c508922404097812900a2193c43c89d081a3006474740458cae011205dc58d0ae502e62c68116813b07140c040758cb220a201bc075006d010e04683bc805b00b40218aa100860274453802d0dc610c405c80bb20862ad453e8353035e0c5c3868b70817718fc05cc04302ea058204ec043013a02ec39b80190172367a05dc02d0176238a04ec63f008605d404e80351e61027601688ad026a00b402187a11e2202740f14043805a22b40688043005a05340c840d1805a010c455802d023a010e0688b490085034601680d1001613d4074414d80162daa074c0e914d62d9c06880e914d600b40a6800b0dd618ec5b9866d060d053638c80e901a203f4535802d114206d4294814d149d03460748a6b005a06dc0aa8b5301a220f20dbc02d023a))))) (q (q (q (ReplayFast.packedGroup 6 0x10d40148b3081d707ac075828a85770afc13e4281886a21720d7c281035e03540f2428d8cb21472140c38d03c909f603c80291e1d059e03c88e280b321e402c84b301c6150c4df80c3073e190c0b381fc84eb0e1c2e5423987ee178a11ac28704720b32119c05501c6130458741ff847a0cc2096c599025906b62198a5f035907f602986a283b703f40ed41a783d21b34140408d9eda3dac0d38f6880f301e404681fd15420a640908289047e07920fec079011a2a8423a41718cae1bac31d8005001605c45bc827d05b1056e080815a83b70c9c41a415b875e2de47fe805b02b5070e11f82d882e30c9c2678318811b02344508078811b01e41c48171011a0bea0d3cf751dbe070c5e64171811a1872076c01306650236076832f11fe006c6cd807901da023413a832f11fe05c411940ed81da048c21c40ed932208cc03c80ed02e3006c3c9415b96f2426456083af14ee0c9c1fc835e81db03b40ad83590679056e5d580ed851a01e411986eb011a056c0018013011e2de413e850f0916069c337815106aa05641ac84a9064e07fc0fe8235070e1ddc3c0856b0a8e07a452c85dd026607ac0ed86d701da0bfc14e817104a1056e14680790466056c33780fd02b20d6411f8b79070e07a411d820304ca093c0b8c85b200a00a400d81711aee25cc6d6428d80f217ac3374275865e224422f8a4104ea1c0c30a874684ff08ec10182f7095d09f61d2834f194d05962c4816484eb00140058782847f0e941a688e0846b0fd46534079846a0cbc370807908ae09d413f830b0cb628148618a29047e16ba13ac235065e23fc03c86e1028a000c07e8c99040e06643ab826d01e9051622b832f0dc22a3451483a1072a07a44d48759032e051212cc6170bee170c092423580f208d41a38adb00f208d413f85cb09fa0c9c11f820084ab0eac6704235851a004403c8799053208d413a843300ca199c561827b033607a426a83a10842090433f8e3b15fe28e211ac28d00f209f4146829900f21e64008808d046a0574287848b024623fc120812106561edc0d381e90bba0e840f280fd04b20d341c2831d0c721c043288ac309d61134485825503d6074c3ed840284b305441958b14846b1e641d58061046a09ec12c8635077e09841fe8a9518b607a213ac06504f6281c17082750b5d05f60be8d5e851b006c15d425987560f5c8488ae4830f18d412c8316824b0eac0808061031101e6092867b00f204e2092c12500f2061c146802902463da2146c0290cb23da46c684f31119061e30e807980f2004c0c386e1065e211c0178c99040e03f41468199026209b40c38079002600bc07e80f50cf6061e09280790026179c21980210fae0fac183417d9b4636645d98da480f301e40c3807902fa0ef40088348877b00bc07e896a82fb08cc092817d00f20ef4008866f15b60d641f343bd865e00bc1038b1304ca0094205868a82fb01e40be83bc878b2614310807c80f301e40918079024a0f14202c02912890f16008843300be2b0c0f24079869208cc092847500f20f1456d83e78966006c000815f0cde36846d282a1109e35d42a081c5156610ea1e2c12515b610cc02f8ac30cdd01e609284750dce0d6403c830682e300a40b8426d8fd6192413641318c4215c43dd909c824b04947bb813105f70bec1dbc02512990bee0178011027104c60468f6d124604c209cc01b1b1904c67b58bfd003600a42498d8d1e5e3da2092c1390262049400883b6824b04940174131827204c40c3c18700220bea0c3c02f004a1cba098c139030e04c4009802f15c603f41e2896b00420094337868b1c1231640c9892518710f1600983bd805e0a9e07e81e5805224c2098c13103ca004415383498036369a153c32f000628a41c380110dc2161c00d866f1aa20d644388da51b3e2e143688da083cb0cbc046802f15c6081c07e8b13143609944b5802510321a2a098c17d065e02340178ae3040e03f450d8265005204c47d04187827202340c38011199d061e0c3802e82730794153813885f7006c6af42a7802610c400d8021024619bc1f58d5883cb04e409183b7027208cc0f2801b0246357a0f2c1e51bd63f242188c55002200847148cbb1dd627b419241e583ca006c0918da683cb14341da8bfd00362264249882b024600942188adb1aa21014192843b03ca35d209cc139054e00a400d82fb1102366209cc13904650c0e0148f94827304e40148e48827304e4153c0291f3904e609c817d802211d209cc50d08ea048413282a7004204e401480251dc20c0c70f817d1d310a9e0148fa0814304040504233811a08cc0918cce85330c9c62d4233811a2dda0bec15b135e18e42488ffd07460b620adc327047e0812098c025078a20646e940f5805232ca05cc39110ae222447680b8811b1bb408283e7083e124407a808d07561444030823507ae424419789e103d209d41a489d903fa13541788b4f0b46266c32740f5820a1bb41d784c70b4e31d451a8c9102610236376841f09220f9c08280d3005203d428e85a500c619642078a0911a229846488183011a0ef40ad81050dda12d20adc0d3060503d6069802902b63da420f80f5065e09cc1d18aa30002263c376849107ce0414069817d09620a240f48a0505da1e8c15c417d931e116207ac41f07ce05f43768491002210bc193847d082a) (ReplayFast.packedGroup 6 0x1a3c0e48313059e0e9c09d8099175a18343998995070e04ac1908e1900463d5a190c43500723db2095c43108660c1c095431788623da2095ce191e8e0c5c095849b1e890c5e79f8f4115f63d0a189c46d053a18e431b85cf086a064c219862509261bbc47b8387060e3cf40958f46860f10c402c42ff87ee0aba177c01f004a386213fc27f095e0bc468542bb8c521d6c58442b9865e08bc3f68c4104020f7c1e08a2883eb1b6c4488a41218a2b043dd40dd83ea2a341a780dc80e301c4177830900a101c615c82bb1c520a9c0388e1885f707a44d48a3285770aec177ce1901a62e8a15cc0d305de0ae470c42ef81a6014454582bb045e0b9e25782c11612266c43a42c197222c1c3ad42bb80a2041415d83d915190aee0ca8e1901a600e40148e1c832b18b402840df86a22a3205ec42f1516065405e822d13b6037c2f64195951608b40ca80bc856b0e941cc8228855f04041f442a786da0142150c079011606da145c03700a10a0e284808913e90a067a280811c3109f6570802c84e3019417088cb0b5d076e375823f03b60a22066ce19019a376a102c56f0a31054e4e68050828f0df41c0820481f703ec4bb4137882603f409b412d82a604b209bc343028e04dc6238132825b09841318283055d044e02e86f1027a0b0408984b9025a247c06284d1043612941a18aa88437086c27e828309aa0b8210dca0702de1082107c05d09fa098c156831a83ef002c1dc83130c7500ce016803300a1079e01a8f0083cb1ba40f285b50a0907963748505093a16e435741d18a1e15444fa82e312bd03fe07f851e837b00b43768ad6832b19fc71d8aff0ced064e1b6802c83232a2c14480bc831b0a240904033820a00ca0bbc05b0189058e03c8f0f01163e820a9c39507421b1209ec2c107721dfc25c811303a21d2a084c0230211046e21182ed0b8d042600f8e868143198447182851416207c3dc81e680b300e41e6404380523c1201dc0e3001e014c2c68391008500e609e8039023600ec02c8109086202840108abd1c1a03f443c87651c41016601c813d023600ec084800f0862022c0c683eb004a10c463c800f04920824397868b1d4e30e462c858b0f62064c75280590e09042656d86410c7e042421e87ee8213022c3f78109003619bc6af8da31b3636841ac80fd0962156c6d281531b4e2f0c0c98d750f3611044bb4109886210fc25f81628077046c09e803902ee00ec79785170a46022c08480211c590426084843100420642084c49300422194710403b807204f408d8177011610c403c86410c7e065413587c91e5e112424984b3037a3f147d682a120021d942378855020e15ec45e81011976016c35086c3004a193c3258ea70706090c01d81c5021225da0dec039027a046c0bb85170a463cbc25984930f9206f401c813d023605dc04586410c7e065428b85231e5e12cc249844904d60a84800885510a631b445e88450d421b0c327864b04360e0c0fb820f004a0c7c19b88651d361c1480a8a91070906f64328fa6832b37bc6f58de70dc23cbc28b89790926148c4328de282ef2b6c00d863f011610c403c8da71aa2367c135843d1b3626346ba811d802a32ea08dc13d011600e40698431023a046c0bb80a11f6e3ec45a48b3f1dca0a8479786e1092625e42698fa282ef065401c411b823a022c069819502ee09ac7db8fb1167e0a848008f2f0892215424988bd0d4223ec361811b1f6906560698cce831b003c21880a107d624920bbc0d31bc904760698431023904f609e807902c1058e0de86cb0caa200a09ec03900f206dc3e4878881271f343a788b9032a1b840a8815906aa024c0f0866b10c1032e1aa81ae81271b841aa8159133a1cd4140403980721012038c0790c8206da01cc2a70071010e049818d02c624244168265111605da01cc04304fa022c0148fa11f2e00e4219813d1f3e07947cd82a1004a213c74c8ee11406196403882fb1bc101c6150805f04d6400442a885b117a203447d84930c4a119c065846d00e1079601480390866197c297413d807200a40188a02807300a47cb808b1f4209241048f950b0e04f47cf80251d3207947cd82a10f622124770838700b6071447b809d0072174431288eb0b560bbc2f8847b05990796014808b027a009474c824903ca20f450186e1096219540d481af069a0c8414982b503ce07a41e786b683cb00a40458fa11f2e3e5409e80251d32161c12480791bc209ac41e8a030dc2195436581a9035e0d3419082b5138a09c435b41af8e6a0c7409d88f3039e0eca0d4c6cb0caa0a2a09ec02901161b9c09e81e506aa05642fd883c827b1b9c0148f9701163e54124813d035e079209ec6e701163e842c382491bc209ac0f2815106aa056439a8387035218fc42189bd06fa3e64236885b027a118a145c971074e152a0f6c15d03da08cc2d541af82a20d540ac83c9035206bc140c05301c60a2c0d4814705010a2e16483f285030ecc0f482b516f506be52c8a690a6e1cf20d4c6f912ee0eca021c105057606bc21a82fb051609f404586df0492082402181a9050218cc0148de11f4239247cf8ee11f36063c1c882a10f8228941738a4285031b7c140828b886a0a2c17dcc7908e90a2e13e808b0dbe01e414580291bc23e847ca8e491f363e7c3e080bb054200940838e990ba6125a145c27d0dbe)) (q (ReplayFast.packedGroup 6 0xff41fc8401014e02543608099127625744a489571e7a1c7c1518f66814f38640888435086218dc2198d49024e25d436085570ad602644ad895d1292245c38d80d68097013421a800b08620364053804b007a01e421a8193009a012431b819b015a02dc07786c1012502de0058639063902b62198e19082210c431b86750d8202b2053c04d0092002c6a4847a809700f403c8435032601340248e19001618e421880090c6e10cc025813b07ee0fec1f780b705aa1aec27084c50be603b44a0892b014e244a05bc4310c6e10cc360810a8097013400780b7029215a402540b79a9200f403c84350326386400586390862002431b84330dfe152c2f880b701da03bc1d4810b813224ec48780a7124d03b63c6818b101d02de4ac892b0152244a024c00b01c6073c04b813b009215b4099404d8012013407180b7061a00f40078287081a052c10340b7809a0284075843308620134050868501c618dc01e819b086a064c005800f016e03b404b813b04ae09044c040ed8c6e00f40cd8435032608d2050c637007a066c050404d886210cc02682d5086a064c31b803d03360b3c03c8e19013224ec38c811103e200ac12080ed125a0d6c16d822312920cfc425404d807a0134085811b848203b2085c639086218dc219835b0fb21b3c3a0404d821600f403c8435032618dc0cd800b0c7200242198a1f01de10341ff83fd04720d6c3a085470236062c407874f0099046e21a800b001210cc0ae85ab03460602085c03d00162de411f840c81df18dc01e819b086a064c50f8454815b026449380ad127503661fd80d90276052437f40d988020fec099409588620024219800f098a188c27184dd0b82025205fc43508621544171891112960b7406c83e5085a204205bc431001210cc1fe80b7017e18040858955098903ae218843305aa038c3428009001e030430084c30c52137426f8abb16f6077a050c4350326002400780e3176e030c1fe82cd1066189408d409981323d5424f8f588133128424d8f5e81270b3c218843305aa38647a3829f06a624ea046c43508620742026c43513ea143c4b04049886a002c2188009018604ec2fc854a808710d431c84310012038c57980c1012e264c2bc403d88620024026803d00860124046809301c6025c3798059001618e431b82ad02de0c6a049c0390866041c21880090c6e024c04c83ef07ee098c7b44099886210d4150843310fa05740ea892b013206cc70f4099886222d2049c02700463822046c049008600f401c8433009a041c0058639063a0e1c046809301320a8421a8f771c363db450a8e8e813318e4005831d0e6a0c64004816910be10542d98af315320682049c04d0092023404c803c811b18e4005831d0e6a002400783a10125012601e804d086a064c007808d01d60ca41be837b06e601240058639054223e431b80a103c60a1447140a185420282046c41b0846104c01e8433009a041c21a800b0c720c6418d837506f2060c0db82a102ba0ecc0468a1d128e24cc0f98938811b0a8431c82850332238a021c04d001618e40218137068603ac18c4043801618e4004863701de0c7418d834d008619c4130404381de056401e8039086207240218433009a00f401c808d1ed50726190803c81df013407783070079023621880391ed210cc21a808b02ba041c2c4808d1eea149409a81a912c903be004800f07420e54049c1e901de09dc308403d807a10d40c98092807b00f40b4804d0846107420a8435032600240d082930c250686071800f0c2105a6005863902d20c640c1c18306ee0dd42d9418387de003c46f81e9079607f20b4c0e300120f24075898907e607a2075c37d06f616ca01ec03d01d5052e1e981fc81d710d40c98f48807b10d40c98431007a3d1204bc00901d500f621a8193101610cc0268107007a025a095c1bf1df500f621a819308623d1431c800b063a0d340ac831b06e610d40c98f51179a124c24d8e19176e00f4292847716ad03ae1fb83f90181025e21a819308663d1a026c097086a064c02680939c3210c40118f44809b00e404b86390c6e173c219804d01263dac24d809980720c5a049c0391c35013631c86370b9e00e404b8e1b0c7218dc2e7803908663dac04b82a1036e013431c86370b9e10d40c984310866024c14f8ba0812700e431c86370b9e10d400584311ed23db47bb8afb1eea009c09a8b2101263a3a04bc09708460134071800f04860f8204bc04d0012038c06081cb001618e40078097063642440f481a107a207f204bc04d0012038c06081cb176e18045bd86390c6e173c21a84310866003c1d7839702d207a413381fd09ba0a5c26185e10d121aec0a58393084e0d143aa854d0e79013631c86370b9e10d40c9800b001210cc00782ff009a108c20d909105960b341d7823303da025c14b809904ce060c2f08689038a07740a586b90b66271c0fc83751521026631c82ff086a064c31b85cf08460b2c1668233212200240d18098812f18e417f8435032618dc2e7842305960b3411980e321220024007809720ba176c04cc16901d6052c2d981e11459013631c82ff0c6e173c21a8193001e013416581e9072e06844eb81fc809b18e417f829d0c6e173c21a8193001610c40048433001e0bb417880ef05d60124026809720ba18ac2bb846d09ca176c2438d4f03d6) (q (ReplayFast.packedGroup 6 0x2e40cc8f4702620f1c1a783fb04da19142a882e3004e2e0c4328b890d323d6205cc095016e00947a940b7916e00ea04bc03b001640b2049c025012a00ec00180071e9e22cc32089fb1df100ee0828003012e00ea036ce8b00da30f4192403b8076024c07e8e85004e3d1201dc0b70126040401d8f3d1dae39046ed80bf1ea61bac3ff86570cc602e205fc101016e024c76b8e410076376c0c78f3d020a000c2c583910ae6209c77c89f5065e2c9c48440b99e963d1c039c58900e611cc390403b8202024c76b8f3d01fa3a1405c8f4b01963d1c05f82ef00762a847a940cb833a0e3a05fc09301fa332a05cc09301fa3a1405c80930c7e1c1a05cc093091d02de04a8093013304147a44095820a025204bc5ad005902563f6802c812700e41db409187922c7a044cf4b011209bc6ed83df189102267a880850f821b84546832f066e28a41c3824f10aa216446988ef0e460c443b4404d9542010a022c0890d2e3d2c022804d011b3d2c31f88b31df205147a7408987ba3d145508f5302e63d140448e190cb616243ff86e115263d3c47886410a9209d477c40898cb6162401188d71e8a222c44d88ef09ee2a847a987670df601a47a7404593aa3b5c3758f4d0cca3d2c0228f51009a02ac70c80230ffe3d12026c0fd1d0a14a45ac8b570c7e127c6448ef90b363862022c3ad02b23a143fb80ab071d010e7a280450086009c74280fd10f2328a021cddb1df2010c79e804d1ea6162c2b98e40809b010c77c863f1e96009c742804d09e208fc020805f0cb20224404852d0e1a081436a8d3a80873be42db880b1df203f43558043043501167a2804d1e8e3d140228f53011a3cf405580fd101502367a38f451df202347a688730932222c4478bcd105a1ff47a880271d0a03f41aa8159070e05944de82510362376c14e813b00a60324060868509c60d8a046c0451ea63be431f8f4b0cae1bac86583651ea2202c375835502a21f4c39a873b06fe1c2c19a40459df21d7404680451e7a18fc7a580b911322a7c09785230a4a3a147a880fd0dce032a046c75d1df23d340b980271ea23a1432086e706aa05642fd8f4e808b3be431f8f4b0cb6017409681f7004e3a14021c4b100ed01063208f4f00722c8201fc65302822822004c657016e2b0484c837313aa16a437583af008200240cf878507f600fc02183d1044a0bdc19a824501220222021c6930d1e139c5c5403fa132195c1d786eb15820dcc020819f0f0a0fec05b802d007e0d7c1828043158242641b9829300aa1bac32b81ef169a023c07b8334807f2b0484c8373052601043758657073600fc3e98b4d008a0cd201fc3af02b22b0484c83730526195c05b8041005a27542d486eb020205540458283011a0b3435b850f2032025c49e803f12a102360aa808b06e6195c20e83350f4e2304399878509060bc417e8cb7104233a40494041808205c432b86eb0c1e025456a80790cae02dc2d480091e8e3d3c046815b0af62dac70c8f49017e116c5508098817f222c44d87291c81025632b80b715aa143c0808b79158242641b989d50b521bac1d78b29047e076c10581e9017e2a8404a40bf85da023c101409580f23864141809505aa02645778ad1166a092c79e409583d2195c0d386cd0bb20252020c10116f22b0484c8373002601040e180e115aa04045bc80790dd642643f89045011a40f2020c01302022de4560909906e6010416c40098cae2b0484c83730dd60ebc08090a90f1a1e2c3ea87ad0f5e0cd400485c300260b62004c3af020206240c2800900b6180c1c58b6b02b21f9205bc6eb075e040408f85a703ca1e2a057cd070c99029e07a80a6815b0f441e4897c8153008c03840a7804e2e7a050c0fd0961025e4d58f3e812b197435e408591663d3a03dc641025501de3208f4e8097040c2ce81cd2129012603687f900ed003e007891c8087003c55640418dce0d3c157403d98f2003e007802b0c6e10d40c9803d03e201e40cd804108260d8411e814718c607fc62d85b30a1e27d41bf8a9b127a2464497896305b61594110885116ca0bbc0a14041807a01e421a8193086218dc21980490096010c2a882e3012a3864020838b07fa01ec16a8601014d01ee21886370866255c3608098808300f403c84350326025470c84310092010c171855100963a140058009001e24a40d9807b12ae02bc054893f122203bc1fb894b022a246c0208203010a060476b407b807a02542188433001e025c2628d4501e201ea04bc4310866025454384350092010c2a88193007a01e4171892900963a140058639001218dc2f985ff12ca03b41f7894b022a053c48d40958862012421a8193007a01e402182e30aa2012c0058639001218dc219809505920ffc1fe83f10142025c2f980ed12c9025e2188049086a064c01e807900860b8c2a88e8501c6012c04b894b012a0ff4494811512360b24050843315fe130a04ac0e30096025c04f8431009210d40c9803d00f2010c171855100ce00ac5db893f017e1a5c075404380960124004809501c602b406081cb008502b604a80e30096025c01e8639086210cc16483ff01421d04120868504ae2602053c1d70989025601e8079086a064c024839c809b008c70c404b823600f2024c03d0236013431b803d033601e421a8193086210cc01583db0092386402581c703a6) (ReplayFast.packedGroup 6 0x59e376807b02ce07a20b4c35d158e09a20b3c03f13fe01420a0c82501a6050426e82e50ca61a52093c07b02da0d444e681c50f96047c118403f8dda01ec570803e80f70e8c03d403f904a18b43768491151616041448229040200fc21280bd0b26122434a81270d0208520b2c28d0131058604c865902c2059c0b281b682cf0584069803702aa19640b2c6ed0c1d058632c81f1037905766fc8df7109a37d20adc6df0252016a0abc0010191050630d85e480cb0194089413385620b0c0f4409d81a610d4078809c8237097c36f80ff11d62df450680878a761674043405b80b604cc08d406f86ba14ec037413380f2037c4c78ca3011d046e02d827d0266009407b86df086a046a099c0250072055a047c02501a63da401c8f4480b7023c01c805b131e18b4665405b811e00e436f8025086a016c07b811b8c7e06ac7a540a781a6029c04e801116fd023e36f84350356023c0128134811f01e4012862d1d06263c2b0405b80a20b1c2388b53186e023c21a8cbb00b6087c2c0834b026629b417982f9002a05dc06084ad042e05ac852408f8236023c6508141004e023c03c8e848283023c03c80d31e8a046c650808e82370654069809c811f034c0478051013b027416b8e18811f0094074808f01ee04d401c85b681ef3be401c8f0281eb034c38e821681b70d740ec40b388360f241e7889102a1023e21a8a7501d21b7c0698c370b022d4c4ff82c70696011411b870d026214540cb87090e22191404780150e7e02cc06382170fce0412059c0b301f21afc30d8cf4811f014c37980c901ce130408d40658052202a012c0db01ea023c034865b01ee00940328451006601e406986ed01d2173c083858d02b63a647cf8f9b014205020adc08f029f034c41e4141888e0a9403840f78066034c0b140f5811e17a40344025804a00ca047c03300f2034c0aa84350dda40b2032c033005200cc03c80d30132023c0db80650069023e333808e8133034c7ca408f81a620a441e406981a6280a032c03300f2026478f4035806601e4333803501ea06da01ac035086605fc03280330ec20afa032c065080a00ca032c0330412159c01a86671142023c503842107420b4c17880690a7e0192034c66700d1023e01a808f05c203dc187897881ef00cc1048567006a023c138841304f204bc03c825a811f00d413c803300f2082412982d319fe03dc047412b81ee0b4a07ac4f302a900d606d8667006601e4095821901ea00d2095c03300f22afc0db40f589e6280a071c1670065036e014803281b3034c724401b803600ca03dc34b01ad011606c871d01e900ce022807b006502f630d862902810116000804500661174545827b03d20adc1d0848d03f60972057c4eb0db101ee2d68044806700cc022407780ee08bc257890b0576327a03bc0af1a0e242c584404580ee02f4022867b1945011605e8437025601dc06d807b0492011203dc07b1e9101de03b8ef91e9e053c0718d86829f007405e414b8cb61b840a584130846106c0498329025e053c1c383790f1e1c4c284901a817b092405e411381a63d1203dc0d300f63d1206dc7490cb616da03dc0db01a604ac03d8f4f004e008c70c85b7088e0284742407b81a601ec06dc4350046007406d8e1881c700441ab88b281b7038c6c3409981b6026401e81128113005c6c54003800602220acc0030909054600182c481bf000c06f414f80060bea0a5c003041d037600180dc8293000c1ef4147800623e20a2c003035d050e0018a768283000c20c413b80060b4209bc003085101be001806e8267000c26b413180061ada097c003146504b600186b08157000c05540b1800602c2093c0031269047e00187348237000c274411580061dc2085c0030f0504260018a12820b000c305410380062a32080c003145100be001802e81fb000c52d40f78006292a07ac003139503c6001878681df000c4a740ed8006231a075c0030b45038e001909a807b000c01e40e180062b3a06cc0030a050036001800c81af000c18e40cb80061b7c28987130ad6140a05fc4790da6280485540658372019433389c104c102be11580ae808b01140218ed6817b01147a240b9845e09fa05bc0110179029e21b80a6813b00840844099835a04f204bc05b0139025603c8f46801f000c00740938006422a047c00306290236001803d054d015e001805b20c5011679e804500061d8470c80570c622e3a02bcef9000611843338641011e1b847a740459e7a024c742805701a601147a38f490b120dbc4ea8ed6808b3d1c0698f4906b23d4421b8a93008a005c6c381230862001c3208f4f02fe184a022c00311e23864140805d01563d347a9804513d23b5c0468387038a101c53b40578006024c7428f471e7a034c7a48431086e015c48e800d1b0e004c1ac8f51002e0a047a680451dae1df430940939e7a000c7a380d31e920bbc00c80ab1b0e0dbc266403b801216da005c0091dad001e0db808102c1000e0038003007603f40058641131605fc5a34007800e01e4001809501fa3a12003c323000702540128099004a001c001809502023b5a001c03b0cb6000c01280930dc202543ff8042800f009404986e1012e025400185b703cd000e01280930dc2025c04a803b01fa0404082800b0006001c185827b065e326410380b7044e18ec407815d030e)))) (q (q (ReplayFast.packedGroup 6 0x36c000801312fe01c431e808880df003406986510c9a0b7c4cd84eb0242113a032c6ed001a009419781f504e602cc1d9404f8dca0da43a880ea8097003401280d315c216041a58341009601444ff81e900ca09cc08a816900de20a4027824d019619a4076805f094e00540618a7901ce0844227833880df16041a0804b00db0034471406586960d042c0804b00a227fc0f4800d092901260328acb009101960248581009200341a0804b00a20194471804f846e2e94046834b068227fc0f48ae10dda003401288290e1a093405880fd0896032c334804f11a207aa032c04906960d04025805113fe07a4570800d004a019441481370e1a093405880db019619a4076805f094e005406180e70106250c232406580920d041a5804b00a227fc570806480a7031c064805314a9019616086ed001a0194123806d017a0cea036c0d31336113c26f84ed0c3605dc4e74065895e02bc328404b801a034c1b6822f05720b9a024c0d3001a044c03c806902a901160528e18807f00e409a400d80ca160401f86a5016e01bc083806d001a012c02288250092378c6f782a91bd90126032803f0d4a02dc037810700da01140df804b104a09ac5888b23004e3a9c0248e9a80df019401f86ed00f601bc211812e80df02dc0068065007e059c196811880db00fc10f806d00ea3e9a036c451001a00fc032821f008a1a940df8825032a012c7268fc51bd202ec08389ff026d003605b800d00ca00fc3528195007a0264280400d80ca160401f86a5104a00940ca803d013210d4029800d043e012c02286ed08a201b40938105023e0d2c06d829302ae030c14e82b10266020c09887b3070e094434a88550d8622f47fc801d004e35ba036c0650b0200fc3528195007a026410f86ed028201ec0a24065809600e4032803f016e016c02580391e9a01bc01f80ff016e0e34012806d009600e47a3805b104a3d4c02286ed09323d4407285530002041c12f8087023607140f582ff15660b3417686d50c9d01be05b838d00e2012c01c8f47007e016c4128f531ea206ec7a6406d80da02dc01f80450dda263c0178103065e0524502800104e6023c03780a907de009401f805b15e21bb4412811b12fe0ecc1dd8091132e103a047c03f065e01b45028a3f0dda03740a8406d807e01143768825004a01b40178103051e033c1f7828907660284053406d809600e4032803f016e016c025803904ca3d1c4128f53008a1bb4050806d05260d34157810700923d32036c03f016e016c1c6804b007209944128f53008a009403682eb011e046c054408f83ce3d1c08380d901760124721406d80da0a541e5813080db1044174403f807e1604025803900da00c47a3406d809600e401f85811e9e190401f8451071a012c03680390b02027477c406d807e16040258039011e3d1c1c68f4f104a3d4c02280271b9e190473a80a715da38bc0368e6e811f00c401fc045007e03c4074808f037e190457080b481d300fc05b804b007200947a38f51008203dc00880e501d23d32072c825009600e47a98045086a039201fc0f1016e012c01c804501f2328c21a803f023a014207cc0e901f10416376882501eb03d408240f9816e012c01c8045104a03e45708f531e8e3d4476b82a91e9903e605b80f8824f104c20d83b30125046637690c502cd03c6069843502323f1c320813f01e229aa08cc119027e00f4093413f81520112093c045086a03c409381530a79046605b804b007201144128025086a3d4c7a3804101d203dc7a6801301cb0aa40dd8ed700e2009c48a40d99bba377c1548dd4816f1bb409f404b809601140128f3d15c2046204cc051139a0362047c191016e08b41618a0e809700a4022c0450412023a022c04b02ca012c089804501ca049c03a8098824f014401e80d90b021bb4412802501f2051c21283410696163c149836b104a291c2df827281b301443768825004a0d4406c814681cb011408985810d4a179c57080f88097044c022890d08a2044c02280e90b021bb4028804b01ca01ec0938141028b0e5c0b48145056204cc097c341025d051602980d3018203240738a4d042d0506376807b13fe04c2072c04b022601140288053007a036408f834b028204c407282b10de50506089804500a200f4025811f06820d2c14984510b022094376843501b2041c01280e900a600341c3830107660f3c3888141042a0a7401280d31f423da47cf8f9b0b1a21220a0c05315e219142ac86f2823f01443768825004a157c08f82b3065204cc1d9821d042503662c086ed104a0094069816d06a201bc0a280ff01420cb4159815913c20eca025c0d301d2053c0aa404582260584228804b028205ac083816108a2012c0b580510abe09cc412802506960ecc1e583cf083a1bb40b687090b02034c07c805b008a1c440aa851502de085414e8f6901a605842c0882502ba036405d8fa082bb37e42c6815c82df2bc411b86450d2a339451880c682d71bb40b6858102d50506089804b02c211442c08ae1028205ae35280f88283044c570804b02c211442c0805113fe2b2c1a5870d01f32094215404b80960d04565404b8dda0584228803f00a2049c2c08167083a4314196811f034a0e5c1e883d50582012c0a080f904221944257899b05e903e60bb84ef174a03e20a0c45101a603a426186d30281) (ReplayFast.packedGroup 6 0x116c3b6876b04ca11b434f878f10fe3d3200ec00100f200347a38ddb1e9200241418ed7003a3902002c00100f239040068f471bb63d24002800905063b5c00ec58907c50016000800700f239040028d871e8e376c7a48f5306de007442d88f104a21dac14e878f004222644158889002e006408b845b1c323a145ce8ed6804301e41da908309023d3a00ec0011ea63d247208d871e8e376c4179005002e006408b8c111c323a1476b852300d10036000800d000e196403c8f49003a00c47a8802100a2057c550812309e63d34167829f1ea6361c06687c1109e3b5c0318367017e3a140798529134a21bc4cf40218042004407686aa804301e4651401d80f219ec3708d8712f2008a001c007002a01e47a58021012a18f47a7867b0dc2361c094801d00323d340288e8506b206d40018f528043005403c802102920212010c0791e9618f47a7867b1b0e001c00080791bb632242288f491c8201cc00b8ed71c32009c7a9836f041a21c401089f4804f01e41058cc6804b01440778e1880430e1c00dc32f02010056000800f005a3be2007c039000d00361248007801a00cc03c8027000e020433082aa800f0004013800d006601e40038f13000210c459f817f1691001e0068035004e00340198079000e006c7884007801a00cc03c8027000e003c01280210052005432087171f910056006803300f2009c09d80150efa00da014c027001a00cc03c8179020d0086013800d006601e4003800f08621b840868021020e1d9431f87ee804310c4370810d02760174019802500f208241d5851107ae024c19684d513b229740628b7d01821ce4642400f801a00cc03c81b7004e003c00dc43116d205fc5b6400f803600340198079036e009c21886410c7e003c6d1817f1b3d003e0108027001a00a4030800e8053009c006803300f21d94083400f801e00a2010c027004212ac5cb40218002009c006803300f200ac21886232162009430d85ab0076041c0108adb1c42110c5ad403b8066082403089d3078604945a783d70f3a18d40568ae704a900ae2518416805300ac019807904120eac014803b015a13240a1907b169e0f5c31a8255077e0bac095403b8066082403083ab005202b412c8142804f00340138032806f038c006402b82be00d2014c061006601e4104879d0a220a6c31a82550aaa0efa00dc01b001b00340148f3d00f23c0a014c00100a600b46c6804b01a1003600081f1005a007c09c8001001a07c4016801f01163ddc0148f6b0e2e009a014c00103e200b400f8a650f7a00040f8802d003e00ac0068175006d009e014805080470074028401f80b619047a7801f00a218fc0f88f4b0076010c76b8023004e0114742803d06aa05ec3a7804701f500f60f8801f00b6010c76b86411e9e1b8401e8f4700a218fc0278f50807b017c2db401f80b200cc02086e11e8e015c02d863f03e201940268f530b0e376c7a58b851e9a007c74283590ab62a4c7a888c311e21a0c4f48045070e0e4401e80d7020e110403e401f803e011401e848e80af015c72040598c823d3c370863f00b1015e3208f4f0dc218fc02b805992f23d2a02bc5b700ce3d1c02d806503e201645508f530ae6041c38b81f11b0e005400b805680d3000403e8619078901960198f3c80b33d1c0f885890b0e0164083405f8cb210cc32088071e9d016e0008f48809b000431f81f11e963d24004804d1dad015e02b8044807707c4021803b1dad01660048f5280a3000402c802d1e8a00e40288f6880b301e47a28053009611fa029c00103250146000803300f23c3c50181631f2e196c41e87491dc2162c0a58944809f0004292804f1ea6161c46481731e96124c7a68409035606a40e08982809f00247a5404b86a2308201bc037060600a402c80791e1e058c2c38a030c82052c7ce4037806e00e4014804b1ed100de000805100be00cc01b803d01da00440168ef91e8a3d2479e8ddb0a4a010c76b86410b523d3c7a986e1025216dc7a6804f200a009c27c8e850af607140848468809f216c46c89bd13be0e1c19b80d6806f00040288d871b3236740168037184236844508337009e27246d3405180a2369400080ed1ea20044016405180723dd4025c0010095013e0009005005a05f406f86c6809704f401a404980020c24016403f92de00641d8402581560a82006cf6d0003003401f800100f20094781403f80720002006c001001a00a40344001801a00fc000815b010900fe00086ed159600fc0968001007e01fc02d806c807f2b2c1a5800115c2160406d8049051601445a982c70096013c01f8ba500a5013e37680f4809722ec000404980022b842c0804904e6012c038803716a6016c15a842a8097027c0ca804900022b84376858100960454094842a80972dbc000404995960d2c1a0832b03d2160419780b8807f188c30d85b104d1000600082b30abe2b140068025009201e401f4049801a0214000855f0092003419785b7037d0006025804f000201240df800d0b6d013e0128001001a00fa000c04b0002013c03c80491e8e00340a4832f1e9a01bc1398499070e3d2c0a68dda800301e4025800d0002019455183711ea63d34001806f804a3cf2032c04b009f01e4006808480031bb403c804b001a00941a2834f01aa1fec0328f4f009e01bc1208af1047607a419584910216)) (q (ReplayFast.packedGroup 3 0xcac2f38f4700260a446458f490b122664249812105b20fb46c38f4d002e12640124005800a004400e8001000a01e40068f471bb63d241c3800b1132225414c8889103a006c7a9836f08b6124c091818d07da014415e8f4c800b00040038079001a3d1c6ed8005070e002c44c88951112207400d8f5306de0e4422d8ed7092600046c380170032386474288f7012e028c295401b800201e4004828301c23b5c4548e408017000403c838700363d3c0068f471e9239041da897300163d4a002c005003b000403c800d1e8e3d240178f4f003a3d4c1b7802111320ed472040218002001c7a48857111223b4127825100d6) (q (ReplayFast.packedGroup 2 0x160248a8b045e3084100834b06560012003c01500061a940248a8b045e310461084af06961a04144832b0401001605c81e88007000400a80791e92000c00280130bce0a448048f47063e05247a78e4113ea001c76b800900aa3d4c1da820d112a11b440e810f0135001e0008079000a05248048e411e9e) (ReplayFast.packedGroup 1 0x3c000801f000500060028001005900160f88003802a000c00380050572012c3464005857201240028077045e2d4c0298111007d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34354 : (runProg 6 (evenMask 217) (s34354,get4 s34354 0) p34354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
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
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h34 h50 h74 h89 h98 h115 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34354 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5067,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1608 96),Z6098,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),Z7020,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z285,Z3619,Z285,Z285⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨Z1960,(R (R Z6310 u34 34) u98 98),Z1960,Z1960⟩,⟨Z2764,Z7319,Z2764,Z2764⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3879,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1281 89),Z5578,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2131,Z6574,Z2131,Z2131⟩,⟨Z2976,Z7497,Z2976,Z2976⟩⟩,⟨⟨Z665,Z4757,Z665,Z665⟩,⟨(R u96 Z1456 96),Z5852,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,Z6804,Z2308,Z2308⟩,⟨Z3151,Z7662,Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3433,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1010,Z5107,Z1010,Z1010⟩,⟨(R u96 Z1651 96),Z6140,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R (R Z7129 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3708,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1161,Z5293,Z1161,Z1161⟩,⟨Z1996,Z6384,Z1996,Z1996⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7358 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z539,Z4160,Z539,Z539⟩,⟨(R Z1329 u25 25),Z5686,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6618,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7532,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z705,Z4821,Z705,Z705⟩,⟨(R u89 Z1503 89),Z5883,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2337,(R (R Z6844 u34 34) u98 98),Z2337,Z2337⟩,⟨Z3181,(R (R Z7740 u34 34) u98 98),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z184,Z3465,Z184,Z184⟩,⟨(R u116 Z1031 116),Z5146,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1850 116),(R (R (R Z6196 u34 34) u74 74) u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z347 u67 67),Z3823,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1190,Z5417,Z1190,Z1190⟩,⟨Z2023,Z6434,Z2023,Z2023⟩,⟨(R Z2839 u115 115),Z7389,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z588,Z4404,Z588,Z588⟩,⟨(R u89 Z1388 89),Z5738,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2231,Z6692,Z2231,Z2231⟩,⟨(R Z3051 u115 115),Z7576,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z747,Z4903,Z747,Z747⟩,⟨(R u32 Z1532 32),(R (R Z5990 u34 34) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),Z6876,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3222,(R (R Z7763 u34 34) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3528,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1093 u81 81),Z5197,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1906,Z6262,Z1906,Z1906⟩,⟨(R u113 Z2720 113),(R Z7271 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z379,Z3861,Z379,Z379⟩,⟨(R u32 Z1215 32),Z5531,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),Z6488,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7444 u34 34) u98 98),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4656,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1413,Z5810,Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R Z6755 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z7611,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5030,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1575 32),Z6038,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R (R Z6992 u34 34) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3260,Z7791,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3341,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,Z5071,Z936,Z936⟩,⟨(R u32 Z1632 32),Z6108,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),(R (R Z7058 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z289,Z3665,Z289,Z289⟩,⟨Z1134,Z5262,Z1134,Z1134⟩,⟨(R Z1972 u98 98),Z6320,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2776,Z7325,Z2776,Z2776⟩⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,⟨(R u89 Z1287 89),Z5582,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2136,Z6586,Z2136,Z2136⟩,⟨Z2985,Z7508,Z2985,Z2985⟩⟩,⟨⟨Z669,Z4769,Z669,Z669⟩,⟨Z1475,Z5856,Z1475,Z1475⟩,⟨Z2313,Z6810,Z2313,Z2313⟩,⟨Z3155,Z7666,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3439,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1016,Z5122,Z1016,Z1016⟩,⟨(R u96 Z1655 96),Z6154,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),(R (R Z7134 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3719,Z309,Z309⟩,⟨Z1174,Z5305,Z1174,Z1174⟩,⟨Z2009,Z6402,Z2009,Z2009⟩,⟨Z2817,Z7362,Z2817,Z2817⟩⟩,⟨⟨Z548,Z4232,Z548,Z548⟩,⟨(R u89 Z1337 89),Z5704,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2205,Z6628,Z2205,Z2205⟩,⟨Z3026,Z7544,Z3026,Z3026⟩⟩,⟨⟨(R Z719 u74 74),Z4848,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1508,Z5951,Z1508,Z1508⟩,⟨Z2341,Z6848,Z2341,Z2341⟩,⟨Z3190,(R (R Z7745 u34 34) u98 98),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3500,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1042,Z5164,Z1042,Z1042⟩,⟨(R u116 Z1854 116),(R Z6224 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2674 116),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3828,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1194,Z5430,Z1194,Z1194⟩,⟨Z2027,Z6442,Z2027,Z2027⟩,⟨(R Z2866 u52 52),Z7397,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z600,Z4484,Z600,Z600⟩,⟨Z1395,Z5743,Z1395,Z1395⟩,⟨Z2235,Z6704,Z2235,Z2235⟩,⟨Z3075,(R (R Z7590 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z763,Z4912,Z763,Z763⟩,⟨(R u96 Z1546 96),Z5998,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R (R Z6891 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3228,(R (R Z7767 u34 34) u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z261,Z3539,Z261,Z261⟩,⟨Z1100,Z5217,Z1100,Z1100⟩,⟨Z1922,Z6276,Z1922,Z1922⟩,⟨Z2731,(R Z7277 u74 74),Z2731,Z2731⟩⟩,⟨⟨Z385,Z3866,Z385,Z385⟩,⟨(R u32 Z1221 32),Z5540,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),(R (R Z6540 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2936 113),(R (R Z7449 u34 34) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z647,Z4708,Z647,Z647⟩,⟨(R u32 Z1425 32),Z5823,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),(R (R Z6769 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7643 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5053,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),Z6054,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R (R Z6997 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7800,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3392,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5083,Z967,Z967⟩,⟨(R u96 Z1643 96),Z6120,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2466 48),(R (R Z7085 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z293,Z3672,Z293,Z293⟩,⟨Z1140,Z5266,Z1140,Z1140⟩,⟨(R Z1976 u98 98),Z6344,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2783 u114 114),Z7334,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,⟨(R u89 Z1296 89),Z5597,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2162 u34 34),Z6596,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2994 u114 114),(R (R Z7523 u34 34) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z677,Z4779,Z677,Z677⟩,⟨Z1486,Z5862,Z1486,Z1486⟩,⟨Z2327,Z6822,Z2327,Z2327⟩,⟨Z3163,Z7672,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z159,Z3449,Z159,Z159⟩,⟨Z1021,Z5138,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6162,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2485 112),(R (R (R Z7178 u34 34) u74 74) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z329,Z3759,Z329,Z329⟩,⟨Z1180,Z5318,Z1180,Z1180⟩,⟨Z2015,Z6414,Z2015,Z2015⟩,⟨Z2827,Z7368,Z2827,Z2827⟩⟩,⟨⟨Z557,Z4292,Z557,Z557⟩,⟨Z1348,Z5720,Z1348,Z1348⟩,⟨Z2219,Z6648,Z2219,Z2219⟩,⟨Z3035,Z7557,Z3035,Z3035⟩⟩,⟨⟨Z724,Z4875,Z724,Z724⟩,⟨Z1512,(R Z5962 u74 74),Z1512,Z1512⟩,⟨Z2345,Z6855,Z2345,Z2345⟩,⟨Z3201,(R (R Z7750 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3514,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5183,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7257 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z359,Z3832,Z359,Z359⟩,⟨Z1198,Z5481,Z1198,Z1198⟩,⟨(R u48 Z2039 48),(R (R Z6454 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z2873 116),Z7404,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z616,Z4528,Z616,Z616⟩,⟨(R u89 Z1400 89),Z5748,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2239,(R (R Z6721 u34 34) u98 98),Z2239,Z2239⟩,⟨(R u116 Z3086 116),(R (R Z7595 u34 34) u98 98),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z768,Z4931,Z768,Z768⟩,⟨(R u96 Z1556 96),Z6012,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R (R Z6922 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3236,Z7772,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3572,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1119,Z5230,Z1119,Z1119⟩,⟨Z1932,Z6284,Z1932,Z1932⟩,⟨(R u50 Z2747 50),(R (R Z7297 u34 34) u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z392,Z3871,Z392,Z392⟩,⟨(R u96 Z1236 96),Z5560,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R (R Z6556 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u50 Z2957 50),Z7453,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z652,Z4733,Z652,Z652⟩,⟨(R u32 Z1432 32),Z5830,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2280 112),Z6776,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3133,(R (R Z7648 u34 34) u98 98),Z3133,Z3133⟩⟩,⟨⟨Z883,Z5059,Z883,Z883⟩,⟨(R u96 Z1600 96),Z6070,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),Z7001,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7850,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3397,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5100,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1647 96),(R (R Z6132 u34 34) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R (R Z7097 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z297,Z3701,Z297,Z297⟩,⟨Z1145,Z5280,Z1145,Z1145⟩,⟨Z1989,(R (R Z6361 u34 34) u98 98),Z1989,Z1989⟩,⟨Z2795,(R (R Z7353 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u3 Z520 3),Z4096,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5652,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6604,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z2999,(R (R Z7528 u34 34) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z681,Z4805,Z681,Z681⟩,⟨(R u89 Z1499 89),Z5870,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2332,(R (R Z6839 u34 34) u98 98),Z2332,Z2332⟩,⟨Z3175,(R (R Z7736 u34 34) u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z180,Z3455,Z180,Z180⟩,⟨Z1027,Z5142,Z1027,Z1027⟩,⟨Z1796,(R Z6172 u74 74),Z1796,Z1796⟩,⟨(R u113 Z2518 113),(R Z7186 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3763,Z336,Z336⟩,⟨Z1186,Z5368,Z1186,Z1186⟩,⟨Z2019,Z6422,Z2019,Z2019⟩,⟨(R Z2834 u115 115),Z7374,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z4352,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1380,Z5728,Z1380,Z1380⟩,⟨Z2226,Z6680,Z2226,Z2226⟩,⟨(R Z3046 u115 115),Z7565,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z738,Z4893,Z738,Z738⟩,⟨(R u32 Z1521 32),Z5970,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),Z6861,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3207,(R (R Z7759 u34 34) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3522,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1077,Z5189,Z1077,Z1077⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6255 u34 34) u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z7264 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z374,Z3856,Z374,Z374⟩,⟨(R u32 Z1203 32),Z5516,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6474,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2890,Z7415,Z2890,Z2890⟩⟩,⟨⟨Z622,Z4632,Z622,Z622⟩,⟨Z1404,Z5785,Z1404,Z1404⟩,⟨(R u48 Z2248 48),(R (R Z6738 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3093 116),Z7601,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z773,Z4978,Z773,Z773⟩,⟨(R u96 Z1560 96),Z6026,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),Z6955,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3255,Z7781,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z281,Z3615,Z281,Z281⟩,⟨Z1125,Z5242,Z1125,Z1125⟩,⟨Z1953,Z6296,Z1953,Z1953⟩,⟨(R u50 Z2751 50),(R (R Z7310 u34 34) u98 98),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z405,Z3875,Z405,Z405⟩,⟨(R u96 Z1244 96),Z5565,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6566 u34 34) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R (R Z7491 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z658,Z4750,Z658,Z658⟩,⟨(R u96 Z1446 96),Z5834,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),(R (R Z6796 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3141,Z7652,Z3141,Z3141⟩⟩,⟨⟨Z920,Z5063,Z920,Z920⟩,⟨(R u96 Z1604 96),Z6086,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),Z7008,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5068,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1624,(R Z6102 u74 74),Z1624,Z1624⟩,⟨(R u112 Z2437 112),Z7032,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z286,Z3620,Z286,Z286⟩,⟨Z1130,Z5259,Z1130,Z1130⟩,⟨Z1966,Z6314,Z1966,Z1966⟩,⟨Z2770,Z7320,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u89 Z1283 89),Z5579,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2133,Z6576,Z2133,Z2133⟩,⟨Z2978,(R (R Z7502 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z666,Z4760,Z666,Z666⟩,⟨(R u96 Z1457 96),Z5853,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2310,Z6805,Z2310,Z2310⟩,⟨Z3152,Z7663,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3434,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1012 u52 52),Z5110,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u96 Z1652 96),Z6142,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),(R (R Z7130 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3710,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1164,Z5298,Z1164,Z1164⟩,⟨Z2004,Z6392,Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7359 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z542,Z4172,Z542,Z542⟩,⟨(R Z1330 u25 25),Z5692,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2189,Z6620,Z2189,Z2189⟩,⟨(R (R Z3021 u51 51) u57 57),Z7535,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z706,Z4822,Z706,Z706⟩,⟨(R u89 Z1504 89),(R Z5887 u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2338,(R (R Z6845 u34 34) u98 98),Z2338,Z2338⟩,⟨Z3182,(R (R Z7741 u34 34) u98 98),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z185,Z3467,Z185,Z185⟩,⟨(R u116 Z1034 116),Z5147,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1851,(R Z6198 u74 74),Z1851,Z1851⟩,⟨(R u116 Z2671 116),(R Z7223 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3824,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1191,Z5419,Z1191,Z1191⟩,⟨Z2024,Z6436,Z2024,Z2024⟩,⟨Z2840,Z7390,Z2840,Z2840⟩⟩,⟨⟨Z590,Z4408,Z590,Z590⟩,⟨(R u89 Z1389 89),Z5740,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2232,Z6698,Z2232,Z2232⟩,⟨Z3052,Z7577,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4904,Z749,Z749⟩,⟨(R u32 Z1533 32),(R (R Z5991 u34 34) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),Z6880,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3224,(R (R Z7764 u34 34) u98 98),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3531,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1094 u81 81),Z5203,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1918,Z6264,Z1918,Z1918⟩,⟨(R u113 Z2724 113),(R Z7274 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z380,Z3862,Z380,Z380⟩,⟨(R u32 Z1216 32),Z5534,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),(R (R Z6534 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R (R Z7445 u34 34) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4664,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1418 32),Z5813,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2260 48),(R Z6762 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,Z7616,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5042,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1576 32),Z6040,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),(R (R Z6993 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3261,Z7794,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z5072,Z941,Z941⟩,⟨(R u32 Z1633 32),Z6110,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2461 48),Z7059,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z290,Z3666,Z290,Z290⟩,⟨Z1137,Z5263,Z1137,Z1137⟩,⟨(R Z1973 u98 98),Z6324,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2780,Z7328,Z2780,Z2780⟩⟩,⟨⟨Z475,Z3885,Z475,Z475⟩,⟨(R u89 Z1290 89),Z5583,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2140,Z6588,Z2140,Z2140⟩,⟨Z2988,Z7510,Z2988,Z2988⟩⟩,⟨⟨Z670,Z4773,Z670,Z670⟩,⟨Z1476,Z5859,Z1476,Z1476⟩,⟨Z2314,Z6813,Z2314,Z2314⟩,⟨Z3156,Z7669,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z1017,Z5127,Z1017,Z1017⟩,⟨(R u96 Z1656 96),Z6156,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),(R (R Z7135 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3724,Z310,Z310⟩,⟨Z1175,Z5306,Z1175,Z1175⟩,⟨Z2010,Z6404,Z2010,Z2010⟩,⟨Z2821,Z7365,Z2821,Z2821⟩⟩,⟨⟨Z550,Z4236,Z550,Z550⟩,⟨(R u89 Z1338 89),Z5706,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2209,Z6636,Z2209,Z2209⟩,⟨Z3028,Z7545,Z3028,Z3028⟩⟩,⟨⟨(R Z720 u74 74),Z4854,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u89 Z1509 89),Z5954,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2342,Z6852,Z2342,Z2342⟩,⟨Z3191,(R (R Z7746 u34 34) u98 98),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3508,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1044,Z5167,Z1044,Z1044⟩,⟨(R u116 Z1863 116),(R Z6230 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R (R Z7250 u34 34) u74 74) u98 98),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨Z1195,Z5453,Z1195,Z1195⟩,⟨Z2028,Z6444,Z2028,Z2028⟩,⟨(R u116 Z2867 116),(R (R Z7401 u34 34) u98 98),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z611,Z4492,Z611,Z611⟩,⟨(R u89 Z1397 89),Z5744,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2236,Z6706,Z2236,Z2236⟩,⟨(R Z3077 u52 52),(R (R Z7592 u34 34) u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z764,Z4916,Z764,Z764⟩,⟨(R u96 Z1547 96),Z6002,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R Z6913 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3233,(R (R Z7768 u34 34) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z262,Z3543,Z262,Z262⟩,⟨Z1101,Z5220,Z1101,Z1101⟩,⟨Z1923,Z6278,Z1923,Z1923⟩,⟨Z2734,(R Z7288 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨(R u96 Z1229 96),Z5541,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7450 u34 34) u98 98),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z648,Z4716,Z648,Z648⟩,⟨(R u32 Z1426 32),Z5824,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),Z6770,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7644 u34 34) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5056,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1581 32),(R (R Z6062 u34 34) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R (R Z6998 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7812,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3393,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5088,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1644 96),Z6122,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2467 48),Z7091,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z294,Z3677,Z294,Z294⟩,⟨Z1141,Z5267,Z1141,Z1141⟩,⟨Z1977,Z6348,Z1977,Z1977⟩,⟨(R Z2785 u114 114),Z7335,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u3 Z517 3),Z4032,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u89 Z1299 89),Z5603,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2165,Z6598,Z2165,Z2165⟩,⟨(R Z2996 u114 114),(R (R Z7524 u34 34) u98 98),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z678,Z4784,Z678,Z678⟩,⟨(R Z1488 u25 25),Z5864,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2328,Z6825,Z2328,Z2328⟩,⟨Z3164,Z7685,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z161,Z3451,Z161,Z161⟩,⟨(R u116 Z1022 116),Z5139,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2487 112),(R Z7179 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z330,Z3760,Z330,Z330⟩,⟨Z1181,Z5322,Z1181,Z1181⟩,⟨Z2016,Z6416,Z2016,Z2016⟩,⟨Z2828,Z7369,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u67 67),Z4296,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1351,Z5724,Z1351,Z1351⟩,⟨Z2223,Z6652,Z2223,Z2223⟩,⟨Z3037,Z7560,Z3037,Z3037⟩⟩,⟨⟨Z735,Z4878,Z735,Z735⟩,⟨Z1516,(R Z5964 u74 74),Z1516,Z1516⟩,⟨Z2346,Z6856,Z2346,Z2346⟩,⟨Z3202,(R (R Z7751 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3517,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1070,Z5184,Z1070,Z1070⟩,⟨Z1873,Z6246,Z1873,Z1873⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7260 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z365,Z3852,Z365,Z365⟩,⟨Z1199,Z5501,Z1199,Z1199⟩,⟨(R u48 Z2044 48),(R (R Z6456 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z2878 116),Z7409,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R Z617 u74 74),Z4536,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1401 89),Z5749,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2240,Z6732,Z2240,Z2240⟩,⟨(R u116 Z3087 116),(R (R Z7596 u34 34) u98 98),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z769,Z4932,Z769,Z769⟩,⟨(R u96 Z1557 96),Z6014,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),Z6923,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3248,Z7773,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3589,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1121,Z5231,Z1121,Z1121⟩,⟨Z1934,Z6286,Z1934,Z1934⟩,⟨Z2748,Z7298,Z2748,Z2748⟩⟩,⟨⟨Z401,Z3872,Z401,Z401⟩,⟨(R u96 Z1238 96),Z5561,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,(R (R Z6558 u34 34) u98 98),Z2084,Z2084⟩,⟨Z2958,Z7454,Z2958,Z2958⟩⟩,⟨⟨Z654,Z4736,Z654,Z654⟩,⟨(R u96 Z1440 96),Z5831,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2281 112),Z6777,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3137,(R (R Z7649 u34 34) u98 98),Z3137,Z3137⟩⟩,⟨⟨Z894,Z5060,Z894,Z894⟩,⟨(R u96 Z1601 96),Z6074,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),Z7004,(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3399,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z989,Z5103,Z989,Z989⟩,⟨(R u96 Z1648 96),Z6134,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R (R Z7108 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z298,Z3703,Z298,Z298⟩,⟨Z1147,Z5284,Z1147,Z1147⟩,⟨Z1990,(R (R Z6362 u34 34) u98 98),Z1990,Z1990⟩,⟨Z2796,(R (R Z7354 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5658,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R Z2185 u74 74),Z6612,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3006,(R (R Z7529 u34 34) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z694,Z4817,Z694,Z694⟩,⟨Z1500,Z5871,Z1500,Z1500⟩,⟨Z2333,(R (R Z6840 u34 34) u98 98),Z2333,Z2333⟩,⟨Z3176,(R (R Z7737 u34 34) u98 98),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z181,Z3456,Z181,Z181⟩,⟨(R u116 Z1028 116),Z5143,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6176 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R Z7205 u34 34) u74 74) u98 98),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z340,Z3764,Z340,Z340⟩,⟨Z1187,Z5389,Z1187,Z1187⟩,⟨Z2020,Z6424,Z2020,Z2020⟩,⟨(R Z2835 u115 115),Z7375,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z4392,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1381 u25 25),Z5730,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2228,Z6684,Z2228,Z2228⟩,⟨(R Z3047 u115 115),Z7566,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z739,Z4897,Z739,Z739⟩,⟨(R u32 Z1522 32),Z5974,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),Z6862,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3208,(R (R Z7760 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3524,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1083,Z5191,Z1083,Z1083⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6256 u34 34) u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2714 113),(R Z7265 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z375,Z3858,Z375,Z375⟩,⟨(R u32 Z1206 32),Z5520,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z6476,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2921 113),Z7416,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z628,Z4640,Z628,Z628⟩,⟨Z1405,Z5788,Z1405,Z1405⟩,⟨(R u48 Z2249 48),Z6739,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,Z7603,Z3101,Z3101⟩⟩,⟨⟨Z774,Z5001,Z774,Z774⟩,⟨Z1572,Z6030,Z1572,Z1572⟩,⟨(R u112 Z2389 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3257,Z7788,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z282,Z3616,Z282,Z282⟩,⟨Z1126,Z5247,Z1126,Z1126⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨(R u50 Z2753 50),Z7312,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1245 96),Z5571,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R (R Z6568 u34 34) u98 98),Z2110,Z2110⟩,⟨(R u50 Z2963 50),Z7492,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z659,Z4751,Z659,Z659⟩,⟨(R u96 Z1450 96),Z5836,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2295,Z6798,Z2295,Z2295⟩,⟨Z3146,Z7655,Z3146,Z3146⟩⟩,⟨⟨Z921,Z5064,Z921,Z921⟩,⟨(R u96 Z1605 96),Z6090,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z7012,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5069,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u32 Z1628 32),(R Z6104 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),Z7054,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z287,Z3661,Z287,Z287⟩,⟨Z1131,Z5260,Z1131,Z1131⟩,⟨Z1970,Z6316,Z1970,Z1970⟩,⟨Z2774,(R (R Z7322 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3881,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1284 89),Z5580,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2134,Z6582,Z2134,Z2134⟩,⟨Z2979,Z7503,Z2979,Z2979⟩⟩,⟨⟨Z667,Z4763,Z667,Z667⟩,⟨(R u96 Z1458 96),Z5854,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,Z6806,Z2311,Z2311⟩,⟨Z3153,Z7664,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3436,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1014 u52 52),Z5114,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1653 96),Z6150,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R (R Z7132 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u3 Z307 3),Z3715,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z2006,Z6398,Z2006,Z2006⟩,⟨Z2815,(R (R Z7360 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z544,Z4212,Z544,Z544⟩,⟨Z1333,Z5697,Z1333,Z1333⟩,⟨Z2203,Z6622,Z2203,Z2203⟩,⟨(R (R Z3023 u51 51) u57 57),Z7539,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z707,Z4825,Z707,Z707⟩,⟨(R u89 Z1505 89),Z5934,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2339,(R (R Z6846 u34 34) u98 98),Z2339,Z2339⟩,⟨Z3184,(R (R Z7743 u34 34) u98 98),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z186,Z3488,Z186,Z186⟩,⟨(R u116 Z1035 116),Z5152,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1852 116),(R Z6202 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2672 116),(R (R (R Z7228 u34 34) u74 74) u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3825,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1192,Z5422,Z1192,Z1192⟩,⟨Z2025,Z6438,Z2025,Z2025⟩,⟨(R Z2862 u52 52),Z7393,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z591,Z4448,Z591,Z591⟩,⟨(R u89 Z1390 89),Z5741,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2233,Z6700,Z2233,Z2233⟩,⟨Z3055,(R (R Z7588 u34 34) u98 98),Z3055,Z3055⟩⟩,⟨⟨Z761,Z4906,Z761,Z761⟩,⟨(R u32 Z1534 32),(R (R Z5992 u34 34) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z6881,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3225,(R (R Z7765 u34 34) u98 98),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3536,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,Z5211,Z1095,Z1095⟩,⟨Z1919,Z6268,Z1919,Z1919⟩,⟨(R u113 Z2725 113),(R Z7275 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z382,Z3863,Z382,Z382⟩,⟨(R u32 Z1218 32),Z5537,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),(R (R Z6536 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),(R (R Z7446 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4676,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1419 32),Z5815,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6765,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,Z7617,Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5046,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1577 32),Z6044,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R (R Z6994 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3262,Z7795,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3378,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u3 Z942 3),Z5073,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u32 Z1636 32),Z6112,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R (R Z7072 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z291,Z3668,Z291,Z291⟩,⟨Z1138,Z5264,Z1138,Z1138⟩,⟨Z1974,Z6332,Z1974,Z1974⟩,⟨(R Z2781 u114 114),Z7330,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨(R u89 Z1292 89),Z5585,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2146,Z6592,Z2146,Z2146⟩,⟨Z2991,Z7511,Z2991,Z2991⟩⟩,⟨⟨Z671,Z4775,Z671,Z671⟩,⟨Z1481,Z5860,Z1481,Z1481⟩,⟨Z2315,(R (R Z6819 u34 34) u98 98),Z2315,Z2315⟩,⟨Z3157,Z7670,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3446,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1018,Z5133,Z1018,Z1018⟩,⟨(R u96 Z1657 96),Z6158,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R (R Z7136 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u3 Z317 3),Z3756,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1177,Z5309,Z1177,Z1177⟩,⟨Z2013,(R (R Z6410 u34 34) u98 98),Z2013,Z2013⟩,⟨Z2822,Z7366,Z2822,Z2822⟩⟩,⟨⟨Z551,Z4284,Z551,Z551⟩,⟨(R u89 Z1340 89),Z5707,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2212,Z6642,Z2212,Z2212⟩,⟨Z3031,Z7548,Z3031,Z3031⟩⟩,⟨⟨Z721,Z4863,Z721,Z721⟩,⟨(R u89 Z1510 89),Z5956,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2343,Z6853,Z2343,Z2343⟩,⟨Z3192,(R (R Z7747 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3510,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5173,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1864 116),Z6236,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R (R Z7253 u34 34) u74 74) u98 98),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨Z1196,Z5459,Z1196,Z1196⟩,⟨Z2029,Z6446,Z2029,Z2029⟩,⟨Z2870,Z7402,Z2870,Z2870⟩⟩,⟨⟨(R Z612 u74 74),Z4500,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1398 89),Z5745,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2237,Z6710,Z2237,Z2237⟩,⟨(R Z3078 u52 52),(R (R Z7593 u34 34) u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z765,Z4920,Z765,Z765⟩,⟨(R u96 Z1548 96),Z6004,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),(R Z6915 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,Z7769,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z263,Z3564,Z263,Z263⟩,⟨Z1102,Z5224,Z1102,Z1102⟩,⟨Z1924,Z6280,Z1924,Z1924⟩,⟨(R u50 Z2745 50),Z7293,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z389,Z3869,Z389,Z389⟩,⟨(R u96 Z1232 96),Z5558,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R (R Z6552 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7451 u34 34) u98 98),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z650,Z4720,Z650,Z650⟩,⟨(R u32 Z1430 32),Z5826,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z6771,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7645 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5057,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),(R (R Z6064 u34 34) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R (R Z6999 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7815,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3394,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5091,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1645 96),Z6124,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7093,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z295,Z3697,Z295,Z295⟩,⟨Z1142,Z5272,Z1142,Z1142⟩,⟨Z1980,Z6350,Z1980,Z1980⟩,⟨(R Z2786 u114 114),Z7336,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z518,Z4044,Z518,Z518⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5624,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2168,Z6600,Z2168,Z2168⟩,⟨(R Z2997 u114 114),(R (R Z7526 u34 34) u98 98),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z679,Z4799,Z679,Z679⟩,⟨(R u89 Z1497 89),Z5865,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2330,Z6826,Z2330,Z2330⟩,⟨Z3166,(R (R Z7733 u34 34) u98 98),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z178,Z3452,Z178,Z178⟩,⟨(R u116 Z1024 116),Z5140,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6166,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7180 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨Z1184,Z5332,Z1184,Z1184⟩,⟨Z2017,Z6418,Z2017,Z2017⟩,⟨Z2829,Z7370,Z2829,Z2829⟩⟩,⟨⟨(R Z560 u67 67),Z4300,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1359 u74 74),Z5725,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2224,Z6676,Z2224,Z2224⟩,⟨Z3041,Z7562,Z3041,Z3041⟩⟩,⟨⟨Z736,Z4882,Z736,Z736⟩,⟨Z1519,Z5966,Z1519,Z1519⟩,⟨Z2347,Z6859,Z2347,Z2347⟩,⟨Z3203,(R (R Z7752 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3519,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1071,Z5185,Z1071,Z1071⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6248,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),(R Z7261 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1200,Z5505,Z1200,Z1200⟩,⟨(R u48 Z2045 48),Z6458,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2879 116),Z7410,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u89 Z1402 89),Z5751,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2241,Z6734,Z2241,Z2241⟩,⟨Z3088,Z7597,Z3088,Z3088⟩⟩,⟨⟨Z771,Z4957,Z771,Z771⟩,⟨(R u96 Z1558 96),Z6020,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),Z6933,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3251,Z7774,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z276,Z3613,Z276,Z276⟩,⟨Z1122,Z5234,Z1122,Z1122⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,⟨Z2749,Z7307,Z2749,Z2749⟩⟩,⟨⟨Z403,Z3873,Z403,Z403⟩,⟨(R u96 Z1241 96),Z5563,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6560 u34 34) u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z7456,Z2959,Z2959⟩⟩,⟨⟨Z656,Z4742,Z656,Z656⟩,⟨(R u96 Z1444 96),Z5832,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2285 112),(R (R Z6783 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3138,(R (R Z7650 u34 34) u98 98),Z3138,Z3138⟩⟩,⟨⟨(R u50 Z898 50),Z5061,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1602 96),Z6082,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),Z7005,(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3412,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z991,Z5104,Z991,Z991⟩,⟨(R u96 Z1649 96),Z6136,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z7109,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z299,Z3704,Z299,Z299⟩,⟨Z1148,Z5287,Z1148,Z1148⟩,⟨Z1991,(R (R Z6363 u34 34) u98 98),Z1991,Z1991⟩,⟨Z2797,(R (R Z7355 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u3 Z530 3),Z4124,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5671,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6614,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3009,(R (R Z7530 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z695,Z4818,Z695,Z695⟩,⟨Z1501,Z5872,Z1501,Z1501⟩,⟨Z2334,(R (R Z6841 u34 34) u98 98),Z2334,Z2334⟩,⟨Z3179,(R (R Z7738 u34 34) u98 98),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z182,Z3460,Z182,Z182⟩,⟨Z1029,Z5144,Z1029,Z1029⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6182 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7208 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z341,Z3820,Z341,Z341⟩,⟨Z1188,Z5411,Z1188,Z1188⟩,⟨Z2021,Z6430,Z2021,Z2021⟩,⟨(R Z2836 u115 115),Z7376,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z567,Z4396,Z567,Z567⟩,⟨(R Z1383 u25 25),Z5731,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2229,Z6686,Z2229,Z2229⟩,⟨(R Z3049 u115 115),(R (R Z7568 u34 34) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z740,Z4900,Z740,Z740⟩,⟨(R u32 Z1523 32),Z5978,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),Z6867,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3210,(R (R Z7761 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3525,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1089 u81 81),Z5192,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1900,Z6258,Z1900,Z1900⟩,⟨(R u113 Z2718 113),(R Z7268 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z377,Z3859,Z377,Z377⟩,⟨(R u32 Z1209 32),Z5524,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6482,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),Z7422,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z634,Z4648,Z634,Z634⟩,⟨Z1406,Z5795,Z1406,Z1406⟩,⟨(R u48 Z2254 48),Z6747,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,Z7605,Z3105,Z3105⟩⟩,⟨⟨Z775,Z5007,Z775,Z775⟩,⟨(R u32 Z1573 32),(R Z6034 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2399,Z6967,Z2399,Z2399⟩,⟨Z3258,Z7789,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z283,Z3617,Z283,Z283⟩,⟨Z1127,Z5253,Z1127,Z1127⟩,⟨Z1958,Z6300,Z1958,Z1958⟩,⟨Z2754,Z7316,Z2754,Z2754⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3877,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1247 96),Z5572,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2113,Z6570,Z2113,Z2113⟩,⟨(R u50 Z2964 50),Z7493,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z660,Z4753,Z660,Z660⟩,⟨(R u96 Z1451 96),Z5837,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2305,Z6801,Z2305,Z2305⟩,⟨Z3147,Z7657,Z3147,Z3147⟩⟩,⟨⟨Z923,Z5065,Z923,Z923⟩,⟨(R u96 Z1606 96),Z6092,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),Z7014,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5070,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u32 Z1629 32),Z6106,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),Z7055,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z288,Z3663,Z288,Z288⟩,⟨Z1133,Z5261,Z1133,Z1133⟩,⟨(R Z1971 u98 98),Z6318,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2775,Z7323,Z2775,Z2775⟩⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,⟨(R u89 Z1286 89),Z5581,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2135,Z6584,Z2135,Z2135⟩,⟨Z2984,Z7505,Z2984,Z2984⟩⟩,⟨⟨Z668,Z4767,Z668,Z668⟩,⟨Z1466,Z5855,Z1466,Z1466⟩,⟨Z2312,(R (R Z6808 u34 34) u98 98),Z2312,Z2312⟩,⟨Z3154,Z7665,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3437,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R Z1015 u52 52),Z5116,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1654 96),Z6152,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R (R Z7133 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3716,Z308,Z308⟩,⟨Z1173,Z5304,Z1173,Z1173⟩,⟨Z2007,Z6400,Z2007,Z2007⟩,⟨Z2816,(R (R Z7361 u34 34) u98 98),Z2816,Z2816⟩⟩,⟨⟨Z545,Z4224,Z545,Z545⟩,⟨(R u89 Z1335 89),Z5701,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2204,Z6624,Z2204,Z2204⟩,⟨(R (R Z3025 u51 51) u57 57),Z7542,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4837,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1507,Z5943,Z1507,Z1507⟩,⟨Z2340,(R (R Z6847 u34 34) u98 98),Z2340,Z2340⟩,⟨Z3189,(R (R Z7744 u34 34) u98 98),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z187,Z3495,Z187,Z187⟩,⟨Z1036,Z5160,Z1036,Z1036⟩,⟨Z1853,(R Z6216 u74 74),Z1853,Z1853⟩,⟨(R u116 Z2673 116),(R Z7231 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3827,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1193,Z5428,Z1193,Z1193⟩,⟨Z2026,Z6440,Z2026,Z2026⟩,⟨(R Z2865 u52 52),Z7396,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z599,Z4452,Z599,Z599⟩,⟨Z1394,Z5742,Z1394,Z1394⟩,⟨Z2234,Z6702,Z2234,Z2234⟩,⟨Z3056,(R (R Z7589 u34 34) u98 98),Z3056,Z3056⟩⟩,⟨⟨Z762,Z4910,Z762,Z762⟩,⟨(R u32 Z1535 32),Z5994,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z6883,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3226,(R (R Z7766 u34 34) u98 98),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z247,Z3538,Z247,Z247⟩,⟨Z1096,Z5213,Z1096,Z1096⟩,⟨Z1920,Z6274,Z1920,Z1920⟩,⟨(R u113 Z2726 113),(R Z7276 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,Z3864,Z383,Z383⟩,⟨(R u32 Z1219 32),Z5538,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2070 112),(R (R Z6538 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7448 u34 34) u98 98),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z645,Z4692,Z645,Z645⟩,⟨(R u32 Z1420 32),Z5816,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),Z6766,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7628,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5050,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1578 32),Z6050,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R (R Z6996 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,Z7796,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z5077,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1642 32),Z6118,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),Z7083,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z292,Z3670,Z292,Z292⟩,⟨Z1139,Z5265,Z1139,Z1139⟩,⟨(R Z1975 u98 98),Z6340,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2782 u114 114),(R (R Z7333 u34 34) u98 98),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4020,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1293 89),Z5586,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2159,Z6594,Z2159,Z2159⟩,⟨(R Z2993 u114 114),(R (R Z7522 u34 34) u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z676,Z4776,Z676,Z676⟩,⟨Z1482,Z5861,Z1482,Z1482⟩,⟨Z2326,Z6821,Z2326,Z2326⟩,⟨Z3158,Z7671,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z158,Z3447,Z158,Z158⟩,⟨(R u116 Z1019 116),Z5137,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1658 96),Z6160,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),(R Z7175 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3758,Z320,Z320⟩,⟨Z1178,Z5312,Z1178,Z1178⟩,⟨Z2014,(R (R Z6412 u34 34) u98 98),Z2014,Z2014⟩,⟨Z2823,Z7367,Z2823,Z2823⟩⟩,⟨⟨Z554,Z4288,Z554,Z554⟩,⟨(R u89 Z1342 89),Z5712,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2217,Z6644,Z2217,Z2217⟩,⟨Z3032,Z7551,Z3032,Z3032⟩⟩,⟨⟨(R Z723 u74 74),Z4868,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u89 Z1511 89),Z5958,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2344,Z6854,Z2344,Z2344⟩,⟨Z3193,(R (R Z7749 u34 34) u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3512,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5178,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1866 u98 98),Z6238,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R (R Z7256 u34 34) u74 74) u98 98),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z356,Z3831,Z356,Z356⟩,⟨Z1197,Z5480,Z1197,Z1197⟩,⟨(R u48 Z2038 48),Z6448,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z2872 116),Z7403,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z614 u74 74),Z4512,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1399 89),Z5746,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2238,Z6712,Z2238,Z2238⟩,⟨(R u116 Z3080 116),(R (R Z7594 u34 34) u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z767,Z4926,Z767,Z767⟩,⟨(R u96 Z1549 96),Z6010,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),Z6919,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3235,Z7771,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z267,Z3566,Z267,Z267⟩,⟨Z1105,Z5227,Z1105,Z1105⟩,⟨Z1927,Z6282,Z1927,Z1927⟩,⟨(R u50 Z2746 50),Z7294,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z391,Z3870,Z391,Z391⟩,⟨(R u96 Z1235 96),Z5559,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R (R Z7452 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z651,Z4732,Z651,Z651⟩,⟨(R u32 Z1431 32),Z5827,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2279 112),Z6775,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3132,(R (R Z7647 u34 34) u98 98),Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5058,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z6066,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R (R Z7000 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7817,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3395,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5097,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1646 96),(R (R Z6130 u34 34) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z7094,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z296,Z3699,Z296,Z296⟩,⟨Z1143,Z5277,Z1143,Z1143⟩,⟨Z1988,Z6354,Z1988,Z1988⟩,⟨Z2787,Z7341,Z2787,Z2787⟩⟩,⟨⟨Z519,Z4092,Z519,Z519⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5649,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2183 u98 98),Z6602,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2998 u114 114),(R (R Z7527 u34 34) u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z680,Z4804,Z680,Z680⟩,⟨(R u89 Z1498 89),Z5868,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2331,Z6827,Z2331,Z2331⟩,⟨Z3167,(R (R Z7734 u34 34) u98 98),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z179,Z3454,Z179,Z179⟩,⟨(R u116 Z1025 116),Z5141,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1765,Z6168,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z7184 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3762,Z335,Z335⟩,⟨Z1185,Z5362,Z1185,Z1185⟩,⟨Z2018,Z6420,Z2018,Z2018⟩,⟨Z2833,Z7372,Z2833,Z2833⟩⟩,⟨⟨(R Z562 u67 67),Z4344,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1360,Z5727,Z1360,Z1360⟩,⟨Z2225,Z6678,Z2225,Z2225⟩,⟨Z3044,Z7563,Z3044,Z3044⟩⟩,⟨⟨Z737,Z4888,Z737,Z737⟩,⟨(R u32 Z1520 32),Z5968,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,Z6860,Z2348,Z2348⟩,⟨Z3206,(R (R Z7753 u34 34) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3521,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1072,Z5186,Z1072,Z1072⟩,⟨(R (R Z1895 u5 5) u53 53),(R (R Z6254 u34 34) u98 98),(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,⟨(R u113 Z2712 113),(R Z7263 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z372,Z3855,Z372,Z372⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z6462,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z2885 116),(R (R Z7413 u34 34) u98 98),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z621,Z4628,Z621,Z621⟩,⟨Z1403,Z5752,Z1403,Z1403⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,⟨(R u116 Z3092 116),Z7598,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z772,Z4971,Z772,Z772⟩,⟨(R u96 Z1559 96),Z6022,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3253,Z7775,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z277,Z3614,Z277,Z277⟩,⟨Z1124,Z5236,Z1124,Z1124⟩,⟨(R Z1950 u34 34),Z6290,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2750,Z7308,Z2750,Z2750⟩⟩,⟨⟨Z404,Z3874,Z404,Z404⟩,⟨(R u96 Z1242 96),Z5564,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6564 u34 34) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2960 50),Z7460,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z657,Z4745,Z657,Z657⟩,⟨(R u96 Z1445 96),Z5833,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2286 112),Z6784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3140,(R (R Z7651 u34 34) u98 98),Z3140,Z3140⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5062,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1603 96),Z6084,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),Z7007,(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3432,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z992,Z5106,Z992,Z992⟩,⟨(R u96 Z1650 96),Z6138,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R (R Z7128 u34 34) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z300,Z3706,Z300,Z300⟩,⟨Z1160,Z5291,Z1160,Z1160⟩,⟨Z1993,(R (R Z6364 u34 34) u98 98),Z1993,Z1993⟩,⟨Z2807,(R (R Z7357 u34 34) u98 98),Z2807,Z2807⟩⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,⟨Z1307,Z5679,Z1307,Z1307⟩,⟨(R (R Z2187 u74 74) u98 98),Z6616,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3018,Z7531,Z3018,Z3018⟩⟩,⟨⟨Z697,Z4820,Z697,Z697⟩,⟨Z1502,Z5874,Z1502,Z1502⟩,⟨Z2336,(R (R Z6843 u34 34) u98 98),Z2336,Z2336⟩,⟨Z3180,(R (R Z7739 u34 34) u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z183,Z3462,Z183,Z183⟩,⟨(R u116 Z1030 116),Z5145,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6184 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7211 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z346,Z3822,Z346,Z346⟩,⟨Z1189,Z5414,Z1189,Z1189⟩,⟨Z2022,Z6432,Z2022,Z2022⟩,⟨(R Z2838 u115 115),Z7382,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z573,Z4400,Z573,Z573⟩,⟨Z1385,Z5733,Z1385,Z1385⟩,⟨Z2230,Z6690,Z2230,Z2230⟩,⟨(R Z3050 u115 115),Z7569,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z746,Z4902,Z746,Z746⟩,⟨(R u32 Z1531 32),Z5982,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),Z6868,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,(R (R Z7762 u34 34) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u81 81),Z5193,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1901,Z6260,Z1901,Z1901⟩,⟨(R u113 Z2719 113),(R Z7270 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z378,Z3860,Z378,Z378⟩,⟨(R u32 Z1210 32),Z5528,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6484,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),(R (R Z7424 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4652,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1411,Z5801,Z1411,Z1411⟩,⟨(R u48 Z2255 48),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z7608,Z3108,Z3108⟩⟩,⟨⟨Z777,Z5028,Z777,Z777⟩,⟨(R u32 Z1574 32),(R Z6036 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),Z6969,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3259,Z7790,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z284,Z3618,Z284,Z284⟩,⟨Z1128,Z5257,Z1128,Z1128⟩,⟨Z1959,Z6304,Z1959,Z1959⟩,⟨Z2763,Z7318,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1250,Z5577,Z1250,Z1250⟩,⟨Z2116,Z6572,Z2116,Z2116⟩,⟨Z2965,Z7496,Z2965,Z2965⟩⟩,⟨⟨Z664,Z4754,Z664,Z664⟩,⟨(R u96 Z1452 96),Z5849,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2306,Z6802,Z2306,Z2306⟩,⟨Z3150,Z7660,Z3150,Z3150⟩⟩,⟨⟨Z926,Z5066,Z926,Z926⟩,⟨(R u96 Z1607 96),Z6094,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),Z7018,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34354 ok34354)
