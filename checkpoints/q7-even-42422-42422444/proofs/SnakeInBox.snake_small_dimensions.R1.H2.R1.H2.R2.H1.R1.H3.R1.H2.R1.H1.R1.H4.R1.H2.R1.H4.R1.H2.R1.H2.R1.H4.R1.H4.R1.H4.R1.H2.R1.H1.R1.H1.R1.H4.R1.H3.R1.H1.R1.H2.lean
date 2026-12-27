import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s28083 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9371927868729675431980) (lf 1138821) (lf 1138821)) (node (lf 7583703081) (lf 945832896689225740) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 16778215534) (lf 7583965257) (lf 7583965257)) (node (lf 69277555056698) (lf 1098971775352291370) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 10134659219) (lf 9372026965513663807564) (lf 10134659219) (lf 10134659219)) (node (lf 855785096552530070) (lf 1098971776694517802) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564384919) (lf 945837292990906388) (lf 14564384919) (lf 14564384919)) (lf 3359007)) (node (node (lf 50029859676187) (lf 1319062) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 76973196132364) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 1062960572801056842) (lf 14832804045) (lf 14832804045)) (lf 7379409277394614468624)) (node (node (lf 101166412497032) (lf 1157554857613033508) (lf 101166412497032) (lf 101166412497032)) (node (lf 119310502109321) (lf 966682) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574799) (lf 7382827034) (lf 69826572574799) (lf 69826572574799)) (lf 7896107269240841109532))) (node (node (node (lf 110511187370117) (lf 9371927869829187059758) (lf 110511187370117) (lf 110511187370117)) (node (lf 3892740147) (lf 1114216) (lf 3892740147) (lf 3892740147)) (node (lf 6040485971) (lf 1125982380147818516) (lf 6040485971) (lf 6040485971)) (node (lf 114852675792889672658288700) (lf 945853785262669874) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86321931657363) (lf 9150566962934502342742) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622837) (lf 945866981549686858) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 97866601611290) (lf 14564384981) (lf 14564384981)) (lf 3375433)) (node (node (lf 990895282853224588) (lf 17248977012) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1056825) (lf 882782500161093644) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 134150485885044) (lf 14967070879) (lf 14967070879)) (lf 6198808653873847435288)) (node (node (lf 102266259726474) (lf 1157532868319674418) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535388921925) (lf 115460130095146) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663525040) (lf 7748434241857140441124) (lf 140753663525040) (lf 140753663525040)) (lf 9372062967922403770396))) (node (node (node (lf 24740957921293) (lf 9371846809433940754486) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337380) (lf 1098959682066612244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 738671710131486740) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153061709118423230) (lf 107759522349124) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 7822230218758660702340) (lf 141303619682337) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276715) (lf 10067476492) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 90170020708388) (lf 52232909905947) (lf 52232909905947)) (lf 3440993)) (node (node (lf 270353) (lf 17248206952) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 107762072190996) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 93465468026906) (lf 1810641) (lf 1810641)) (lf 9150539907251877609496)) (node (node (lf 130303739125925) (lf 1157559258209747018) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 111063828348996) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135043461982617780) (lf 1125990074984284196) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371864816135868874792))) (node (node (node (lf 112711552966797) (lf 9372062984415078187066) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 129751499767834) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 801722104512135188) (lf 134705007206597) (lf 134705007206597)) (node (lf 3383707) (lf 1098993765584846930) (lf 3383707) (lf 3383707))) (node (node (lf 963870386419851410) (lf 141297311645708) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107381) (lf 6272559594774731063308) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051466) (lf 97866602053682) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3391869)) (node (node (lf 94569275629700) (lf 115454224113690) (lf 94569275629700) (lf 94569275629700)) (node (lf 1761481) (lf 1228904) (lf 1761481) (lf 1761481)) (node (lf 1941613) (lf 945863679390810138) (lf 1941613) (lf 1941613)) (lf 6641611578635998052380)) (node (node (lf 61026184060971) (lf 141303082762348) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898083468) (lf 129756465823826) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528440295481) (lf 909820590197129258) (lf 66528440295481) (lf 66528440295481)) (lf 8855247897879028072492)))) (node (node (node (node (lf 9463472261) (lf 7822230230848925761582) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 1098955284020101132) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 82473304408084) (lf 14027448521) (lf 14027448521)) (node (lf 139105067032763) (lf 7748515314347014651954) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14161207443) (lf 8855419053356566134862) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 945853787410153522) (lf 3825655861) (lf 3825655861)) (node (lf 14967038103) (lf 1098959680724336660) (lf 14967038103) (lf 14967038103)) (lf 3522857)) (node (node (lf 49480036745243) (lf 2105370) (lf 49480036745243) (lf 49480036745243)) (node (lf 12819325103) (lf 7748371178268217606156) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 1126010967584358474) (lf 14832738461) (lf 14832738461)) (lf 7822203192758487072784)) (node (node (lf 32438747504683) (lf 141298250989604) (lf 32438747504683) (lf 32438747504683)) (node (lf 5235114059) (lf 107763145932836) (lf 5235114059) (lf 5235114059)) (node (lf 69276749652046) (lf 129750291808282) (lf 69276749652046) (lf 69276749652046)) (lf 9371864809538799108124))) (node (node (node (lf 110512261177481) (lf 9372062977818008420398) (lf 110512261177481) (lf 110512261177481)) (node (lf 837769598330101906) (lf 1114230) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 120410819158163) (lf 909808493555564564) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067180253) (lf 9224317890641246437426) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117108525670547) (lf 9150666044325327929434) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 1126010966644834378) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 10067181594) (lf 14564368585) (lf 14564368585)) (lf 3490121)) (node (node (lf 1288081172622204954) (lf 1157515274120101908) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 1564857) (lf 945832894944395276) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 909817289648668698) (lf 17114587343) (lf 17114587343)) (lf 9371765728147973521432)) (node (node (lf 59926672416811) (lf 1157554858552557618) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 134151828045866) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867061) (lf 882795694300626980) (lf 68727597867061) (lf 68727597867061)) (lf 7822320294045380313118))) (node (node (node (lf 41784394776589) (lf 8855419040162426601526) (lf 41784394776589) (lf 41784394776589)) (node (lf 134702591025331) (lf 107762206965828) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530437) (lf 6567806583544469602324) (lf 119311307530437) (lf 119311307530437)) (node (lf 1056893) (lf 8707809069770579001418) (lf 1056893) (lf 1056893))) (node (node (lf 100615582834835) (lf 1114241) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844221098) (lf 97865930522636) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 67626072694811) (lf 801734202227048490) (lf 67626072694811) (lf 67626072694811)) (lf 3539297)) (node (node (lf 1319057) (lf 10805756022) (lf 1319057) (lf 1319057)) (node (lf 5100863557) (lf 129752305074196) (lf 5100863557) (lf 5100863557)) (node (lf 2105561) (lf 93466407551002) (lf 2105561) (lf 2105561)) (lf 9298239960631389061144)) (node (node (lf 130304007577741) (lf 1126010966175072330) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 13154238532) (lf 121509793849485) (lf 121509793849485)) (node (lf 69827109511255) (lf 8707664936990316838954) (lf 69827109511255) (lf 69827109511255)) (lf 8855419032465845207080))) (node (node (node (lf 7527046286980976582794) (lf 8855365006862502707272) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002839869819446395028) (lf 137448081276954) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 801722105451659284) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3490065) (lf 129749754937448) (lf 3490065) (lf 3490065))) (node (node (lf 10330573028833030774804) (lf 738678858970333196) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685058221) (lf 666609717644263436) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 97866602168370) (lf 6241869901) (lf 6241869901)) (lf 3506557)) (node (node (lf 385065) (lf 17247879194) (lf 385065) (lf 385065)) (node (lf 57729796874309) (lf 1228918) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 945866977925742618) (lf 68726792233005) (lf 68726792233005)) (lf 6715425576528734748700)) (node (node (lf 104465417232554) (lf 17247944814) (lf 104465417232554) (lf 104465417232554)) (node (lf 1504262754990161999) (lf 137453047332946) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 113643749955258445950812216) (lf 909820591136653354) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043618180232095678508)))) (node (node (node (node (lf 10000375941) (lf 9371864819434403758126) (lf 10000375941) (lf 10000375941)) (node (lf 16174686381) (lf 1228936) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 882788000269369364) (lf 16174948557) (lf 16174948557)) (node (lf 1144052860663316666) (lf 9224254840246463135794) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 29139004497941) (lf 9372062995410194464846) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 1125997772505301042) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 9224434967738883866644) (lf 5973401673) (lf 5973401673)) (lf 3359035)) (node (node (lf 15944730714125) (lf 17248370730) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 9224137725765430362124) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1098993767866597458) (lf 6376054863) (lf 6376054863)) (lf 7896107262643771342864)) (node (node (lf 102816082665643) (lf 882798994110578730) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455051) (lf 129753378816036) (lf 113813212455051) (lf 113813212455051)) (node (lf 69276682272814) (lf 134148338384922) (lf 69276682272814) (lf 69276682272814)) (lf 8855392004271011168284))) (node (node (node (lf 900812294115631236) (lf 9371873829932193398836) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 102266796662930) (lf 765693309640589332) (lf 102266796662930) (lf 102266796662930)) (node (lf 119860996235410) (lf 81371242643476) (lf 119860996235410) (lf 119860996235410)) (node (lf 9445872513900345000124) (lf 7748542345840383574084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516071190661) (lf 9372063002007264231514) (lf 99516071190661) (lf 99516071190661)) (node (lf 67623924949035) (lf 115457848688722) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 10067296282) (lf 14564270233) (lf 14564270233)) (lf 3457359)) (node (node (lf 104464343359638) (lf 1157554856539291668) (lf 104464343359638) (lf 104464343359638)) (node (lf 1548473) (lf 1062926485793112076) (lf 1548473) (lf 1548473)) (node (lf 761937) (lf 90167335747610) (lf 761937) (lf 761937)) (lf 8855337958876459368472)) (node (node (lf 59926403964941) (lf 141300398358596) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625468997) (lf 111062620389426) (lf 59929625468997) (lf 59929625468997)) (node (lf 68177774944308) (lf 9002920925262728740900) (lf 68177774944308) (lf 68177774944308)) (lf 9372080983420424912926))) (node (node (node (lf 112709673787531) (lf 9372062982216054931510) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 129752439521388) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206611) (lf 765693307493105684) (lf 134705007206611) (lf 134705007206611)) (node (lf 2105597) (lf 1062960570653573194) (lf 2105597) (lf 2105597))) (node (node (lf 118209782161559) (lf 141303082975340) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126003273486450858) (lf 9396092940) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138003542139091) (lf 93468555542570) (lf 138003542139091) (lf 138003542139091)) (lf 3482023)) (node (node (lf 2953117733) (lf 141298653020186) (lf 2953117733) (lf 2953117733)) (node (lf 117111478853765) (lf 137448886583316) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 945853783786012698) (lf 66528037642313) (lf 66528037642313)) (lf 7379454319987958022172)) (node (node (lf 130304812884109) (lf 1098993766457311314) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 115462277578826) (lf 130306960629957) (lf 130306960629957)) (node (lf 69277286588502) (lf 7748515309948968140842) (lf 69277286588502) (lf 69277286588502)) (lf 9372026945722454507560))) (node (node (node (lf 10035389090458612408332) (lf 9371927884122838220872) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 3825655859) (lf 90169081135140) (lf 3825655859) (lf 3825655859)) (node (lf 9003002018649834291348) (lf 8707745989688981749780) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424537)) (node (node (lf 119307280507017) (lf 882794047046451212) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091053) (lf 801723206439682060) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 107762206703684) (lf 6241820701) (lf 6241820701)) (lf 7379382255796850196496)) (node (node (lf 1384489) (lf 17247944730) (lf 1384489) (lf 1384489)) (node (lf 1477237858288402505) (lf 11945787418) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 68177036410924) (lf 111058593857562) (lf 68177036410924) (lf 68177036410924)) (lf 9150395794262824747036)) (node (node (lf 12752117930) (lf 141304022384758) (lf 12752117930) (lf 12752117930)) (node (lf 1712209) (lf 966760) (lf 1712209) (lf 1712209)) (node (lf 1153058410180837560) (lf 945849387618811946) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8855355984270085161004)))) (node (node (node (node (lf 13221666949) (lf 8855392014166615818286) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 11946491954) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1062931985364516884) (lf 16174948497) (lf 16174948497)) (node (lf 68727732084845) (lf 909824988646293554) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 28589181566997) (lf 9371909876321398472788) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416639129) (lf 107761267228740) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 9224470996535902896148) (lf 8120901717) (lf 8120901717)) (lf 3473729)) (node (node (lf 121506572181645) (lf 17248698450) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 801717706465624076) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 134150485868648) (lf 8523603999) (lf 8523603999)) (lf 9298122862643030704144)) (node (node (lf 837765199746654346) (lf 1157554858015686698) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113263389532298) (lf 137449960325156) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129722695761) (lf 7748398213060121411620) (lf 62129722695761) (lf 62129722695761)) (lf 9371909845535072895004))) (node (node (node (lf 13624254603) (lf 9372080995515052818484) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 945837294735736852) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995625029) (lf 6567779561946705330196) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827243729007) (lf 945863681269973060) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117110136283269) (lf 9372081028500401651824) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558541550600218) (lf 129751499849836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978131) (lf 882795696984981540) (lf 67626206978131) (lf 67626206978131)) (lf 3424599)) (node (node (lf 999903581619609750) (lf 81372518465556) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1515681) (lf 9932324884) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 801734195516096538) (lf 1827033) (lf 1827033)) (lf 7822347312344609701912)) (node (node (lf 97318390292645) (lf 141300398473284) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 11946278962) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905641074869) (lf 8707809048879858073636) (lf 136905641074869) (lf 136905641074869)) (lf 8043600163634562908200))) (node (node (node (lf 95118293082253) (lf 9298086856935755857978) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702591025317) (lf 97865662087194) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 9224137730163476873236) (lf 134704470319253) (lf 134704470319253)) (node (lf 3449251) (lf 1062964968163213394) (lf 3449251) (lf 3449251))) (node (node (lf 819742003801809042) (lf 9395511308) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 9396207628) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 1125993375398314026) (lf 138003676356811) (lf 138003676356811)) (lf 3449251)) (node (node (lf 99517145063557) (lf 141300398063642) (lf 99517145063557) (lf 99517145063557)) (node (lf 116561655931012) (lf 11946606642) (lf 116561655931012) (lf 116561655931012)) (node (lf 65978214719560) (lf 1098976173398310938) (lf 65978214719560) (lf 65978214719560)) (lf 9297915703657241051164)) (node (node (lf 8707709976289488486540) (lf 141303082745960) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 134153975529546) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2039929) (lf 9002893906963499352106) (lf 2039929) (lf 2039929)) (lf 8855220876281263800364))) (node (node (node (lf 936836693155217544) (lf 9372081006510169096264) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7986470967) (lf 945849389363642410) (lf 7986470967) (lf 7986470967)) (node (lf 1540282755513507922) (lf 9002920916466635718676) (lf 1540282755513507922) (lf 1540282755513507922)) (lf 3375389)) (node (node (lf 7969822190145161576596) (lf 1157554856002420748) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 82472768290828) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 107762206818372) (lf 14832853205) (lf 14832853205)) (lf 6198808649475800924176)) (node (node (lf 101716168319113) (lf 882795695575695396) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 851994) (lf 13490495625) (lf 13490495625)) (node (lf 138554573168812) (lf 1098993765584617498) (lf 138554573168812) (lf 138554573168812)) (lf 9371765730346996776988)) (node (node (lf 3288703017) (lf 76974940962828) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 15838658668) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 93466408058922) (lf 69827377979451) (lf 69827377979451)) (lf 7896161321232462676012))))) (node (node (node (node (node (lf 1204357) (lf 9372026947921477763116) (lf 1204357) (lf 1204357)) (node (lf 7583703057) (lf 76974941601804) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 16375529588) (lf 5436416017) (lf 5436416017)) (node (lf 68177976049722) (lf 1125993373519167530) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 12013707411) (lf 9372062994310682837068) (lf 12013707411) (lf 12013707411)) (node (lf 101167352135830) (lf 1125993374458789930) (lf 101167352135830) (lf 101167352135830)) (node (lf 14967038163) (lf 945837293527777300) (lf 14967038163) (lf 14967038163)) (lf 3408159)) (node (node (lf 50031738724379) (lf 2105494) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 1098955282677186572) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 111060741636170) (lf 16980353237) (lf 16980353237)) (lf 9371702673355143708688)) (node (node (lf 101166882300040) (lf 90170758905892) (lf 101166882300040) (lf 101166882300040)) (node (lf 972891882211803272) (lf 16778215450) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69826572574767) (lf 134148204068890) (lf 69826572574767) (lf 69826572574767)) (lf 8855337961075482624028))) (node (node (node (lf 110512261111941) (lf 9298239972726016966702) (lf 110512261111941) (lf 110512261111941)) (node (lf 3892756531) (lf 15838806124) (lf 3892756531) (lf 3892756531)) (node (lf 6040502355) (lf 738671705165348884) (lf 6040502355) (lf 6040502355)) (node (lf 114852675792889672121417788) (lf 8707809056576439468082) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516071190675) (lf 9298239994716249522262) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 1062960571861532746) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 107762206408730) (lf 14564384969) (lf 14564384969)) (lf 3408201)) (node (node (lf 8117414157133615890572) (lf 2105462) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1056817) (lf 7748542315054057996300) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 137449020801142) (lf 14967038159) (lf 14967038159)) (lf 7822122132363240767512)) (node (node (lf 1417261) (lf 909824992068845618) (lf 1417261) (lf 1417261)) (node (lf 59928820162635) (lf 11409358890) (lf 59928820162635) (lf 59928820162635)) (node (lf 140753663295664) (lf 801730901007810596) (lf 140753663295664) (lf 140753663295664)) (lf 9372080982320913285148))) (node (node (node (lf 42333143965709) (lf 9371864823832450269238) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593222676) (lf 1125981279830884372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 9002749779680795328532) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754602934462) (lf 9003074065242245660740) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 7822230220957683957892) (lf 141296640524300) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 138001528610995) (lf 9395453964) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626341195803) (lf 1098968479099158564) (lf 67626341195803) (lf 67626341195803)) (lf 3473761)) (node (node (lf 1319071) (lf 141303083090028) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 111060607123476) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 1062942977795899418) (lf 2105565) (lf 2105565)) (lf 9298113859841822457880)) (node (node (lf 130303739125901) (lf 111058593857569) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 115461874925636) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355885252788) (lf 7231925411090868355114) (lf 136355885252788) (lf 136355885252788)) (lf 7896161319033439420456))) (node (node (node (lf 6346382602072256233604) (lf 9372080998813587701818) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936804533563976614036) (lf 9127706650) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 8707664924895688933396) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408145) (lf 115456640663634) (lf 3408145) (lf 3408145))) (node (node (lf 1253401) (lf 76968028749836) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 6567707499954620760076) (lf 12685107373) (lf 12685107373)) (node (lf 1126020867820241098) (lf 1062947378661523506) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3416479)) (node (node (lf 98967322140804) (lf 141301337702426) (lf 98967322140804) (lf 98967322140804)) (node (lf 1761487) (lf 15838920812) (lf 1761487) (lf 1761487)) (node (lf 68727060930637) (lf 107759522054170) (lf 68727060930637) (lf 68727060930637)) (lf 7822203199355556839452)) (node (node (lf 4228243499) (lf 1157559260491448428) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 14093762642) (lf 1695823) (lf 1695823)) (node (lf 66528306077785) (lf 8707773023381373927466) (lf 66528306077785) (lf 66528306077785)) (lf 9297969755648862617644)))) (node (node (node (node (lf 10000343173) (lf 9371783754641110941742) (lf 10000343173) (lf 10000343173)) (node (lf 16174686383) (lf 76974941716492) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 738672812193251348) (lf 16174948559) (lf 16174948559)) (node (lf 140204578660539) (lf 8707746006181656166450) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14161436819) (lf 9298140911126400680014) (lf 14161436819) (lf 14161436819)) (node (lf 8120639543) (lf 1062947377721999410) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176150) (lf 81371780153364) (lf 999917878962176150) (lf 999917878962176150)) (lf 3391789)) (node (node (lf 49481915793435) (lf 11007172644) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819325087) (lf 738667312084975628) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 115458788098130) (lf 16980353181) (lf 16980353181)) (lf 9371765723749927010320)) (node (node (lf 3087368235) (lf 1125990077601628196) (lf 3087368235) (lf 3087368235)) (node (lf 6040420427) (lf 111061680865316) (lf 6040420427) (lf 6040420427)) (node (lf 69276749652014) (lf 1126029657402867738) (lf 69276749652014) (lf 69276749652014)) (lf 8855364982673246896156))) (node (node (node (lf 110512261243017) (lf 9372080992216517935150) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266796671155) (lf 16778330234) (lf 102266796671155) (lf 102266796671155)) (node (lf 119861130461395) (lf 945837291111399444) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664527069) (lf 1062947375977168946) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 117110136283283) (lf 9298239996915272777818) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064487979) (lf 1062964969908043858) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 129752439291930) (lf 16711885013) (lf 16711885013)) (lf 3539273)) (node (node (lf 10551960982613844549658) (lf 1157518572655034388) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564849) (lf 945832895481266188) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 945846087204503578) (lf 14966972575) (lf 14966972575)) (lf 7600959361861928157208)) (node (node (lf 24741897609229) (lf 141299190448178) (lf 24741897609229) (lf 24741897609229)) (node (lf 59929625469003) (lf 11409473578) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528305913909) (lf 9224254832549881741348) (lf 66528305913909) (lf 66528305913909)) (lf 8855337962174994251806))) (node (node (node (lf 41784394874893) (lf 9150566945342316298294) (lf 41784394874893) (lf 41784394874893)) (node (lf 103915996995749) (lf 111060741849162) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771155) (lf 7231889370199221420052) (lf 134704738771155) (lf 134704738771155)) (node (lf 1056889) (lf 945866979804856394) (lf 1056889) (lf 1056889))) (node (node (lf 118207768879251) (lf 141297177395220) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029098) (lf 107761535320076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072629275) (lf 882798995519864874) (lf 67626072629275) (lf 67626072629275)) (lf 3408241)) (node (node (lf 1351717) (lf 17248206966) (lf 1351717) (lf 1351717)) (node (lf 5637734469) (lf 9933013012) (lf 5637734469) (lf 5637734469)) (node (lf 2105553) (lf 1125993373518610458) (lf 2105553) (lf 2105553)) (lf 9372026936926361485336)) (node (node (lf 103915460010125) (lf 1157562556744679498) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 134153572876356) (lf 130305886871693) (lf 130305886871693)) (node (lf 69827109511223) (lf 9002812842170206535722) (lf 69827109511223) (lf 69827109511223)) (lf 9150566937645734903848))) (node (node (node (lf 7527046286980775231620) (lf 8855392028460266979400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 882795696045457444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 9224173758960495902740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522833)) (node (node (lf 84122774184073) (lf 1157515273583230988) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 9002677717688710758412) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 1125997773444825138) (lf 8389369947) (lf 8389369947)) (lf 3539325)) (node (node (lf 450601) (lf 141303619682330) (lf 450601) (lf 450601)) (node (lf 57730333745221) (lf 16778444922) (lf 57730333745221) (lf 57730333745221)) (node (lf 68177238007884) (lf 111057654333466) (lf 68177238007884) (lf 68177238007884)) (lf 7379508363183486566428)) (node (node (lf 11812593834) (lf 141304022384750) (lf 11812593834) (lf 11812593834)) (node (lf 14027448523) (lf 15838576744) (lf 14027448523) (lf 14027448523)) (node (lf 113643749955258445145505848) (lf 9224281857446180896810) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9297996777246626889772)))) (node (node (node (node (lf 11074117765) (lf 8043708253324154880046) (lf 11074117765) (lf 11074117765)) (node (lf 11879653521) (lf 1114138) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 909809598033641492) (lf 14027432081) (lf 14027432081)) (node (lf 138555311210682) (lf 7748542335944778924082) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 46731190542357) (lf 9372081009808703979598) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 909834885995774020) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 81371780202516) (lf 8120901719) (lf 8120901719)) (lf 3391803)) (node (node (lf 85837127663781805736280084) (lf 17248436274) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 7231925394598193938444) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 115458788212818) (lf 6376054815) (lf 6376054815)) (lf 8855337954478412857360)) (node (node (lf 96218878664843) (lf 1157532867782803498) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410282221707) (lf 11006754852) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 6567806592340562624548) (lf 1974385) (lf 1974385)) (lf 9150539909450900865052))) (node (node (node (lf 900812294652502148) (lf 9150566944242804670516) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1482805) (lf 801722106659618836) (lf 1482805) (lf 1482805)) (node (lf 119861130453138) (lf 1098959680723697684) (lf 119861130453138) (lf 119861130453138)) (node (lf 9445872513899808129212) (lf 9002920942854914785348) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117108257235077) (lf 9372081016405773746266) (lf 117108257235077) (lf 117108257235077)) (node (lf 67623924949019) (lf 1126015364691345490) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 137449020801050) (lf 16711884953) (lf 16711884953)) (lf 3391829)) (node (node (lf 122056529404054) (lf 141297177182228) (lf 122056529404054) (lf 122056529404054)) (node (lf 1548465) (lf 76973733691404) (lf 1548465) (lf 1548465)) (node (lf 729169) (lf 1098968476816801818) (lf 729169) (lf 729169)) (lf 9298059816646293913624)) (node (node (lf 59926672416781) (lf 1157554859760517188) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132458639373) (lf 115460666966066) (lf 51132458639373) (lf 51132458639373)) (node (lf 65978550091828) (lf 909817292601770020) (lf 65978550091828) (lf 65978550091828)) (lf 7379481348182792060968))) (node (node (node (lf 95118293049483) (lf 9372080996614564446262) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 10067443822) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785941) (lf 8707628896098669903892) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105593) (lf 1062964968028962898) (lf 2105593) (lf 2105593))) (node (node (lf 100615985488019) (lf 17248092270) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126004372998078634) (lf 129751768203276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138003542139083) (lf 1062942980615012394) (lf 138003542139083) (lf 138003542139083)) (lf 3506545)) (node (node (lf 3489988645) (lf 97859890585626) (lf 3489988645) (lf 3489988645)) (node (lf 117111747289221) (lf 1228826) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 97863514603546) (lf 66528037642281) (lf 66528037642281)) (lf 7600815248872875294748)) (node (node (lf 6936768500368374268044) (lf 1157559258746617938) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 13556842570) (lf 121509793800333) (lf 121509793800333)) (node (lf 69277286588470) (lf 882798992432857130) (lf 69277286588470) (lf 69277286588470)) (lf 9372062974519473537064))) (node (node (node (lf 1225023082331373585) (lf 9298239987019668127816) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 7986421815) (lf 90169081184292) (lf 7986421815) (lf 7986421815)) (node (lf 1761367) (lf 882786898207604756) (lf 1761367) (lf 1761367)) (lf 3473689)) (node (node (lf 101715094446217) (lf 1157532865769537548) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 882787999732498444) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1062957274266173508) (lf 8389369933) (lf 8389369933)) (lf 7600743184681767469072)) (node (node (lf 7046766629) (lf 141304022384666) (lf 7046766629) (lf 7046766629)) (node (lf 12101532535098593321028) (lf 13153894426) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 139104396091597) (lf 115455700910106) (lf 139104396091597) (lf 139104396091597)) (lf 9371756723147742019612)) (node (node (lf 1450033) (lf 9396355084) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 16778215528) (lf 5436465229) (lf 5436465229)) (node (lf 140754200232120) (lf 9002956957358282653738) (lf 140754200232120) (lf 140754200232120)) (lf 9371864818334892130348)))) (node (node (node (node (lf 13221798021) (lf 9150539919346505515054) (lf 13221798021) (lf 13221798021)) (node (lf 32439284441139) (lf 13154451524) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 82473305096212) (lf 1728595) (lf 1728595)) (node (lf 68727329366077) (lf 9002920932959310135346) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46181367611413) (lf 9298239993616737894484) (lf 46181367611413) (lf 46181367611413)) (node (lf 16711622839) (lf 1098986070345678916) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 1125981278891327508) (lf 5973385241) (lf 5973385241)) (lf 3506497)) (node (node (lf 846764701413179532) (lf 2105448) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516153) (lf 8707664920497642422284) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 10067296360) (lf 14967070935) (lf 14967070935)) (lf 9298239956233342550032)) (node (node (lf 102266259734699) (lf 141298653577258) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860459298954) (lf 97867943788586) (lf 119860459298954) (lf 119860459298954)) (node (lf 111225898279995991730552880) (lf 765702103988781092) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9371927859933582409756))) (node (node (node (lf 13624500363) (lf 7379535399074901999670) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 81372988112916) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 7453223277486374420500) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975227967) (lf 9002956971651933814852) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6641530511650192507012) (lf 9372081032898448162936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178115550791936065562) (lf 137448081277038) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 909817294749253668) (lf 51133398278171) (lf 51133398278171)) (lf 3391835)) (node (node (lf 270367) (lf 141297177247764) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 90169885884436) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 882798990016725018) (lf 1827025) (lf 1827025)) (lf 8855364980474223640600)) (node (node (lf 130304007577771) (lf 1157540566511796298) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 134152364916786) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664330421) (lf 945846089083928612) (lf 139104664330421) (lf 139104664330421)) (lf 9371765736944066543656))) (node (node (node (lf 112710479126669) (lf 8855419042361449857082) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915996881045) (lf 107761266884634) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 7231925398996240449556) (lf 134704738771141) (lf 134704738771141)) (node (lf 3482023) (lf 9003074072938827055186) (lf 3482023) (lf 3482023))) (node (node (lf 963857191877664914) (lf 9396297740) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 137448349712396) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 882803393566375986) (lf 138003407855819) (lf 138003407855819)) (lf 3473785)) (node (node (lf 99517413499013) (lf 111055640731674) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366468) (lf 13154566212) (lf 116561924366468) (lf 116561924366468)) (node (lf 65978214719528) (lf 97864454127642) (lf 65978214719528) (lf 65978214719528)) (lf 9371702679952213475356)) (node (node (lf 8707709974640019669132) (lf 141303619682408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 13556957258) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528440393833) (lf 882798993372381226) (lf 66528440393833) (lf 66528440393833)) (lf 9297942734051098345516))) (node (node (node (lf 936845490254913676) (lf 9298086866831360507980) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 101717107957911) (lf 93467616018474) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540295950055702615) (lf 909808496508747796) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 3391773)) (node (node (lf 7969822190145161576584) (lf 141296640311308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 765688905285713932) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 1126007669049475140) (lf 14832853197) (lf 14832853197)) (lf 7379400270195359711248)) (node (node (lf 828759099802157192) (lf 1157532867380150308) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399305) (lf 15838576666) (lf 14027399305) (lf 14027399305)) (node (lf 131957301805228) (lf 115456640434202) (lf 131957301805228) (lf 131957301805228)) (lf 9371783744745506291740)) (node (node (lf 3288702993) (lf 801717708613107724) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 137454792163436) (lf 5436448841) (lf 5436448841)) (node (lf 68727731871803) (lf 1125993373519118378) (lf 68727731871803) (lf 68727731871803)) (lf 9371900847131911159852))))) (node (node (node (node (node (lf 1204363) (lf 9372062976718496792620) (lf 1204363) (lf 1204363)) (node (lf 11879702701) (lf 1062926487001071628) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 137455329034356) (lf 7583965201) (lf 7583965201)) (node (lf 69277487677498) (lf 9224471008630530801706) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 14161191059) (lf 9372081008709192351820) (lf 14161191059) (lf 14161191059)) (node (lf 104465954168982) (lf 882803392626851890) (lf 104465954168982) (lf 104465954168982)) (node (lf 122609976631447) (lf 9224317874148572020756) (lf 122609976631447) (lf 122609976631447)) (lf 3424553)) (node (node (lf 50031738740763) (lf 270362) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 76973733003276) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1098989369820086346) (lf 14832803997) (lf 14832803997)) (lf 9371720687753653223440)) (node (node (lf 828759099802157192) (lf 141298250924068) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1663051) (lf 93469494558756) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 7919697946) (lf 62129856700463) (lf 62129856700463)) (lf 9298059818845317169180))) (node (node (node (lf 92919001391241) (lf 9372026949020989390894) (lf 92919001391241) (lf 92919001391241)) (node (lf 102816619602099) (lf 1114222) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953392339) (lf 765693303332225044) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792886373586534460) (lf 945853785665323058) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 117108257235091) (lf 9372026971011221946454) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622825) (lf 111059802112074) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 111060741341210) (lf 16711885015) (lf 16711885015)) (lf 3424585)) (node (node (lf 1302559) (lf 16778215457) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 9224281840953506480140) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 765702099425329178) (lf 17114587351) (lf 17114587351)) (lf 7895909108658213191704)) (node (node (lf 26941055131685) (lf 1157536166854606898) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688581) (lf 129753781469226) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007157) (lf 7748515306650433257508) (lf 2007157) (lf 2007157)) (lf 9371720695450234617886))) (node (node (node (lf 42334217707533) (lf 9371900852629469298742) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740197) (lf 10067443738) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 738671710668357652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105473) (lf 1098986069003452484) (lf 2105473) (lf 2105473))) (node (node (lf 7822230220957885309060) (lf 1114145) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 138001528610987) (lf 90169349013516) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694859) (lf 90170020773924) (lf 67626072694859) (lf 67626072694859)) (lf 3490145)) (node (node (lf 1319069) (lf 17248206958) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 115458653700116) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 93465870680090) (lf 1810593) (lf 1810593)) (lf 8855401009271242670104)) (node (node (lf 97318390243469) (lf 111059332415562) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 13154189380) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554908508340) (lf 7453286339975785627690) (lf 138554908508340) (lf 138554908508340)) (lf 9150548923247225389096))) (node (node (node (lf 7526974222789667537028) (lf 9371864833728054919240) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759972) (lf 134149546344474) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 801722104914788372) (lf 134704470204565) (lf 134704470204565)) (node (lf 3440913) (lf 1098993765719113810) (lf 3440913) (lf 3440913))) (node (node (lf 10330573028833030774804) (lf 76974471200780) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107357) (lf 7453151215494289850380) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868874) (lf 97866602102834) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3441021)) (node (node (lf 98967590576260) (lf 17247830042) (lf 98967590576260) (lf 98967590576260)) (node (lf 14362984648) (lf 1228910) (lf 14362984648) (lf 14362984648)) (node (lf 68727060930605) (lf 107760058925082) (lf 68727060930605) (lf 68727060930605)) (lf 7895990175650529263644)) (node (node (lf 7449468971) (lf 141303082827884) (lf 7449468971) (lf 7449468971)) (node (lf 61028331806795) (lf 134154512400466) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306077753) (lf 909820590599782442) (lf 66528306077753) (lf 66528306077753)) (lf 9371765739143089799212)))) (node (node (node (node (lf 11074084997) (lf 7822320302841473335342) (lf 11074084997) (lf 11074084997)) (node (lf 11879686313) (lf 1125976881784373260) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 765694409957523476) (lf 14027448465) (lf 14027448465)) (node (lf 139654890217690) (lf 882803390882021426) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 945853788350218387) (lf 9371927887421373104206) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120639541) (lf 1098976174741028914) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 1125981278891212820) (lf 1777753) (lf 1777753)) (lf 3391797)) (node (node (lf 49481915809819) (lf 17248321572) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325179) (lf 7748398199865981878284) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1062964970847567954) (lf 6376087639) (lf 6376087639)) (lf 7600959357463881646096)) (node (node (lf 3892674603) (lf 1157562554194542628) (lf 3892674603) (lf 3892674603)) (node (lf 6040436811) (lf 115459727441956) (lf 6040436811) (lf 6040436811)) (node (lf 61580100878382) (lf 134148204118042) (lf 61580100878382) (lf 61580100878382)) (lf 9371873816738053865500))) (node (node (node (lf 756688309946753156) (lf 9371765743541136310324) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 100067639189650) (lf 82473305309204) (lf 100067639189650) (lf 100067639189650)) (node (lf 981902380739747986) (lf 81370839990292) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664527037) (lf 9224434984231558283314) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99516339658901) (lf 9372026973210245202010) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638576050203) (lf 115457848623186) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 10067230746) (lf 14564368537) (lf 14564368537)) (lf 3391821)) (node (node (lf 1288081174635479071) (lf 1157536164841340948) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1564833) (lf 9224317869750525509644) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 90166933094426) (lf 17114587295) (lf 17114587295)) (lf 7822320290746845429784)) (node (node (lf 59926403964965) (lf 141299190513714) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 137450362978346) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 7748542328248197529636) (lf 68727329169461) (lf 68727329169461)) (lf 9371927861033094037534))) (node (node (node (lf 86321394720907) (lf 9371927874227233570870) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915996995733) (lf 115458788360274) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530389) (lf 7453250299084138692628) (lf 119311307530389) (lf 119311307530389)) (node (lf 1056881) (lf 9002956974950468698186) (lf 1056881) (lf 1056881))) (node (node (lf 100615985504407) (lf 111059802267722) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261234) (lf 111060070252556) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 104576584825608357357895706) (lf 909820593284137002) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3441009)) (node (node (lf 29140078370853) (lf 141304022614138) (lf 29140078370853) (lf 29140078370853)) (node (lf 5637767237) (lf 134150351650836) (lf 5637767237) (lf 5637767237)) (node (lf 1712289) (lf 882803388063301658) (lf 1712289) (lf 1712289)) (lf 9372080980121890029592)) (node (node (lf 130304812884133) (lf 141301337882706) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 13154304068) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528440148023) (lf 9224173771055123808298) (lf 66528440148023) (lf 66528440148023)) (lf 9298140890235679752232))) (node (node (node (lf 7527046286980976582788) (lf 9298113886230101524552) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424645268) (lf 909817293809729572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 7453367392674450538516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375385)) (node (node (lf 101715094462613) (lf 1157518572118163468) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 82472767537164) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 909834886935298116) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 450607) (lf 7919116314) (lf 450607) (lf 450607)) (node (lf 12101532535098593321028) (lf 11006148634) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68177238007852) (lf 111058056986650) (lf 68177238007852) (lf 68177238007852)) (lf 7527082315773431414812)) (node (node (lf 104465417232554) (lf 141303619698804) (lf 104465417232554) (lf 104465417232554)) (node (lf 14966972619) (lf 901224) (lf 14966972619) (lf 14966972619)) (node (lf 113643749955257345633878072) (lf 945849387216158762) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9371783753541599313964)))) (node (node (node (node (lf 13221601413) (lf 9298086850338686091310) (lf 13221601413) (lf 13221601413)) (node (lf 16174686377) (lf 11006967844) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 945838395052670996) (lf 16174948553) (lf 16174948553)) (node (lf 139654822838458) (lf 909824988243640370) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 46732801155093) (lf 8855401042256591503444) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 945863683014803524) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1125981278891261972) (lf 5973401625) (lf 5973401625)) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 13154394180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 7453286323483111211020) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 1126015365630869586) (lf 8523604047) (lf 8523604047)) (lf 9371864802941729341456)) (node (node (lf 102815948431499) (lf 1157540564364312618) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410416439435) (lf 134151425392676) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 7231889378995314442276) (lf 62129856946281) (lf 62129856946281)) (lf 8855401011470265925660))) (node (node (node (lf 900812294652559497) (lf 9371927873127721943092) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 29140480991253) (lf 882786899952435220) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 81371779514388) (lf 1744981) (lf 1744981)) (node (lf 9445872510601273245884) (lf 9224281871739832057924) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 117110136316053) (lf 9298276037806919712880) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924883483) (lf 129751499767912) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 765702106673135652) (lf 1794139) (lf 1794139)) (lf 3424597)) (node (node (lf 999903581619609750) (lf 1157559254585868308) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105533) (lf 9224470992137856385036) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 90167872618522) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9150503878454858579992)) (node (node (lf 59926403915789) (lf 141300398407748) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 11946229810) (lf 59928551661581) (lf 59928551661581)) (node (lf 68177573347380) (lf 9224281854147646013476) (lf 68177573347380) (lf 68177573347380)) (lf 7527055300772736909352))) (node (node (node (lf 112710479093899) (lf 9371864826031473524794) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 137449020915834) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 9002776801278559600660) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105585) (lf 1098993765584797778) (lf 2105585) (lf 2105585))) (node (node (lf 118208171532435) (lf 141303619846260) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 9396142092) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 1098971777634041898) (lf 122610245066955) (lf 122610245066955)) (lf 3408249)) (node (node (lf 3490021413) (lf 97865192325146) (lf 3490021413) (lf 3490021413)) (node (lf 116561924391109) (lf 11007082532) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129453998121) (lf 1062947375842476058) (lf 62129453998121) (lf 62129453998121)) (lf 7822176177757792567324)) (node (node (lf 8707709976289488486564) (lf 141301337997394) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 129755928952906) (lf 130305886822541) (lf 130305886822541)) (node (lf 65978684325942) (lf 8707746001783609655338) (lf 65978684325942) (lf 65978684325942)) (lf 9372080988917983051816))) (node (node (node (lf 10035389090458612408332) (lf 9372026963314640552008) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4228309043) (lf 882798994580340778) (lf 4228309043) (lf 4228309043)) (node (lf 65426915254355) (lf 7748542319452104507412) (lf 65426915254355) (lf 65426915254355)) (lf 3490073)) (node (node (lf 119307280490633) (lf 1157536164304470028) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 909809597496770572) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 107762206752836) (lf 6241755165) (lf 6241755165)) (lf 7895891089861657165840)) (node (node (lf 10920940896786848227364) (lf 1157518573728776228) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027399365) (lf 13556596762) (lf 14027399365) (lf 14027399365)) (node (lf 139104127393965) (lf 1062964968028782618) (lf 139104127393965) (lf 139104127393965)) (lf 7527091322972686172188)) (node (node (lf 3288719377) (lf 666609719791747084) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 15838593132) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 945849388155682858) (lf 2056315) (lf 2056315)) (lf 8855364991469339918380)))) (node (node (node (node (lf 7231862348606289805445) (lf 9371900848231422787630) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31889461510195) (lf 13557104714) (lf 31889461510195) (lf 31889461510195)) (node (lf 50033618231379) (lf 1098960782383546388) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672658419804) (lf 909824989183164466) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46182978224149) (lf 9372026969911710318676) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416622761) (lf 107761267294276) (lf 12416622761) (lf 12416622761)) (node (lf 8120901705) (lf 90170020102170) (lf 8120901705) (lf 8120901705)) (lf 3522881)) (node (node (lf 990879889489035404) (lf 17248911468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516145) (lf 7748515293456293724172) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 10067296366) (lf 14967070927) (lf 14967070927)) (lf 9372026932528314974224)) (node (node (lf 95669055742090) (lf 1157559256062263338) (lf 95669055742090) (lf 95669055742090)) (node (lf 119860593516682) (lf 107763548586026) (lf 119860593516682) (lf 119860593516682)) (node (lf 111225898279994892218925104) (lf 765702104525652004) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9298239962830412316700))) (node (node (node (lf 111062084059275) (lf 7527109351664846848054) (lf 111062084059275) (lf 111062084059275)) (node (lf 64325524299797) (lf 1062930885047582740) (lf 64325524299797) (lf 64325524299797)) (node (lf 46734814781461) (lf 7748371182666264117268) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754603163870) (lf 945863681806843972) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 7822122132367603810436) (lf 17247830049) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916399648939) (lf 1126034056389017716) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909905995) (lf 945846091768283172) (lf 52232909905995) (lf 52232909905995)) (lf 3375457)) (node (node (lf 270365) (lf 141298251251748) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 93468420816916) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 909820588183601178) (lf 2105567) (lf 2105567)) (lf 7896161310237346398232)) (node (node (lf 103915460059301) (lf 1157554860163170378) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 11946344498) (lf 130306155323595) (lf 130306155323595)) (node (lf 138555110105300) (lf 945846089620799524) (lf 138555110105300) (lf 138555110105300)) (lf 9371783751342576058408))) (node (node (node (lf 112711552868493) (lf 9371927876426256826426) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460773) (lf 115457848393754) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307415701) (lf 7453286327881157722132) (lf 119311307415701) (lf 119311307415701)) (node (lf 3514795) (lf 1062964968700084306) (lf 3514795) (lf 3514795))) (node (node (lf 963870386017198226) (lf 17248124940) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 675621317361434636) (lf 8389107757) (lf 8389107757)) (node (lf 999920078253867210) (lf 909824991330648114) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506553)) (node (node (lf 810742502202318980) (lf 111059332055066) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14430101705) (lf 13557219402) (lf 14430101705) (lf 14430101705)) (node (lf 61579698176040) (lf 1125997771565187098) (lf 61579698176040) (lf 61579698176040)) (lf 7895981168451274506268)) (node (node (lf 8707709976289488437388) (lf 17247944808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 137452510462026) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528440393785) (lf 9224254835848416624682) (lf 66528440393785) (lf 66528440393785)) (lf 9371729710346070769708))) (node (node (node (lf 936845490254913672) (lf 9371900864724097204300) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 105015642841239) (lf 1062942979675488298) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384979) (lf 945837292588253204) (lf 14564384979) (lf 14564384979)) (lf 3440925)) (node (node (lf 7969822190145161560200) (lf 1157559254048997388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309039) (lf 945832893064888332) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 945866982489210954) (lf 16980353243) (lf 16980353243)) (lf 7822122127965194256400)) (node (node (lf 101166882300068) (lf 1157536165915082788) (lf 101166882300068) (lf 101166882300068)) (node (lf 14564270217) (lf 901146) (lf 14564270217) (lf 14564270217)) (node (lf 138554371571884) (lf 1126015363751493658) (lf 138554371571884) (lf 138554371571884)) (lf 7600959364060951412764)) (node (node (lf 7583703085) (lf 882782501905924108) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 16375513198) (lf 7583965261) (lf 7583965261)) (node (lf 69827243499579) (lf 9003074050948594499626) (lf 69827243499579) (lf 69827243499579)) (lf 9298122878036193493036))))) (node (node (node (node (node (lf 9799024772) (lf 9372080991117006307372) (lf 9799024772) (lf 9799024772)) (node (lf 11879702697) (lf 76974941650956) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 16778215542) (lf 14027448525) (lf 14027448525)) (node (lf 140204713140443) (lf 7453367409167124955186) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12013723795) (lf 8855392031758801862734) (lf 12013723795) (lf 12013723795)) (node (lf 104465887019158) (lf 909824990391124018) (lf 104465887019158) (lf 104465887019158)) (node (lf 14430134423) (lf 81371243282452) (lf 14430134423) (lf 14430134423)) (lf 3457321)) (node (node (lf 31887850700827) (lf 1056794) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819325111) (lf 1125976880844062732) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 111060741701706) (lf 16980353229) (lf 16980353229)) (lf 7379481334988652527632)) (node (node (lf 1400875) (lf 1157559255659610148) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 97867541135396) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438094895) (lf 129749754937370) (lf 69826438094895) (lf 69826438094895)) (lf 8855355975473992138780))) (node (node (node (lf 110511187435657) (lf 9298276001523035996206) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816485367955) (lf 16375677044) (lf 102816485367955) (lf 102816485367955)) (node (lf 118211795902611) (lf 801722100888059924) (lf 118211795902611) (lf 118211795902611)) (node (lf 139105067245805) (lf 9002956961756329164850) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339626131) (lf 9372081014206750490710) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622809) (lf 1098989368880562250) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 115458787917850) (lf 14564384921) (lf 14564384921)) (lf 3457353)) (node (node (lf 1288063580436160538) (lf 17249026170) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 1564861) (lf 8707809035685718540300) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 801730896981164058) (lf 14967038111) (lf 14967038111)) (lf 7895981166252251250712)) (node (node (lf 26941055131661) (lf 141299190399026) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710789) (lf 11409408042) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727597867093) (lf 882795693897973796) (lf 68727597867093) (lf 68727597867093)) (lf 9371783745845017919518))) (node (node (node (lf 42334217805837) (lf 9371909859828724056118) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740181) (lf 93468555804714) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 9224110708565712601108) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1056895) (lf 1098986069137719364) (lf 1056895) (lf 1056895))) (node (node (lf 87421443301523) (lf 1319048) (lf 87421443301523) (lf 87421443301523)) (node (lf 138001260109995) (lf 93467883945996) (lf 138001260109995) (lf 138001260109995)) (node (lf 50033349713947) (lf 1125990076863430692) (lf 50033349713947) (lf 50033349713947)) (lf 3514795)) (node (node (lf 1319065) (lf 141303619960948) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 9932963860) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 1098971775351734298) (lf 1777873) (lf 1777873)) (lf 9298122867041077215256)) (node (node (lf 130304007577765) (lf 141300801126474) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 129755526299716) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135043461982617780) (lf 7748434245155675324458) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9298122875837170237480))) (node (node (node (lf 7527046280383705464964) (lf 7822347338732888768584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 9127772186) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 9002812830075578630164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3457297) (lf 9224471030620763357266) (lf 3457297) (lf 3457297))) (node (node (lf 1261056277933719577) (lf 141296639623180) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091067) (lf 7748299120674179547148) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 1098976175680553010) (lf 6241869909) (lf 6241869909)) (lf 3473789)) (node (node (lf 3691372585) (lf 141303082745882) (lf 3691372585) (lf 3691372585)) (node (lf 1646665) (lf 16375791732) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 1126007667169984538) (lf 62129722466349) (lf 62129722466349)) (lf 9371729701549977747484)) (node (node (lf 61027123585067) (lf 141303619682414) (lf 61027123585067) (lf 61027123585067)) (node (lf 61029271330891) (lf 14093828178) (lf 61029271330891) (lf 61029271330891)) (node (lf 113643749955258445950943320) (lf 9002920928561263624234) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 7600896322462261133356)))) (node (node (node (node (lf 13221568645) (lf 8855337970971087274030) (lf 13221568645) (lf 13221568645)) (node (lf 11879686289) (lf 9933226004) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 801723206976552980) (lf 14027432137) (lf 14027432137)) (node (lf 139654890217658) (lf 9002893911361545863218) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1220629) (lf 9298239990318203011150) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 97865662644274) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 9003074038853966594068) (lf 5973401685) (lf 5973401685)) (lf 3424565)) (node (node (lf 1286173) (lf 11408850977) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9002776796880513089548) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 115458788147282) (lf 6376087583) (lf 6376087583)) (lf 7822320286348798918672)) (node (node (lf 3892690987) (lf 1157522972178006058) (lf 3892690987) (lf 3892690987)) (node (lf 120410416455883) (lf 11006705700) (lf 120410416455883) (lf 120410416455883)) (node (lf 567515133149560878) (lf 137447141654554) (lf 567515133149560878) (lf 567515133149560878)) (lf 7896161312436369653788))) (node (node (node (lf 900803498022609028) (lf 9371864822732938641460) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102266662445202) (lf 81372987473940) (lf 102266662445202) (lf 102266662445202)) (node (lf 117661972979858) (lf 1062930883167862804) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445872513900345131196) (lf 1098976173398802482) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117108525703317) (lf 9298276025712291807322) (lf 117108525703317) (lf 117108525703317)) (node (lf 32439015923739) (lf 1098993766927073362) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 134150485868570) (lf 16711885001) (lf 16711885001)) (lf 3457357)) (node (node (lf 122608365592727) (lf 141297177133076) (lf 122608365592727) (lf 122608365592727)) (node (lf 2105535) (lf 76973733642252) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 1062939679260966938) (lf 778329) (lf 778329)) (lf 7896107267041817853976)) (node (node (lf 59927477723179) (lf 1157562555134066738) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162629) (lf 107764085456946) (lf 59928820162629) (lf 59928820162629)) (node (lf 68177774944340) (lf 8707773020082839044132) (lf 68177774944340) (lf 68177774944340)) (lf 9372026940224896368670))) (node (node (node (lf 95117487743115) (lf 9372026953419035902006) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702859460787) (lf 10067443816) (lf 134702859460787) (lf 134702859460787)) (node (lf 121510330785989) (lf 7748398204264028389396) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105599) (lf 945866980341727306) (lf 2105599) (lf 2105599))) (node (node (lf 118208171548823) (lf 17248092264) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261226) (lf 115458116829196) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 121510733439179) (lf 945849390303166506) (lf 121510733439179) (lf 121510733439179)) (lf 3457393)) (node (node (lf 28590255439909) (lf 141298250317850) (lf 28590255439909) (lf 28590255439909)) (node (lf 117111747322053) (lf 9933078548) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445732885817342951584) (lf 909824986230177818) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371657643955939688476)) (node (node (lf 130303739076749) (lf 141301337931858) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 137452107808836) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 7453367404769078444074) (lf 69826975031351) (lf 69826975031351)) (lf 9371927866530652176424))) (node (node (node (lf 1187857) (lf 9150566955237920948296) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 945846090828759076) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 7748515297854340235284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408153)) (node (node (lf 119307280507029) (lf 1157522970164740108) (lf 119307280507029) (lf 119307280507029)) (node (lf 12684992669) (lf 765694409420652556) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 945863683954327620) (lf 8389369941) (lf 8389369941)) (lf 5756068777307456864272)) (node (node (lf 3624255528) (lf 8658010138) (lf 3624255528) (lf 3624255528)) (node (lf 1477229061658452036) (lf 11408850970) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 61579966644268) (lf 1098989367538040858) (lf 61579966644268) (lf 61579966644268)) (lf 8855247889082935050268)) (node (node (lf 12752126127) (lf 1157562559563251828) (lf 12752126127) (lf 12752126127)) (node (lf 122059751022794) (lf 16375513192) (lf 122059751022794) (lf 122059751022794)) (node (lf 140754200461528) (lf 8707809052178392956970) (lf 140754200461528) (lf 140754200461528)) (lf 7600977387255553949740)))) (node (node (node (node (lf 11074183301) (lf 7896161322331974303790) (lf 11074183301) (lf 11074183301)) (node (lf 16174686353) (lf 11409621034) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 82473305047060) (lf 14027399313) (lf 14027399313)) (node (lf 2072701) (lf 8707773027779420438578) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 9298122900026426048596) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 1062957273326649412) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 1098959680858652692) (lf 5973385289) (lf 5973385289)) (lf 3408193)) (node (node (lf 85837127663781805736230924) (lf 17248632906) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325167) (lf 7748434228663000907788) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 10067230824) (lf 6375989279) (lf 6375989279)) (lf 8855391997673941401616)) (node (node (lf 102816082649227) (lf 141298653528106) (lf 102816082649227) (lf 102816082649227)) (node (lf 119860593524939) (lf 11006820388) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856946225) (lf 7453250307880231714852) (lf 62129856946225) (lf 62129856946225)) (lf 9298122869240100470812))) (node (node (node (lf 11476770955) (lf 9372026952319524274228) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 909808497716707348) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369477) (lf 1125981278890573844) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 8707809066472044118084) (lf 2089087) (lf 2089087))) (node (node (lf 117110136348821) (lf 9372063014101892137072) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550665754) (lf 9127706728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 801730903692165156) (lf 51133398278219) (lf 51133398278219)) (lf 3359063)) (node (node (lf 122058542678175) (lf 81371779571732) (lf 122058542678175) (lf 122058542678175)) (node (lf 1515697) (lf 10067542036) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 1125990074983677978) (lf 1827037) (lf 1827037)) (lf 9371864807339775852568)) (node (node (lf 90673421238059478307602444) (lf 1157559257807093828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 129754318340146) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104933028021) (lf 945846088681275428) (lf 139104933028021) (lf 139104933028021)) (lf 9371729708147047514152))) (node (node (node (lf 112711552835723) (lf 8043708259921224646714) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 93467615510554) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 765693308432629780) (lf 117112149942421) (lf 117112149942421)) (node (lf 3416479) (lf 115456640614482) (lf 3416479) (lf 3416479))) (node (node (lf 118209782210711) (lf 17248092278) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107771) (lf 134149814779916) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 93468555657258) (lf 138003676356819) (lf 138003676356819)) (lf 3424633)) (node (node (lf 99517413531813) (lf 141299189956634) (lf 99517413531813) (lf 99517413531813)) (node (lf 112163609419908) (lf 11409735722) (lf 112163609419908) (lf 112163609419908)) (node (lf 66527500509225) (lf 97863917256730) (lf 66527500509225) (lf 66527500509225)) (lf 7895963154052764991516)) (node (node (lf 8707655931444491223180) (lf 1157562557281550418) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 13556891722) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69277219209270) (lf 882798992835510314) (lf 69277219209270) (lf 69277219209270)) (lf 6862972516317008347180))) (node (node (node (lf 114908697043081) (lf 9372062992111659581512) (lf 114908697043081) (lf 114908697043081)) (node (lf 7986405427) (lf 909820592344612906) (lf 7986405427) (lf 7986405427)) (node (lf 65427317907539) (lf 909808495569223700) (lf 65427317907539) (lf 65427317907539)) (lf 3522841)) (node (node (lf 119309428007049) (lf 141296640262156) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341815) (lf 945838394515800076) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 1098986071285203012) (lf 8389369885) (lf 8389369885)) (lf 9297843639466133225488)) (node (node (lf 97318121808009) (lf 882795691481792545) (lf 97318121808009) (lf 97318121808009)) (node (lf 14564270277) (lf 14093533210) (lf 14564270277) (lf 14564270277)) (node (lf 138554573168844) (lf 115456103563290) (lf 138554573168844) (lf 138554573168844)) (lf 8855256896282189807644)) (node (node (lf 7583703087) (lf 82472768438284) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 134156257230956) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 9224317886243199926314) (lf 69827377979483) (lf 69827377979483)) (lf 9371873825534146887724)))) (node (node (node (node (lf 92919001325701) (lf 8855419035764380090414) (lf 92919001325701) (lf 92919001325701)) (node (lf 3624304691) (lf 14093975634) (lf 3624304691) (lf 3624304691)) (node (lf 5772050515) (lf 82473305161748) (lf 5772050515) (lf 5772050515)) (node (lf 114852675792889672658419772) (lf 9224281861844227407922) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46182978256917) (lf 9372081013107238862932) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416622745) (lf 1126007668109951044) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 93468555034650) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 990895282853224596) (lf 2105454) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 466993) (lf 882782499758440460) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 137449020801134) (lf 17114587355) (lf 17114587355)) (lf 9372080975723843518480)) (node (node (lf 102266125508746) (lf 1157562554597195818) (lf 102266125508746) (lf 102266125508746)) (node (lf 1679437) (lf 111062083518506) (lf 1679437) (lf 1679437)) (node (lf 140753663525072) (lf 7453286336677250744356) (lf 140753663525072) (lf 140753663525072)) (lf 9372026939125384740892))) (node (node (node (lf 1155085) (lf 7822257256844736544822) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 81372988162068) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 738671709728833556) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754603163838) (lf 9224317900536851087428) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 7822230220957885309074) (lf 141303082745889) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 138001394393267) (lf 81373255860236) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626341195859) (lf 90170020659236) (lf 67626341195859) (lf 67626341195859)) (lf 3408225)) (node (node (lf 270361) (lf 111061480161354) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 97866467393556) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 945849385739436058) (lf 1810649) (lf 1810649)) (lf 8855392002071987912728)) (node (node (lf 95119232770189) (lf 141300801060938) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 137450899849266) (lf 114912724082829) (lf 114912724082829)) (node (lf 138555110105268) (lf 1062939679395774500) (lf 138555110105268) (lf 138555110105268)) (lf 9371846801737359360040))) (node (node (node (lf 112711552835717) (lf 9372026955618059157562) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 9127657498) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 7748434233061047418900) (lf 134704738771093) (lf 134704738771093)) (node (lf 3547567) (lf 9224435001823744327762) (lf 3547567) (lf 3547567))) (node (node (lf 963870386419859607) (lf 1157506477490077708) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 666609712409772044) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 945853788349677618) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375485)) (node (node (lf 98967590600869) (lf 141300800765978) (lf 98967590600869) (lf 98967590600869)) (node (lf 1695945) (lf 14094090322) (lf 1695945) (lf 1695945)) (node (lf 65977744687144) (lf 909834881834975258) (lf 65977744687144) (lf 65977744687144)) (lf 9371720694350722990108)) (node (node (lf 1433647) (lf 141304022384744) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 14093713490) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528440295513) (lf 7748542331546732412970) (lf 66528440295513) (lf 66528440295513)) (lf 7527082324569524437036))) (node (node (node (lf 7674638256168252833928) (lf 9371927886321861476428) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104465954169010) (lf 93467616067626) (lf 104465954169010) (lf 104465954169010)) (node (lf 119311441748119) (lf 8707809040083765051412) (lf 119311441748119) (lf 119311441748119)) (lf 3490077)) (node (node (lf 32437673631771) (lf 1157562552583929868) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 1062926485121351692) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 111060741587018) (lf 14832853149) (lf 14832853149)) (lf 9371648630159615164432)) (node (node (lf 96768365985928) (lf 141298250874916) (lf 96768365985928) (lf 96768365985928)) (node (lf 114912455598217) (lf 16375513114) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399170220) (lf 129749620686874) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7822320292945868685340)) (node (node (lf 3288670225) (lf 909804099670196236) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 966766) (lf 5436448785) (lf 5436448785)) (node (lf 69277555056730) (lf 9224434979833511772202) (lf 69277555056730) (lf 69277555056730)) (lf 9298140892434703007788))))))
set_option maxRecDepth 524288 in
private def p28083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f233bc65f0ced3b7e76d864f0caa213c32988510aa221042a987bb0ac2194442986450a860d0419d83350af215dc74a882d0b520b644db834507aa0d3c422849909de189437286590d6a111c04780971dbb048c3bc49b78c9e194c428865110a620b42d489d30caa213c2a888410aa61eec2a585490a86119c4db8383108a10f4011802b126a03140308ec89db7193c32a884f0ca621442a987bb0ca23b662bc86530ca20cfc19d85bf02ae05f276bc34f0b7924ee49d85db125d3b5613085be9da7040c768c5fb12e53b3e27b81169333194432a833f066a074c2bc4981933223e40d589809d9b195432885789d97193c19a85430682048c3bc88fd126a04444b54ec98a860d0419a81209d8f04843bc4ec5866a0cbc10e82cc9d871944327860e9d83152c2a4801500120e0a75fc23f02a93af632a86510aed3aee32785290a9d3ae618581369d6f0cbc29e81369d4714d475184469d6b0bac0a280a7023d3ace34682429d5712a423548f38a3a3abc75548f191e223cc1a14eb1869e14041ec4eaf89f213ec1ad4ead8d2e0c92755c40906ee153a754c15703093a9e32f86c89d4b0514284806102413a8e35f8ea18dc61aca362c65d0d8a14d274fc38f09b93a76371868c9d3712bc2f94e998566370a475c499088d23a647588e90685263610682e902ae074a4c5c98b131a0d0a74bc14701f615241a14e9582ae0ba41324e9385d208341a14e91869e0e0a747c5070c6903ee0a380fa8263050c18581308d231bb434846cf858e068234cc64d0b360c9436786d10d313a3622b84309d171b8c3654e898106001a35bc6ed0d6d3a16130816491271954328864f1126160c4474e7d83ca2442739c5430a7a022c26f49e98a96150c003800f00120f824f3c33f066a006c00a81dc936b121c070499d801a05824cdc00f06ad265600780069327005c003421d8ca2193c10e860c9033165440c47df82e61706329865102a6108411984350b8116ae1cf834c843b0874328864f0c1e0aa42d582c70fbe2652499c015078a0d6a3efc6510c9e183c2d582c70a8614f410e84dd096a194c3ef85bd125b10d4210492b855239ba3efc2a9096a1f7c4f3899b084210d421d843f125a26d4499801906b60f1473947df85521f7c737899c8fbf0aa425a89e1084210d421f8e6f132624ac00c80830fbd278621d8420934b006400349a18caa19444d245ab8b56244a45ac0b9015702ac00345ab843a12d4328864f0c1e16ac48c86530ca2108421a85bd124116ae15485ab11f627a22d5c2a90b562682413c01b06b516ae19782a9096a195432986510c9e0cfc11089c10b5622d445d858303de209a2d5c5ab084127062d68420934b07042bc49a191f627524bdc1e5031524b632a865113c21f844da47e3855e088a3f0c3c30aed1f7e1ad87758726001a3b0c17302a50876328864f0c1e136c73e82c7096a195410e89a50ec226a43b6ce7f0aed1d864d284b50ec200dc1c5839f074e268400a835b0852001a3b0c9a51d0223ba10ec4db0ca2193c3078e7d058e25ec25a876d0ec20aa43ef821d04661dd43f08e848eeb087411984db0ca2193c3078e7d058e25ec25a876d0ec2158415487df0fc60cec197827f0eea1f86042801713791dd62b085430a960f7419a834102421f844b589c111fa24d41d681110ee91f861198543066a0d0409082390fc224b2743c01701850876328864f043a183a742c2771276234c4f6421d8552248c13b821c9d030eb41c549bd800e06540b249878036058a4bdc6530ca216f4212842912f525f6088809e92f714f41a0832f026e0cec197827f01c2240a3f1c6530ca2152c2a1833b066a00dc7438013037e0f5c0b287e304ce24a622a85bc8fc7021400347df86760cd44df82650fbe1f8c4f688fb84ee088a3f1c7e3135625f23f1c38b073e0e9c46989ab125225ec0088e808fbf1f7c2b08335067e07742a1854b07ba19544e0898711fa06d41d687f10b2a276a3efc543066a0d0409087df11a61f861c583ad074e237c479808511f51f7e2b08335067e07742a1854b07ba1954328897d11ea06d411b87df0fc2158c3f14761855219543288761137a15e40e0897d137e26ac4e0476185521954328864f0a860d0419d833507160e7c2bb89671d0a3a1c09088f9075226cc00d835b08aa115c4f1893104ce044411c81650ede1dcc0c885830ec13a1e2a18341066a00dc00981bf02ca01ac08f80a7000d3a164c089bf1356278a4dfc6530ca20cec19a85bf1d0a098a4d5c23704411db673e84b5137e26ac3b64e838222042a4d5c39f071626fa47dc01908ae030a3b6c96913560aa425a86550ca215dc4f0876d1d0624cc085838b021e0eb447d8037002201aa742c6530ca211642de4e838ca6194446989e70b7a115473d89b491a708e4110476d832a1db4003808912891db64d5876d0012234a3b6c9e112d2194c328854306820cfc19a81dd024223ec00b815b075a24cc2df811113ce08e43b64e8188ae0d6a73ece7d123d39fe1cf838a9cfb0aa473789109047194c32882530b7d1f6632a865110461f6273dc3a70715208e32a86510ace15a441147db82e205ba3ecc7db0ac61f6273cc087000d39de0da83ad1ceb04440254e7391f639c60d8818c939f121c2194995939e2654737c1e5031d39b611285be9cd7100410085550b35) (q (ReplayFast.packedGroup 6 0xcec19a8465136600fc02e80570e1626ec2df829105261eec394815701fa03e4131808713d126ce3278655109e194c428806110821544497854306820cd447b81230ef204444b248458c9e194c42880610ca2214c42285a713660d6400a80191dba3b2a4d9c6510c9e214c3298851108a169c32a884f00c221042a8814f0a96150c19d83351366210c1eb83e1007200fc76e89e30aca1f9402e805f0e163a84148828d0f7620b474a81571d1209b24d9c563068e26ca76ec6530ca216f2763c039000d26ee3278655109e101410181410ca6214432289ba9d43194432788530caa213c20282030282194c42886450b4e12644ddc5ed0dae19643328070909b0cfc19d818280c3053c327865310a21954427865110a6152c2a4833f067601842a987bb109a23441c181850aca158c3f2884302ae0d3c41685c70b522352426c64f0caa213c329885100c2154c3dd8edd1dca00ac01487290e1604fc24f84051376210c426864f0caa213c32888530ac6053c2a18341066a23e40218ec69377193c32a884f0ca6214403085530f7600a4385802b0e523b9476e814f0a96150c4dd8ee107c126ee3278655109e10143298851093e04fc426c03f108f01d4213c6650cb219c40734061829e193c32988510caa213c32888530a9615242a18ee90aca158c3f288431dde3bac4dd83d707c200e401f805d00c21c2c3bc8141040613dc16f836d0cc6195c33d8115022e023c42684690926127c4238729084e27a47504eef8c9e1954427865110a6158c42185650fca053c32988510a920d0419f833b066a0a44149828d1dca1eec394882d02ae03f407d80b103ba0204776c057000d3bae327865310a2211432888530b4e3bac2de88d49dd7193c3298851108a126432888530b4e19142f686db0cb61a1c36b86590cca19544278ee90ac6210c2b287e5029e0cfc19a8edd06da07740a589db02ea171c0ab87ba86db00fc02e870b02820db2774c14f13b13b9614882930f7600ac3944edd8402080c3dd80290e153a860a7864f0caa213c32888530a9615242a18341067603f446880b3014a15942b180070fca210c02b83e09377053c3278655109e1944429834f136f210c2b189d8909b053c327865310a21954427865110a619142a585490a860d0419a808f08e2047c2d287790bda266408886d70aca158c32c87e5108619941f0805d0e16080c1b6c40500e9053e327865310a2195432885490a8615dc0a7836d0932127424f884510821ca41a7846708d202d42df436d829e19543288577136e1584327865310a2214c32285490a8614f4750808f1dba16942d385a9108a20b423380b5016e0d141e1834f0e521de4420813f09ee0b7c1b686570cf61b84089862309ba213426486a3899626ea1b6c64f0caa213c20086a306d93b76750808f136e1584327865310a21954427865110a619142a58341067e3b743bc813d09ee0b7c4cc8625063e0a4414986e10dd21eec39486570cba1b2c33f859d022e1004202803f10821c2c015807e9dbb3a8404789b70ac2193c32988510c8a3b742f686d50dba195c32e86e10cea3b943948ee7827e03a2772c6510c9e214c32280af015a211441684ef1dc70b643124edd85260a3439480ad10593a860a786550ca215dc2bc864f0a860d0419a89bf1d421de403081229d4326dc2b0864f0ca6214432a884f0ca2214c322854906820cec27b82df0c4a2664370831f05220a4c32b87bb0e521b2c07e859d0056100442049bf8c9e194c428865110a615242a185a50b4e11ac422499985be13dc2f686250daa1a1637186e0829f195432885770af226dc2b0864f0ca6214442788530c8a150c1a08335029e1eec14882011d42023c77186850bda1b5436b86570cb21b84366859d0a621014312870b05be017476e46858d0a052c750808f0caa19442bb85790c9e194c42885490a860d0419d84930932127424f8847108a21043948427069e03f42388021000e26fc02b8231032a2662342cee30c9e1954427814f0f7608043298851052226dc2b086451dca17b4299859d0d9a196434281749dc73a8404786550ca215e40d189b70c9e194c428885306760cd42d285a9105a099c136808b04622684154818d132d3a86327865310a2053c3dd8291083619444db88530c8a3a847714ee58c9e195442782010ca6214414889b70db6196c34381749d43169c24c84ef0bda111475086d49dc719543288577073e26dc3278845125e115c76dc34d1361053e32a86510af2068c4db865302e23b6c2df8233029d3b6e327865502e219442bc81a3136e3b6c76fc82d029f055c0a7897e9db7193c32988510ca226dc42985a913b526de327865310a2195442786510aa61eec76c89b70c9e194c42886510caa213c2a987bb067615e474a864f0ca621443288853105a16a449049b7936e193c32a884f0ca621442a888410aa61eec0458231045a1954328833f067615e42bb8157030a008c003819500ae26324dbc64f0caa213c32988510aa221042a987bb0ac219444298645067e0cec76d8edf043215e42bb89b7069e21142d384ef1dc206140a58157105a0b6414682410c4a1a3c36c86e49dc3193c32988510caa213c2a88379108126de3278655109e194c42885511082154c3dd854b0a92150c19d833508ce0e0c4db80230056055c13680831d4a) (ReplayFast.packedGroup 6 0x98c394c08112811c5605b8ebd066a0cfc01181dd007e0cec0c287790ca6193c441865511021a2c432855113b622f44bf849d001207540038651110a191441785c705b20a3411a85ed125e1b5405486570f1219ec767470b846a20ba345cebd066a0cfc05b81dd00120754327803f0ca6220c32a88810a860d04014802b0e2a019439b81410406101403a849f0526199432c867101d20b2e047811e804702dc75e864f0ca6220c32888850caa22042a18341067e0cec19a87f30aca27642a8855310ca1f040c2802900461c5438587890242195432788810e2a101475e8651110a1fcc2b288bf05ba07f405b8645007e019c3bc8075006e00e433187290cae1b8430f40b78fca004c05b81610d16208c3f281bf0ca6193c4418655110202dc3e085530ca20cd419782cb0592183a165c9a7132e193c19a832f13be0b2c15888548d171f940df81a30ca6193c4418655110202dc3e085531d7a1944442868b132e276430c89df0ca2193c307884585520632345c6530c9e220c32a8881016e1f040dbc55313b502de3f2803f0296193c32988830ca2221432a88810c8a02dc43284010aa206dc3f98157105e16a434489da836f07f42b282dd036e1674745868a816f1f9401f814b0c9e19444428655110202dc01487150282080c20280750cc6195c3458845105e055c3f9856505ba06da422c64f016e00ac39b80290e2a194c4418651110a16a442640b78fca004c327865311061944442854306820cd442285a90b4e20bc43e815710fe02dc08f49998116001a43fc54b06820cfc03e806c908b193c2a58341067e211403e8714908b1f940098ebd0c9e194444286551102150c1a0833500de21140ab87f300da15944f18261023d211632a864f1102101410181410fca00fc0a5865311061944442854906820cec41782d9051a213439b80fd011e2112426c64f0a860d0419a884d011e024408f8788909b194c3278883051a194444282d90caa2204202820302821f9401f814b108b090c34688438cae01c633180708fcb052c329864f1106194444286551102150c1a0833f06760cd43f285510aa621943e088430e2a21140a0887f02ae20bc16c884d02461e240c1828d00561cdc24f809101d2090c74e866e909b194c3278883051a194444282d90caa22042a987c10aa2219404782430d1a195c337884d00561cdc24f80e890ff211432786531106195444087e50aa221942a987c110861c5475e8651110a150c1a083350fe6159447c89e300821e24091885184c2005c0b248458c9e194c441865511021f942a888650aa61f0442187151d7a1944442854306820cd42d485a7105e21f40ab81590fe61c2c3c480b70245210e2a58341067e00a403f484184fe20b613b80588fcb0cd475e833f0c9e19544408651110a27642b287f303b2194c44187e513b616a430c89df0ca2193c30782a9058e08844d347e58c9e194444286531046269c2df85bd046610d43f289cd08aa3b6a3f2c6510c9e088421082a90bf6183c4ef47bb892617b23bcc6530c9e220c328888506760cd42d285a90b4e20bc43e826d011e02dc05a87890e6e04f427b82df022e127c14980e90ee719ec371866e8e5317d43278651110a150c29e8335065e0b3c27088550bf621fa0eac33f066a077401b81d48e17043c0d18565008201b447c46db8bda0dcc366c6db0d4f1b4435346898ca619442df465f812a024c3b9436d8d9a19643528370829f00240034061867e0cec0be8183001a001a02cc6550ca6194432786450a92150c429884f10a201844208401093a154442289b30ef21ca409f829300b21f940fe85650b3a1b3432c86710d4a03a41b6837280b3193c32a884f0ca6214403088410aa2053c328885300b226da213c037000d0db61a2808f08e10166327865310a21de43948293027e0184420849d0caa213c02c805d0e16080c213836c80b3193c32988510ca2214c02c85a9105a1de439482930caa213c03088410aa21274200814f0a96150c19f833507c207741a2814b02ae0dcc3dd86ab040205d432f868880b3193c32988510ef21ca414989b30caa213c03088410aa21274200814f0ca2214c322854b0a86278c2f685630db6210c32d86a706e601641a283e08ef321143278655109e194c42880611082154424e814f0ca2214c322833f066a26ec4df89e7011e02d4057882d0ef20b6414685ed13321b540ee865702963aca4f3c64f0caa213c32888531366053c4df89e30ac6210c4dd88450a92150c1a0833b08e211ac07c89e70112001c02b8eca937f26ec4d9884500c2053c327865310a2194442985490a860cfc19d83350b5220b405a8471137e099c4f3808b1d1208c41ab8057032a07624ddc64f0caa213c329885100c221042a8814f0ca2214c3f2856513b1016601f864f0caa213c329885100c221042a8849d0802191414985ed0dae19644cc813f0cca1de402c870b040601d24ccc03f0c9e1954427865310a201844208551093a19444298645133226ec2b1870b00ba210a744c54906820cec73c80f8936716943278655109e194c42880611082154424e814f0ca2214c2a5854313b215942b187e5108626cc1f0803f00ba1c2c4dd8291051a3b7c3dd49b38c9e1954427865110a6053c329885100c221042a889d90ac6210c2b287e50b4a211424e85490682))) (q (q (ReplayFast.packedGroup 6 0x32632786530caa032445b44c38c9e194c32a88b7051a194445c85a90c8a1b542f6866f01ca1d2c11986bf09861a2449a40c98196032445285cd00b11a3e010801f0f11130e46086510c9e195445c8653116e16a4119804f067e0cec19a832f09863a5c4a3800b0b8e02dc23280a50cbf234400344c38c9e194c32a88b7051a194445c85a904660b7c27b813d021e013c322854b0a8614f41a0833f067603ac040807f0e3a010c01188df10ea1e2420181850a6a052c00b8e87000e090c468868f08ae196433e86e502261884261865e91bf152c2a4838300320d3c06148c1809e237c47080eb11850396146813d093e02440724737827e13dc048887c8d0f04047684673927624d2330c6730da21a1a0bdc13f0e6d04e632986511251035636c867081a714f41a0832f010e04d2027c6550c9e194c45b817b120604e40038087009e1ebc06980d500b222942e68971135a087476289f10a1f0acc42f404f8c9e1954027874b0ca622dc149849f027e143c32b866f01cd143e328864f0caa22e419a890302f604e400385430682020408f879f05be13dc027874b0a1e1694044813f007e191429e867b0dc2045431081010cbf17d426f88ac8a1f194432786551172194c45b85490a860d0419d83350102021c044826708d6047c41b889d0cbe16a449a41f986760cd4132808304d905ee19f833b002600240bd8ec10d1504e6328864f0caa22e42a1853d066a0cbc01b8039043a0b3c270892710be02be2fd88ac815b022c13340718ce21b64332404f807e013c05080ad0caa193c32888b90ca622dc322854b0a860d040038139007201c40478eb70f3e1ebc09e84f705be21f433e867f0cb2197435a86e9018e02bc0fc862500b202dc2b080d107ae22941a284650926111c44e40c78ca2193c32a88b90ca622dc2d385a9113a02d441b40a18caa193c32988b7018e028406580c9010e1ebc3cf88a500b217344b880ff1d8a217a09cc0ad009e00fc32a864f0ca619441a08335065e001c01b803900e23adc3cf87af027207e4057805901a22294289850f01fe217c73682c88a1f1944327865511720b7c27b813d0c8a0cd419781150cf219fc330865d0d021ba4095862105f617d4167885e815f1944327865511720b7c27b813d0c8a150c29e82ff015e045433c867f0cc2197434086e90256188428785f509c222b2057c64f0caa150c29e80ae83f3193c32a83411d6e1ebc2a1853d12d602be08080af115904e632786550ca222e432988b70a92150c29e85a50b4e22742358487086602be10e84e0815b15241a0833b0022002407e404f867e0cec19a832f009e3a5a050c54306820cd4050811e80e3194432786551172194c45b854306820cd402a8053023e008c2bf80b7100602bc2b4889d0b4e278a027c009007e013c00383410676152407c808f0ca2193c32a88b90ca622dc32285430a7a0cbc04280a50146028409a889d106e171c3cf87af09de169c16c88c110fa25ac33f81010cba22b437484df0bea1882027c3410676152407c808f0ca2193c32a88b90ca622dc29e832f02721ebc027879f015e02b402a8053113a008c2bf88030b4e15a44f1404f827600dc01f86510c9e195445c8653116e191419f832f09ee0b7c43e867b0cae1a5c027880300e21f4414881f9064a0c0c4d340718c9e1954015802510ea1c740fd8070809f19443278655117213dc09d803f10fa19ec32b8663006e0cfc197804f00ae1c7401183ff00ea07d44d3c1e9104901c6201813d00e1234632a864f0a96150c1a0833507b20e4c45681211d6e1e7c3d788bf8202242245ec6dd11071b1c33a48818aaa233a43ec2df022d2196042842e8f7f16a477147898caa193c3c485510f7d1e2632a864f0f1221d242ac33f06763aa2426c553119d199e42086bc8cb7196c33348418dda1a023b9c01906b51cde0748773022d1c2e32a86510c9e1ec42b187ae816f02dc76e41d58566088a05bc7e5105e016422c80230caa19442a4853d03aa02dc245870a83ab194c3288ed4816f02dc39b80810016008c32a86510aee1f040ea80a8905f0cec197827e8e17252c38585770f811c56075808101b91c2e32a86530c9e1c52054c6550ca2193c054870b11711fce01d81d88fcb194c32882550b7d1f064d489e506760cbc420473780463af439b47bf8aae1f4239bc33f0676060c2a585490706194c328864f0d1623442b1873711751e262a987be815b194c32880af015a171a3bcc6510c9e194c45d86551172152c2a483830e6f21e4394c551119d1c5638a8563116e173445247158ca6194432788bb0b9a229a385c567100d02a632a864f01511a2e32a86530c9e22dc3e888750aae233a054c5630ad2200a053c6530ca202a405385c6816f119476e4023816e3af4329864f11061954440833f066a008c0ee868b0f82154c3858009119d1c2e38580b71d7a008c0eac1d5000d1c2e329864f11061954440868b0f82154c38a87290ca6193c441865511021a2c3e08553134e02dc4bf833b066a24bc131870a8e2b194c32788830caa220434587c10aa61cda345c0b71d7a008c0ea8335067e0774327865311061954440833b030a0024003868b10ca154438a89a70e6f021c4a047158ca6193c44186551102008c05b833f0676061434588650aa23af419a81dd0012075400382190e2a) (ReplayFast.packedGroup 6 0x15da057c85f09c202ba055c6550c9e194445c8653116e0b7c00f86570dc213dc32280fb0ac218942d3889d0b4a1efc41b80cb018e003402785490a860d3c46880ab08e103ee06580c7001a007c32b86b30ca2193c32a88b909ee013c32988b70a96150c19f833501f60f841ee8345069e22742d38499088e024c3a58127005627a43f98160822700ec00340fb803e195c06380cb01f6008c006804f0caa193c32888b90ca622dc2a48543067e0cec19a81130b4a16a441b8193011e11ac133808b025223e430c80a9000e23fc0ec81950c1d04a602786550c9e152c1a0833f0251064e32786550ca222e400f8657004619ec27b813d009e152c1a0833f025221f2089c01f0cae008c370867b0ca2193c32a88b905be13dc02786450a960d0419f8621022604a60218688822717d4328864f0caa22e416f84f7027a013c19a832f022a23f441182cd0a1e23ba07dc023001a1b84328864f0caa22e416f84f7009e194c45b8645067e0cd444e85a70932189405481d902260d6c07d41138d6619ec27b813d10fa0ed422340fb809e1954327833f06760cd419780930e96049c01380070e3a00ec02188f5074e23c2065c0c7001a052c00f86570dc21a34328864f0caa22e416f84f70ca622dc32280cb022603ec41b85a9051a024431082410e96049c00382190bea194432786551172150c29e8335065e0b3442f85fb05660ac4456895100761382093c3410676023c2a480a101f1044e063800d009e152c1a0833f00f600c207dc64f0caa055c40180e58c9e1954027854b06820cfc03d871d019f010446e40cb818e052c00f86570d1a19ec328864f0caa22e416f84f7027a013c32988b70a960d0419f887d019e20dc34486550c9e01bc02080cb1005033e2d4828d0485032e00681570061031e00f86570cf619443278655117213dc09e804f0ca622dc2a58341067e01fc38e80cb0b4a16a441b80cf10fa010440181570d16013c32786550a960cfc1a0807f0e3a194445c84f7027a007c32b867b01961694067887d0086008c063889d0a923a42067c6550c9e031c44e854b067e0d04027807f0e3a15242a1808f019e039423840cb8caa193c00f8657018e22742a5833f0682013c03f871d0dc219ec32888b905be13dc32285490c4218942b080cb019e0e0c072c34f0046010c46140cf8c9e19541a0833b0a92023c07e874b012220dc2a5833f009e01fc38e868b0192055c0208802819717d432786550a960cfc1a0804f00fe1c7432888b905be13dc09e85430a7a21f4089804300460f84465846508ae137c4e984c91159031e32786550a960cfc1a0804f00fe1c7437086b30cf6194445c82df09ee04f432988b70c8a150c2d384990c4a1584063887d088e010c1a283e10045031e32a864f0a920d0419d808f0126031a064c04f1185031e07e874a803f193c32a813d0ca622dc337801f0e96127c14980e6803f193c32a80e5106e194c328854906820cec00f80f9018e02d42de8946803f1b54027864f0ca6195445b86450a960d0419f80cb114a124c00f871d00fe230407580250fa20a4447b892f0bd60444094401f8c9e194c32a88b701962294341813d003e0c6c1458059019a1ebc289812c803f1b54327865501ca20dc32988b701962294249801f0d2e194445c82df027a191419a832f064a032405180c7016217a42e68059019a1ebc003830305f6209442f8225032e0b22064c697027a1944327865511720b7c32286d50ca622dc249801f064a1afc2a4834106760cd407e80cf01920034347826d0b4a17b2064c3410676152407e806f0c9e194c32a88b70926191419a803101f6001c74480c904ce16942f440fb8c9e194c32a88b70926194445c84f7027a013c32280fb0f5e144c29a83ff00460de446840fb8caa193c29e8341019a016417b8eb910bd033e1a0833b0a9203f432786530caa22dc24986bf0ca222e427b813d0c8a00ac43a84030a6a144c75b87ae803f013c32a864f0a920d0419d833503fe07ec0fa87d1100620940ab898d0326033c07e8263003e3a22067c0eb10a9032e327865501ca20dc34b865111720b7c09e804f0ca622dc322854b06820cfc06780cb01a21ebc02c828b05fe0c9407d80eb00fe1c740ff81fb0fa2215440140fb8c9e19540728837009e152c2a48341067e0cec07e8689009e195432781ff03f607d43e88803104a007c4c68193000d039634b86830cde1944327865511720b7c09e804f0ca622dc322854b06820cfc2d4828d01ca1d2c093852f0926126424e88a5113a21d40f4831d019e03443d7805905fe0c9403d80fb0e390c76027854906820cec07c8947016602dc232865e83d315241a0833b0196029407c40fb8caa193c2a4833b063a07fc3e8812d00561ebc06780fa824f193c32a8653116e19bc072874b051a194445c85a90daa198c09e86450a920d0419d85e90bda130c047809701fa03e444e868f0192001c09388c10e3a237c0f4807491bf013c32a864f07fe100c0118875069e23420f4c6550c9e0cfc19781fb03ea200c412819303d1230601280270f11049e1a0833b0c9e195432988b70cde03943a585490986023c07c828d0ca222e42d486450daa17a4341813d022204a445280cf01a21ebc02c82ff024d04a6341864f0caa04f432988b70b9a016406687af0a2604a2344c07b0e39)) (q (ReplayFast.packedGroup 6 0x15c02a40a388ca00641ac405780ae1f9405b86510ca6152c2a18edd08ca0f6406586510c9e0d042a1853d066a0cbc01d8393059204dc09088630c2207d43d14059814602c40034057816e004402b8007010a020c0408058819716fc45a85bc814f220443c4055816e01fc008803f0ca2193c05380370072015402880cb100e3a1407f80fb132e06b44bf40ff81f63b344ec40fb8ca2193c32988bb016e007c2a58543067e0cec2a985510faa21e40c283791d9a0f5a065c5a5003e193c065875f0dfe07f416e85650282101407d88430dc1032e05b808f0b4a007c329864f0c8a152c2a1813d09ee0b7c08b80ff0cfa15842b2865907ae201435a834508ca23ac3fd40a78b4a01fc008808f007e194432786450a8614f41a08335065e001c05380850106020409a8ecd0202201c3af82df027a13dc08b867f0cba1ba431085f5059a137c0654101803e250c2b280598ca2193c32988bb0a9214f419d832f09160a0445380590b9a252a07fc4f710fa031c31240d3801e0de41ab40c78dd21b1c33f40af87060d92054c379006501fe06385a50ca61944327854306820cfc19d8335065e048403f821d059e0b3441185bf0b7a1f940be8225044e016400380a9032207742b080af01a6033c0b38766815f007c32986510c9e19143e9875b0faa1edc09e84f705be07dc05786250d0a1a5a069c01f0ca6193c2a98167105102a62a585431d9a034c054802306a60f82069c543066a0d04090801f0ca6193c09381e913b10286050879b0ef604143a740a181fe1e9c080885c80ff01fc06380a10341033e47b8965022224ba050c33f065e07ba03fc543066a0d0409080c70ca619442a5853d067e034c0508ec309be033c0fc85bf0b7a10a4003800d02b607fc03f80e48143034c328864f0c1e0cd419f882303a6150c1a081210caa1944327853d09be39cc117825503fe008c2bf80a10152049c3af41ff8a96150c766813907c107e619a833f03a6007c328864f10c61fb42b28ecd1301034e2a1833506820484063864f0a9214f419f832f03f207fc41181d30482090c42e877b0fda040405087a7026a034c76e81fb000e1f941a9846884870cd441185430682048432782430f363adc07f4243866a0cfc0e986510c9e0cec19781030f461d7c2fd899f11fe06ac4c54241866a0cfc0e986510c9e239c4a88973129e06ac40388010bf61fb20ffc543066a0d04090864f03fe033c42e8eb7117e1e9a0fdc089139d033e06781fb05660ad44c741ff8ca2193c3d1879b0ef617ec06781fb933e0abc4d741f98ca2193c30841f58c9e03fc067c95112e60ac44ab40cb8ca2193c40387a510021a1c3f640c78a860cd41a081210caa19442a5833f065e01ec06380cb007603941c9839103da033c2bc891c819f150c19a83410242007c328864f019e1e8c2b2875e819f0d0475b854b067e01ec00f86510c9e07d42b280cf0e3d07d600f864f0fee1f743d288010b0a04044b440e58caa1944011857f01520392065c54b067e0d0403d8543066a04843278ecd07ba008c05b80a9024e23e406586fe824f259c47c8111126103ee328864f0f4619142a1853d0c4a187c27585f509c21e6a063c3411d6e152c19f807b0a860cd40908001003e194c327833b01f600ec0ca80c701920f6409c817d0326233c09381e98f42154c3ad419386f200c2093c5430a7a13741a08eb70c9e233c09380ff1211049e00f86530c9e21842a987bc81ff040c07f87ac818f152c2a1882303820f7401187c10a860cd41a08121003e19443278563018e1c2c3d180ff10c5032619f8335019103ee2a1833506820484197833f03a6208c164803d0caa19440ec85770726193c30881ed024e20bc02c81670ca2194c2df854b067e0d0403d864f131a03ec38141278c9e049c3b34129856a063207dc33f065e0cd40ec803d0caa19442bb83910c9e0e4c0e98823059218444c6882f00b2007c10184050282150c19a834102420cfc19781ed01f6049c328864f02ce39f43e787d50f7a17ec4f541278ca2193c41588211da6202a07dc01f0ca6194432787a10f461dec3ad878d0ece0a2c16b82f70aa6161434c40e58c9e0cfc19a88f903b2011e06586ff008e1c12065c043008a1d7a027c379005d007e027864f0caa007c764879e81933af40ee40c792be0eb447340b98016001a057c28b05fa0c92055c2250599028619a833f03a6195432880230afe02a44c0401f8ca2193c32a88b905be13dc0278653116e191419f833b066a007c32b86e1015602842b087bf0c4a188c41b85a50b4e07e4136889d0172039440181d3000e17d4328864f0caa22e42a1853d0076065405740a1818e02ac02786550c9e152c2a1833f06760cd419781dd07ba200c06580fb11d206b4476803b014227a406440a1827a1944327865511720b7c27b801f0cae19ec08b808f009e2384055833b066a0284043874b04c61cdc41b40fb8196193c32a804f066a0cfc05581dd1006150c2a580c707ba0d0402081b1036a1c744ba893d00fe00ec4f4819f010e3b12065c64f0caa013c19a833f0156077440185430a96031c1ee801f0cae1b8432888b905be13dc32988b70c8a0d043df88f90c4a260441b80410b4a00ec0fc871d13d201fa063c0ab009e1954327833f066a008c75e81dd100602a402388f88157194432a80fb0156) (ReplayFast.packedGroup 6 0x1954328801f115617e442d41978c32180a0c2c639099218120bac6390c09059e265838c827306ac0c64027843a009a091c6530c9e007c3c481230aaa21da095c927065e0cec13f891f1246244c31c882c824f003c73c41238ca6193c3c487d2820318e42c84027867e0cbc493891f124607b431c8e7d003e195432986510c9e20a448d80270b2a154c48e8ed90f6d0396009816081430ad40c74047802a0d5a011c0470142008c48886550ca2193c1a0854b0a860cfc19a832f122e00e41c8839500f6237409089090aee18340ec891d124e0b3c07281b1056a049c2fb87ea81430e142a5853d07dd011e091802312221954328864f0682152c2a1833f066a0cbc0f6891f122e00e403d88dd024202842bc891d0362011c095860d0726039408087f0825724243278335065e249c16782b50fae1fb42c387e6808f195432780470fb2161c2c187f4814324241a08eb70a860cd401c812100461954328864f067e0cbc0ec85770726183449382cf014218e449141278fd217e43ff4123843a24241c280231222150c29e8335065e0b3c270892702460ad426588568047087401d89170076150c29e84e10046048e327833f065e247c4848927099607bc4918639003e16144104023807614f42a583ef123e00ec2a1853d09c2249c01b803b000a194c327833b066a048c26584c512c6008c2188457027225ac0938025112218642d489671062268413641278ca217f42fb889310b2065c40a40238996239c328854b0a860f644ac83a9004617dc43d41238caa19443278889111622342c185f91026065c42b411789960e2a082c35f06ad04062c087ef0aca21ea074c13d01260a3c07440ff8c9a08042aa859c81f7083c03d40d18a3e190a067c27d04620c2c06c40cd881e13ec2a740cb8c9a166a062c41700f502fe2dd85030c6102de0a281228163022c21940ad85be188a053c8410dbd02460628003017d01fe19b832903dd01be1a383fb0771016e09d83f300af14d4333812c8087021422c8430807f004421340258ca2193c32988bb003e246c2a987d5004a0cfc19d817c804f248448d85db12450096013802511aa194432786531176233c2ed88d6804f00fc047814b0ca2193c32988bb003e010c05b805b0052009c3ea874d0aa60a4402b813f093e1984074405b804a248432786510086194c45d801f1236154c3ea802b0e9a1c7c0a0837900b602dc01f808f0bca178c07486710db219940394057852205d2021c6510c9e194c45d801f10f2154448d403f804a194432786531176007c1a0854b0a92150c19f833b066a00fc38f807d00f6003402188790aa2276c02b835906ae11ac028805d000e02b40b24043804a194432786531176007c1bc802900ae06dc3ea403f804a194432786531176007c1a085490a860cd4021803f02461e8c037837908e2015c44f89db126a23f404b8553008220e43ea8157100d01be328864f066a150c1a08043007e048c3d1801f0ca622ec43c8551019d00fe00f840504060504328864f0ca622ec01f80750cd61a7c355806f10f2154424e837080df00941bc892100af1944327865311760094339807f1362176c4dc40438086004c02b80250ca2193c32986731175015e328864f007e024443c83410676152407e874d00de009432988bb003e150c06587a30126227c23880b100ad0246327865106820cec2a480fd0e9a009432988bb003e033446a807f1195010e327865106820cec2a480fd0e9a009400f8543066a048c46587a30126024444f883908e2230c0208043100e22140ab834f014e1f52066c49f080a080c0a0855100ea0dcc335869f0d55032e1a08543066a0b2a058c08f004a1944327833b066a1e8c0498091113e20e41a7826d02ae01b202dc0250ca2193c32988bb003e0d042a585490a860cfc2998531080a0ff438f888500f600a4013805d00b600fc3ea874d100e1e8c14882db02f6024c05840b7803e1944327820104061f54014871e80ff0094328864f0a92150c1a2844300fd02c6047807f88e2227a02ac6d30d8e19a2012c0550682150c19a811f0049015e42687d4804b00943bc864f0ca21e8c09e86531176007c02b8293093e02c42a8855310f21f54014807f0e3e00fc1018405108d02c6328864f0ca622ec02b849f05261e8c09e85a50c8a17b436e86c70cea039a02bc0250ca2193c3d1813d00aa169432988bb003e19141a0854906761d3407c80b1004e00ac03f871f0faa00fc10184050aa60a4403a80570cd2121c36388a70dba1eea058c0550c9e194405886531176007c43c85510b7a10d404e892e80af194432785490a8611a402b889e804b193c32887a3027a01542d286531176007c32283410a920cec1a28139019621e42008551093a24bc4e680fb016e0dcc18d831f05160a4414986a10d521a9442987d50e9a1bb436386d9004a03e434086dd0cca1c7c06880cd0bce01d445387b1022211dc09540fb803e194432786530e5222ea065c139068a193c32880b110721e8c09e80550b4a194c45d801f0c8a0d042a485430a7a0cec1bc80fd0e9a01fc149849f007e0054065888510fe0ff427a88550faa154c4e685ed0daa1b5c37186d90d5a1b041db853512ca0e1426084dd1165032e32986511dad02de2008551093a1b6a058c6530ca208cc2df4057925e26c421e89cc80ab)))) (q (q (q (ReplayFast.packedGroup 6 0x22404585648cc3048c4858ac5121a011c1bb8375067e09e440f465f83ca05620dbc65d036e2e3232ec1590cb306b44bd4657886a167232ac503066901b6036800100d1194e292832e8ca3184c307831301a1193e30a860d05ce0cd231ac2ed06690a1e045822e85070a1c19482828acb327465b84e784ee1f8a229c38b096a10c41e9c435069905660ac81b707a60e9c31a83e31b760d241b38365090e33021e9c15908a636a44c189850b362c2c00a856509ce011c1ac836507a60f3c22484830a9d15961f1835f0ac9139e1bc8a7288a706dc6dd433b810a114c21842d988aa0d6a0acc5f5035a05641d3838b0ae215bc1a4834d02aa054427382d90b5a0cea321c47308651896312843084f3134426b854e82b309e4321839f01a60562322c613066a0c9c197415982b22ada321c1591c811896001835a8b4716542ae44f3887e107a0f0c4c7084106de0f084f3036e168c0f284778b162e3a0f0c4f3036e168c31e83a712ee25e423a847703c2369a2d1cda9074e0e2c2638d3089e706dc31284f28b1716542c5838b031e15ac31b84b50552168a320c4350c7f003c1bc83588c770a4c0fc46258c4a07940c782a90c7a0e2c25a863b0c2315ac2c586170c6e184231ec1e50316159c31e858c8b9f173c2c5462583ca189431dc595171d1896239858d0b160f8c2e4836506ce0de42ac8a708acb0e241cf83ad06ae005458544f3972606de0d6818d0552062c0f28561036e05642b28d1686df101c1ab42f9897a0f9c1c641e18b2a07840f381a9035e0eac1b741e783ce18ec2c541e18b2a06340c5856d0ade0be40f084f305ae0dbe1d181f9088e1784353836f0ab116161c485850add09e60d6862484e709e413981f88a5f14bc223463d870e108a31ac3a707110cee19d85430d0a1b2a319c0eb0c63002c019462f855208aa312c61f0c4712d41c54621835a055230fc18d0ae20aa40fe461d803617f626385f9871610842fbc39f086a0d6a2f9c01b034617cc0b881608be70e7c2b3835706ce15722b1c01b073e0d6c1ab843506ce158a2f8c5db0b6517be15f822e8bdb0e9c2f5c4c7071517a611c821e84b7096c0b240b78a160bcc05b45e7874e179621e834c8aa70aa42a945e3846a087a2eac237043d172e15785a08b830b8c0ec45a98876107a02dc30300b5169e154818e8b47185c30845a1844206342cfc233034605922cdc1b1075a166c0c6838b0c2e0aa425a86128b3b0e9c1a6459b83620eb42b845638bb616bc2b185588b0f006c0b24583874e0d222bfc4c70719159604381550aa708cc117449b898e108a074c49b01d1033e04380ce8153003c0544193801e064a037c4ed00dd02b632480ac8a970a7474945498c9617aa08ac13d022901d60a0807481cf04fc07345438c92188229ec6490c4914d6324861c8a67192431145318d3e1a52297c6d10d61144e36886ae8a1f1b6435c44ff8db21ad227ac6e30d75130e371869289331b2429a44478d8614d2214c6c10a690ffe35f853487fb1af429a43258d360c92039c14100e504b609d812c81ff100407f40d18c9e034205fc651017d0f5e3298e9a81f7052407d40c5829203121dcc01b06b10ede0a18eb8872b103c75843838ca23a3a03cc14900f101f60a4807c823f051408f407b829201ea08ec1450239046e0a2811a824305140904135828604d21b9c6550b450d0632a85a0867f19542cf433b8c9a39aa07ec14701f903e60a380f8866b194431a432f8c9e190a18ec6530be50c6e32985f085ff194c2f74133828604ca09bc143026d0bf6327864085f7193c31f42cb8c9e18f2148c6510c650a3632886308503194431740c9806e0322121c4ff1d6909061778ea4843b00ec1ce41ff86ce15620fec6170c2507e619285351d4e1a720fac4650ee507c62eb84230c6e12d430a41b783e238ac0db8da3035a062a0dbcda3035a06da0f8c1f11b7e09dc0fa816f0316053410f41f583ea39a20fbc3250d3e1a720fac17311f606240a841f183d62e4a0f6c5d70c6e18520f5c1ad03d3062c0dbc16902a105660b9812b835a0542091c1eb065607c2064c1c3033d01861e28398804f176c2ea40258b7e11c2011c1ad0319007e10e812b1246249c48f801f004e12d4011833f065e18e40f782410341007e0f6802306760cbc00f8433090e001c142822d004a25342198361090e2514491863902462502012c33f067605640be401f8046194c3278025073a0d7c493891f1236248c48c89090c72132400f88b10aa221c2012c02703da008c329833f06760cd4197802513be27c44b989d713960184263800703f207dc0fe80c9044a067c0ad898b02e61f2c2e081f48193194c32885bf13de176c41989c1115d00960f680230ca619440ff802513ba27544e3806103f207a44f680c9055217e40db87cd0aa622ba0f4c82303d1032632a8651032e1db44f24025923e18e40f68027004607fc030802503f22732012c6390046152c2a18061000e07e41218025044a067c0ad88cf0012003c1ec80c8804b193c01286530ca216fc41a89c113b5090e31c823104830aa430241ff83fe1a8c4b141ff899213144af41fd8caa194c42588490aa61ee20fcc6530c9e007c45885530f9d07de32a86530b9e172c45088a90f960d842aa886e83db07b409541f58bb627ba0f6c087120507a63ef8988836f) (ReplayFast.packedGroup 6 0x81c0c140d78116035c1188131061604dc24287a081af022c18880d7026e1e8629084328f3f13242104047878a011a3cdc1cd038e0b423c6c1c503960b4205fc2ed017d1e2614083350a6e13f419786148a5b0c6429681368ef713f41484779852217123b3c1bf0ecd1db60e0857a8ecf06740cf86830dc5182e105857885fb147c30582fc8ebf0c5c18686608eb712bc25583b88e9f0c3c18386608db70c5c36d474d803600ec37f816502c2067c170870a8e9700ec39b86dc8947146c16984a309420ee239bc01b06b60e6c1d584a90a3a13e420482d2819b146c066472987520d22381c1c10af9149e29383148dc7004c0df80e50dc61c0c0b2471f898a0e3238ec4c508411c160cf819d02c2059437f82e10e091c0e17087028e1719940ce870586121c0e10382d08dff059414e81608ddb00340bc81608dd300340bc81628dc706fc00980e5053a0592370c41506e51b7e0de8333064e07bc0cd46dd80760e621efc40707dd0f6e1ef854107b51b6e294832e8db3136c21946d783420b8c0ce40cd89460332349c3d90af501a60e180c900d21a4c1728011023d1b561e0837705a51b4614b86c88d970684364819c81af0c4406b852702691b2610682e305a11b1e221834a8d8b119c42884688ae7006c1768573017e0d6a361c5790af60bb4360c50705191afe2be85790d7b10441b9433f882a0cfa35dc4a10d73148c16946b589b60e6a359c25304551ac6252831c8d5f0a9418d428985ee0a2475646ad87860e62355c2f10aea0a42354c4b3054e03f2353c4b301f11a9629383b68d470f540234683806e0674184819e8a9f13ec2808430803f007c3414279803e09e2066c01f0199152e00f88f28687007c2a542d3803e153a168c01f068509ae168832705a509a6135833104d11a861b9833f04161a7e0dd819c8d3b0ac4110469b887e108234cc01b02c11a5e0c685690c051a3e1da868e8d2b02147464693806e019a347c1a30add1a361b386348cfb15540a846678076067c1cd82a9096a180a332c03b033d198601d81a080c300e403040e5837e039232ac01906ad194e158818e8c8708fc0a9463d83563afa31ac43b069518460d181508c0f070c01b819c8be71a141ff45e18bb618e42e945df856223ea2e8c03907960e622e7c1ab02a1172615882228acf0a6c18e431f8282111c214865b01aa01cc18f8ee680f3000403d8079042600ca2b1c11d02420bac060454389f2138223ac08304a208ba1d5c01b06ad0c5618a813685f300ac15180fc855716542b741f98c6e16220d7c5db0ab5041e2cd8107035e2f0c1d381e50b162f7a0f3c087045d06be2cd810702b2079c0fc8013002e00340d741f983ca063c154818b034605640b0817102de09bc0fc838b0b16131c6a98475046107e60f2818b0ace173c31e41e783ca139c33a818b0ce608cc0d181b102e20574009800d13f106be0f2818b036227d42f389fc8353079433941078b36056400d82ab0756150c0d181a9035e05840b882f917be16542f9855b0b16079c2b583890716192c2f085df031213ac1f383e503f204ec09e810712c10be630e82f908ea168c1b386608a8725ec2cd42f980360e7c1ab836706b610d430e841f08420e1c17c84759aa6021c65443ab8556166c0ac801b0756068c0b2816102e211d430e8bdf176616542ad82530bb62f9223acb7116f2094c2ca855b0bb62dfa1d5c2ab0b36062c2c2815907562f7c5d985630cce094c5f243ab80360e7c1ab836706b610d430e841f08422de41c382f887471a1475642f98b2a15642e485888557166c0ac801b0b9617d45bb8905120e2de417c85950ba206342b7856d05560e7c1d583a30ac60d6c2a184350dd2107c23a86c48ba3006c0d185f302ca162c1198189044116c61d384528b3705642cd85b10026003450345b182b218445f685610ba206340d18165046618d42d8838b096a2ee4045866f0cca181c21986550586194a2d8c3a70c8617cc2b486650b62391231ac1590ba2168230fc233044117460ac861117da158415486350c0e190c1c584b50ba2187c71781a302ca19f4218868b81123392321c3a70d15181e0458665050e08c433f826f0ca218dc30386430bad1a2e1cf8e0d0ac60d6c22a8e2e8c6b0aa40ac861117da158410c82af0d160e2c25a86130c3e068c0b28161053a18d433e8431011232b2345c3a71ac60e7c2b1835b08aa3632344c1a302ca08cc1cf856906b610d42da45d18bb6185430986370c2e17442d78473086a10aa32ac60d0caa10c2332c08b0cc91a1e10681d88c6b0bb431a833b04cd1a0e174820506851a0630b85b08cff185430784fd0c6919f62dd86128cf710ec2da467584ee087a2d8c5db0b6119ce13b816e8ce30e7c069466f849617ba335c233043d19a625680f88ccb094c332466780361992308cbe30c22199c2f58b7c8ccf0e9c5e446118c220562332c165045e068c4224663853a060a330c3b9086a197e1c4841f07c611cc1b2465d84a608b2308c61d16f9096612c81628b1b104c07d4581888616722b2c5670b1911de22a8624836f022c1184159836e19740ac847707120e2c25a81e5031e0aa430885810aca10cc23984870bae09bc13b8231196d11de23b865d074e2e2223bc1590cba197c23b81590cbe062c0d881b70cba15840c3839f0ace16341c386608acb)) (q (ReplayFast.packedGroup 6 0x24164c5808b120926b64d68083010e30424d6ccdb0102316a4c5ccdb011238224a3c9470116262a4d0c9a1184d0cfe1a0833f042e085401849ab99ce022471349a999ba022470949a799ba020462e49a1810232824cfcd4d010e328a4cbcced010e381a4a0c941131f02240458ca09317251c0448085181d26260428c26930b34ac0448c9c930736940448cb892a3260c04489509307333c0428c0c93032604044808118dd260667780851821259e4b38089010a305a4bfcc4d010233324bccc77010233fa4bbc173120525d664f8081184925ce66a80891be525c66b08089194525ae62a808119a925a66d680891975259e685808118f9259621e834a92c735cc0448ca892b335a40448ca4917b04f409f80988303060445e80e6927b2564042893c91ab2354654496198520204652495f92be02140408cbc92bf302c0448c3c8a6314c404280811a1914c663f808918310ae629882b892b324f40448c0892af30ec0408cba92a30204627494f887607824a6c43b0b39252e71080871a15251e4a38081010e317a4a3ccdf010630524a2ce23010e34324a1cdc7010e333a4a0cca7010e354249ecc2b0102329a49dc93b0112022c578493b962e021c57b49359856020c6a84931876a06d4025492f82e6173a494c1b11ce9249e21e843b116d248e571808715b924860da8ebe923f31840438c16923b0ed41a642e582360b94177819e923700bc01982130819246626482b3032d245e01680c50065242621e8908922710f421d8c8e922310f421d8aea921b19dc375490b957e0ed45a44909887631520aec18302b924160438cee920708d40a948ff889610aa47ec5d90abd23e60fe85b491ef040c04f41f987c607e247acddd1ace0abc70848f3846a1882478cc0b010632da2c8c6370b2122de4788083116d23c660e808718cd23be0bc825702b923b6628808119a123ae68c8081191123a661c8081196d239e61f8081197d23860408c22916b22d462148df810230ca46ec23302a5235e6178081195523560408c2c91a3020461848cf82e6168a465cce101023182461c08118c92306631808119c522fe21d82370ad122ee0b986428d171a2c71248b99982020462048b78102339a45ac081198519f633e8348916708e404e48b18886396a457c2c7033d20c64188030915b110c1a648ab8706184a33ec67d0add22a63c486508a131284234406380c6019c284811e914f14742a148a582e628821dfc039077e0b4c1f5839891430fb41df4145828a0524031489f821e042a44ec6190b69137e1cc851d09bd224e134826d058e0a540db4243861e007a035c24300d52246157802287930c1c16843bf877e0f22446c3ed090602ba420c8371081222e1bd802e91130b9408f48858c120b9c1464881855e26aa35cc39d0fc61ae243fc5410a8e11c243ec23f17f921ee14c80f890f310bc43c843290eb21d45a68235177521e627c847083a307440e482d090ef068c154866490eb08dc11f8b3e90e30aa4064455782a60d2c2ab85b290b30e7c42c486f811608b2431c2b51cdd21860f28ba090bf0b1c064485d89f214041cd485b846e19d242cc4b51001215e0448085166d11fe23f842e90ab0b1c1434853801239e2426c4db0d6a1aee35d839c88df0d9c1a5446d88de14fc2364569869a16d42b4815490972ec41d38bb690930ac401148478552077c0d043c987920b4a422cb5501022cea421c2b3044121065a2844317c920e601c84db0d6a1fec1e4864e906f10ec21e8b4c8fef10841a684b50fed18ee09f863a8d13006c34447ef80721fba24cc3f509310a2616a82888e1700ec3854069806e01a2371c3090dc51b561ba86d48e6f1cdc1cc4823880e208a3d0c2970f411ef61e187bc8527020405c4181893e0a4a0bfc181066e05fa056c4f7015916e625585b88d5f12bc3574835811610ba353c2a70d4d0bf618682fc8d57141c35542f989620be2098c1c102be05940008003001a0674098822c90670584000819e90630a8c07c440d881a01ea417c03b073520b6178882b8a060a42414c3c301a5209612e815e904710241ab482188aa10bc40fc00306b120561878813840e07ba272c0870459138e272853709c5152624e85510a91202e27e828c900f08543ee48058026073c0b042938526152229ec4f70a79200e0e0819a900300e41cd45318a621baa31dc49f0c75175e31c85d68fff0ac40c647fb80720f2c1cd47f7873e0e6a33cc2b90d2219e23fac2330b891fce0d1819e8fe313141c547ef878a0054030839b0a960d5a3f6c29505091fae10281dc8fd30af41178005033d1f9e25680fc8933124428884988b730a842dc831a88c3116c23082d28fcb0f0c1cd47e38736101c1ce47df8c4e184a3eec40b06e51f660e787a307aa15ce2bd85730af91f5e22b87728fab10d406147d3887617c2251c4fb0772103c25147d184a617123e7c22f052a08c2057c5390a7602ba3e6c2350f97055411087c183460aa40cf46d1860e059436881628f7f0ddc1ac46bb880e153c21986bb08611ef6356851d07351eee31386130c1e0c5c06847b9836a05423dbc25302c51ec601a802f001a05f23d7c00b005d1eb621e84208f4f18642b847a5834605523d1c013039e05920edc4c90845075e0eb833303b51e8614a81628197080c20280ca80e301c40394131852e) (ReplayFast.packedGroup 6 0x21de0fc83b1046a18844a5815512ad19f64798c9e8c43188420d89410c42022420d81f910ee32c4652867d12c521de31080890836327c48f8ca482ab055443b822092af276c32c8d3e929718841d88949887a26ca310c3b103f218844ac859d13b6258c22183af1af1247e1d381f91316258a310c3b1123e18840fc83b1128f00143e646218762188448fc5e7181d22fe69c8087193d18861d8843d03f208d42ce86211a790ec61d88947117e17b41d881f9134e230c4d98927075e232e4658083123d23ae49389b291bf237c04380831819237e6648081189122fe1d88930917335ec0428c3487630ec40fc893d11220f4c4b388b592a205cc3e0c005116919f600283a711f61f0433e43d387a602140448c1e87a7344c0408c8287630f4c1d881f9000a224445f85ed1172272c47d89b30552237c4b588eb033e239e0b9861091bf07e41d78c3c917300144bf897902e622d647d87f385521fcc0a8455999b2020462c43d383f222fc1e988d111aa0ebc2ce89b312c10f4e46f8cae876307e445f83b1192e020469043b1988617b447081f9185a0ec41d789b28763324c0408d1c875f05cc4d841f983f20f4c1d885ed075e10f44d98b8a83f30ebc47483af07620f4c62080051172239c2ca85ed12ae23ec33a82a9056608cc4a58559084212d41ce81f90c29156621a843b116a170c2e285d90c2e15641a3856a927f335c4a4876715f115962b280870106307a2b2cc69010233a21d7cc1b07a6270c21e83b10bda24741d78005083e26cc239834d06960d9c1b283e30aca268c0438ccd127e1d9c57a49a39b8a2c544d187668acb07942b2897a98370f4c4e1843d076217b41d789b3138b38640438d0293870ebc4e1808101062d624e1c9c3010e2cda4e1c3af167d230e2878c1b01063392287c08711850ebe1d883d3000600141d7850f087a179c2e58421096a0d341cf839b0fb62e7a287c3b10006172c1d780050fb6308a1d7c3b107a600144ad843d0bce259420f84210922143425a84bb08f60d34287839f075e0e6c4e289c3085130b668d80811915256e5b48081169d238663d80811a0d162665880871ab50ec661683d311c210f400289650bce107c2108367092211cc28684b5069a0d941cf83af07620f8c1cd8d711ad616542c4863912b531166ab8087195930b61e988e1087a179c4e9c005084212d41a6839f073635b2470c8e1185a310c4e98930988732c40408c34985b2344498897503ca30b2620cc45010233124eec4b513b930fe0438cb484b706f412d4c3d96c202045a34c3b948a02045174c3989921a6a616c0030316068c0b282330cea2e02615ccb3010e3572610cc21010e02046354c29967e02045ac4c23967a02045ab4c2199d6020c61048d191a232b260bcb3901022d4a607cd4f010e32924d3c9a7010e020c6094af1837e05924a5ccc70102311a470c8e119390f4e1e98af11b6e258c72b8003000a252c27387db13a920b62e1882d0b7d2bc60448b6107a70f4c6078af1127a251c00180050b96305c0408b5e982f320c3ed8c4e981f0f4c4af893d011602240428003000a303c60f85cb0fb63032605c60d16170c341974af187a6257a4f8c50707c10f4e4f883d316ed2bae13b8df495bb09740b24a739c26160471349f187a627c45398b5f010e2ade5d089cf176529ce53989e4891714ec2a3848b06c929ce00180050fb62f9a4f8c3d3171927be2e285bd13d70a8435849e5976626ae0438b5e87a70f4c4b9c08916c90f4e1e98969811602245ac468f86ce0d921e9c00512d20f4c04480030d1e261465887db13e11a3e00283d30112000c4b985cb0d1e1f6c4f7468f8006172c2ca8089000a27944a48cd710861d9c1198af90d1e05924b9ccc513da331a4b4c08b011225a465b808b0b2a022400189df074e16742b5856f086a110c1c58617034626ac25a85bd0dfe1ac42154969811225a44b989eb134309dc65849738b2a022400185cb1342274c66683a70b3a160413b856b086a25cc10f8a718c2e1fd24e9c003000a1f6e47d82770552087c0d0823303be1f6c0b149a18006172c0448005068a341c66b83a7134125a64c28089198a25a427389d292d316540028969074e23ec3e0856e93e3327c2ef8cb293df33644f6c2b311f527ae2ca80030bd2087c119816502c6068c0b882ab0ada156c1d386170bb216fc6b749e9856605d24f3c1a303310f4e35a839f07a52796044800513ca0e7c69183d389b60e741b183d30855279635a8d22937317642df477782221dda4d0c5611342023c68e89490b2a1d9c17283db13722be24d0c3410372082c0ce49319342021c0418c0891e3044449848e991e2021c47449e39a4e021c64e468b8d16022c68749df99ba022c67e49dd873e20ba4edccad011235da4eccc530102334a4ebcbe101122d8a4eacded011233424e9ccb5011236624e7c2af044605b40c749cd876a06d433e49cb969602045b246cd85c2099a1b8c6cd06e1271e11f89c08aaf110c11f85569383110c4be49bf8886313a4ddc2d304f2114421549b982221e1a220c36b08820d2a4dbc3a90699242e48588370699257620d81069143228426c84d3077d256e26684f512b625741ff48a1873a22841cd49b3800a1fda4d8c4350b2a168c2ad8153068e1764119856b0b8f185c2e349af876a0aaa4c5c1ad0cf9))) (q (q (ReplayFast.packedGroup 6 0xebc1d480810a1e2b8c2b28c2110e205d21d7c705000a131c1c6838b07c60e7c1d48423196e11cc1b283af033a15ec10586e0875f068c0e1815102e62c620a2c38700ce07e41a280050c6e122c047843d028a182c04388af058e1b3c10287c103861eec172846d087a211465d8cff15ea0ebc68281730222176c3aa8793054a05f2305c145087a188430588451b3e386c45d8e148c17001431388451b3e38540b98611033a182c35f4145887a05143108087108a3402245c637070e019c0fc836909160b1c3dd89a7124e0782245c0670916020459f448b83f2019c31b836919ba131c0f0838b124e0e7c313848a8c6f0e1c03381f9000a1a4c04388af058e068c4988cab0e0a1eec31b469380ce2dc231bc9e31d7e32ba245c57d0aee084437087dd09160dca2c9c39f0af901ae3fd83cb039e01ac3d1407d842601f22c7c4c50f590e1e3498387117e021c5ab808700ce237c460858f136610f449381e512f639bc05081a3055222dc610458f934e10f43d681e512f639bc20f834b069a1e7c25a81a3055211cc1b3839f1a1218542bd83650c6e164c1f1858e91bf303c4a489309183230c4a48d02917f0e1c3498067117e230421e8949084227146e28e15075e12d4264897b1cde387c0d182a9116e184c70d86170bb616ba460c949181d22fe46f88c31262269c0f2897b034639bc05082a9184223ac45bc627116b1f7c30786bf01a30cac068459184a61e8a1c3c067116a10f40f088bf188a079421084b5098a063c1a68c2b05520e1c2c88614916b1a4c03388df118624c426389e1116e07941c5897b073e068c050857d0c4e3082349c06703f20da421e8693010e32ac4a487c183c23402349c369087a35544d9862183c2385a1b4c8c1010e020c60c40678c420da403386930f8205cc5ef469380ce2f9a310c36900ce18843828b8c8c4307e403389d686d3019c1b48ba08c3f189c310454d8b7e1ba42a6436986d2019c34989770c3d1a4e3498e568c3f000c4e7861f130a167c4ed469389ce258a30fc0031b7a172c6bd4559888617c2298c3cb0af90f4e0e180c90ff60f2c304857c86d3019c49e83d306d2257c4b389cf11690da603381f90a6224f400185cb0e0a2542033c55906d2251c1b48067172e09dc34985e90ab20da421e879f011e019c0fc884511c22e445ca861f173123860fc8db11b5e36d43dd82a911f5211626387ac8d27019c1b48b9704ee1a4c2f48d328d27019c0fc8d2f06d22e5c21e8693136634a2349c42111f612d426286928ab30da40338559046a19d448181731b0a273c6fc455983f2156442288d5939e2e12422c277087a34bc69285e9084223ec2e48d33096a1a4e15487df1a6d156669a89cf1b390da6422836912b61f040b98c3c86d30da42ac88d486330c64197455984ee07e434988fb043e273c0b982b3046608dc4ec81510ab225ac0d186270d7e17142df83370a990da646a89cf06d12356621897511a223540f281730ce52116033884491af189c40385290c1921de11c85f08c3f0d1400286270f760aa430f86208f7700143dd81a08c4317142df885d0c4115fe109817c80cf019c4a4857f0e0a07e443b8081169121de0fc8b62900f189c60587de8aff15fc4a480668aff15fc60b47db8c4e1712382c0050e0a0704196833d03de06722bfc0030b96308a2a6c4ab06390da662b808119ad019e0fc8003000a15fc03381450fb63942033c57f00ce10f40fc814503c20da46bf4145800a1c140a2854d0d410da621e8003000a10844b2841f0fb612f425b849106d2235a2bfc067087a07e40018965083e10841b3849108e612d41a6836507f615fc40385cb10ee13246f18de9047237ac47d8de705521f7a403c0031ae234f42cf89d28aff0f8c274839f0a1a000c2bf84c50752235c33a82330472058c0b888070ce623b43d1857711c22c1a476cd4303ca361a470c6271605235e23d86b712de25b41fe469391aa30b427388ec80cf000c00280670d261f6c47046939316061c0018005098e17ac24d838d08420e941d483a10a2210dc3ed893f08f6020435b8939126e0ff2033c1f900061a4c46b898f098e172c2f5849b071a0e7c1d4847307c60d944b0806715c20204577498f8006310c4ba88d10b3f19d42cf897a9317000c00287db188525860018c3b0b96291c0408a3091af000c4b085cb12fd1a4e00188d70b9627620a2c3450006001438281c10289151625a87de828b15142a681450d2525e611a815492b30acc6ff4067800600140e788050052019a4abc3a9071523f611988fd0b8523ce35b847a912308d4421467b8bf619ea382c003000a0704382484b93c22d9a33ec4c513c1188625584688aaf159c2e143b1865e18321d7cd07010e38720fcc1f90116022433e8b5883f30ec40fc89490cfa27920fcc1f9010e155a0fcc1f9112219f41d886211c26388453983af0b39188633e83b10ac210f4425834c8aaf07e4448867d076218844ef8d0b0b3a155c1d78d108c4318842f68b5c912319f431089c50bda38940438d0e8cfb0ec40fc82350cfa23cc20d81f90c420ec4448890302e62752479c1f9076208d433e88f2929710f4210891f93ba0d32479c3b10c4207e411a889110ef087c1108aeb087a23dc210467d800a1f2a310c621131e18844a589408c4318841d881f9046a21dc04481550cf9) (ReplayFast.packedGroup 6 0x1462343d7889a11fa14dc29b07ad208e2e28019010608bc06182e712b517463fd85d10a3a0f2c00a814910460d6c2548eaf05a5323e2ed855e99170a5433086650e9e007a132c29504fe0c9c1324c89844a194263ec01704b6058c0b2820d05a126164c38033130a0ee2461c017118531ee0e08af9033e06740b286ff040e314a63bc2a3030531ae00c835706b2101c5754c69869e03ac02789a70826014403d4c6580762132333c1a30ccd1a5e1da83488ac70ac434b40bd8ac602f2631c4db086123be05888ef12d931861d687a68c4b0a5c16840ab85c20c1c05543e987ea0fa2191c2c30c2a0c4c118432189ee0b7c08a426b8a3a0fba065c2cd04d60c240ce4073889e189202ac0cb00aa01ca0a1c1430cb90c7e18f8321064601c60388ee698bb0a9416845f388b2219229ec2df0a79154609e84f70be602b22a4c2150dc10dc62a883710a913166001835698af148409b4c5584fe079c142451782760fe428b805687d314441f44073880a01ca18dc31b02fe060c106885098a70b8418482d08b5b088421085ad0c05311e35687e50a960522621c44905a531062fd818c987f0f1439b4c3b846e2862212c4250b89274e5758358826704cc09b48cb9196374421f8c4a921324246ec491398e2244c63f42038aee08440e94073840601ca27cc333066e099a177c0850032115c06640af8a3a02ba029c005000203ac05d805305de274a1b7c51d09f21124169854b06dd238606d80e1095a2382285c08101d6036a08fc50b05e6047a519cc3b151a08fc5194c3b846e08d45204c35942e00dc4f948a7885e229c2194c2d88aa0332614c331053a0482611cd7d0562354249fc0bd086a107a066c0cd085d050e0a1893e819b050c0664aeb82862baa4ebc14313ad23be0a188ee91d7050c47546b982861ae235dc1430d75090e0a1824291db050c47643c982860f22364c1430d9118de0a186369377050c4dd48a182862282426c14310990efe0a183be83a3050c0e84461828611823f7c1430fdd1e360a1878c8f37050c3cd44a38286128a368c1430da11b2e0a186ca8e17050c38546e382861b8a3a6c1430e991d2e0a1874a8dab050c36a473782861cda00fc143003d09e60a182788a97050c2a54c2182863aea1a1c14306850b4e0a182d285a3050c1684c1f8776307c0008398983f0dd41dd83569837050c1e1835b06aa00041bb83750f7a1f9416984fd0aee15f460cc2110dc1305e0e3821502c1252603d80fb1291302e06d88e1853203f2082c1430112003c1bc848706ca04141ac81fb0a9e101c22488e096330f0c356800106ad2c5636c84db000a0e72480c2a902e9050e0a18900960f020c0894af983820582463c23702a51ec61638230867b0b1c0db4147887a24720a1c8c70286051a19cc2770bd105261e18356828f0ce40a4833d028e1ec2196c3ad03621e9a0a1c33902860cb40a3836101b6037c043827e95eb0aa4117405f80be3bb2575c45d08c60b4a570c20d030529ce280846a8eb71d6c18e4a7188ca170a4f1c2530b85269e00d8177134e00d24eec4a701f11b2600d89870d920592140c281066a1344281896c93b70a043bd84510521276614f886e894f129c256842e930b12b44c249d78942140c16949d5861e0c2419483270462098a099c31101ba04ca4b2c2ed051904d64b280dd026913d620383d907b6141c2bc44cd87fe13d4266436d86da03fa4d9c0c51365274e08d800b024127161838284938701ec07d8209033104262638108937f001411749498412067220cc419129126ce2068364936306e40bb8160927f094c49f49a7841e05824d1c03905251146228843087930a541e4498f887e25f2121c295115e090c367498b8c4e1f7c307851f09f21372090c0bb018214140904985816a03e24bacb7717a2132c5f4496f92de25d426384c91c6925d671f84cb1c6125be6b38d61098a357a4b6c08b086123be42e88ee92d700ec0ce496784a6057a3f6c1b70fda0a1a4b2c0870269258e00286ce92c306f40cf495f88320dca4adc50b0241252610b807a927f1b4411749398b8a16f425782a1063924de24080fd01b124c62bd857705e2249e281828c9247115421746bb8d760e6a477c4a10d7123b627c84a10a360b4a066c0cd06b123ae3f18ebb073923a614a829b0b7d03361ad80cd0861238628e82d291bf0f141ab48cb887626fa461c26102c5230659e800b142d016e28b805a8947128c413425b802e096a45fc01711dd013e007804e90e308cc06047f3841a0bc40ec47c185c60b223c9c6270c191d9e0e088508d2710f411a897c8c6f00dc3b34155846e0552310c4ad006501ae001800500d5182e61f8d928acb189c2bc45318c4e15f2287c13d027e026a245c4c51cf50ebe0e1853086d3108421a822114e2180a0a2c41b028a25241b443878c4e15da1b4c067070e0ebc4988369000a15944748c211186232c26481730fe605d21b4c067070e05140fc848b058e0da43dd88ea8917019c61443af83f21c141b4414580ce05141c383af087a122c28780870c1610f421084c91a11182e0338145070e0ebc21e81e1091517fe31c85fe8a1f07843cf8e1e8917019c1c38145075e10f4615871d181d0ebe0fc8369075e020c4d38931098e159461088c302ea0e2c15483a90192248a1d7c1f912620da44d384c70716)) (q (ReplayFast.packedGroup 6 0x83c18c832f06561d7c18981d301be098452289f7022228b2049c3430ebe2632038c24100e2050409f80ff02f607cc074851107ea097c049871a81d31e2c074888e812704fc288825f0f3a13c4049831e83e71e5445180e981d22434056417b8e2e1e4444d8895110e100c32481f281ff0a3c07f86d31106039a0a0c17b08060504391873f0e861cf439c864d03e714442a84141880605040f987490e8a07dc39d41f3880615541b64071848201c40bd872d0e661cbc398872b0282089a0e8c7db0c4e16f4150804105d208942a3853f03e60f6418681d080e304fc12082630a5a01c4435870f10ce21b440687a90c9a13dc100407189e2024c038871310e621a440787ab0c920806181851680e3193403887070e1a1c041fb83030e2204fc288805680e30804147840500e1098e37d87830efa1e043c282270efd03463ed86270b7a0a8409e831d0a722c2c0684227880a07de288830481a3189c2bb80410fb61f442de89eb054204f409a831d0a7214fc174861303ee0f2c33080d103a5083e3a987510df21d543ab87590a220fd40a0825e83ef20d426e417b8dea1bbc37986f102f61bda0e3c62712721f6c2de89eb05420c742bb81c70c260e3c0f9883505c107ce3ed804105d2189c2de82a1044a0bf40e7826310ca0b820e3c13d0c4e16f43ed82a1063a14e4585413d8c4e16f43ed82a1063a14e42a3853f127227ac2bb80410c1e1e4c164813d071e07dc41083d8827b1f6c31385bd054201042bb89eb063a14fc29c860f0f2624e416482a7027a0cac0e381bb041a083c3e08035106a095411384dd0fc20e4c0f9413d8fb6189c2de82a1008215dc4f5831d0a7e14e4307879312720b2415382e905a20f24162830b0586037c0e9822504c2056c17e8b1502790b261e582c910ca13721d1cb7902222b42182c48f04bf1924277825e85fb14fc2a383d885c3184c307851f09ba14fc18e42dd84220dca16dc4fb09ba14ec1ec42c985d2073c0e882c304c5097e1ff86850a6904d618b801e80eb08441b98547063901063ed86270b7a0a8418e853100ea1f6c313860f05c215e42088041000a089c45b40418c4e16f425784b30a7214c403a879309f6183c020841b0af21f6c09a82550fa20b0c26e824907960f0c1c98215042e00d40f9c01d000d04d6313853100ea1e4c3ed860f05c2010409a800103e5089605183b904c507ce29886270af2104445b41358a7213ec20d877509b901d631385bd05fa14c431385790822111c40340418c4e22d431385bd054e010431385790a62104403a832b06e501d63ed825505c2189c2de85790a620a84168820b185a104427d82c9116e181c0008005017901063ed86270b7a15e402084730a62104466884fb00ea20d41128227058607cc09a80df16bd07de27d851d1d3d07ce25986a701c2148416940758a621f6c31385bd0af20b84150807504c505ee28883f50c92154209ec08d0ee901d62088373042a058400088b68083189c2de87db05420c743ed86270b7a097c66886270b7a129425784b3091a14c427d8579082215842d285f505fa183c444837303e608541058217027a332403a87fd0e8e1f1c38c8797051e010416d809302f501d632485350dca1b9c37584ff0cb6111403a87250eba1d5c3b2813f05ba0a3c0fb83050f3101d6049872f0e4e1bd4020840300e904f644b813d11321fe43e188170e7a1e3c32482dd051e0c141d180ac99a30a84616c31d0a72201a12fcc2d0fb6095412f85310c4e15e420885bd100e13ec16984a510ca0bf430784dd072622da664c4f109de1e5a45bc37306561a8416442fd85fa22da616c5310c4e15e420885bd088f14e42234c1d8a3a134c1f582d298330e041dc84ad005d093e19e824310a90926124824f05a104d62908134982b136c1cb46ad958a06c45c8440987861ab43de84088cab0eb4155456b8b2a15aa204c7730caa1024575406b8072004c03580068dc70324371860698232be42a4876c937f0b1c4df86ce8dab0fb41f5801915d631ac36a835a8fab189c1ab8531183215da37ec0eb092d043e00280011859012e025834d021e1f5235bc6b7183a33dc21e8d108d6f1adc60a844319dd1ade21f843b1821144e35b866c892f0004017413d828204f437e4447863a0cdc1b942a789660a9c18e406f89da125c223851300dd29ee0b98a7a98cf07945ab490982c2057c00b84f89197232c4848df298b7317c633843b18b5331e304877a93b308fc2f8493387760b4a46fc06111be24cc20489d88b7312ac2dc85670459331622a8430983f0fac60f45ef8cba159c4f1424d849a17ba661c08b090e238441a4cbf890632f622782d29967020c00c8251196510963048424997703ac06c4109827a04ec0844c3f807230fa175c11b05d617ba65cc255045932de12887a2996b09441178cb38da208b2658c51b09c13296041814280db01b408f857c993b022c0a144c3978e2f345e0895d17850b5613d824704510ade092847301c10a2616a821b0512130c15b4c97896212b42a3853f06b20f62450c03911410f2617083c888f30ff435b84788d97147420382d28a7b06e4168830d062e0682096c207066e0cac36540a7825a029c29e4c9389120fb41b249d988c20d3c26c839a90f72774256887b13b1322e1da81b10ae1311e163847f845e322c118444d8006) (ReplayFast.packedGroup 6 0x11943538772862318b418845f78fe217dc38e46959aa6356445d8c268a9f297c53288bb145d13866548caf1176302222bc08b0fae115c34a854f106a120c2704477811611544918cc508ee32c23a1c4350be11cfe530815914ad147628e862d01711cf652b8a6314b21cee0f286528e7335ec04580891172356c4d085e28e6712d40fd47319282240c49e472f806e214a396c1a30335114e1d484528e570e9c3954243858e090c117472b869a0e2c21a84b512d91c9e6a9885b1b0506260c4816e8e4b16c4655472383f216c2390c675029a19ca293c0d90a4e037238dc34b086a23f40a94601845e08b41fa82a90c2e1802015c26110a2028c01580908e3332cc23a4033801e18cc01980f10b491c5e069863f18d20a4a1eec54707b9103600783790c7e034c2d28481063212b41b28051134e1032388c29306f21c42048c4650122209a316c6fd0c5a18ca388c6fd0c661474316c213052e05f228ec0b900160c4638a8cbb09121472164c0eb0509095e38a850b062209fc12b8053117d0996129865d050e0fd418382c90c1218b409882ce809b005c12886d0805b002c28580eb05261c54188802d04ca09fc05d8337009a245a218c9ef086201043884713821e26621f7c3ef06c911be21a846e8e2313f427046d190de1b44143463190de0a1c1838285052e0a64318470f8e2a142c188827f0b77095c374445183f2001a1c0c4d108a10dfe1c0837e867b2154163833d0b761942386c39b0fc627c2383c831005d1c0625684a9005d1bee1f083dd08aa1124475864e872b0e542be46f9940a2a5c1d48aa28def068c4bd4479874a11e237ac13301b51bce37986f512b2350a37ac2b1055e362a379cdc91c5a0ad46aa4521828a07e40338e2282030f8c08042f18112121c1b281fb06ea148465e842e83b30bc40ec877b105d0bce179895a882b0ccc0f742e785ce20aa205c40b082a2c621aac7e10fca15ec178880a80e70d5403943418fba2c641a046f1811226d2235c5370a7211aa377c0050db11aa604488e10a4207ea1aac44906ee0d52039cc1f0d520f1c1f6807281c3302c07046cd9a0e33fc2ed8d0484d709ac0fd45bd8a02310a13cc27908550a862de831d06620a843bc45bd8b861b342de46eb811611fa373c449078d1b96355829105da161a369cbe317d218e45f346cd85da0a421c8c3ed07220e3c1e583bd06fa1aec2158003095a246a365c5870dfe1b32356c32b03b90d76356848308fa0f341f5835d197e0d52356c48308fa0f34354cc1f078e0e5a322c645164e06ac6dc464583620ff458444a38a36128c25088ed079a0dd41d545c1841a1702306c0131d8d11de4f7850709fa11da1e7c3cf075503ee30980fb0c19171632780fb0c89089e00782268187227c061437f86fe0b4a0ebc1d70fd606821b6c01506d90f361e08932816f1b7460e882e80e701cc1694097879a0dfc4cd4095886a023c1198097012a170c2e286a9016e1c82353c39f0fe11a160e085868d071154020448585a609e424284328d0309a4449833d06620bb4049465b86f2028a1fec1b5035a2c321e3c4d507f90ef61e383bd05a5193647a86498c920ad41588d4c8c933a6469d45fb922617ec71b843f1c8517ee21e88b0841f085c563820f17090c8620f8dee818f095411740ad815a031c19045af9906041c63f45a586b229cc1ab458d882e30ac6a884c5181d15ce1068c5c8aab0b041684551810e311a2a4c08715e514f622189d88a6b13542678c43106914ce01d88ee8a3f0f8c1c4451d81d61bf4019821302fa0ca409b451781d621c40a940c5800200cc016820901890c2e12a830a8a2311cc2eb44ff8c92192c2d744fb80123b1a27bc2330d02322214fc05d0b19016614f805901f911e6288849108f113c614b829d10dd13be21a85aa8967176c2e944af875a24a2252c2310c2608bc176829505a1127612682d1048e09ec11644478c2e26e2222c2b5032d105e20b8e290996384a20bc4c70992387a052c0a5009d101e263869a8803370c0438cca87ff05cc4634241873e17aa048c24101210ff626782d287ef10d402088ca87eb16fc2e284ab0acd0f5e49b80e08793001406e43b7959e06ac5c642b98bf60ae429943b1802e020c65a4393801e26121b8c98b0081074e2d281d286db00e446f4343837a14f218dc2a5063507ce20081f2863f15cc2c34319801e3062185c46510450c1604283d685ab021c16a43038036305a17bc25514e10ba600689b085c30af44b0424d81060932164c2e7198d0a3e27e888480fb1a8c1ea81cf100a15242bd4029882e00a403e4289801a044a131c01b18220eaa12fc3230761089e003802f007201e2112c12304121a0c0f742178d5a06ac0d68ad2841f06ac0da8ba4840306ac4bd41f7979207945ce41f3893a0dc20e9cc5b087e110c704418184ee06020e8c1b112f5071e10b895e82f72f545e383a915a504f6288813c82830bdc144413f84f210ca09ec49107ea01d647983fc80e32fd456a83b51791010602080710fb6189c2de82a100e904d629083b681ff00f400340fb8a4a2c2a074c7930a4a201a06fc6130a3e183a068c4070d9630843c9409399121944183827e80e3189c2bb87db00820ba42de82a10ac216942fa831d054e27ac49c85470a72123409e8135038e03440e883cb048203ec0388093006a))))) (q (q (q (ReplayFast.packedGroup 6 0x2427d87ef028a0f4e5e684e716b639e45d743c9859203d43f78b9d0733051427d8a1685930b2417982c9142d0bce512820113e50b2616488290a1220a45d1839917d90b261648b9d159608045e442c981ea0514164838f02e60edc5cd88c705e62ea21dbc3b7125e2b521dbc97b03562b642738ac885e72e6c5ab890311822cf40a98007062203ac1198361079202ec17983f4871f2e8c5f884e717690b2607a82c9076e0e3c21e83d30aee164c56c89d915ad164e0d5897d12f621f22bbcbab13b22ea21e9c0f5076e0e3c5688ba30c7a2fba1dbc1450172002c1e9857703562b5c1db8ac08aef002c0a2897b17fa0edc5b243d3801605145ab8ba9076f1a34188438f871e05cc59e85cf157d0e3e5748c510402321a164c0f5028a106c1c783d300020edc14cc24d04aa031c65c812105860a6416443d3828a02e41dbc3b707a614260b9820f02a10f4e21e8ad1123a2faa1dbcb4b167a0e66107897a871f010431385b90b7e09541c7853709a6201a1c7c627008211a428485470a720df44038365071e14c416e857683af00ec0eb435f8a721bd2136c081007d03d62c980f5007200ec13640f581ea0d7c0eb826d97c608165d083b712f5075e62382c7115e1b3c041820503de01fc193874f03ae08ac3dd826c86bf03d450f80091cf22d7a07ac0f500762ada07ac3d30c920e6c1cc83eb06be30745d9868312922f7c0b98a1f0c8203d43d746839742139c5f346499766287c5ef81730c921a0c1e185a68d0705cc4818c6f130202e2324c17300ce02e4320c903168908761f684d90439169e56787b917c10f4e3f7864107322ecc1af83d30c92048c03384fb000e00442d38aad02e605fc43086830f6a1ecc0e4834704d211b451988088b4f395c2738dec87a71fbc1e985a68d0729e415784e700463972324ce3d09ce3742320c3cb0b4f287c27d85211785072631385310aee07243ee45938b26305435a83630ddd164e2c98503000a169a281c6d90a06120c23e83bc8b4f164c14084db03f60e743f1839186c610ac42e86fb07222842140c4db114220e43fd88010a720a022c9c4db03f6010c2d385c50002001436c838106c2120c16983630b260e5a2e2c4db0b4e0e743f1836307da26ea2d3c47d11fd0a061978327061a22aa12fc00109420c8c0fd836306c2120c3f6839704be0afc1de828113ae167622c859388261c1c508450398c61b6426d84830b8a140c07d446f96fa06a60d28b7502822db45c08b7902e606a423780050b4e164c5b8454f8c821c72237c1730a9e2e0c26285ff0c2e1c7421a8b7104ee231c237821e8a9f10c41548b83093f13140ba41a982e616742d3854f093e18fc21a871d1a9606a46ae45a7828a000c10c8c2b0bee267a2cecb83098a05d42ff82a90c2e10c439e871d086a18fc324843b0ec211be3fa8b7e886305cc23741a5810a2dda0a0c431034a05046c08d571a6205cc48188d083e30aa40f8459391f6211c339454f828a353469d81e512f61c846b244e188ca01020d2c1410862355c0a08d811a6205cc48188c7186236340d28d630cb6298a0d2c1411b0234c40b988c71b1a240c61881730e36298c1b3851d195905060a08b6d08622de45c0817316e223ec33982a903be1cb40a8414196da10c42fa84e102e62dbc0f2818f12f605bc0d2814102a5138621880851aa636143a482770e4e088c154837080670de401944318862021c041800516da2de410c8589188a153c270458982e61844457454f810a2dd42c48c9f0eae07942d3837088ef0b1c237c8dd045d10c65b68b7916fa05cc0a98233045e08b4163826f02de07945b7408596f22db42378b750d2a10c43b2808501121382218cb7916da11bc0b9841b0d2a1cc45bc8b6d0b2605cc237871b06ce10c423b8ca11206302223bc487114e0d92218cb750be61164241848708621c92237cb6d0b2611bc17784770a9e15fe04581050c7e0de4007844910f61c1c05484f10afd11be5b9859301162d4c2438835114e11bc1b2459396ea164c5bc8b6d0d06167239cc459008116762ce869582e61a544818b7305de28bc0828c088d2b35341778a5904221a522cec17308361cc45b8817308a61d840a8823716a6068c0fd8487085e10d42ce834d073e2dec2be8531051e1d12341c85516da08cc3b04485811212122c9cb7516da164c3aa8b790eea106c3bc808501121ce40ac8cab12e21a0c270477996a607ec24384b509a210bc1c683e306ca12a4242837516e51dd669d8d3905de25dc612475596f2106c3b280890ec21d54650476596a61cfe0fd8487096a10bc353c38d086a1a3e1f1868f0695164e5ba859316d9084622a863e836f022c3138041086a16e42df8c89069a06dc1cf82c30a6215dc10882488b27164c5b986a714ce04145a946a785de1a9c2a7810509c11a9e34184550c7e1cfa2c9c08b0d4e1d945bc81730ec2054411981a316a60a1c0fd84b5051e164c1c547658c4e010421a85b9069a16fc1cf82330f4a14c23aec08b0c4e01042dc85bf1912169c0db475981be0cba3abccab02b2327a3aac23512791d4e01b814e80ef01dc445433b89a20cea0a0c21b12aa254c0a0424384861ec23a8c46506160f543b947499a5a35fc6a086591b011c0638087068e8f02044d2474581922c0a353c08b0b622dea24fc73d14d1060624f81808c5b) (q (ReplayFast.packedGroup 6 0x33c5ce40f5978e288c067c24101a502de26380cf016e27845fb865917f9033e2f684c717d605cc1c58421068e1c6a019c03317a605cc5ea812b173d00ce01b8032802300b400880370192217c154814f007e28645078235044100ce0a78a1c802300b40198011002a0f54351836701a61f542c988a517462eac6478ba8816f253c5d44011898e02dc5e2817301ea2f2c34d84211682286c21a80110a2e2d6a05bc4c701ea02dc4f08a2716ce00242108435106e1d840758870816f27845f7403380622e7c0198bb1055e01be7378bd6806700c40da402d806600b45ef81730b4d00b6019802d006201bc05b80cf04062b2456889f3158205cc1bc89030a3a2afa067cbb717d6288c5b1817306f214744818b48816f2f4c5d88b5d143a05cc1bc851d12062d0a037c03100de2b4405b89f280df01bc101803117d6288c05bc17303362652037c03117aa18f45e94033806601bc5f28bdf02e602dc4638bb2816f033c5f1406f97ce00c41b882a917c6081447d82c7176500ce016803300de2b245688173118e240c56b84e1157d01be56c8031159a131c46d88d90ac22b4456a80b702e62b5c1c5838d191e10841fd83e700dd00ce01680310066131c1a9839505321194210843502a618fc61d44659776240c5b38a270e222d321cac041086a07821a9c0310066131c14c84210b9e11dc21a863f142d0a660b98a21049b24b431f40b780820dc405b82c706a603fa019c1b517622d741268bd9118e05c40198a1c849b01042328bd312ee2d0a0dacbdb17a62f5c0da822f04620dc427b8bd8836b0aa41638e6f173d00b6018802d036a2f0c5658bc1178e080e1d685ea836b00b45e1802d00622f042638bc502e603d45e5869b168206d44638bae836b05cc50d80b9033711dc01e40f5925a0102067c17308ee0812016c02d019e2b3c0188acd0bda2b4a067cacf00622b342638421086a10ec0208ad6805b080c018802d0752033c0cd824d17662f840da8a1f00162f9c13b80f5043d09361268be1143e02e401e82c70f6208bc063867f052a0c4c168869706ce2d7c37e82130c65066e2638421086a131c0cd81731cf6288c5b1800b0a2d066e73d8bea832b17b45db40cf875200c42f581951766287c5af80b9007a2f9c06782770baa2f920cac03117be287c05c803d058e10c2062ccb904aa189c1fa402d80622f44101803116ba287405c803d018a00b4067851d17aa0d9c34b402d97622f6421d88c7083e05c4239802c819f02e402083710c4e14740ca8394818b00f4075800b049a0a6406782c702422f6424e8233087615a45ea81bb0336081c06242038062080c5a28acf17a2271c5f28551123a25f45f08233046a010431385bf0b722eca2a8c9c717ca10d40208e7717c1080e01882030aee15445d886931685080e01882030aef2b344228abe8407080c2a8c4c70f5a131c4f08b4d084217b421a80411691080e0188b43087a24745ea820305b602dc5ec84ef847e263a05bc0b706e1080e018843d123a2f541018bd9047e25f2101c04109de080a140c43d087631e2101c7df016f189c29882bf058e080a018c0b70062136c0fd8b54806302dc0188b8c81df00e42e28280816f02dc0778b528a9725ec5f140b781de00c45bb84db03f500c605b87ef0061011e00a854b008d00c601880b716e605141e6c4fb14250bae05c8a14816f00c405b8b6c83af2ce44bb8b78816f02dc0188b52816f00c405b803b03ae2dba05bc0b70062075c509829316de1f3459c40b7806202dc0ebcac3035625ec5be40b780622dbc2a88b708063106c0eb80b70fde00c2107c21d0aed00c60778a1516aa003c1bc8c1f19262e5c27388fb170a0aa401d8113138600c41e68c58816f03bc5c480ef041e02dc0778b88816f075c07780b70076235205bc1d7139e051400380ef170a2b140a280ef16aa285410e800b07922cec05b83bd087a24745c841d783ae03bc5c682eb0fde2e22175c0ef041f051427d8a1483af03bc0eb820f01de2e1c0778b89142a2d540078379010e324c1ab83c90799083e0778b8d01de05140918ac5142a2d545c38b8f1726083c00580eb049a2e5c14c8121172a08cc3e9420f970a07940a28345167610f4088820f08da0bac3b1420f970a0d344bd839f034614c410741d783ae2e1a2bbc3cd016d14962738bcc890328a41498b68818710d420e80c286ef149432742c9959e0ed45f040f797be24bc56740f58466012a077c0ef01ee192407b82c901de03d40a28c47025b00fc5108a1912ee283a07bc2c901de03d427d87ef028a2d6c5e28551134605cc5d78903168103be07b82c9043a03bc05b83cd14360b2410e80ef016e0ef407b89f31446273451040ef8592075c07b821d01de284450d8a1909020ddc510836502e631ac4818a0e81df0b2407b821d01ea0d140a28a110226120400e80ef0de903de164821d007603d40eb857701ee02dc1cf83bd079a2d6c5658bc7052606d473a8b4081ef03d416481d70aee087401d854706fa25240188003001e0f245ad4031805e00c407b812d02f915de10e803b028a02e42bb80b7073e0ef42f28abf168e2d2431ec1730f7115de01d814501720f245b08b3712ee2d621e4c48101e21bd2164c3c9059203d42bb863d0c931fbc50d463d828a164e51281e5144228a4273818f14320aa421845778072) (ReplayFast.packedGroup 6 0x1db2057c0af00222d54243808908ee07ec217844f171102be08e808b015e2e5c5c98b99171e2d5424381fb106a12d421a8175055208bc11985f1172a248c2128b88815f0474045812d17fe2da424381fb106a12d4057813b1246112c5e6836f175606d44bd81ab07162fe40d1844915b10dbe04580d701c21cbc4ab8ad8815f0e14057412d823a04b4218836e88930e7c0e3c57b038e01b2218c11d090e20d421a81fb096a022c4918425178a2f3c5e483ff920210c21b7c12d01162d845b28b6b02e618e40a982330c0104b61c2812d015f035c1b780ae825b2d845b38a1102e6190c6478153166e0d9c1198630815f022c24381fb01b620d4253854310f204b4057411d823a0ffc5ac8487011207ec491842f096a1a9c5d743ff823a0e141ff8b97173209dc11182b308dd0ffe22481731206215c1ff848703f617cc491842f096a1a9c5a0444996c22fc424382770be6178c5a343ff966e2d945b58b690be609dc288411d823a2ef45da8b871776176c0b9855f02a60d9c43a8b5907fe286208ec449023a2e5c5c98b951732115e13b85e0823b05cc08e8153090e02240fd8875046e10bc25a82ef0d4e2f2a224cbf1171e216c5f743b79722160c5c4437b84661d0a021c04306f60d941f1838c827711642f9847d027609542ab436f890e20d40fd854308ae04141db42f185de0dbc22482f101c105660ac8b9084230844508447781120414177804288cb07ec378852d026a183a229c0890e7d113e25a86a6884b1a3c1c644198752045a132c08b04c90ffe040851c857313ac15c43f38c9618ea134c34504d10f2629c83c883b31aac0ec422786f2089a1f8c1870c890f4e1e18930876f121c354435587860d521cac32309490e3e1518c28818b020c0624091812221421a0c6e106810e0628386e4815f146c05740a38106028a015c02b11850a561e1857c8517022c4c4413b810632e2063c083018d00460a5801081270a5404940578276015a0c0c28b03010d4e5b4817516c90cf611784f704610c461888031067700445c543118622004419a8145171200c40678140866b00445c64311800600440188a6f028a29ac2fe8140814b029431f430586f60d9217bc2a90a890ade263824d148d0a6e0338c6e853326a404389de850710ec520426998b6074c21e8e2684831404234420599e6257467c42039cf637f20f9cbe7020a2da20e4c65b142d004601880110281066e0cd821e831708d4481816b043d05a60d585cf02d2062a0cdc16b02a5042621e89b680230044084819b01122d840b9890310ad066e0088969021300c4008819b039204245ef817316be02043204109800607240a281f302e6042448189ca8213131c2f5890308420e341cf83f309da10d41f381090936054c1ad848f046e245475141f3978a033c51041c993ca07240a28003000a080c0f984c7084217ac21a839f06b60f4a101c1450006001426384210bd610d41cf858906b62eba0f9cb57010e2e6a0e4cbb5010e2d820cdc10f17a605cc4818b4301022d72087cbb101eb021c5ae404383f6121c26b842f0dea23843f3832918ad004600880310086287407a817f114a2844510833b118a232420d830503f6121c2428a2905de12d421785f307e2286c21a8a2705fe176c1a6855f0f8a11e41c640f5941e03d450c88a5120503d606b8cc31421010e00880f5021e04cc0218b5916c204761ff8b66808700c4008813316ba1ce4021865b096a2d6c73d8b62821f0044099810e804f2d845b4802716cd043e0878b6116d22d9c0b98c8f06ce080c27b8630821f010c2f980c704aa109207ac01101ea003c0cd810506f2001c1418b59021e09a443a81c90ea618fc2278449023a0bfc3838419166e2b04088876b0ed21dc43b7827704e207ca0e4c00f000e043c0828b59036e22045b3419b802215fc07ac19b01ea2d045d782350cea2f3207ac19b040a00440e48011040a1d4c07a82410532114c5604299846a121c217843512fa25dc568424196b22b240fd83a90c4503d6008820508a603d20e4c1b704820a6c0e4829885372d64157824f91f62da20e4c38103f6121c25a84d707920e3c1db8485071605cc1bd839f074e240c1b281c9176d09065a784e7167d06de5cd8ba312ee2cf20cdc011036e066c5ce8b5b05322f240fb86590eba2f1a0dbc205002206dc120819b8f62215414a824f000200dc16380d703361fb44ee832b02f906de0db8299166e2d845b4853d16cd0a660fd848709ae0f2443c41b78e5606dc5f58bf502e60794101826f02dd09065ab81fb090e12d426b83c910f20e2c0db83a7174908160088031040a04145ae420580622d0c1028bb1046a054c0b98bd2840b00c400880d7040a066c5ae420597822e7c5ae81fb090e134426b842f17ae0f24238897b036e06b45ea420391ba08b20bec17d122d066e42a8487025a10bc19e8680826707ec24380eb025a135c099412d890e142a07ac753157d028e17b8cb90536028a019c60f09fa0cd2016c26f056d0046016801101ea00ca095c8fb17cd03d60088bdf02e603d40958be081eb0044018802d17be05cc50f8b5f0012053c07a8be517ce323c1b383110c862d1207ac371055202de7378be280672e8401b814f143d00460168031002200cc05b8037029e090c09640b7816e03d40cd895d036b19645ff419b942e))) (q (q (ReplayFast.packedGroup 6 0x2672013c6c10af100960428027004a022c05880d7009a2d4c013802501ae02c4045808500e6013624381fb01b620d40268265099e09e2039cb65004e00940458085017e01cc5b5886316ad01ce012808b03aa009a012c027010a01cc24380890db200945c08b8316e22df40fd84b5142605d41448134804b009c0398089090e1b640128bff177227b46004025804e01cc04484870db202140128bbf10c62e6c1448a18804b01cc0448027010a183424386d90166024c01d80cd0512044c0fd8993037207040ec888d02b6133c37a82a7085e129c0124093804e01cc04484870db2024c159822304de1bc409287330219024e60384e7175901ce5a9802700e62d6404982b3049d024e5b48b6b09ce024c5ab40cd807625ac3328309082a032a05fc2891421024e013803b010a03bc26d8c650d6a0e743f1870507c20d8c280842a804f02140138093011602fc00d80cd0e261b445ed843517b208cc2f88bd2817f009c0498085009a2d7409d80bf1939024e0138bdb004e0214049812d16b9024e0138bc117622d7409f809317ba27b45ba40938112121c04280270c6e10bc5668093086a24745ea413f804e2ec45cf802709ce2dd2082cc4d0472379a042c085020a02cc039c07314210416013808516ba041450e407380e60d7460f800f06f20d941ac83ed0b7902c660f835d0a6a02c2059c35d183e02240fd86e7085d0216042813f01662da209fc1ed010a301c5ff8bab10c62e02042c085027e06ac5c98031173209ac37582110a6509ae5c2826390c62db20d5c085027e098c0d586eb0a6602cc15484b506a506ae045826b16fa2e9c51284fb025206ac56a426b811609ac1008863079a2b0a135c08b16ae07ec25a83ff1745098e0f6813f010a098c5d680b316d5098e600808b145613ec1008ada84bf00ec05c40b3810a04fc04580b30225084615484b502e907b609f8085011607564268c630db2136c12f413f804e2e2c0138bd7010a04fc0fd84b50116009c5ed833b17ba0ffc5e9413f804e2d72099c2a903d90216013808502662ec45ac80b3800600040594133810a000c000802702662f5c5b280b38d7613542678003090e1bd421784a701660f1c1df801d07d60c12099c08500060004013813f17162e5c4268b990d7604cc5b6413f810a000409f8003000207545b484870d7610bc5f884d502e61bd448180b3169d0756001800103aa1aec25a81750566284c5bc800b12ee2ce20eac003000221345b584870d7610bc5f984d512ee1bd40598b50827f009c5ae8bd312ee2d0c1498a1c826712d44f4408582662ee40998085170e2d640448ec702262b241008b9a826702140998b550112044c5c28b6d09ce2e5a099c085026604fc4b98c0102262e9c2ef8bfe827f04cc09f808903aa215c4488b5283ab02245b5413f810a04cc09f81130e762dbc4f68baa827f044c5d68b8309ce301a09ac2b116dd02160138bb10266009c5ee808513da2f6a099c133026a136c0fd813f000a0e743f183910d6904fe09a84db03f6318c36c847d090603ec4eb83eb072e140c207859c826b009c19d4133804e03bc19d40af86ea0f3a021cbcd16e6139c5ce4027815e009c02182f1004e022c0578b69026a2d9c0998b5b003603345b0837b0da104d60458143001a2842099cb6516d2009c021808b015e16c45b1826b16c20cf44958b568087022c0578385009a010c096813b028602fe129800d026a0a1a021c0af009a022c5b48b3700862d6c00d80cd02861b4421a8b67046617c45b0404396ca2da45b586390116010c05f8b670cba094c2c8828715820c1c1d482fb050a0cdc27888e903de259c0e0857518ce204205fc443069a0ea456086e316ae218c5a9404396c60d842c08b66804f02bc05f8027090e02240fd84b509ae1bd4253813f0266010a013c0bf015e2d645b4827703aa2d8c013826300822d6c21a834d043e0ea411987a31581009e5b4827716ce009c23985e910ae2cdc219842f05de12d421a842516b5075605781d516ce098c3918b5a83ab17a442b8b370b620bbc5ad40bf815e0dbc05f812d042102fe0ea82a1017e114c5e640bf890e022421780af08a62f3c5d78277017e17245ce40bf8382286c00682e902ca02fc35f42a196b22da45b588fb05662d4a0eac36f015e0a8416c8453179e2f345d7827703aa2dca1b7c0af086210b405783b906de0e02216c0af085a10c60968b5916ca2da45b58b6708ae2d82216c2d90773114c5e48bcf179a2ebc5e5863904ee12cc5e242d996b22d945b18b6916d62d6c13b81f905b10e065ac8b6916d6177c5ab436f8dc62d6c5b58ac10752045c5a94361811619741298287060e0a1419889db11d10b6673d85d7096a11cc32b842c8543006c16c845507021efc4f7842b1d5e0a82178c0d70116121c23b81fb01b620d402684d104ca09e6253847084d7022c42a87b1058e0914142830f1005024e243808903f6135c37a84a70266024c23b88788127189c0498464826702240fd84d7090e1bd42178017026603b405a81b48127024c1fa426380360b6422a83b90f7e103c1b08278836b058c5708164826b07ec09a8cc280f3006c0e0826315f215e410a86bc809f0de4069804f000e104c02880788277022c243883510f221fc254826b06c904b604484870036041421982f1019904760e086e309ea) (ReplayFast.packedGroup 6 0xc2e26285ac83b707d43f7830b03b50c1e16380c683b700ec0fe8409078a03343f581da84870c44121430587a2118c3b9430198360f4c1a082870666249a17dcc1f00761a841aa42f1898a1a6a16cc0d1198107ce5ea8bd717ba2f4c5ec81ad0b2a07ca169c5e714f90a1e3f0840b050d0b161fe83f11bdd08966e3843b1b95076e11281a080db00a4036403f807e2b5a016c2b30992076c016822280c32ecc0a28bae808f001403083c5008e0e6a12fc25f00850a86328822a851f0fd4304870c850f0a5416e87e084f303446d4426581a2370212bcdc7038e377a078c1a91b1d03460128b8d01a2095c0d48265142a03c42638b89028a1d4c4ab8ac484cb095c0d48a15019e03c6078833b04af00c4078c25704f2095c07881a9019e285212bcb8b01e32db40788265173103c6068803b04ae307c50a8379001e1fbc0898e7912921c0440f40d181a20cd414340d1851e2e2c0688b3b087a108426381a881a32e245c28b5505420a1c12b8a15001e0de404380d30c7e013c07885a501a205660ac8b9681a30de406842a197160a3e0188287970a098c5cc427996762e642c78b8881fb03a450a40218962008407e426b89923a0a12bc257142a00c40214257804a2e1c50a804316da2e6412b8b8d04cb2e240958b3a84af1fbc59d8b8d09920acc7418ac4849f0e1402141dd83fa0772124c015084d089635682cc843f10ec48f89e0838710ec48e40e18a72148c29580e080d3070c1e58607044a01a2108c0030bf1077606687eb03ba198419582cc83fb00ec193833303de1b5a016c02d021907ee124822c83e718642b640c981920f2c3fd81c3010b0a3c2be4077838e02140088385043201dc5158a2112ee17dc00c8a0e83e300642fb408583da02141c2821900ee28a2042c1c704ee0e1410c807703e213142e487f111f639ec1d482a9056630d452b8085033e2ad40e18a0283e30e1410c8077002228aa0f6c385043201dc50d41d9887626da02dc05b021907560128a1e838f00940cac385043201dc50f417b9cde2ab207dc0e70135010e07d804316e104fe0d48d56825b10fc43b40fb808601dc5ba40d1812e034203bc19500ee03a6007837906b2034c21a80e88153003c1bc865b08b61c1c209807b066e084c33480a881d30e7c32f4077825a05ec0ca813f00ee0ea402b89b707160e2421d843d096a10741f1872906ce0d940748c051802071c5a840e981f6185c64581d5180603a45fc41d584ee07c447d407780862de40bd804300ee046602b8b8280ef06540bd812d027e010c03b8119069a10ec21e8b0315be2c040e3c6f710a104660968043032a04fc03b8b5311c623941d083a5074e2bfc08c8adf087a11043d6841f069612d425e847306ce01d41b2833911ae2c0a08cc02500ce0034003804304ae2c1423988fb0b520aa41b88b0280ef00940338b5300ee2ce421e85e7069a2dec1cf81cf038d01de00683c9000e03ac12b807708e612241698119127d02de15880b6835709dc2eb4195804a010c5bb417b808604b40bd819503562b0c0848b388357010c096813f004a05ec033800d16a603ac38784730b52107c21a80c10466098433a8d90832b0094033875316dd05ee0128b76827f010c237413b979a061c33a823302c605c40fb8672825b010c5b94125875a1fc206dc3a90fe1010e0218bb1008604b4007837901b60d6421a81350086036c0968125001e0de41ac84350276003c1bc8359086a034c20f842108e612d41b283df0a52185415482c511f608846d982330dd21b2209dc011026b10842648bdc82671c5c20640d18a02116c068862708c20d9428d80fa825b04b40218bb0825b010c092812d02662f6c13b821f046600940338753171600340038165007a068c5e98acd17ae26bc5ea413397b6004447d82b317b904b60218bc0825710f43cf4125939e010c5cf40db808602c60128bd0808702c40678042816300945d980250162010c1bc83ab073e036c1bc83ab073e0e2c1c484b507c607cc1b2827711f611cc09940b1808602c4012867101b725d41c540b382e61c6a02bc65302da1722021c057008602cc09280db001a0514003803d098e27842108bbb087a098459f41258166010c0ca80db80862eba059c0ef0087015c00680db008602cc0128067000e00f411984c713c2049433a8c02824b08cc26382610842087c21e8277169d010e06d8057179a09dc006804318f619ac01e40db8166131c02b802501b6019c2f68bf90716139c0bd87531749036e263800d178e172c1c58b9d075a18dc56540b3804a015c00680bf00ce001c059803d046619d45f3403d8f4605940e0803c816700940598be912ea2f9c4f48be28167009405f8be717be2f845f188fb01660e9c15484b503fa15aa059ce7b17c1015e01280b301b6015c20b80ef170e2efc5da842102e61fc44f083470e362eea077c0251765015e05980db01de049415984c70e3e1c743f88605044610e421b83a10c8e145418080570219049606d80b3173203bc2638bf302e610841c589e1068e1c6c60240ef804a03bc159812a81df00945f440db81662ebc5e689ed179d02fe0128bc2816702c405984c7002202fc06bc9e1172902fe263838b084210d41a38041076d02ce0088b888163009419a409380262bc2042c1730ce605440ef89e680e71654427404d82ee)) (q (ReplayFast.packedGroup 6 0x5660f68219049e056451142879186098416b41ed803207b211bc0bb050e08641278236851729840838a66850f0864131c24f142d07762e58a5a8177005c0ee80bb04c6019c08940bb81762da45ab84e716a5098e05d825b80322d6a0eecb5d0177020400b82190176097c0ee40bb8102005c003801904b60f2405d823304c619d44e78b8084c719d45d5425b942e08de51484e71425089e0218a76817703ac040801700a6030405d85050d8907d600c8a1a83e3010c54941dd82262872019c595006507361c7818282b317b450940d984b60ba42dd82d0816b0204075801702ca1e8c0e681208147230c1308627008216fc22f854d063500ce2b684470ab500ae0a28cce804700cc30a401985de008c00880c501b20064011802b0e3202d450c40198046028c00c820f01b1006600c845d0f7d05262fe8a4481ef010c50e40d98e32010c00c8a1d142617f450f40a3804600ac00c80a3016a0364514809189ce024206cc0230056028c50b80b58daa02d431f8379044e118c1b284d906ed02d660f8c1b07862bac26c8396814702d40518719008600642cf8a24816b1c640218a2881471c6405140a587aa073c40286ff0af60c0c0c1407983ca2f8a027cbd517ae0744566402385de013c015804f02960a2c01180a500f202d41318043155501e612d8305051a01e205ac0a5009e052c145801902b22f52052c04f00461d2c3a6829f014a00ec3a38a10814b02d4052825e809f013c3f78023009e00ec06c840903b90366027802300322c1a05bc5eb0351013e05b804f16b902de06c80b717d20694338811681b307c40278d1f003217f40d440b79422013e05b8081009e287205bc0b70102013c50f40b78102013c00c85fd0352298a02fc1c71511008e011856100be008c05b814901ee08dc10f81f5073e010c06c4237829203dc0628019050e010c53d8a8302a60b1411b85f71bcd0b160f88dc4850f03dc0a4821e81ef008c05b80f68293008c3a8830102922e840a48019173e17dc5d641f3835235120a4c0230ea20c1400c80f7078605243b98931050e1b84199828c81ef03140f980f700320b144978acd0bee2b6a162cbed04022b420f9c1f304f72f8c5f4886316ed07ce01186a300320de40e4ca1d0bfa284a011c02302960a2c02f41598bee2fea079c1e10f3e37aa011c0c5004603cc0e487ef142e0de4069863f073e10d436a836508e60c8420f83fd1bee1e9c6f940f3818a008c3f782f306f218fc21a86d506ca11cc20f80f6816b020c31f8159009e03cc05a8051845a271411740238046014405140d995061fc453b40a38086285a028c023008628ac02b8a1880470314051802300a203646f78df71bbe37cc58682c518c1036600c85091bc217dc6fd4051818a0144041804f16c6020c02781ad00df25ec5b2404f81d6013a028c02305e60312011c0231742008c0418019142e02e4028806f035217f45ae406f9bca17f46a2402380462f8401180c5035a152a011c0190146031403781ad12f6008c5be82b5180101461bc86fd00a2034a037c06f0bfa07ca037c1a91b0d017e037805f016f0f0c0fa830080bf2d8c037805f01021d1c38b80390de60b541198221176d017e00c808302860c0402f406f80de1c640218a1080df1c5c13d80d900de2e8405b8a1880df285c00c8a19056217dc03742d580320bea13dc71714550366040801904a2261c0da82a304f60b5406c86a501b90a2e062802b05160bac3a681a30e960e7c01d802b0e8e2dac3d38bef06230aac5fe42fb85ae261a175c02b0516006460f86d505d60de438b80d30c7e16ec3f7839306ca2dac1cf83c1086a11740bb847309461ae403d8497016a05940d187a7083e2f92175c5610056017c14580191456286417587ef05f62e82175c01901222464513409197022dbc2cf8b7c805700ac04842d7871e06d2145c28b05ae2f445f48b5f04da2b3c1838b7685170bac188801905150c4600c8bdd0bfa2e0a175c26305af0b5c5af82d700322dac2fb8b5c85af158402f82d705d50c1e1d6811685f70ac42e58e7115f90bae5d08bb317d22f941588975032d0b5e2b0801900be1c5c515828b851617dc5ec82b992322dd2145c5f71761098e00c808304a2261c049838f18fa090e160822e80bf00640418251048605944c380d300be1704117409190a2230c048820d18ed090e00c808304a2261c0da829706520cc41678228844f089c1d5877308c60dfa113c01907820eec1bf89d2843f009412b403d800200f2027c00f009d076e00d86ca82830b5c15c40f1828203c20accc1f044d0246130809081fb009429040d7851624d2033c02500cd031606280251719031606b803106a6035c0ac80c501fa2e2420d831104860b1c1838037045e2cec5628233087a25f45b6415981fa2e545c4835501ad03f607e80d7867a035c5c48145018a05645c5803b05d5056606b8b99098a03145c48957158a09b45aa40d781ae2e6406281db0c5a2e2a06bc0c501ae2e2c5ca8159043e2e220accb9917262e5417d8b91171e18642b58595073e199c2b640d79732131406b8b990fe20e7c0698a14818b0cf4131803106a6098c5c2834106ba00c419d80c502b10d765ca8b8906ab00c419d894f16d90d4e0218a148683098c07ec03101fa0cea131cb851732098c5c940d781ae2e2219ec0d11725) (ReplayFast.packedGroup 6 0x285c00b8057141e27cc0ea843d123a0d2c2108a1114460d9c25a8a2919262884273812d100e299202bc025068a005c02b808f13ea27fc2f38a05141609dc2f48a090082189c503803d0dee15f2047c017141e015c2fa843d139e0d2c210841f069a0fec248850d07520ecc28788cd0999015e0128017140228e455083a9156209dc083834d0bd22aac21a8041155d014e50c808f142d00f617e8240805b0ccc171815c802f009401e802d01b2005c12880830485005e0168017007a010c01d829304b500f600c8a1b002f00f40418017005a094412180d8807b005c016803d0e0a097a01ec02d002e03f412f4017943e00b40a2803d04a2005c4de822e807b00b40a2803d04be07b201ec057005a051412f80170146001c05d8053007902ee0a2802d00ae028c12f8a1d13e6284c5118307145502d60dc8161040e066202bc017058a00b2029c261002e070457c86e30d8608540e6404b86e61af42a089650e0500b61d8802d176600b4051828d00ae2fa2016c053005a21440d1804b12f62ee2025c053005a098442880a30176012c05a40bb80a6028c047ca290bbe28aa029c02d16ae21441308a170097014c149402d8032012c5d7804b04b6012c051801901022f3c0168b72809704bc04780a3009602d602b8b6a8097005c0a2804b016a028c00c89a301d602ec2d484730dea14dc29c8467017902ee0a28c05005a2dfa05aca190096023c1c280a3002e172c513843b13c216a431a84ff069a1434274849107f6065449284cc811f028c00c808f1b863734112879f1a71023e05a808f00960514306408f811e02d605180191bba332c040802d1a75023e0a280a3002e2eb404782330176058c0b2820d039a02d45ab40bb81462eb45d4843b0f3e0562047c221175219ec4f0404b802e047465280bb011e028c08e88510096073c0d180190182384c7048e291c460e9c73d8c410ae1030605d808f0146047442881a3002e172c611818c8177023c6ef80191ba20474428804b039e37bc1d380a3040637da047c0a3023a214402581cf0346006404780bb1762063432686f3074e17b43f88d5c8177028c42881a3002e006405d81450ffe172c11b80a314d102ee42881a3002e1ffc2e58d66811f028c08e88510096073c00c808f1b8637146e6848b1b91023e051811d10a2012c461820d04c2005c04780bb028a0304151823703050306060843501e7078438e8d4a8177028c08e80191bba07142628368811f028c00b808f199a25fc53b80eb01822dd421a80f2809702ec5d9811d10a2068c02587ff0395012e05d8197023a21440d18261002e00640478b0d1ba20ea44a8804a8397028c05d8197023a21440d18261002e006471f8b2d07523454040804a8177065c05d811d10a2068c0e584c503e21ffc021895713f507c60e5811d017621440d187ff04d9072e02180a3145502ee0cb811d039613144618851041a098400b80bb028a1c7421a80c10546060c075895715dd072e02181f0832f089c08e8851034607d43ff8bb0823b072c08e801704a205940d1808315ea063208ec197023a2eca0cbc1cb050e065615880170b4104760cb81cb050e047433e8057032904760e58287023a0ae43d182330d3a2ec215ccbd9050e2ec415c8bd4850f0a1c0518be8850f065c0fa80a3180a253c0518b8283eb028c5ee41cb876204740e581f51b8e0a1c3d18233108634fa143c19703ea377c0e58def074e377c101c1171a7d07d60e58197023a07d410184c5050e27846e542878f4608cc26289e11086351a101c4c513c2080a0fac1cb023a379c6e281f50f4608cc4218b7483eb371415c8de2839704740cb80a31bee028c0a282371505065e1438197003204740e581f50f4608cc128869d175d07d600c8bc30032005c26287f103ea09440b281a302522dca0fac1f51c1e158c72141f583ea2eba0e5c01901462f3a0cbc287003237440518ddd098a376408e81c5032e16b46ea8cb71b85071600c801705520b54041825102c6059411481c503960a5c168827d19950b5600c80a30c990a1e00c8bc083eb0ac42d641f181462a0a08ec3b103e204740cac043151904760f88195023a2ec40ec804313f507c60ca80a303ea0a1c0f880571ccd07c605182d503e20ea43f880a300862af216ac043154d0a1e0ca81f5050e028c02b804315650a1e051843b01ee076438e80431419095e0218a4a83eb07d40218a8083eb095c051843b044e076438e8b1083e3015c59a419584da00640ca80431535065605d8019032a010c54a4195832a0ac4185801903e1065600c80a300862a7a05dc019008629d2051c0250762028c05d8bb2823b010c54440a3814604741638474823b028c00b811d058a02ec0ca411d8176028c31b8043002e07d40a282870086006431b801705aa070457c8c7b007a198c10a876d023a15e431483d9081e0d9423985a9177507d602181f485ab0b545db42c5828a044a051c3b1014505666a18d4703862bea051c15901760a3416280a3025f05145dd8a190b5216ec2398b590e2a03ac285827f025e1bd216acbbb129a2ec2162c145053f2edc50c8237159207445dc428d81762e6a136c01900862a120acc019017605620cac019175d05661d88bae817702ec0ac8194846f13ec02141ed84da28420acc0bb046e07b410c824f02b21d9c513894f1425)))) (q (q (q (ReplayFast.packedGroup 6 0x22741198202822f01e4094409b822e0c7203cc00700f2026c3f7812f028a069e1138bce825f026c306800682031834043820c81630d3442c84208137040404d825300f202c40978003001a08bc1548e6f157504be0a18087028a33ea058c0790202026c12980b10006003411782a91cde2892058c2530432050c0b28145034602c2080c1330137005c04d8b51002e2d2c4318b388137005c0128007039601ec23680790202048c5e78c01180a2b6c5c18b6b028a10f44f081e50222130425d83c9025e063c4bd834d0696026c17f823d055a069c1fd83f31035040600380790396005c012807b044e10f43d6850f0f3e107c1a6834b096a12e425f8b7d120e0e7c1fd849103ca0e5c0808074844f2f244318b728397005c50781cb145508360a28a48839701e40e584c91425080e2c38987041a1a1c198818283e30d5c755835a832b2b5c21f8194822f14fc25582910fa101e603c825304320754006814302ca021c0d1897b0d1501e60128be9004a005c5a28025000e045c00b81f1068a11b403c41f19cc2218c6bc407988861b1c1b381f119261b4c0918079059620720f8cd0f10c6329a0bdc02516bd045e0038219022e05ec27d87ef120905ee01287ef1529045e0038025002e07540f8807b801a307c02dc3790c7e169418c84ad00f5001e02d8b9f022e016c00b800702f605140a1800d1462001c08b817b028a050c006805b0b1e2a0a0bdc05b000e03ce012821914f200344a18142800f05ec02d8017004a001c46580f282f7016c094c0251741045e02d80071bba045c10c84010286003453a4117804a374400b88cb0e3a373a06bc0170286003451b405b800e016c06b8117025205140a1800d143904a60128129001a2a82094c2190532050a08bc117001a2a4a08bc219132e050a06bc05b000e005c094817b01ae05140a18013001a27d406d8a4281af05ec0128017190a045c009859101ae0e9c63f4117804a005c57383a901ae003451c40d78432050c08b80d682f7005c0bd800d146905ee10c89ad028504a602d812902f6051421e8143002600342c789b7141905ee094805b004a05ec00985910286021c0fc8d0c82f704a402d82030006094c11782a9001a00940bd4203804a08640a180871276345420c89408253016c003812904a6000c11782a9001a39bc54c412984a608640a18165010e068c67d80b18252267a02dc20300b602c400b8281044b10840e68bdc840702c402d80071c66005c0128c6d12de1a6a058c05b002e02c41018b4d0406005c33e8b50840710f4101871d1809080e21e89e10e3a131c5c141cd89922dd2058c05b000e02c40b3c017168102c65e582f1179d016e0128017168a001c0e680b1040600941128e6713a239546bc811702ce028426582b508820e9402d4225888600941a5834d074a0e9c27f8bdf06d608943d182330ab22f9a112ce5f1aea132c15a816700b60282101c02503e338fc6b088631c7107360e6802517c907360588007002e009405f8b45088600941a683a9159d0586221834d07522802016c2450dd1001e09980070036009400b802d02c202bc0fa8a7682c3005c003802d004a006c53b83790c7e169418c84ad09420732016c0250036005c0168160839b269c4d9416182c2001c00b8a31150613140e2c69b15010586003801b004a005c53c802d86f216942a381f4800f006c00387b704a6161c0b085bf0d56034c0164007803600940e681f1143a073400d802503e2071400341ed802e283a0e2c1c51455073600d8025002e07b405781cd03eb0de431f85a508d612841f741ed8036009400b81cd06f2034c2d28547192e0c6403dc9a700f5073652580070036009400b81cd06f2034c31f85a5073e128428f8364839b29540e2c01b0bed001e099800682c30a943ad413384a6161c01680d30c7e1aac2a6402d80361edc1298587041a060c19487a1005a1aca003c0070fb200940e24007804a006c10c8161053233f40038133154105860b081d5003600940f84161804a073468a8161194d073601281cd164639240d8897b1c95073600d802503da07340f8c1331cf1073601281cc83db009457b8d151a220cb468641cd94022abc555832d1565072e34d8a26838b2ddc4ba8be517d211145f041b98b0e17044c341999bce37ac44e8de2832f35042f88d48832b2b442f88ad882c3132c1c5839f0252068c18f415d875222b20adc20b18a50566168879b0099029600980a4805b0b3c19882cf049600b2097cc070be22fca096c2d10f1a0132095ce4f1cba320c2578d7a82332b1c5d2891d173902460488053008604641bc863f002e307c5ab8bab192609dc2308ba90bd22cf208ecc9308c104660488ac7002e02440128b3d02322e845d281471739046600b8091167a046401283f71742108425a8bab04ee23ec2f482a90fbe2ea208cc01701222cf40488025173a2eb45d080d982562dba060c02b19950246029800d0182010c414809117020abc56c8e7117f10306060852516e5030602980c1004a003400b85cb15862ddc59c8b8116fa10f413b833903a210841118b7f05ee2dea060c053001a172c08c40539432014c50b40bd8bfa295a029c0531436006c05dca250b3e28a2051ce3b18de0ce471e408f8c4e010401e8531070e056c2df84ab08d2150416e405787861cda029ca1900a6) (ReplayFast.packedGroup 6 0x283c1018233144606540e88a248053001c01482c70066012c129822f0d6626fc0028003061e02d431287b68097001c0148033058e008c025832f0f12037a025c313062e258c3d84033849606f43f4402f915208c2014c0070432005c0198253009601bc03c800d005a050c3db8165000a021c027878d05861acc1fa811f01361d6c4f18669005201741a7802e805301940148356813705142004079809629dc00b8033009601bc03c8143010e291a03cc01b14ea0b4c518406f806603cc025c03300de012c0a281430026003403c80d7087a2a8c48e89fe80f3001c0a28143001a01e2025c06f0066009410c804b001a026a025c06f004a00cc10c804b0137050c0fc894480df01bc0038025098501be019801b0286021c1298587034601ba03cca2912ba288a019c007004a005c019807901360034016816502c6013c3c6802b199e333409a8c9e813701e4012801714f228c40978a7680f3001c019807901360034016816502c6068c027878d005625ec681409b80f200cc5528e6f14960aa40f34079800e00cc10c8079001a00b40b281630346013c3c682c3005608bc04d814512f631142fe82048137001c012897b0256398a03cc033015e04c403c8017013502be012804b02c606d414b84e5149901e6009816502c606d40d182970c5e0632027c6870b820c9c62a822a80970094009804a8067001c119824b048a045c019804f025a00ac03c80171a0a304c21f86cd0b6501e61258245022e013c0968033001a08cc012801700f204d40574079800e00ac012801702b601e45a781070bf60784617415b800e009400b807902b6041c2fd81e11955056e0ad8d890bce3592015c2c30055056e26384070f5a391a09ac5fd11960782057c1351849013e0278017022e009400681cb0419013e01981170466013c003800d004a005c0e580af12ba2fac0ad8bf6815f130c6018ad903862fe2019c117001a08cc0128017006637d46f98def1bda37c42ca85db0be210d446581ff06b100ce08b8033004a08cc5e88007004a005c2d78025000e005c0578079020e394c72d815b8bf617c2095c59b1cb102be01280071cca395c72e8e630b0207944bd8e3d0d12162a03cc00d015e07d2019c117001a092c0128017023600cc6278ddf1bde37b45868d3f1be20eb4088859503960cfc1ed87868067005c0128117001a08cc003803302be04ac0ad8079095e25f40e585fa8067003400b8033039638c20afcc7f19020744573415b820e2c9a095c12b165504d66a3843f032d045e08b801303aa005c09a8a37148228bc4a785fd146904d60ea8233026a2dd45538a77154a1a6c21f88f71cdd04d60978131800e009414584c70c3a101c3d68a9a825f2a042038a56822f07541198017022e2dd451b89ff131e2a9a08bc1d5002e045c52b8a31098e071208bc007004a005c04d828b0c3a089c2038a9a813728f44fa81d1147d01e66ba81d11aed012e53c8aab14020744556403396ea393463a89c11645001e003803304a6012c01d82e1026201e408b80030135045e129812e809700cc0038253026201e40258117028a08bc15e809b84a608bc04d865c822f001c019807900960094550803304a6001c012807901262804559841914b9026e1fa82e7052214fc2f7407984a604c4006802d02ca06f404d882c809700cc1298007026200940258a95152600cc12980070262012c0498a97153e04944fe404b8036161c08b89868067001c01981c10e0a012c03c803b12d61994170813502be1c2c15182970a4e284209ac24502b61b0a03cc017004a001c019804b026a1b8c50f8079143a058421d843d1222106464c41618e3a28aa025c1c1001a0ba40b2804b0d8504d600380331436070434286990d860c0c331403995422abc0b08a38806700e40038025002e00cc1208135046e051414442418c6e001a09ac039004a005c11b82411082078409a424196ea090461b867d1865090621e85e70e3a362a11bc84105920d32019c039000e009400b8033143e252c5074033800e18dc01c8025006601e411389ff1546070c5534227868a17ac2f686f880f32dd403c83a913f100e601c800d000e089c01d8e7916b6001c00b8637004a01ea113c0070c6e00e4012822712de005c012823717961a6c5a04237963a38c47408e36844f005c012800d03970de4069863f0b4a14041ee41338582068201cc0390036286a01cc0070072044c0438a10807300e450d80070c6e006c00b81330bfa28dc5538c39155100ae043802a82672dd45348a61024a27e203ccb750fe229a201cc039004a2a5401280070e960e7c3a681a3155e2aac3d38ab28073001c31b802500672a845008aab15660c1c52e402b84fa08c2003c03900f2001c0128237001a050c043802b029e0302015c039046e00340a1808700f20094015803904a608dc006816503461edc0b88079026637546e980331bad04ce0998038829f006c2268142825f1edc0b28117905a0a940da4039802e045c03c8007025e00e411b8227004a232c21081cb028a053a0e5cddd0992072c27d423780f2285a113c007187e04be00b800700f2009408b812f0602232c2108bad09922dba097c02500f2005c097820d919604620e5c1451a7504be0128007002e01ec03c8017167a01e40e5812f1505072e03c8a80825f045c03c843f14fa)) (q (ReplayFast.packedGroup 6 0x1140128029030e00f402a807d009b10fc11c869b0bd2131c026405580aa093c55540558bd209dc2c08e3c807b001c03680550bce2eba011c007008a0094011856100b608e4037843f0e3a1a6c263803c8047001c00b802300ca2c9c2c08b1c808b011400380f680cb10fc11c869b09e617a42d9850d04ee09c424988b308f6144c0734045808a001c1278a268093093c5574045800e00a400d801700ca012411c8007004a0114038807d0cea093c55c404d84ea0134110407d887e08e434d84f3075a17a42d984b7097a0e2413b816b0c96124c45e88b300ea04f40c085990ab901c600385e904ee093c55840458052061c012804900360114038407986722cc2022c5fd008901c6003806f849e2802024c0070052006c00b804900cb070434281db0dfe1b7c133404980ca001c0248055849e2a2a024c007004a01b421f871d0052006c0c380170d3613cc1d685fd096e12f41c4850f09fe01c4037807900fa08cc11e8587130e068c0b880490ade101402a85850b2e09cc0b7407d89fe143c00d85b30b6a02742ee85cd0c36039c336888301aa19dc348842909320aec1fc8049034606cc0ed86ff064a0bd413f883d107e0d3c41d4079875a17c41198587130e068c0b886550092323c1f484030a5d01c600d848d092612542d285b30466261c17c86af0e8229cc39a406f80862a3a036c24f15110196003805b849e27ea026c1410b69011621f871d04721a6c2f488d3096e09d404f85b505be19e408a40338c6e00a60038017005200cc0228c4901221fbc02e8c4a808b01140198029000e02443f7804d00ba3762026c033005201140038091002e1fbc01288cb00ba08e40128dd10b6617a427985cd1bb501160198007173500ce0148025006601ac003801700a6024403d846d00b609a4564806502462ee40f2897b069a107c0d1804508e601344d9870880cb001c077405b802e00a4019806b000e0244012805300f62eba019c029000e00cc048805b00bb019c306405b800e00a40198091009f30fc009813a8067001c01980fd053d00ce0038baf005230fc01280070066382c58981b112f63832019c017000e00a403d8052805300a402d87a3000e005c402829d04ce0bb40e78033009e379c626805d1b9e110c2d5857c80b700cc003804f1b8a005c02d405d802e00a401c8033000e013c6e2805b820a31340128ddf1bce10fc0cc88d30d360aa425a88f8809f00cc0038262809702f453c403d8b6a02b404f402b8056198a01cc805039e0f5403686a28067001c0218029005e004c05d402f800e010c016c007143100ae19b84f9036900a6003804300a5008e5718b171636179c5894007802e00940038023005600a416381c10e0a200c1188815106500ae129802b029e187c0008005028500ae12986270b7e01042c8837105860afc015803d0a6215cc04787b68057261c15286c88053008c017806b005200cc01c8007004600ac00b802d009605143378159058608bc11882331912185c41b85b516cd012e003802300562d6a01cc007004600cc015817a8067285c00b8007006607540a2866f0236005c012802908da283c5128a13144e079421e89e11cde048c0818762806700a450d402f800e008c01c802b0052009401780c1000e008c01c8017005e00a4012802d0cde05641618323045e12d411988cb084200ca015c02d010e00ac3378158805f008c01c802d0052001c01787a304960564015804b00ca001c0118039005a00bc3d1824b02b200ac014804b058620140bb8395096a013a025c007004600b43d1824b009500be01480250432005c017805b010e05144cb8ca30d6e078202dc0290072005c0128007004600bc016866f02b200ac19184b50d6e1082017c017004a00a410c802f010e016c67e893b0d6e26da02dc02519dd00be0148039004a005c0038023005a19bc0ac832b05860c8c117823105b608cc644802f0c52137429d83730dee15ea027c84b16b5012e0ac802b02f500e60ea802300721e8c0e788050cc608542bd839f142617ac50e4039805200e450d8a1d144e07644f940398052005c0128039152900be71c8e61165232044e08d768053001c0118025002e006c01783c3089a07c40148eaf0c520c8c3cd8294806737d46f985f11bd900be011801b004a005c017809700fa016a017c02f003600cc0438149149500ce01180a5003603fa017c0230036009400b807d03aa025c02d4029848a1e841164023800e00a401782c7188e00ec0198661000602d4027802300961b6c36e404f8d661edc3a78624809700cc163802307061d7c3ac402f800e00a4017804f0096021c02e8065828a2d6a02ec02f000e00a4027804b004a08644a281f91209013e129836d0b0e261c0dc87f30541012e12981430cba08bc3068001051d00be014802f009e005c01288cb00962e740588118809f005c014802f004a30fc03d8a16809704a4017c05d0096013c0148017005e059c0a284fb121500be02e804f001a0cfc0258017004a11b4003802900ca051421e87ad0cde13ec1a684b500e20c8c73782a9005d01960918bc7179607dc5e28bc9087e206202ec017004a00a4025804f017e2d7c11b808709f5013e00b8a0f03aa012c0148101009e10f41a68a23076a27ca027ca99152e07444fe404b8052009400b8c3f00f600a461f801703aa) (ReplayFast.packedGroup 6 0x2fdc09c85d115ad004e5e5802517ca05140098ba9007e2f644a5803b169a02e4513403f804a004c5d48037180a2f2c5f28145098a163c4ab803f1699004e0038025018a2f2c0098be4808b0c2440940418076198434f8554807b091c19880ed024100e60038030806f001c00880c48067009400b800717ba2fa451580d3073e17ac078401780661fbc01b8301068a005c56d8c0512422fea01bc7ef005e28aa019c345002e00646468c9502e600dc6488595006632640d78c9a806700cc3f7802e806f00644148a0e80670064521402d8ec205cc47e402b89be0e6a014c0c900d218ac1d74023983e0c043de84611835005600d80150046004e0098029028a13ec0088a2b144a218c5094029802205a456d8ad510c62b0a009c011000e11bc0f5801317ba218c5eb40138022253c2f581e100260d1c60280b317e500560148baf00560054077801b00221fbc0218a910bee2a1a015c01b159208045dc4029803600440118029034e00ac3f7863f086a004407482248057004400a87ef145617dc50e40298036008c0b4802900562c840f28549163e05cc0c7855302a500ae0b4800f0022001c568817302a22b6c10b85f710522b32014c02902d2280a014c173125e281c4fb815303ca063c04385528047006c008802504f5006e00380c4802f001c6d5801904c9004e15a84cb0142042c302810d0c06078c28c80a6801b13140e640078036004c006805d002e001c00686371735006e00b8013001a18dc3f78b9c802f005c009800d00ba004c00b804f0019005e009800d00d6001c00b802500c20a7a00bc013187e00360098017003600340e08033141e003400d8013038225ac3328309000e008c01481ef04161db41cf80330e9a286c2f28a1e80530704019866500761c1463280cb066600f2006c0070122001c01180130036005c029800d1736001c5dc81e5177e02845b8400d80520cac414800d004a189c020802b0d7e1534269815708d20df4310402b8f260c343ef4029801a00a4022401b8026008c00b801b005a00ac01c8037005e0a240338c708073005c00d8023002600ac01d8037001a00bc02a4037802e283c00dc013004600b4012802b006e006c03382891446051c50f401b802e008c009802d005600dc01d804900360b9401c800d006600a4174833f037a0b445e38bcd178a2f245b9874f04ee16543bb4049802600ac01d802d004600e4006803300520ba4017833f037a0d0c168874f179e2f1c5e68bc5179218e413b80728073004c015803b144a286c39b874d073e068c51082ab144500de01b8067051227ca01bc9f3005e2b2a00dc21d0036307c01c402b805600b60038013006e012402580fd051200b2025c007175d012600380370092012c07e829f1735012e0038dc31c1a07447054049800e2b2201cc20f08c21efa01bc0070046004c50c802f983e034c31f8379023a02a2009c007008607b400380f70026005c0178039000e00940218a1b143e10f40f08a12805f004c0038043004a008c00b8053038200bc000801b033e023c1548037004a012402583a9069a23ec21e8ab0809723ec54e404991f6282a01bc00713f62a2454280db152100be0e08af902ca198c10a825d0656081c2b282cd1005004e024802f000e010c00980250046005c01b8057009a179c02581dd14e9012e30e85f700960a2c534405794fa172c530404d8026009452e85cb14f1012600380431442001c021802f144607544f983ad024a0e2c2f584b5145628a447d82a90c26185c2b58a62806f004c0df80370126039412e86630426018a022c79b15ba056201ec33103062092015c007012100a60bc8258804700a431b8007005200ac0228023002e00f40248c7101fa0a245074049809200f4014802b0076008c00b804d001a01562288b40809b28d44fa81c31481012601e8007004a008c00b8c5f0536005c0128023005200ac1448a38807b00ac014803b004a008c00b874b0e9a01ec02b839f034628fc51e82ab147500ae0148637002e001c0118043146e005c0118007008600ac01e804913ea0a0c4db4049802e008c51a402b8092005c0118007008600a40158a3c8093005c0118007008600f4024804d18f22b940e18c6c809b29044a68a348093005c0118007008628dc00b8023003600f400380430bfa28ba01ec017004a008c0038043147100ae0e0804300361a14015869880670ba4006896b0cca1bb46298164804700cc0148023000e00f4022c1c1009100f601e8bf7007a00a401180450076013402a800d08a22f2a02ac94b1535013601180250052001c71d80fd05122aba022c74b0e9a0e7c0d18bef06222fda01ec04500ca00f2022c045004600940148007005a0184144404992d6199418481ef040e2422022c03d004a008c01480170e961d3403d839f03460114024843f047225f45094049809201e415585e904ee2cba024c339166501160118017004a01ec016403d804600940148007002e00f4022804901fa0a2450f4049804a028a022c025000e005c58b8e091c46074c48e403d804a008c00b807b143d008e019800701ee01140118025000e012401e8109049e2a6a01ec24f1411008e02280250052061c011803d0ac201540268007049e057454a4055804a001c02a805b13c2131c1278a5880b7093c5424055800e01b201ec023000e))) (q (q (ReplayFast.packedGroup 6 0x5cc094801d002205fc53b8a83012a1c72014c12900223804702849f1bcd00760128ba1003a00445d687ef142e153c5cf401d804a2e840088bad173a0e640a5801d005237a402488fb056607ca014c01d00ee2e6a00ecb9f002200742c78845170500861998020804f017c002402384660aa402a40218466018200ec0251742008c010801d000e365c6268dcf002237ac0068423084227846f38255018e0aa453b800b00d900760108023000e00746eb8d9b0022380c33e84c708420e2c21a8347004d00760038021098e008c4878029132200746e981730bd610841c684ed07c60f941f3849b08e6123c1b28ea306ce323c03a4029800e131c4f085eb08420d1c21a80c5004f2e8c016800e8047008400c8023189a17ac1cf80d31461008e0128019189d008600381f2803b01346ca401389022d3a004c43d001a1082002c007018a01cc004803b00720014012802300f22ebc4a58bb2800b07f40048039002625ac33282c103de082c002802700a10016004803b0072008c0148007009e0024014803b0072008c009866512d60b040f78337041615e4315800500ae08cc2bd8209008a01cc02e801d00420df401a80e30132054c0b983a280430e7c01d8039004603e401a836706922d6a00ec06900d6008464983bc800b0b040128039000e02ac142805d000a00742e1806b08d1004e004803b007200940fe8073034606ec01f80410652014c009862b0d5600aa029cebf001d013e00e805c807f00240dd8007032207bc3a78063007d002600380c500a6002403d896b03be01f413780570466013c0a9407d809e05ba03dc1a302a2013e0b98b78801300240188c1f00762524027802f114a27cc3dc8a22809f01cc007864302e205cc0c98a20801301cc0278009004a287c4a58a1a809f014c03d8073004a013c154807d04d6252c565407d97c22f0c4788ace80f701cc0128039002e01ec0048bcf17f62fa40a38ada80f700e4515405380f62864004805280f701cc0038979018901e601d87cd00e72d1c5078007167605cc008815103460094039866505522d2c5a88b4f167206145a24073800e2cec008802500962d4459c8b4516862afc20c80cf168101c619880ed00c1000e00180e08027000c009403d800600f2037c00304bd01b600180c280d7000c1e440698006149a033c0030c01019600183d680c7000c4ea40618006048202fc00301710176001811280b7000c06e4057800608b202ac003045d0146417803b010a067a027c00308fd002600480031d8d00ce01b8032809b086400a404b80061d4a023c0030f9d00fe00182288063000c1244005800616dc153831d0d620d7c0284003806202240268003000e00fc482800512e100fe001804d006202040448047007e0a6c62f403f800e01340188089008e00fc0338da0807f000c0188089008e062c03040059302260c0088235108638fa001c04d006202245ef8003009a00c40448be2800700c4044804d000e02040688003000a11345f04005809a00c40408089008e010c3b0805f00ae384a001c0310102001c0688173009a000c044804b008e00142ca87b90b460d9c1ab839f0556068c0d6805502fe1d84027821f09c600fc3e4858d038e015e11a8c74809f013401880890096011c0274055809a00c4044804b008e010c027c7ef019a2c32026c055000e00c4027804d0072031400b844d0fde020402b8891187a2d2431e8abe80af001c0eb80c480ab013c026844d0fde011c029c007018a2ed4564863d176d013e003804d008e014c02a804f027d01560878053808e010c0038031010201540298a6c80ab0154027804c80ab001c2374053831628da026c14500a6015c02a8007008e010c0a2804d14d5015e00a840080ab00c40408145008e014c01c864d000e09e41108235189639bc6394053806205140298081000e09e44a38b4080a702240238060809b0514023804300ee2a4a018c0530062011c0268043149101360338053008e336c0a2804c80a7006400382d9002200c4023800300a6337467585f70099014e018804704ae0064003807705b100c601280310032011c046403180a600c465140538062051403389408063011c018814500ce0132018c04719b6001c0188cfb056623ec67c404d804a337a023c05500a600440438057009a011c226801700b610d43cf8ca915da18f4655405b810e015c029804d089a207c31f836714a6293c4678a50809b021c026805700a6004402a81450432267c67c8cfb19ea18e4264860519e20aa40b986110cc9015e02a814500a600440268087000a03d402d84c700ae33e467d8cf50c721814154819f11ce33c202dc053029608640d48c4480af000c07a85fd00ab022c4d54053800e020c04382d8809f131c108404d809a022c10c80151285013610c8015010e327c0278219002a013404382b71999013e10c80150106014c027804d010e303457784ef19aa00bc523405384320054003805303e6013400180530432005404385fd1999014e3f7804c809f086400a80070c15013610c80150116021c060404b800e0cd2024c0151b8900fe20886a080270b4447481fa801f001c0098a27001e00fc0128be5018a00442fb8c04807f2f6401f8037180900fe0038b670026031400c8b4d007e2ea401d87cd1776049c513403f8026031400a88490562) (ReplayFast.packedGroup 4 0x7c05580270f4a0672013c07f00ca284200fc007033e06840238063003d008609b83150265004e0088019000a0722008c019000a00cc006824c8017005c00c8005004a00dc4ba802517a2287c73f80d28013005c00880090026009c012804b006e001c0058be9159e10640d2400b800e012c01b800b15b60ea405b8c008017001c062871d0fe219f406d8435068e003c0168ad080130094009804b004e001c00d8bd116ba00245a1800b01d600f45e9817d00421d82004c037004e004c00d804b087a0d2c1a68421083e0fec28684e90922143c5ba800913922c94214897d0222035411d80fa804f004c00ec03b004d004e0128a1f006e284c5158a290f3e132421e843b141e003c06382a902ea2892008c0170022007450c4011802e001c0628011003a0752008c077003a004450e803b12f205543e587f7144a28ac0078233086a004c13b86390356174c20e85d90b8e17fa00ec04300de001200bc007018a285c5ab8029002e04a45d18761046603640a5801d167a2304075807100c20ccc0be402980222eb200bcb9d002e00640db40179746006459e8bab003a05cc0088153047e08cc0148017161e0c043dc8dfc802f004400b801d005e019c31c8a7e805304a40b98153047e08cc02a82a9005200ac069839f00661fc45cf402b8296)) (q (ReplayFast.packedGroup 3 0x66c003814d0312088a003c01b000600040cd816d0436063a002c01b03d20002001c0150003002400b8003003200040378a1a8007005c00280030002010c50c4003800e031400b8001000a01dc07b40018002005c0048003003a286a001c025000e03140008037001225bc0018173000200245e24003800e0314000803700122f3c5e48bcd02a6008c0ba4001802e002c01880330032004400980010042000400c8003003e0152001c019000a00cc00680730d3614e40008011006e2844244800306ca0d44007805700b2016a007c0ab0ace170c007402180e6008401380550552284c13589f2804f001c06280370466) (ReplayFast.packedGroup 0 0x6c0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28083 : (runProg 6 (evenMask 217) (s28083,get4 s28083 0) p28083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h9 h19 h50 h51 h53 h57 h71 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u19 (R u3 (R u1 Z91 1) 3) 19)
  have u7 := (R u19 (R u3 (R u1 Z100 1) 3) 19)
  have u11 := (R u19 (R u3 (R u1 Z102 1) 3) 19)
  have u35 := (R u19 (R u3 (R u1 Z104 1) 3) 19)
  have u83 := (R u19 Z936 19)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s28083 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1219 32),(R Z6724 u4 4),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R (R (R Z7169 u7 7) u71 71) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7682 u119 119),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z434 65),Z5813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u123 123),(R Z6826 u4 4),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u99 Z2224 99),(R Z7274 u119 119),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3460⟩,⟨⟨Z622,(R (R (R Z6106 u7 7) u11 11) u71 71),Z622,Z622⟩,⟨(R u32 Z1579 32),(R (R Z6942 u77 77) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R Z7372 u11 11),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4774⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z6384,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1859,(R (R (R (R Z7080 u7 7) u71 71) u77 77) u123 123),Z1859,Z1859⟩,⟨Z2795,(R (R (R Z7475 u77 77) u116 116) u119 119),Z2795,Z2795⟩,Z5151⟩⟩,⟨⟨⟨Z182,Z5580,Z182,Z182⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z6742 u4 4) u7 7) u71 71) u116 116),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7187 u11 11),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3181,(R Z7712 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z486,Z5854,Z486,Z486⟩,⟨(R u96 Z1452 96),(R Z6856 u4 4),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R (R Z7296 u11 11) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3652⟩,⟨⟨(R Z721 u77 77),(R (R Z6160 u7 7) u71 71),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1638 32),(R Z6997 u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),(R (R Z7395 u11 11) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4905⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6496,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1925,(R (R Z7111 u7 7) u71 71),Z1925,Z1925⟩,⟨(R (R Z2888 u116 116) u119 119),Z7515,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z5191⟩⟩,⟨⟨⟨Z261,Z5671,Z261,Z261⟩,⟨Z1329,(R Z6761 u4 4),Z1329,Z1329⟩,⟨Z2151,(R Z7211 u119 119),Z2151,Z2151⟩,⟨(R Z3260 u123 123),(R (R Z7755 u116 116) u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z509,Z5942,Z509,Z509⟩,⟨Z1503,(R (R (R Z6885 u7 7) u11 11) u71 71),Z1503,Z1503⟩,⟨Z2308,(R (R Z7316 u11 11) u119 119),Z2308,Z2308⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6272 u11 11) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),(R (R Z7043 u7 7) u71 71),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R (R Z7428 u77 77) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5039⟩,⟨⟨Z1128,Z6620,Z1128,Z1128⟩,⟨Z1955,(R (R Z7129 u7 7) u71 71),Z1955,Z1955⟩,⟨(R Z2995 u121 121),(R Z7563 u119 119),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z5389⟩⟩,⟨⟨⟨Z293,Z5751,Z293,Z293⟩,⟨Z1353,(R (R Z6788 u4 4) u77 77),Z1353,Z1353⟩,⟨Z2179,(R Z7242 u116 116),Z2179,Z2179⟩,⟨Z3341,(R Z7827 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R Z564 u67 67),(R Z6040 u11 11),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1546 96),Z6905,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u77 77),(R (R Z7347 u11 11) u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3874⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6321 u77 77),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u115 (R u99 Z1799 99) 115),(R (R (R (R Z7062 u7 7) u11 11) u71 71) u116 116),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨Z2734,(R Z7446 u77 77),Z2734,Z2734⟩,Z5102⟩,⟨⟨Z1152,(R Z6676 u119 119),Z1152,Z1152⟩,⟨Z1976,(R (R Z7153 u7 7) u71 71),Z1976,Z1976⟩,⟨Z3061,(R Z7661 u116 116),Z3061,Z3061⟩,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),(R Z6728 u4 4),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R (R Z7173 u11 11) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3141,Z7690,Z3141,Z3141⟩⟩,⟨⟨(R u65 Z447 65),Z5828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1414 32),(R Z6832 u4 4),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u99 Z2233 99),(R Z7280 u116 116),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3515⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z6112 u7 7) u71 71) u77 77),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1600 96),Z6952,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R Z7376 u11 11),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4819⟩,⟨⟨Z1044,(R Z6396 u123 123),Z1044,Z1044⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7085 u7 7) u71 71),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7481 u77 77) u123 123),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5164⟩⟩,⟨⟨⟨Z186,Z5585,Z186,Z186⟩,⟨(R Z1301 u81 81),(R (R (R (R Z6746 u4 4) u7 7) u71 71) u123 123),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2116,(R Z7194 u77 77),Z2116,Z2116⟩,⟨Z3192,Z7717,Z3192,Z3192⟩⟩,⟨⟨Z492,Z5863,Z492,Z492⟩,⟨Z1466,(R Z6862 u4 4),Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R (R (R Z7301 u11 11) u77 77) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3658⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z6180,(R (R Z746 u7 7) u11 11),(R (R Z746 u7 7) u11 11)⟩,⟨(R u96 Z1644 96),(R Z7018 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R Z7403 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z5001⟩,⟨⟨Z1099,Z6516,Z1099,Z1099⟩,⟨Z1931,(R (R Z7115 u7 7) u71 71),Z1931,Z1931⟩,⟨Z2959,(R Z7527 u119 119),Z2959,Z2959⟩,Z5270⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5698,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1337,(R (R Z6769 u4 4) u11 11),Z1337,Z1337⟩,⟨Z2164,Z7227,Z2164,Z2164⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7798,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z541,(R (R (R Z5959 u4 4) u7 7) u71 71),Z541,Z541⟩,⟨(R Z1513 u77 77),(R (R Z6890 u7 7) u71 71),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨Z2314,(R Z7332 u11 11),Z2314,Z2314⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6286 u11 11) u123 123),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7048 u7 7) u71 71),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),(R (R Z7432 u77 77) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5052⟩,⟨⟨Z1137,Z6627,Z1137,Z1137⟩,⟨Z1959,(R (R (R Z7133 u7 7) u71 71) u119 119),Z1959,Z1959⟩,⟨Z3005,Z7638,Z3005,Z3005⟩,Z5408⟩⟩,⟨⟨⟨Z297,Z5764,Z297,Z297⟩,⟨Z1357,(R (R Z6792 u4 4) u77 77),Z1357,Z1357⟩,⟨Z2184,(R Z7246 u123 123),Z2184,Z2184⟩,⟨Z3397,(R (R Z7833 u116 116) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R Z591 u4 4),Z6046,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1556 96),(R Z6911 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R (R Z7351 u11 11) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3878⟩,⟨⟨(R u19 (R u3 Z942 3) 19),(R (R Z6336 u77 77) u119 119),(R u19 (R u3 Z942 3) 19),(R u19 (R u3 Z942 3) 19)⟩,⟨Z1830,(R (R (R (R Z7066 u7 7) u11 11) u71 71) u123 123),Z1830,Z1830⟩,⟨Z2754,(R Z7461 u77 77),Z2754,Z2754⟩,Z5115⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R (R Z6696 u119 119) u123 123),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨(R (R Z2002 u7 7) u35 35),(R (R Z7157 u7 7) u71 71),(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨Z3075,(R Z7665 u123 123),Z3075,Z3075⟩,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5558,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1242 96),(R (R (R (R Z6732 u4 4) u7 7) u11 11) u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z7178 u11 11),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3155 u117 117),Z7696,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z471,Z5836,Z471,Z471⟩,⟨(R u32 Z1431 32),(R Z6838 u4 4),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z7286,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3589⟩,⟨⟨Z676,(R (R Z6124 u7 7) u71 71),Z676,Z676⟩,⟨(R u96 Z1604 96),Z6981,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R Z7380 u11 11),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4862⟩,⟨⟨Z1070,Z6455,Z1070,Z1070⟩,⟨Z1901,(R (R Z7090 u7 7) u71 71),Z1901,Z1901⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7486 u77 77) u123 123),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5174⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5631,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6752 u4 4),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7198 u77 77) u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3207,Z7741,Z3207,Z3207⟩⟩,⟨⟨Z499,Z5867,Z499,Z499⟩,⟨Z1484,(R (R Z6867 u4 4) u123 123),Z1484,Z1484⟩,⟨(R u112 Z2286 112),(R (R (R Z7305 u11 11) u77 77) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3684⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z6216,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1648 96),(R Z7029 u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2462 48),(R (R Z7407 u77 77) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z5017⟩,⟨⟨Z1105,(R Z6548 u116 116),Z1105,Z1105⟩,⟨Z1941,(R (R Z7120 u7 7) u71 71),Z1941,Z1941⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7543,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5312⟩⟩,⟨⟨⟨Z277,Z5706,Z277,Z277⟩,⟨Z1341,(R (R Z6774 u4 4) u11 11),Z1341,Z1341⟩,⟨Z2168,(R Z7232 u116 116),Z2168,Z2168⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7810 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z548,(R Z6012 u4 4),Z548,Z548⟩,⟨(R Z1517 u77 77),(R (R (R Z6895 u7 7) u71 71) u116 116),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨Z2327,(R (R Z7337 u11 11) u116 116),Z2327,Z2327⟩,Z3830⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6304 u77 77),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1753,(R (R Z7052 u7 7) u71 71),Z1753,Z1753⟩,⟨Z2645,(R Z7437 u77 77),Z2645,Z2645⟩,Z5078⟩,⟨⟨Z1141,Z6643,Z1141,Z1141⟩,⟨Z1967,(R (R Z7145 u7 7) u71 71),Z1967,Z1967⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7645,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5414⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5782,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u19 Z1362 19),(R (R Z6800 u4 4) u116 116),(R u19 Z1362 19),(R u19 Z1362 19)⟩,⟨Z2188,Z7252,Z2188,Z2188⟩,Z3434⟩,⟨⟨Z600,Z6062,Z600,Z600⟩,⟨(R u96 Z1560 96),(R Z6921 u11 11),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),(R (R Z7356 u11 11) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z4741⟩,⟨⟨Z989,(R (R Z6344 u77 77) u123 123),Z989,Z989⟩,⟨(R (R Z1843 u4 4) u35 35),(R (R (R Z7071 u7 7) u71 71) u77 77),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7466 u77 77) u123 123),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z5124⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u119 119),(R Z6712 u123 123),(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z2030,(R (R (R (R Z7161 u7 7) u71 71) u116 116) u123 123),Z2030,Z2030⟩,⟨(R Z3101 u123 123),(R Z7669 u119 119),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z5477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,(R (R (R Z6737 u4 4) u7 7) u71 71),Z1254,Z1254⟩,⟨(R u112 Z2076 112),(R Z7183 u11 11),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3163,(R Z7708 u119 119),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5842,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),(R (R Z6844 u4 4) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),Z7291,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3617⟩,⟨⟨Z715,(R (R Z6144 u7 7) u71 71),Z715,Z715⟩,⟨(R u96 Z1608 96),(R Z6986 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),(R (R Z7385 u11 11) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4892⟩,⟨⟨(R Z1089 u81 81),Z6476,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7094 u7 7) u71 71),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2852,Z7505,Z2852,Z2852⟩,Z5182⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,(R Z6757 u4 4),Z1317,Z1317⟩,⟨Z2141,Z7204,Z2141,Z2141⟩,⟨Z3222,(R Z7750 u119 119),Z3222,Z3222⟩⟩,⟨⟨Z505,Z5871,Z505,Z505⟩,⟨Z1490,(R (R Z6876 u4 4) u123 123),Z1490,Z1490⟩,⟨Z2301,(R Z7310 u11 11),Z2301,Z2301⟩,Z3719⟩,⟨⟨(R Z775 u71 71),(R Z6227 u123 123),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u96 Z1653 96),(R (R (R Z7038 u7 7) u71 71) u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),(R Z7423 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5029⟩,⟨⟨Z1122,(R Z6564 u123 123),Z1122,Z1122⟩,⟨Z1950,(R (R (R Z7124 u7 7) u71 71) u119 119),Z1950,Z1950⟩,⟨Z2988,Z7547,Z2988,Z2988⟩,Z5358⟩⟩,⟨⟨⟨Z287,Z5730,Z287,Z287⟩,⟨Z1348,(R (R Z6782 u4 4) u77 77),Z1348,Z1348⟩,⟨Z2172,Z7237,Z2172,Z2172⟩,⟨Z3333,(R Z7823 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z559 u67 67),(R (R Z6029 u7 7) u71 71),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),(R (R (R Z6899 u7 7) u71 71) u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R Z7342 u11 11),Z2335,Z2335⟩,Z3861⟩,⟨⟨Z923,(R Z6312 u77 77),Z923,Z923⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R (R Z7057 u7 7) u11 11) u71 71),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7441 u77 77),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5086⟩,⟨⟨Z1145,(R Z6656 u116 116),Z1145,Z1145⟩,⟨Z1972,(R (R Z7149 u7 7) u71 71),Z1972,Z1972⟩,⟨Z3052,Z7649,Z3052,Z3052⟩,Z5427⟩⟩,⟨⟨⟨(R Z401 u71 71),Z5788,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u19 Z1378 19),(R Z6822 u4 4),(R u19 Z1378 19),(R u19 Z1378 19)⟩,⟨(R (R Z2211 u11 11) u35 35),Z7269,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,Z3451⟩,⟨⟨Z614,Z6084,Z614,Z614⟩,⟨(R u32 Z1574 32),(R (R Z6930 u11 11) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),(R (R Z7360 u11 11) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4752⟩,⟨⟨Z1029,Z6363,Z1029,Z1029⟩,⟨(R u99 Z1848 99),(R (R (R (R Z7076 u7 7) u71 71) u77 77) u116 116),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7471 u77 77),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z5137⟩,⟨⟨(R u32 Z1212 32),(R (R Z6716 u4 4) u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),(R (R (R Z7165 u7 7) u71 71) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R (R Z7676 u116 116) u123 123),Z3109,Z3109⟩,Z5488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1221 32),(R (R Z6725 u4 4) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R (R (R Z7170 u7 7) u71 71) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7684 u119 119),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z440 65),Z5815,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z6828 u4 4),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u99 Z2226 99),(R Z7276 u123 123),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3462⟩,⟨⟨Z628,(R (R (R Z6108 u7 7) u11 11) u71 71),Z628,Z628⟩,⟨(R u32 Z1580 32),(R Z6943 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R (R Z7373 u11 11) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4798⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6386 u119 119),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z1870 u116 116),(R (R (R Z7081 u7 7) u71 71) u77 77),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2796,(R (R Z7476 u77 77) u116 116),Z2796,Z2796⟩,Z5153⟩⟩,⟨⟨⟨Z183,Z5582,Z183,Z183⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6743 u4 4) u7 7) u71 71),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7188 u77 77),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3182,Z7713,Z3182,Z3182⟩⟩,⟨⟨Z488,Z5858,Z488,Z488⟩,⟨(R u96 Z1456 96),(R Z6858 u4 4),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R (R Z7297 u11 11) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3653⟩,⟨⟨Z723,(R (R (R Z6164 u7 7) u71 71) u123 123),Z723,Z723⟩,⟨(R u32 Z1640 32),Z7009,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),(R (R Z7397 u11 11) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4914⟩,⟨⟨Z1095,Z6502,Z1095,Z1095⟩,⟨Z1927,(R (R (R Z7112 u7 7) u71 71) u116 116),Z1927,Z1927⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7518 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z5192⟩⟩,⟨⟨⟨Z262,Z5679,Z262,Z262⟩,⟨Z1333,(R Z6763 u4 4),Z1333,Z1333⟩,⟨Z2156,Z7212,Z2156,Z2156⟩,⟨(R (R Z3262 u119 119) u123 123),Z7760,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z510,(R Z5956 u4 4),Z510,Z510⟩,⟨Z1505,(R (R (R Z6886 u7 7) u71 71) u77 77),Z1505,Z1505⟩,⟨Z2311,(R Z7317 u11 11),Z2311,Z2311⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6276 u11 11),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z7045 u7 7) u71 71),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z7429 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5040⟩,⟨⟨Z1131,(R Z6621 u123 123),Z1131,Z1131⟩,⟨Z1956,(R (R Z7130 u7 7) u71 71),Z1956,Z1956⟩,⟨(R (R Z2996 u114 114) u121 121),Z7633,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5397⟩⟩,⟨⟨⟨Z294,Z5752,Z294,Z294⟩,⟨Z1354,(R (R (R Z6789 u4 4) u77 77) u119 119),Z1354,Z1354⟩,⟨Z2180,Z7243,Z2180,Z2180⟩,⟨Z3393,(R (R Z7828 u119 119) u123 123),Z3393,Z3393⟩⟩,⟨⟨Z565,(R Z6041 u77 77),Z565,Z565⟩,⟨(R u96 Z1547 96),Z6906,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2346 u77 77),(R Z7348 u11 11),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3875⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6324 u77 77),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u115 (R u99 Z1808 99) 115),(R (R (R Z7063 u7 7) u11 11) u71 71),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨Z2748,(R (R Z7449 u77 77) u119 119),Z2748,Z2748⟩,Z5108⟩,⟨⟨(R u19 Z1159 19),Z6680,(R u19 Z1159 19),(R u19 Z1159 19)⟩,⟨Z1977,(R (R (R Z7154 u7 7) u71 71) u119 119),Z1977,Z1977⟩,⟨Z3066,Z7662,Z3066,Z3066⟩,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5541,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1236 96),(R (R Z6729 u4 4) u123 123),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z7174 u11 11),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3147,Z7692,Z3147,Z3147⟩⟩,⟨⟨(R u65 Z452 65),Z5830,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1420 32),(R Z6834 u4 4),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2238 u123 123),(R (R Z7281 u116 116) u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3528⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R (R Z6114 u7 7) u71 71),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1601 96),(R Z6955 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z7377 u11 11) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4848⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6398,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7087 u7 7) u71 71),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7482 u77 77),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5168⟩⟩,⟨⟨⟨Z187,Z5586,Z187,Z187⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R (R Z6747 u4 4) u7 7) u71 71),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7195 u77 77),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3201,(R Z7723 u119 119),Z3201,Z3201⟩⟩,⟨⟨Z495,Z5864,Z495,Z495⟩,⟨Z1471,(R Z6864 u4 4),Z1471,Z1471⟩,⟨(R u112 Z2280 112),(R (R Z7302 u11 11) u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3660⟩,⟨⟨(R Z747 u11 11),Z6188,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1645 96),(R Z7020 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z7404 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z5013⟩,⟨⟨Z1101,(R Z6520 u119 119),Z1101,Z1101⟩,⟨Z1932,(R (R (R Z7116 u7 7) u71 71) u123 123),Z1932,Z1932⟩,⟨Z2962,Z7530,Z2962,Z2962⟩,Z5273⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5699,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1338,(R (R Z6771 u4 4) u11 11),Z1338,Z1338⟩,⟨Z2165,Z7228,Z2165,Z2165⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7799 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z542,(R Z5964 u4 4),Z542,Z542⟩,⟨Z1514,(R (R Z6891 u7 7) u71 71),Z1514,Z1514⟩,⟨Z2315,(R Z7333 u11 11),Z2315,Z2315⟩,Z3827⟩,⟨⟨Z883,(R (R Z6288 u11 11) u123 123),Z883,Z883⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R Z7049 u7 7) u71 71) u119 119),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2484 112),(R Z7433 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5053⟩,⟨⟨Z1138,Z6628,Z1138,Z1138⟩,⟨Z1960,(R (R Z7134 u7 7) u71 71),Z1960,Z1960⟩,⟨Z3006,Z7640,Z3006,Z3006⟩,Z5409⟩⟩,⟨⟨⟨Z298,Z5770,Z298,Z298⟩,⟨Z1358,(R Z6796 u4 4),Z1358,Z1358⟩,⟨Z2185,Z7247,Z2185,Z2185⟩,Z3399⟩,⟨⟨Z593,Z6048,Z593,Z593⟩,⟨(R u96 Z1557 96),Z6914,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R Z7352 u11 11),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3879⟩,⟨⟨(R u19 (R u3 Z944 3) 19),(R Z6340 u77 77),(R u19 (R u3 Z944 3) 19),(R u19 (R u3 Z944 3) 19)⟩,⟨Z1832,(R (R (R Z7067 u7 7) u11 11) u71 71),Z1832,Z1832⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7462 u77 77) u116 116),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z5117⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u119 119),(R Z6700 u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨(R u99 Z2004 99),(R (R (R Z7158 u7 7) u71 71) u116 116),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3077,Z7666,Z3077,Z3077⟩,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5561,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1244 96),(R (R (R (R Z6733 u4 4) u7 7) u71 71) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),(R Z7180 u11 11),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7705,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z472,Z5837,Z472,Z472⟩,⟨(R u32 Z1432 32),(R Z6840 u4 4),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R (R Z7288 u119 119) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3591⟩,⟨⟨Z694,(R (R Z6128 u7 7) u71 71),Z694,Z694⟩,⟨(R u96 Z1605 96),Z6982,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R (R Z7381 u11 11) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4864⟩,⟨⟨Z1071,Z6456,Z1071,Z1071⟩,⟨Z1906,(R (R (R Z7091 u7 7) u71 71) u119 119),Z1906,Z1906⟩,⟨Z2840,Z7501,Z2840,Z2840⟩,Z5175⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5644,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1307,(R Z6753 u4 4),Z1307,Z1307⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7199 u77 77),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3208,Z7745,Z3208,Z3208⟩⟩,⟨⟨Z500,Z5868,Z500,Z500⟩,⟨Z1485,(R Z6868 u4 4),Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R (R Z7306 u11 11) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3708⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R Z6220 u119 119),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1649 96),(R (R Z7032 u119 119) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2465 48),(R Z7408 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z5019⟩,⟨⟨Z1111,Z6552,Z1111,Z1111⟩,⟨Z1942,(R (R Z7121 u7 7) u71 71),Z1942,Z1942⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7544 u123 123),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5330⟩⟩,⟨⟨⟨Z281,Z5707,Z281,Z281⟩,⟨Z1342,(R (R (R Z6775 u4 4) u11 11) u119 119),Z1342,Z1342⟩,⟨Z2169,Z7233,Z2169,Z2169⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7818 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z550,(R (R Z6016 u4 4) u119 119),Z550,Z550⟩,⟨(R Z1518 u77 77),(R (R Z6896 u7 7) u71 71),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨Z2329,(R Z7338 u11 11),Z2329,Z2329⟩,Z3831⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6305 u77 77),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1756,(R (R (R (R Z7053 u7 7) u11 11) u71 71) u77 77),Z1756,Z1756⟩,⟨Z2646,(R (R Z7438 u77 77) u116 116),Z2646,Z2646⟩,Z5080⟩,⟨⟨Z1142,Z6644,Z1142,Z1142⟩,⟨Z1968,(R (R (R Z7146 u7 7) u71 71) u116 116),Z1968,Z1968⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7646 u116 116),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5416⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5784,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R u19 Z1369 19),(R (R Z6802 u4 4) u119 119),(R u19 Z1369 19),(R u19 Z1369 19)⟩,⟨Z2189,(R Z7253 u119 119),Z2189,Z2189⟩,Z3436⟩,⟨⟨Z605,Z6064,Z605,Z605⟩,⟨(R u96 Z1561 96),(R Z6922 u11 11),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z7357 u11 11),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z4743⟩,⟨⟨(R u19 Z993 19),(R Z6348 u77 77),(R u19 Z993 19),(R u19 Z993 19)⟩,⟨(R Z1844 u4 4),(R (R (R Z7072 u7 7) u71 71) u77 77),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2774,(R (R Z7468 u77 77) u116 116),Z2774,Z2774⟩,Z5126⟩,⟨⟨Z1201,(R (R (R Z6713 u4 4) u7 7) u71 71),Z1201,Z1201⟩,⟨(R u48 Z2032 48),(R (R (R Z7162 u7 7) u71 71) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3103 u116 116) u123 123),Z7670,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,Z5480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5569,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1255,(R (R (R Z6738 u4 4) u7 7) u71 71),Z1255,Z1255⟩,⟨Z2083,(R (R Z7184 u11 11) u119 119),Z2083,Z2083⟩,⟨Z3176,Z7709,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5848,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1446 96),(R Z6845 u4 4),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),(R Z7292 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3618⟩,⟨⟨(R Z718 u77 77),(R (R (R Z6148 u7 7) u71 71) u116 116),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1628 32),Z6987,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7386 u11 11) u116 116) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4899⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6480 u119 119),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7107 u7 7) u71 71),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2865,(R Z7508 u119 119),Z2865,Z2865⟩,Z5186⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5653,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,(R (R Z6758 u4 4) u116 116),Z1321,Z1321⟩,⟨Z2144,Z7207,Z2144,Z2144⟩,⟨Z3229,Z7751,Z3229,Z3229⟩⟩,⟨⟨Z506,Z5872,Z506,Z506⟩,⟨Z1491,(R (R Z6880 u4 4) u119 119),Z1491,Z1491⟩,⟨Z2302,(R Z7312 u11 11),Z2302,Z2302⟩,Z3735⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6228 u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),(R (R Z7039 u7 7) u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),(R Z7424 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5032⟩,⟨⟨Z1125,Z6604,Z1125,Z1125⟩,⟨Z1951,(R (R Z7125 u7 7) u71 71),Z1951,Z1951⟩,⟨Z2991,(R Z7548 u119 119),Z2991,Z2991⟩,Z5362⟩⟩,⟨⟨⟨Z288,Z5743,Z288,Z288⟩,⟨Z1350,(R (R Z6783 u4 4) u77 77),Z1350,Z1350⟩,⟨Z2176,Z7238,Z2176,Z2176⟩,⟨Z3335,Z7824,Z3335,Z3335⟩⟩,⟨⟨(R Z560 u67 67),(R (R Z6031 u7 7) u71 71),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),(R (R Z6900 u7 7) u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,(R Z7343 u11 11),Z2338,Z2338⟩,Z3862⟩,⟨⟨Z926,(R Z6317 u77 77),Z926,Z926⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R (R Z7058 u7 7) u11 11) u71 71),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7442 u77 77) u123 123),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5087⟩,⟨⟨Z1146,(R Z6664 u116 116),Z1146,Z1146⟩,⟨Z1973,(R (R (R Z7150 u7 7) u71 71) u123 123),Z1973,Z1973⟩,⟨Z3054,(R Z7650 u123 123),Z3054,Z3054⟩,Z5429⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5794,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1389,(R (R Z6823 u4 4) u116 116),Z1389,Z1389⟩,⟨(R (R Z2214 u11 11) u35 35),(R Z7270 u123 123),(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,Z3452⟩,⟨⟨Z616,(R Z6088 u119 119),Z616,Z616⟩,⟨(R u32 Z1575 32),(R Z6934 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R Z7361 u11 11),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4758⟩,⟨⟨(R Z1036 u83 83),Z6364,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u99 Z1851 99),(R (R (R Z7077 u7 7) u71 71) u77 77),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7472 u77 77) u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z5147⟩,⟨⟨(R u32 Z1215 32),(R Z6720 u4 4),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),(R (R Z7166 u7 7) u71 71),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3115,(R Z7677 u116 116),Z3115,Z3115⟩,Z5493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5507,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1229 96),(R Z6726 u4 4),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R (R Z7171 u7 7) u71 71),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7686,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u65 Z441 65),Z5816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6829 u4 4),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2228,Z7277,Z2228,Z2228⟩,Z3510⟩,⟨⟨Z634,(R (R (R Z6109 u7 7) u71 71) u77 77),Z634,Z634⟩,⟨(R u32 Z1581 32),(R (R Z6944 u77 77) u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R Z7374 u11 11),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4812⟩,⟨⟨(R Z1041 u116 116),(R Z6388 u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1871,(R (R Z7083 u7 7) u71 71),Z1871,Z1871⟩,⟨Z2797,(R (R (R Z7477 u77 77) u116 116) u123 123),Z2797,Z2797⟩,Z5155⟩⟩,⟨⟨⟨Z184,Z5583,Z184,Z184⟩,⟨Z1281,(R (R (R (R Z6744 u4 4) u7 7) u71 71) u119 119),Z1281,Z1281⟩,⟨Z2110,(R Z7190 u77 77),Z2110,Z2110⟩,⟨Z3184,(R Z7714 u119 119),Z3184,Z3184⟩⟩,⟨⟨Z489,Z5859,Z489,Z489⟩,⟨(R u96 Z1457 96),(R (R Z6859 u4 4) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R (R Z7299 u11 11) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3654⟩,⟨⟨Z724,(R (R Z6165 u7 7) u71 71),Z724,Z724⟩,⟨(R u32 Z1642 32),Z7015,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R Z7399 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4915⟩,⟨⟨Z1096,Z6504,Z1096,Z1096⟩,⟨Z1929,(R (R Z7113 u7 7) u71 71),Z1929,Z1929⟩,⟨Z2946,Z7524,Z2946,Z2946⟩,Z5221⟩⟩,⟨⟨⟨Z263,Z5692,Z263,Z263⟩,⟨Z1335,(R (R (R Z6764 u4 4) u11 11) u77 77),Z1335,Z1335⟩,⟨Z2159,(R Z7213 u123 123),Z2159,Z2159⟩,⟨Z3264,(R Z7763 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z511,(R (R (R Z5957 u4 4) u7 7) u71 71),Z511,Z511⟩,⟨Z1507,(R (R Z6887 u7 7) u71 71),Z1507,Z1507⟩,⟨Z2312,(R (R Z7318 u11 11) u123 123),Z2312,Z2312⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6280 u11 11) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,(R (R Z7046 u7 7) u71 71),Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R (R Z7430 u77 77) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5043⟩,⟨⟨Z1133,(R Z6623 u123 123),Z1133,Z1133⟩,⟨Z1957,(R (R (R Z7131 u7 7) u71 71) u116 116),Z1957,Z1957⟩,⟨(R (R Z2997 u114 114) u121 121),Z7635,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5405⟩⟩,⟨⟨⟨Z295,Z5760,Z295,Z295⟩,⟨Z1355,(R (R Z6790 u4 4) u77 77),Z1355,Z1355⟩,⟨Z2182,(R Z7244 u119 119),Z2182,Z2182⟩,⟨Z3394,(R Z7830 u123 123),Z3394,Z3394⟩⟩,⟨⟨(R Z588 u11 11),(R Z6043 u77 77),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1548 96),Z6909,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2347 u77 77),(R (R Z7349 u11 11) u119 119),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3876⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R Z6328 u77 77) u116 116),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R (R (R (R Z7064 u7 7) u11 11) u71 71) u119 119),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨Z2749,(R (R Z7451 u77 77) u123 123),Z2749,Z2749⟩,Z5109⟩,⟨⟨(R u19 Z1161 19),(R Z6684 u123 123),(R u19 Z1161 19),(R u19 Z1161 19)⟩,⟨Z1980,(R (R Z7155 u7 7) u71 71),Z1980,Z1980⟩,⟨Z3067,(R Z7663 u119 119),Z3067,Z3067⟩,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5544,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1238 96),(R Z6730 u4 4),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),(R Z7176 u11 11),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7693 u119 119),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z455 u77 77),Z5831,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u32 Z1426 32),(R Z6836 u4 4),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,(R Z7282 u116 116),Z2242,Z2242⟩,Z3564⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z6116 u7 7) u71 71),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1602 96),Z6975,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),(R Z7378 u11 11),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4860⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6400,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7088 u7 7) u71 71),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7483 u77 77) u119 119),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5171⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5597,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6748 u4 4) u11 11),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2131 u97 97),(R (R Z7196 u77 77) u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3202,Z7726,Z3202,Z3202⟩⟩,⟨⟨Z497,Z5865,Z497,Z497⟩,⟨Z1480,(R (R Z6865 u4 4) u119 119),Z1480,Z1480⟩,⟨(R u112 Z2281 112),(R (R (R Z7303 u11 11) u77 77) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3672⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z6204,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u96 Z1646 96),Z7021,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R (R Z7405 u77 77) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z5014⟩,⟨⟨Z1102,(R Z6528 u123 123),Z1102,Z1102⟩,⟨Z1934,(R (R Z7117 u7 7) u71 71),Z1934,Z1934⟩,⟨Z2965,Z7539,Z2965,Z2965⟩,Z5306⟩⟩,⟨⟨⟨Z275,Z5701,Z275,Z275⟩,⟨Z1339,(R (R Z6772 u4 4) u11 11),Z1339,Z1339⟩,⟨Z2166,Z7230,Z2166,Z2166⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7800,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z544,(R Z5999 u4 4),Z544,Z544⟩,⟨(R Z1515 u77 77),(R (R Z6893 u7 7) u71 71),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2319,(R Z7335 u11 11),Z2319,Z2319⟩,Z3828⟩,⟨⟨Z894,(R Z6292 u11 11),Z894,Z894⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7050 u7 7) u71 71),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2485 112),(R Z7434 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5056⟩,⟨⟨Z1139,(R Z6632 u116 116),Z1139,Z1139⟩,⟨Z1962,(R (R (R Z7135 u7 7) u71 71) u123 123),Z1962,Z1962⟩,⟨Z3009,Z7642,Z3009,Z3009⟩,Z5410⟩⟩,⟨⟨⟨Z299,Z5772,Z299,Z299⟩,⟨Z1359,(R Z6798 u4 4),Z1359,Z1359⟩,⟨Z2186,Z7249,Z2186,Z2186⟩,Z3432⟩,⟨⟨Z594,Z6056,Z594,Z594⟩,⟨(R u96 Z1558 96),(R (R Z6917 u11 11) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z7354 u11 11),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3881⟩,⟨⟨(R u19 (R u3 Z953 3) 19),(R (R Z6341 u77 77) u123 123),(R u19 (R u3 Z953 3) 19),(R u19 (R u3 Z953 3) 19)⟩,⟨(R Z1839 u35 35),(R (R (R Z7068 u7 7) u71 71) u77 77),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R Z7464 u77 77) u119 119),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z5118⟩,⟨⟨(R (R Z1198 u71 71) u119 119),(R Z6704 u123 123),(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨(R u99 Z2014 99),(R (R (R (R Z7159 u7 7) u71 71) u116 116) u119 119),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3078,(R Z7667 u116 116),Z3078,Z3078⟩,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1245 96),(R (R (R Z6734 u4 4) u7 7) u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),(R Z7181 u11 11),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7706 u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z475,Z5839,Z475,Z475⟩,⟨(R u96 Z1440 96),(R Z6841 u4 4),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),(R Z7289 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3596⟩,⟨⟨Z695,(R (R Z6131 u7 7) u71 71),Z695,Z695⟩,⟨(R u96 Z1606 96),Z6984,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),(R Z7382 u11 11),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4875⟩,⟨⟨Z1076,Z6468,Z1076,Z1076⟩,⟨Z1912,(R (R Z7092 u7 7) u71 71),Z1912,Z1912⟩,⟨Z2841,Z7502,Z2841,Z2841⟩,Z5179⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5646,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1315,(R Z6754 u4 4),Z1315,Z1315⟩,⟨Z2136,(R (R Z7200 u77 77) u123 123),Z2136,Z2136⟩,⟨Z3210,Z7747,Z3210,Z3210⟩⟩,⟨⟨Z501,Z5869,Z501,Z501⟩,⟨Z1486,(R (R Z6869 u4 4) u116 116),Z1486,Z1486⟩,⟨Z2295,(R Z7308 u11 11),Z2295,Z2295⟩,Z3710⟩,⟨⟨(R Z773 u77 77),Z6224,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1651 96),Z7035,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),(R (R Z7409 u77 77) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5026⟩,⟨⟨Z1114,(R Z6556 u119 119),Z1114,Z1114⟩,⟨Z1943,(R (R (R Z7122 u7 7) u71 71) u116 116),Z1943,Z1943⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7545,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5331⟩⟩,⟨⟨⟨Z282,Z5724,Z282,Z282⟩,⟨Z1343,(R (R Z6778 u4 4) u11 11),Z1343,Z1343⟩,⟨Z2170,Z7235,Z2170,Z2170⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7820 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z551,(R Z6020 u4 4),Z551,Z551⟩,⟨(R u32 Z1520 32),(R (R (R Z6897 u7 7) u71 71) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,(R Z7340 u11 11),Z2332,Z2332⟩,Z3859⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6307 u77 77),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R (R Z7054 u7 7) u11 11) u71 71),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2647,(R Z7439 u77 77),Z2647,Z2647⟩,Z5081⟩,⟨⟨Z1143,(R Z6648 u123 123),Z1143,Z1143⟩,⟨Z1969,(R (R Z7147 u7 7) u71 71),Z1969,Z1969⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7647,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5417⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5785,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u19 Z1371 19),(R Z6819 u4 4),(R u19 Z1371 19),(R u19 Z1371 19)⟩,⟨Z2192,Z7265,Z2192,Z2192⟩,Z3437⟩,⟨⟨Z606,Z6072,Z606,Z606⟩,⟨Z1572,(R Z6924 u11 11),Z1572,Z1572⟩,⟨(R u48 Z2363 48),(R (R Z7358 u11 11) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z4745⟩,⟨⟨(R Z1015 u4 4),Z6356,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u99 Z1845 99),(R (R (R Z7074 u7 7) u71 71) u77 77),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2780,(R Z7469 u77 77),Z2780,Z2780⟩,Z5129⟩,⟨⟨(R u32 Z1209 32),(R Z6714 u4 4),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R (R (R Z7163 u7 7) u71 71) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3105,(R Z7671 u123 123),Z3105,Z3105⟩,Z5484⟩⟩⟩,⟨⟨⟨⟨Z87,Z5571,Z87,Z87⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z6740 u4 4) u7 7) u71 71),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2084,(R Z7185 u11 11),Z2084,Z2084⟩,⟨Z3179,(R Z7710 u123 123),Z3179,Z3179⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5849,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1450 96),(R (R Z6846 u4 4) u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2259 48),(R (R Z7293 u11 11) u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3619⟩,⟨⟨(R Z719 u77 77),(R (R Z6152 u7 7) u71 71),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1629 32),Z6994,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7393 u11 11) u119 119) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4900⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6484,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7108 u7 7) u71 71),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2866,(R Z7510 u123 123),Z2866,Z2866⟩,Z5188⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),Z5654,(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,⟨Z1326,(R Z6759 u4 4),Z1326,Z1326⟩,⟨Z2145,Z7208,Z2145,Z2145⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7752 u123 123),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z507,(R Z5930 u116 116),Z507,Z507⟩,⟨Z1497,(R Z6882 u4 4),Z1497,Z1497⟩,⟨Z2306,(R Z7313 u11 11),Z2306,Z2306⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6240 u11 11),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),(R (R Z7041 u7 7) u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),(R Z7426 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5036⟩,⟨⟨Z1126,Z6612,Z1126,Z1126⟩,⟨Z1953,(R (R (R Z7126 u7 7) u71 71) u123 123),Z1953,Z1953⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7550 u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5372⟩⟩,⟨⟨⟨Z289,Z5746,Z289,Z289⟩,⟨Z1351,(R (R Z6786 u4 4) u77 77),Z1351,Z1351⟩,⟨Z2177,Z7240,Z2177,Z2177⟩,⟨Z3337,(R Z7825 u123 123),Z3337,Z3337⟩⟩,⟨⟨(R Z562 u67 67),(R (R Z6032 u7 7) u71 71),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6901 u11 11),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2343 u77 77),(R Z7345 u11 11),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3863⟩,⟨⟨(R Z930 u81 81),(R Z6319 u77 77),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u99 Z1796 99),(R (R (R Z7060 u7 7) u11 11) u71 71),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7443 u77 77),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5096⟩,⟨⟨Z1147,(R (R Z6668 u116 116) u123 123),Z1147,Z1147⟩,⟨Z1974,(R (R Z7151 u7 7) u71 71),Z1974,Z1974⟩,⟨Z3056,Z7651,Z3056,Z3056⟩,Z5430⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5801,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1398,(R Z6824 u4 4),Z1398,Z1398⟩,⟨(R u99 Z2217 99),(R Z7272 u116 116),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3454⟩,⟨⟨Z617,Z6092,Z617,Z617⟩,⟨(R u32 Z1577 32),(R Z6939 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),(R Z7370 u11 11),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4761⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z6372,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u99 Z1853 99),(R (R (R (R Z7078 u7 7) u71 71) u77 77) u119 119),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7473 u77 77),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z5149⟩,⟨⟨(R u32 Z1216 32),(R Z6721 u4 4),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R (R (R Z7167 u7 7) u71 71) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3121,Z7679,Z3121,Z3121⟩,Z5497⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5508,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1232 96),(R (R Z6727 u4 4) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R (R (R Z7172 u7 7) u71 71) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3134,Z7689,Z3134,Z3134⟩⟩,⟨⟨(R u65 Z446 65),Z5819,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1412 u83 83) u123 123),(R Z6831 u4 4),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u99 Z2230 99),(R (R Z7279 u116 116) u119 119),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3512⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z6111 u7 7) u71 71) u77 77),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1599 96),(R Z6945 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R Z7375 u11 11) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4816⟩,⟨⟨Z1042,Z6392,Z1042,Z1042⟩,⟨Z1873,(R (R Z7084 u7 7) u71 71),Z1873,Z1873⟩,⟨Z2807,(R (R Z7479 u77 77) u119 119),Z2807,Z2807⟩,Z5161⟩⟩,⟨⟨⟨Z185,Z5584,Z185,Z185⟩,⟨Z1286,(R (R (R Z6745 u4 4) u7 7) u71 71),Z1286,Z1286⟩,⟨Z2113,(R Z7191 u77 77),Z2113,Z2113⟩,⟨Z3189,Z7715,Z3189,Z3189⟩⟩,⟨⟨Z491,Z5862,Z491,Z491⟩,⟨(R u96 Z1458 96),(R Z6860 u4 4),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R (R Z7300 u11 11) u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3656⟩,⟨⟨(R (R Z745 u7 7) u11 11),(R (R Z6168 u7 7) u71 71),(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R u96 Z1643 96),Z7017,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R Z7400 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4960⟩,⟨⟨Z1098,(R Z6512 u116 116),Z1098,Z1098⟩,⟨Z1930,(R (R (R Z7114 u7 7) u71 71) u119 119),Z1930,Z1930⟩,⟨Z2958,(R Z7525 u116 116),Z2958,Z2958⟩,Z5267⟩⟩,⟨⟨⟨Z267,Z5697,Z267,Z267⟩,⟨Z1336,(R (R Z6767 u4 4) u11 11),Z1336,Z1336⟩,⟨Z2162,Z7214,Z2162,Z2162⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7766 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z539,(R (R (R Z5958 u4 4) u7 7) u71 71),Z539,Z539⟩,⟨Z1510,(R (R Z6889 u7 7) u71 71),Z1510,Z1510⟩,⟨Z2313,(R Z7319 u11 11),Z2313,Z2313⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6284 u11 11),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,(R (R (R Z7047 u7 7) u71 71) u116 116),Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R Z7431 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5045⟩,⟨⟨Z1134,(R Z6624 u123 123),Z1134,Z1134⟩,⟨Z1958,(R (R Z7132 u7 7) u71 71),Z1958,Z1958⟩,⟨(R Z2998 u114 114),Z7636,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5406⟩⟩,⟨⟨⟨Z296,Z5761,Z296,Z296⟩,⟨Z1356,(R (R (R Z6791 u4 4) u77 77) u123 123),Z1356,Z1356⟩,⟨Z2183,Z7245,Z2183,Z2183⟩,⟨Z3395,Z7831,Z3395,Z3395⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R Z6044 u77 77),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1549 96),Z6910,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R Z7350 u11 11),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3877⟩,⟨⟨(R u19 Z941 19),(R Z6332 u77 77),(R u19 Z941 19),(R u19 Z941 19)⟩,⟨Z1818,(R (R (R Z7065 u7 7) u11 11) u71 71),Z1818,Z1818⟩,⟨Z2750,(R Z7452 u77 77),Z2750,Z2750⟩,Z5114⟩,⟨⟨Z1163,(R Z6692 u119 119),Z1163,Z1163⟩,⟨Z1991,(R (R (R Z7156 u7 7) u71 71) u123 123),Z1991,Z1991⟩,⟨Z3073,Z7664,Z3073,Z3073⟩,Z5456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1241 96),(R (R (R Z6731 u4 4) u7 7) u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),(R Z7177 u11 11),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7694,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z459,Z5833,Z459,Z459⟩,⟨(R u32 Z1430 32),(R (R Z6837 u4 4) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z7284,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3566⟩,⟨⟨Z671,(R (R Z6121 u7 7) u71 71),Z671,Z671⟩,⟨(R u96 Z1603 96),Z6979,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R Z7379 u11 11) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4861⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6452,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1899,(R (R (R Z7089 u7 7) u71 71) u116 116),Z1899,Z1899⟩,⟨(R (R Z2811 u53 53) u183 183),(R (R Z7485 u77 77) u119 119),(R (R Z2811 u53 53) u183 183),(R (R Z2811 u53 53) u183 183)⟩,Z5172⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5624,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6749 u4 4) u77 77),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7197 u77 77),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3206,(R Z7727 u119 119),Z3206,Z3206⟩⟩,⟨⟨Z498,Z5866,Z498,Z498⟩,⟨Z1483,(R Z6866 u4 4),Z1483,Z1483⟩,⟨(R u112 Z2285 112),(R (R Z7304 u11 11) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3675⟩,⟨⟨Z769,(R Z6212 u116 116),Z769,Z769⟩,⟨(R u96 Z1647 96),(R (R Z7025 u116 116) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R Z7406 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z5015⟩,⟨⟨Z1104,Z6532,Z1104,Z1104⟩,⟨Z1936,(R (R Z7118 u7 7) u71 71),Z1936,Z1936⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7541,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5309⟩⟩,⟨⟨⟨Z276,Z5704,Z276,Z276⟩,⟨Z1340,(R (R (R Z6773 u4 4) u11 11) u116 116),Z1340,Z1340⟩,⟨Z2167,Z7231,Z2167,Z2167⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7801 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z545,(R (R Z6008 u4 4) u116 116),Z545,Z545⟩,⟨(R Z1516 u77 77),(R (R Z6894 u7 7) u71 71),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2326,(R Z7336 u11 11),Z2326,Z2326⟩,Z3829⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6296 u77 77),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1749,(R (R (R Z7051 u7 7) u71 71) u123 123),Z1749,Z1749⟩,⟨(R u112 Z2487 112),(R Z7436 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5072⟩,⟨⟨Z1140,(R Z6640 u119 119),Z1140,Z1140⟩,⟨Z1963,(R (R Z7136 u7 7) u71 71),Z1963,Z1963⟩,⟨Z3018,Z7644,Z3018,Z3018⟩,Z5411⟩⟩,⟨⟨⟨Z353,Z5780,Z353,Z353⟩,⟨Z1360,(R Z6799 u4 4),Z1360,Z1360⟩,⟨Z2187,Z7250,Z2187,Z2187⟩,Z3433⟩,⟨⟨Z595,Z6060,Z595,Z595⟩,⟨(R u96 Z1559 96),(R Z6920 u11 11),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z7355 u11 11),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z4733⟩,⟨⟨(R (R (R u19 (R Z958 u17 17) 19) u51 51) u147 147),(R (R Z6343 u77 77) u123 123),(R (R (R u19 (R Z958 u17 17) 19) u51 51) u147 147),(R (R (R u19 (R Z958 u17 17) 19) u51 51) u147 147)⟩,⟨(R (R Z1840 u4 4) u35 35),(R (R (R Z7070 u7 7) u71 71) u77 77),(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7465 u77 77),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5123⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z6708,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R (R Z2027 u71 71) u119 119),(R (R (R Z7160 u7 7) u71 71) u116 116),(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨(R (R Z3099 u116 116) u123 123),Z7668,(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z5473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1247 96),(R (R (R Z6736 u4 4) u7 7) u71 71),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),(R (R Z7182 u11 11) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3158,Z7707,Z3158,Z3158⟩⟩,⟨⟨Z478,Z5841,Z478,Z478⟩,⟨(R u96 Z1444 96),(R Z6843 u4 4),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R Z7290 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3615⟩,⟨⟨Z697,(R (R Z6140 u7 7) u71 71),Z697,Z697⟩,⟨(R u96 Z1607 96),Z6985,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7384 u11 11) u116 116) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4885⟩,⟨⟨Z1082,(R Z6472 u116 116),Z1082,Z1082⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z7093 u7 7) u71 71) u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2844,Z7504,Z2844,Z2844⟩,Z5181⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5649,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,(R Z6756 u4 4),Z1316,Z1316⟩,⟨Z2138,(R Z7201 u77 77),Z2138,Z2138⟩,⟨Z3211,Z7749,Z3211,Z3211⟩⟩,⟨⟨Z504,Z5870,Z504,Z504⟩,⟨Z1489,(R (R (R Z6870 u4 4) u116 116) u119 119),Z1489,Z1489⟩,⟨Z2300,(R Z7309 u11 11),Z2300,Z2300⟩,Z3716⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R Z6225 u123 123),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1652 96),(R (R (R Z7037 u7 7) u11 11) u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R Z7410 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5028⟩,⟨⟨Z1121,Z6560,Z1121,Z1121⟩,⟨Z1946,(R (R Z7123 u7 7) u71 71),Z1946,Z1946⟩,⟨Z2985,(R Z7546 u116 116),Z2985,Z2985⟩,Z5339⟩⟩,⟨⟨⟨Z283,Z5727,Z283,Z283⟩,⟨Z1347,(R (R Z6781 u4 4) u77 77),Z1347,Z1347⟩,⟨Z2171,(R Z7236 u123 123),Z2171,Z2171⟩,⟨Z3331,(R (R Z7821 u116 116) u123 123),Z3331,Z3331⟩⟩,⟨⟨Z557,(R (R Z6024 u4 4) u123 123),Z557,Z557⟩,⟨(R u32 Z1523 32),(R (R Z6898 u7 7) u71 71),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R (R Z7341 u11 11) u123 123),Z2333,Z2333⟩,Z3860⟩,⟨⟨Z920,(R Z6308 u77 77),Z920,Z920⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R (R Z7056 u7 7) u11 11) u71 71),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2648,(R (R Z7440 u77 77) u119 119),Z2648,Z2648⟩,Z5082⟩,⟨⟨Z1144,Z6652,Z1144,Z1144⟩,⟨Z1971,(R (R (R Z7148 u7 7) u71 71) u119 119),Z1971,Z1971⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7648 u119 119),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5420⟩⟩,⟨⟨⟨Z392,Z5787,Z392,Z392⟩,⟨(R u19 Z1375 19),(R Z6821 u4 4),(R u19 Z1375 19),(R u19 Z1375 19)⟩,⟨Z2201,(R Z7266 u116 116),Z2201,Z2201⟩,Z3439⟩,⟨⟨Z611,(R Z6080 u116 116),Z611,Z611⟩,⟨(R u32 Z1573 32),(R Z6925 u11 11),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R Z7359 u11 11),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4749⟩,⟨⟨Z1027,Z6361,Z1027,Z1027⟩,⟨(R u99 Z1846 99),(R (R (R Z7075 u7 7) u71 71) u77 77),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7470 u77 77) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z5134⟩,⟨⟨(R u32 Z1210 32),(R (R Z6715 u4 4) u11 11),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R (R Z7164 u7 7) u71 71),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,Z7672,Z3108,Z3108⟩,Z5487⟩⟩⟩,⟨⟨⟨⟨Z181,Z5577,Z181,Z181⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R Z6741 u4 4) u7 7) u71 71),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7186 u11 11) u123 123),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3180,Z7711,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5852,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1451 96),(R Z6847 u4 4),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R (R Z7295 u11 11) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3620⟩,⟨⟨(R Z720 u77 77),(R (R (R Z6156 u7 7) u71 71) u119 119),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1636 32),(R Z6995 u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),(R (R Z7394 u11 11) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4903⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6492,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1924,(R (R Z7110 u7 7) u71 71),Z1924,Z1924⟩,⟨(R (R Z2887 u116 116) u119 119),Z7514,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z5189⟩⟩,⟨⟨⟨Z247,Z5656,Z247,Z247⟩,⟨Z1327,(R (R Z6760 u4 4) u119 119),Z1327,Z1327⟩,⟨Z2146,(R Z7209 u116 116),Z2146,Z2146⟩,⟨(R (R Z3259 u119 119) u123 123),Z7753,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z508,Z5934,Z508,Z508⟩,⟨Z1499,(R (R Z6884 u7 7) u71 71),Z1499,Z1499⟩,⟨Z2307,(R (R Z7314 u11 11) u116 116),Z2307,Z2307⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6262 u11 11),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),(R (R Z7042 u7 7) u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z7427 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5038⟩,⟨⟨Z1127,(R Z6616 u119 119),Z1127,Z1127⟩,⟨Z1954,(R (R Z7127 u7 7) u71 71),Z1954,Z1954⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7557 u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5381⟩⟩,⟨⟨⟨Z292,Z5749,Z292,Z292⟩,⟨Z1352,(R (R (R Z6787 u4 4) u77 77) u116 116),Z1352,Z1352⟩,⟨Z2178,Z7241,Z2178,Z2178⟩,⟨Z3339,Z7826,Z3339,Z3339⟩⟩,⟨⟨(R Z563 u67 67),Z6036,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1535 32),(R Z6902 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u77 77),(R Z7346 u11 11),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3873⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6320 u77 77),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u115 (R u99 Z1797 99) 115),(R (R (R Z7061 u7 7) u11 11) u71 71),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7445 u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5101⟩,⟨⟨Z1148,(R Z6672 u116 116),Z1148,Z1148⟩,⟨Z1975,(R (R (R Z7152 u7 7) u71 71) u116 116),Z1975,Z1975⟩,⟨Z3060,Z7660,Z3060,Z3060⟩,Z5434⟩⟩,⟨⟨⟨Z405,Z5810,Z405,Z405⟩,⟨(R (R Z1408 u83 83) u123 123),(R (R Z6825 u4 4) u119 119),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2219,Z7273,Z2219,Z2219⟩,Z3456⟩,⟨⟨Z621,Z6100,Z621,Z621⟩,⟨(R u32 Z1578 32),(R Z6941 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R (R Z7371 u11 11) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4767⟩,⟨⟨(R (R Z1038 u83 83) u116 116),(R Z6380 u116 116),(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1857,(R (R (R Z7079 u7 7) u71 71) u77 77),Z1857,Z1857⟩,⟨(R Z2786 u114 114),(R (R Z7474 u77 77) u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z5150⟩,⟨⟨(R u32 Z1218 32),(R Z6723 u4 4),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R (R (R (R Z7168 u7 7) u71 71) u119 119) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7681,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28083 ok28083)
