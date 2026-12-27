import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918844286085726280) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 84671790792716) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 111063828348996) (lf 43435743043599) (lf 43435743043599)) (lf 1148555360443678910)) (node (node (lf 81000834017446539126980612) (lf 7822176175558769311768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416622757) (lf 738668411462385678) (lf 12416622757) (lf 12416622757)) (node (lf 5973401685) (lf 9076897070334237114436) (lf 5973401685) (lf 5973401685)) (lf 3211559)) (node (node (lf 116560313417880) (lf 7895963155152276619294) (lf 116560313417880) (lf 116560313417880)) (node (lf 103916399648923) (lf 90170288537626) (lf 103916399648923) (lf 103916399648923)) (lf 16644636840) (lf 3539297)) (node (node (lf 86441664369572614550798350) (lf 16778215457) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 9002812838871671652388) (lf 1613893) (lf 1613893)) (lf 2023543) (lf 819744752848519196))) (node (node (node (lf 1006706695) (lf 981902379597906006) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 6567788564747913576460) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 130855440597066) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 25840603750411) (lf 8043564126041450856472) (lf 25840603750411) (lf 25840603750411)) (node (lf 65425170161687) (lf 9002812826777043746830) (lf 65425170161687) (lf 65425170161687)) (node (lf 16846119115) (lf 9003083075740035301450) (lf 16846119115) (lf 16846119115)) (lf 3424565)) (node (node (lf 963870386419859607) (lf 7600842277067709333544) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 111061009776666) (lf 8389107771) (lf 8389107771)) (lf 69826572574767) (lf 3342711)) (node (node (lf 1351717) (lf 9002650693891923230728) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 9002920925262728740900) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 2039929) (lf 837759151492251678))) (node (node (node (lf 79791760605864921497911300) (lf 8043618164838932889616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686383) (lf 7453286323483111211020) (lf 16174686383) (lf 16174686383)) (node (lf 1531287650685304900) (lf 135256305746036) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3244301)) (node (node (lf 113811198828687) (lf 7379535382582227583000) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322663) (lf 7231817313704694988822) (lf 135802505322663) (lf 135802505322663)) (lf 1679517) (lf 3293511)) (node (node (lf 85232590831888008332066826) (lf 7822347321140702724136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16980091037) (lf 9002902905366661087258) (lf 16980091037) (lf 16980091037)) (lf 1080995317913600174) (lf 3506557)) (node (node (lf 1324083581899038726) (lf 111059801817096) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 13490495625) (lf 130853024677926) (lf 13490495625) (lf 13490495625)) (lf 1702428837122097210) (lf 954857689941966892))) (node (node (node (lf 5033287691) (lf 7379409281792660979736) (lf 5033287691) (lf 5033287691)) (node (lf 1089971177462849698) (lf 1125976880844734476) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 65426781003847) (lf 1098976173398786098) (lf 65426781003847) (lf 65426781003847)) (lf 3424537)) (node (node (lf 96766755192968) (lf 9372062965723380514840) (lf 96766755192968) (lf 96766755192968)) (node (lf 12416639157) (lf 130851950936086) (lf 12416639157) (lf 12416639157)) (lf 1990851) (lf 3277139)) (node (node (lf 1286173) (lf 10066599958) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 747687705345048612) (lf 12819226783) (lf 12819226783)) (lf 16846315699) (lf 878288798956634136)) (node (node (lf 11342766245) (lf 8781559980984648679432) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 9224281855247157641254) (lf 1679437) (lf 1679437)) (lf 14020102025499227619388) (lf 900819991971561526)))) (node (node (node (node (lf 155655) (lf 954875282128011340) (lf 155655) (lf 155655)) (node (lf 96768634421388) (lf 6125057699778824273932) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405532717255) (lf 134153572876356) (lf 131405532717255) (lf 131405532717255)) (lf 1056895)) (node (node (lf 95118293049483) (lf 9150341748868272947224) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443154597) (lf 9224110705267177717774) (lf 16443154597) (lf 16443154597)) (node (lf 5973385241) (lf 909835983628353606) (lf 5973385241) (lf 5973385241)) (lf 3326247)) (node (node (lf 47832447049751) (lf 6862972508620426952734) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610995) (lf 738675008532152346) (lf 138001528610995) (lf 138001528610995)) (lf 137454927306954) (lf 3285391)) (node (node (lf 855771350710796430) (lf 7231754255613330292744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4899512325) (lf 882795694166409252) (lf 4899512325) (lf 4899512325)) (lf 1684415537923154006) (lf 954852741669879836))) (node (node (node (lf 1543626759) (lf 1135026963804553306) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 9224119711366920847372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1522266157712302098) (lf 14093746258) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3416479)) (node (node (lf 81604190059559036492267526) (lf 7379508360984463310872) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101717107957911) (lf 9076680867865308987406) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1126034055449444460) (lf 120410684874907) (lf 120410684874907)) (lf 3506491)) (node (node (lf 10330573028833030774792) (lf 7379508369780556333096) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094009373) (lf 134150754304026) (lf 4094009373) (lf 4094009373)) (lf 1648379043718479918) (lf 3187075)) (node (node (lf 2751766533) (lf 90169080578056) (lf 2751766533) (lf 2751766533)) (node (lf 118211393167559) (lf 9224317882944665042980) (lf 118211393167559) (lf 118211393167559)) (lf 16712130805) (lf 1134996726899245086))) (node (node (node (lf 110511187435657) (lf 6862891440528599253016) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 7453367388276404027404) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 8781532982476628590642) (lf 1745107) (lf 1745107)) (lf 3211535)) (node (node (lf 927837191354318991) (lf 8043681219631762702360) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651925158) (lf 7453223278585886048278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6376087631) (lf 3195211)) (node (node (lf 102815008792731) (lf 7600842279266732589100) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 9076707896060143026202) (lf 4228341791) (lf 4228341791)) (lf 13577380161132323012656) (lf 734170311808974864)) (node (node (lf 819750800968704162) (lf 134149546344456) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1486230763086635018) (lf 7231925408891845099558) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 139105067163867) (lf 1116987276527599660))) (node (node (node (lf 13624254603) (lf 7895918115857467949080) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 82472901722126) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 7748542345840383574084) (lf 65426780905495) (lf 65426780905495)) (lf 3277083)) (node (node (lf 5570224147) (lf 9371657643955939688476) (lf 5570224147) (lf 5570224147)) (node (lf 12416622761) (lf 7231925400095752077334) (lf 12416622761) (lf 12416622761)) (lf 892997) (lf 3424597)) (node (node (lf 1279055281669775372) (lf 11945787425) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 96718788214909369626001440) (lf 97867541135396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727597867061) (lf 878297595049787416)) (node (node (lf 11342766217) (lf 1098953083654602760) (lf 11342766217) (lf 11342766217)) (node (lf 59928551710733) (lf 9076897053841562697766) (lf 59928551710733) (lf 59928551710733)) (lf 139105067245757) (lf 963877534855512118)))) (node (node (node (node (lf 1597579) (lf 1117004868713644108) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 7453223273088327909388) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813011087502) (lf 115462009143366) (lf 113813011087502) (lf 113813011087502)) (lf 3162371)) (node (node (lf 774704907479523466) (lf 7600833261072361553944) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339772796951) (lf 107761669537806) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033349713947) (lf 945864780647383110) (lf 50033349713947) (lf 50033349713947)) (lf 3506477)) (node (node (lf 84023517546404981246148614) (lf 9150422816960100646942) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004373065261234) (lf 7231871359099246788634) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 68727060930605) (lf 3457393)) (node (node (lf 104464276177038) (lf 9076428662987640897544) (lf 104464276177038) (lf 104464276177038)) (node (lf 117111747322053) (lf 7748524313849688014884) (lf 117111747322053) (lf 117111747322053)) (lf 140204444672183) (lf 1116982328255512604))) (node (node (node (lf 4764917767) (lf 1144052854756982908) (lf 4764917767) (lf 4764917767)) (node (lf 7583703087) (lf 111060070252556) (lf 7583703087) (lf 7583703087)) (node (lf 1089988771796639938) (lf 137453047332946) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3547567)) (node (node (lf 81605370723245044522893318) (lf 7379517368183718068248) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 135802102669463) (lf 945833994321805326) (lf 135802102669463) (lf 135802102669463)) (lf 1794261) (lf 3473729)) (node (node (lf 32437673631771) (lf 7600878305864728363048) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 7453286331179692605466) (lf 12685107373) (lf 12685107373)) (lf 132507192090799) (lf 3277179)) (node (node (lf 810742502202319010) (lf 9002749773083725561864) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661570228418) (lf 9224471005331995918372) (lf 117661570228418) (lf 117661570228418)) (lf 2056315) (lf 918826693899681832))) (node (node (node (lf 109962438246537) (lf 8043483061248158040088) (lf 109962438246537) (lf 109962438246537)) (node (lf 32439284441139) (lf 9076680866765797359628) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416773) (lf 7748524321546269409330) (lf 16443416773) (lf 16443416773)) (lf 3490065)) (node (node (lf 26939175854089) (lf 7822347312344609701912) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653868811560468630) (lf 7231871356900223533078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8523604047) (lf 3342667)) (node (node (lf 120407194820747) (lf 9371783759039157452854) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 1125984577426128922) (lf 8523341855) (lf 8523341855)) (lf 16577896691) (lf 774708755769425936)) (node (node (lf 100067236438178) (lf 7748434226463977652232) (lf 100067236438178) (lf 100067236438178)) (node (lf 113813212455051) (lf 9076680881059448520742) (lf 113813212455051) (lf 113813212455051)) (lf 9372081034555501134042) (lf 918829992434565166))) (node (node (node (lf 909811796654784651) (lf 9297870665461944008728) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11363716799950966136868) (lf 6051225688587089690638) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 9224281871739832057924) (lf 118211661586583) (lf 118211661586583)) (lf 3440925)) (node (node (lf 12147990681) (lf 6346436652957855711262) (lf 12147990681) (lf 12147990681)) (node (lf 16711622825) (lf 882787997585014806) (lf 16711622825) (lf 16711622825)) (lf 565285) (lf 3359067)) (node (node (lf 1286285) (lf 13556596769) (lf 1286285) (lf 1286285)) (node (lf 1548473) (lf 115459727441956) (lf 1548473) (lf 1548473)) (lf 68727329169461) (lf 918823944382414872)) (node (node (lf 12416524453) (lf 78074720927756) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 111062620389426) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 115457138711704186634616894) (lf 954865386523361338)))) (node (node (node (node (lf 4630585349) (lf 1135020366734786638) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 9002749775282748817420) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 135253218738246) (lf 5436465225) (lf 5436465225)) (lf 3227907)) (node (node (lf 1171471) (lf 7379481339386699038744) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 135249460641806) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844702937114) (lf 9224471024023693590598) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277107)) (node (node (lf 118209782161559) (lf 7600833269868454576168) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 9224119719063502241818) (lf 1548349) (lf 1548349)) (lf 68726792233005) (lf 3228023)) (node (node (lf 270353) (lf 78074452492296) (lf 270353) (lf 270353)) (node (lf 116561924366530) (lf 9224263839749136498724) (lf 116561924366530) (lf 116561924366530)) (lf 1144050661371822262) (lf 878294296917508126))) (node (node (node (lf 22541129293829) (lf 7822104113566684741648) (lf 22541129293829) (lf 22541129293829)) (node (lf 7583703057) (lf 134149814779916) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 16778215532) (lf 48933972369477) (lf 48933972369477)) (lf 3227913)) (node (node (lf 96217938927759) (lf 8043600154838469885976) (lf 96217938927759) (lf 96217938927759)) (node (lf 100617327796375) (lf 1107963581578444814) (lf 100617327796375) (lf 100617327796375)) (lf 1745101) (lf 3162439)) (node (node (lf 50029859659787) (lf 7527109343968265453608) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685058205) (lf 882790196608270362) (lf 12685058205) (lf 12685058205)) (lf 140203773485263) (lf 3391869)) (node (node (lf 1368103) (lf 9076545756577952743432) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 108862791794726) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 69827243499579) (lf 819749701120606252))) (node (node (node (lf 1006739467) (lf 6420178589958019465240) (lf 1006739467) (lf 1006739467)) (node (lf 102816619602099) (lf 945832894810177548) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 909824988512075826) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 79724190736521) (lf 7896161310237346398232) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 108861718052886) (lf 8120639543) (lf 8120639543)) (lf 12987084340326780502048) (lf 3490125)) (node (node (lf 981871590655615114) (lf 9127075848) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 6567788577942053109796) (lf 17114325179) (lf 17114325179)) (lf 16846348531) (lf 1134996725959720976)) (node (node (lf 10920724719606218129416) (lf 9224254817156718952456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8043708269824413548682) (lf 9076689888258703278118) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9298289549712696230074) (lf 918833290969448500))) (node (node (node (lf 42334217707533) (lf 6715371531134182948888) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460787) (lf 6125057700878335901710) (lf 134702859460787) (lf 134702859460787)) (node (lf 118211594469526) (lf 1098986069003436100) (lf 118211594469526) (lf 118211594469526)) (lf 3359007)) (node (node (lf 12080873624) (lf 6862945487022662680606) (lf 12080873624) (lf 12080873624)) (node (lf 67623924949019) (lf 9224254824853300346902) (lf 67623924949019) (lf 67623924949019)) (lf 16711753897) (lf 3408225)) (node (node (lf 52228882915343) (lf 15972810785) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 135250937036836) (lf 1614019) (lf 1614019)) (lf 1135043461982863540) (lf 756694358065217564)) (node (node (lf 1417261) (lf 82472767504396) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 134152364916786) (lf 13758931085) (lf 13758931085)) (lf 140204578889919) (lf 1080966176089964602))))) (node (node (node (node (node (lf 90117) (lf 918844288233209928) (lf 90117) (lf 90117)) (node (lf 103915460010125) (lf 6567734521552385032204) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 115461874925636) (lf 61028197556239) (lf 61028197556239)) (lf 140204511772862)) (node (node (lf 86321394720907) (lf 7895963151853741735960) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443187381) (lf 8781388847497343172622) (lf 16443187381) (lf 16443187381)) (node (lf 5973401673) (lf 9224471022924181962820) (lf 5973401673) (lf 5973401673)) (lf 3227943)) (node (node (lf 1237015) (lf 8043537107742221467678) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 7231862351899992031258) (lf 138001394393267) (lf 138001394393267)) (lf 16846282987) (lf 3178861)) (node (node (lf 86441664369572614550765582) (lf 6051162634893771505672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 9224173767756588924964) (lf 46734412161093) (lf 46734412161093)) (lf 69827109511255) (lf 837759151358033948))) (node (node (node (lf 1543577607) (lf 1135024764781297750) (lf 1543577607) (lf 1543577607)) (node (lf 855780697969049742) (lf 7231871351402665394188) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033618231379) (lf 134153975529546) (lf 50033618231379) (lf 50033618231379)) (lf 3318163)) (node (node (lf 43432789794827) (lf 9150368770466037219352) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 882783599538503694) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698504347) (lf 9003083080138081812562) (lf 14698504347) (lf 14698504347)) (lf 3408183)) (node (node (lf 117659959230615) (lf 7895990182247599030312) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074925) (lf 115459056353306) (lf 4094074925) (lf 4094074925)) (lf 62129856700463) (lf 3408249)) (node (node (lf 24741763391493) (lf 82472499068936) (lf 24741763391493) (lf 24741763391493)) (node (lf 1468216364308684806) (lf 9076707901557701165092) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 113643749955258445950812216) (lf 878304192522305566))) (node (node (node (lf 79791760605869320014209030) (lf 5829873772398985314328) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879686313) (lf 801717706734059532) (lf 11879686313) (lf 11879686313)) (node (lf 1531287650886656068) (lf 137455329034356) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3293453)) (node (node (lf 783713206245908618) (lf 7600896311467144855576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802505322647) (lf 90170020102166) (lf 135802505322647) (lf 135802505322647)) (lf 2072733) (lf 3342663)) (node (node (lf 85232590957988797898440714) (lf 9150512894450206359592) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 7748542322750639390746) (lf 1564735) (lf 1564735)) (lf 1144046262788145326) (lf 3539325)) (node (node (lf 1324087979945549830) (lf 115457848393736) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 110514207752328) (lf 134151559610406) (lf 110514207752328) (lf 110514207752328)) (lf 1702429936633724986) (lf 963864889196724268))) (node (node (node (lf 5033385995) (lf 7526983234382605828120) (lf 5033385995) (lf 5033385995)) (node (lf 1089973376486105250) (lf 9076897039547911536652) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 47834326425623) (lf 7453376426261984362564) (lf 47834326425623) (lf 47834326425623)) (lf 3490073)) (node (node (lf 96766755176584) (lf 6198817663272125448220) (lf 96766755176584) (lf 96766755176584)) (node (lf 12416639145) (lf 134150485868566) (lf 12416639145) (lf 12416639145)) (lf 1990819) (lf 3293523)) (node (node (lf 10478020867438799962124) (lf 10335035418) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325167) (lf 8781397866791225835556) (lf 17114325167) (lf 17114325167)) (lf 16309182643) (lf 756694357796782104)) (node (node (lf 97318121824393) (lf 9002920909869565952008) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 9224317884044176670758) (lf 44535388921925) (lf 44535388921925)) (lf 14020102025499227553852) (lf 918834390481076278)))) (node (node (node (node (lf 155659) (lf 963882481382768716) (lf 155659) (lf 155659)) (node (lf 103365905588364) (lf 90169349013516) (lf 103365905588364) (lf 103365905588364)) (node (lf 113813078204559) (lf 135253084520516) (lf 113813078204559) (lf 113813078204559)) (lf 1056893)) (node (node (lf 112711552835723) (lf 9297915701458217795608) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 7231871352502177021966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 9002920943954426413126) (lf 1794139) (lf 1794139)) (lf 3408169)) (node (node (lf 84022336846697872777953286) (lf 7527055295275178770462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 138001528610971) (lf 9002749782979330211866) (lf 138001528610971) (lf 138001528610971)) (lf 7584194637) (lf 3309935)) (node (node (lf 87421510402190) (lf 7748263089678137262088) (lf 87421510402190) (lf 87421510402190)) (node (lf 5704884293) (lf 9076680879959936892964) (lf 5704884293) (lf 5704884293)) (lf 1684412239320891446) (lf 963859940924637212))) (node (node (node (lf 2617368583) (lf 1144034163059310682) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 97865930522636) (lf 1450033) (lf 1450033)) (node (lf 1522266157846519826) (lf 130855977467986) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3449251)) (node (node (lf 81605370651179753903570950) (lf 7600869289869380583448) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135802102669491) (lf 891790798793261070) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 9224480053213180903534) (lf 138003407855771) (lf 138003407855771)) (lf 3350935)) (node (node (lf 10268893321) (lf 7600869298665473605672) (lf 10268893321) (lf 10268893321)) (node (lf 8389107757) (lf 135250265948186) (lf 8389107757) (lf 8389107757)) (lf 1648386740299874350) (lf 3195259)) (node (node (lf 3557072901) (lf 6567779555349635563528) (lf 3557072901) (lf 3557072901)) (node (lf 963883583378350274) (lf 1107975676206350372) (lf 963883583378350274) (lf 963883583378350274)) (lf 136905775554745) (lf 774711505823563816))) (node (node (node (lf 110512261243017) (lf 7379400274593406222360) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 7748515293456293724172) (lf 16174686377) (lf 16174686377)) (node (lf 134704470319301) (lf 9002893911361545863218) (lf 134704470319301) (lf 134704470319301)) (lf 3244303)) (node (node (lf 927837191354310794) (lf 9150485864056349065240) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9076653869361651925142) (lf 9002749780780306956310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376087583) (lf 3244363)) (node (node (lf 102814874558603) (lf 6863008546213539004462) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 945840591391571994) (lf 4228309039) (lf 4228309039)) (lf 13577380161132188794928) (lf 878285499884830736)) (node (node (lf 819750800968704162) (lf 135249057988616) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1486237360156401674) (lf 9002812839971183280166) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 139105067032763) (lf 1135001675037114412))) (node (node (node (lf 10403045515) (lf 8043492068447412797464) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834789) (lf 6567716508253387145230) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151174) (lf 909834884116725828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293467)) (node (node (lf 3422773267) (lf 6420223628153316507676) (lf 3422773267) (lf 3422773267)) (node (lf 12416622745) (lf 801723204292198422) (lf 12416622745) (lf 12416622745)) (lf 892965) (lf 3490133)) (node (node (lf 10537361549) (lf 11946434610) (lf 10537361549) (lf 10537361549)) (node (lf 1564861) (lf 107763145932836) (lf 1564861) (lf 1564861)) (lf 66528305913909) (lf 810737553325326360)) (node (node (lf 97318121808009) (lf 1125974681821478920) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 9224471006431507546150) (lf 59928551661581) (lf 59928551661581)) (lf 139105000128700) (lf 981884785264377910)))) (node (node (node (node (lf 13020446858) (lf 1135019267223158860) (lf 13020446858) (lf 13020446858)) (node (lf 34637770711055) (lf 7748371178268217606156) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855776895118) (lf 13288439878) (lf 130855776895118) (lf 130855776895118)) (lf 3187075)) (node (node (lf 918820095555379338) (lf 7895981166252251250712) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772698647) (lf 111060204470286) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694811) (lf 8781596043866528170054) (lf 67626072694811) (lf 67626072694811)) (lf 3506479)) (node (node (lf 84023517546408279781031942) (lf 9297996769550045495326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004373065261210) (lf 7453232287984164061210) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 62129722466349) (lf 3482023)) (node (node (lf 270367) (lf 9224002615577585745928) (lf 270367) (lf 270367)) (node (lf 954875284611965122) (lf 891802893421166628) (lf 954875284611965122) (lf 954875284611965122)) (lf 136905775308983) (lf 1134996726765027356))) (node (node (node (lf 4765048839) (lf 5756068777307456864272) (lf 4765048839) (lf 4765048839)) (node (lf 3288703017) (lf 115458116829196) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970819895490) (lf 15972810860) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3383707)) (node (node (lf 87420906365067) (lf 7600878297068635340824) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015642841255) (lf 9002956941965119864846) (lf 105015642841255) (lf 105015642841255)) (lf 1794253) (lf 3506497)) (node (node (lf 50029859676187) (lf 7822239234749645635624) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 9002812833374113513498) (lf 12685107357) (lf 12685107357)) (lf 140203907735759) (lf 3309947)) (node (node (lf 94569275629730) (lf 9076536749378697986056) (lf 94569275629730) (lf 94569275629730)) (node (lf 1646665) (lf 9224480012531250675748) (lf 1646665) (lf 1646665)) (lf 69827377979483) (lf 981877088682983464))) (node (node (node (lf 109962438312073) (lf 9297861658262689251352) (lf 109962438312073) (lf 109962438312073)) (node (lf 1378131176279400466) (lf 9224254819355742208012) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1745093) (lf 891810590002561074) (lf 1745093) (lf 1745093)) (lf 3162391)) (node (node (lf 44531361898505) (lf 8043708241229526974488) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 747680008763654166) (lf 1515577) (lf 1515577)) (lf 8523603999) (lf 3375437)) (node (node (lf 120409073901723) (lf 7527172402059630149686) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 9076897047244492931098) (lf 12819325111) (lf 12819325111)) (lf 16846332147) (lf 837759150552727568)) (node (node (lf 1384489) (lf 7305793433487435923464) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 9224254833649393369126) (lf 129207314784459) (lf 129207314784459)) (lf 9372081034555501134010) (lf 981880387217866798))) (node (node (node (lf 1155085) (lf 9371657641756916432920) (lf 1155085) (lf 1155085)) (node (lf 12416622771) (lf 84671925010446) (lf 12416622771) (lf 12416622771)) (node (lf 135804116164759) (lf 945863681135755332) (lf 135804116164759) (lf 135804116164759)) (lf 3473693)) (node (node (lf 14295474329) (lf 6420223629252828135454) (lf 14295474329) (lf 14295474329)) (node (lf 16711622809) (lf 8781532967083465801750) (lf 16711622809) (lf 16711622809)) (lf 16712081609) (lf 3490139)) (node (node (lf 1548445) (lf 14093533217) (lf 1548445) (lf 1548445)) (node (lf 1548465) (lf 11006738468) (lf 1548465) (lf 1548465)) (lf 139104933028021) (lf 927848735823216664)) (node (node (lf 11342749833) (lf 7231763265011608305676) (lf 11342749833) (lf 11342749833)) (node (lf 13758980293) (lf 115460666966066) (lf 13758980293) (lf 13758980293)) (lf 115457138711704186097745982) (lf 963872585778118714)))) (node (node (node (node (lf 2483134469) (lf 981901277938794580) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 9076536751577721241612) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 137452242026566) (lf 5436448785) (lf 5436448785)) (lf 3252619)) (node (node (lf 25840603766799) (lf 7600842268271616311320) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 137448483930126) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698569931) (lf 1071967769371443274) (lf 14698569931) (lf 14698569931)) (lf 3309875)) (node (node (lf 118209782210711) (lf 6641611585233067819048) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 97866870046746) (lf 4094124085) (lf 4094124085)) (lf 13429788193594314162220) (lf 3252619)) (node (node (lf 1351843) (lf 7231763262812585050120) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7748542328248197529636) (lf 1630279) (lf 1630279)) (lf 1117028513516011702) (lf 774708756708950046))) (node (node (node (lf 40133315338245) (lf 7895891089861657165840) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879702701) (lf 135249326424076) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 134156391448686) (lf 64327135158341) (lf 64327135158341)) (lf 3293449)) (node (node (lf 113810124972175) (lf 9150404799263056248856) (lf 113810124972175) (lf 113810124972175)) (node (lf 135801968418983) (lf 9003083042754686468110) (lf 135801968418983) (lf 135801968418983)) (lf 2072789) (lf 3211591)) (node (node (lf 50031738740763) (lf 7600896320263237877800) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 9002893898167406329882) (lf 16980091061) (lf 16980091061)) (lf 131407411798191) (lf 3416479)) (node (node (lf 30239724216359) (lf 97865662087176) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 111061815083046) (lf 13490512069) (lf 13490512069)) (lf 1702429936701104218) (lf 837764099630121004))) (node (node (node (lf 1812045835) (lf 6641539518842936737816) (lf 1812045835) (lf 1812045835)) (node (lf 133603213615283) (lf 9002956940865608237068) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 8781560004074392862770) (lf 48934106587207) (lf 48934106587207)) (lf 3293463)) (node (node (lf 97316511015049) (lf 8043744270026546003992) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639465) (lf 111060741341206) (lf 3825639465) (lf 3825639465)) (lf 1990891) (lf 3359055)) (node (node (lf 981886983952629915) (lf 9395511308) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 7231871364596804927524) (lf 12819292335) (lf 12819292335)) (lf 16577880275) (lf 734172511369134104)) (node (node (lf 97318121824421) (lf 891787500258377736) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 9224263840848648126502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372076526007534436538) (lf 981883685752750132))) (node (node (node (lf 42334217805837) (lf 6862945483724127797272) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170917) (lf 90169483231246) (lf 12148170917) (lf 12148170917)) (node (lf 135254360342678) (lf 1107993268392394820) (lf 135254360342678) (lf 135254360342678)) (lf 3440927)) (node (node (lf 14228357272) (lf 7379454321087469649950) (lf 14228357272) (lf 14228357272)) (node (lf 11585104751533025091634) (lf 7748524306153106620438) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16644964552) (lf 3440993)) (node (node (lf 34636696838159) (lf 16375513121) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630403) (lf 137449960325156) (lf 1630403) (lf 1630403)) (lf 1117027414004367540) (lf 774708756574732316)) (node (node (lf 59926403915789) (lf 675616917167456268) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 135251876560946) (lf 1695823) (lf 1695823)) (lf 140204578824383) (lf 1116994973108994106))))) (node (node (node (node (node (lf 155653) (lf 981894680869027912) (lf 155653) (lf 155653)) (node (lf 846773498580074636) (lf 7231817308207136849932) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197523471) (lf 13154222148) (lf 61028197523471) (lf 61028197523471)) (lf 140204511707326)) (node (node (lf 95117487743115) (lf 8043537104443686584344) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685058213) (lf 9002749776382260445198) (lf 12685058213) (lf 12685058213)) (node (lf 8120901719) (lf 9224480030123436720196) (lf 8120901719) (lf 8120901719)) (lf 3260711)) (node (node (lf 30238650327047) (lf 9150341752166807830558) (lf 30238650327047) (lf 30238650327047)) (node (lf 138001394393243) (lf 7453223280784909303834) (lf 138001394393243) (lf 138001394393243)) (lf 16040943819) (lf 3211631)) (node (node (lf 87421577519247) (lf 76974940848136) (lf 87421577519247) (lf 87421577519247)) (node (lf 5704851525) (lf 7453367401470543560740) (lf 5704851525) (lf 5704851525)) (lf 69827109511223) (lf 900809546141335580))) (node (node (node (lf 2617319431) (lf 1080983768276009050) (lf 2617319431) (lf 2617319431)) (node (lf 1071953480082833550) (lf 747674511205515276) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1522266157846528083) (lf 135253487173706) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3326211)) (node (node (lf 43433863536651) (lf 9371729699350954491928) (lf 43433863536651) (lf 43433863536651)) (node (lf 93696104730989123407757334) (lf 8781532962685419290638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119067) (lf 1126030756914511980) (lf 16846119067) (lf 16846119067)) (lf 3506487)) (node (node (lf 117659959279767) (lf 9150368779262130241576) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094074909) (lf 10335649818) (lf 4094074909) (lf 4094074909)) (lf 1648386740367253582) (lf 3424633)) (node (node (lf 29139809902597) (lf 84671522357256) (lf 29139809902597) (lf 29139809902597)) (node (lf 1468220762355195910) (lf 9224281854147646013476) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 13872528070710259286072) (lf 918823944785068062))) (node (node (node (lf 79791760605869320014209028) (lf 6198808653873847435288) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11879686289) (lf 9002812825677532119052) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 137455463252086) (lf 14295916741) (lf 14295916741)) (lf 3326221)) (node (node (lf 927828394321764490) (lf 7896044216647034552344) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135801968320663) (lf 7231862349700968775702) (lf 135801968320663) (lf 135801968320663)) (lf 1135026967093543068) (lf 3424585)) (node (node (lf 85232590957989897410068490) (lf 7896161319033439420456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 909811794372542490) (lf 4228341815) (lf 4228341815)) (lf 1144045712696787118) (lf 3359103)) (node (node (lf 1324087980348203014) (lf 9127690248) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1663051) (lf 135251071254566) (lf 1663051) (lf 1663051)) (lf 140204713140467) (lf 981879287706239020))) (node (node (node (lf 9597722763) (lf 7600770210677578252312) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 9224470992137856385036) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426781003799) (lf 891820485607211076) (lf 65426781003799) (lf 65426781003799)) (lf 3195163)) (node (node (lf 1812127763) (lf 6862900449926877265948) (lf 1812127763) (lf 1812127763)) (node (lf 12416639129) (lf 135249997512726) (lf 12416639129) (lf 12416639129)) (lf 133056612024482) (lf 3342675)) (node (node (lf 1279055281669775386) (lf 11006148641) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 17114325151) (lf 9076545771971115532324) (lf 17114325151) (lf 17114325151)) (lf 2007157) (lf 878294296514854936)) (node (node (lf 11879653543) (lf 9002956938666584981512) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710789) (lf 1107976775717978150) (lf 59928551710789) (lf 59928551710789)) (lf 14020102025498824900668) (lf 954863187500105782)))) (node (node (node (node (lf 1161938600137375748) (lf 981896879892283468) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103365704188044) (lf 6567779557548658819084) (lf 103365704188044) (lf 103365704188044)) (node (lf 131405532717199) (lf 137452107808836) (lf 131405532717199) (lf 131405532717199)) (lf 1056889)) (node (node (lf 112711552868493) (lf 9371702677753190219800) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 9076545759876487626766) (lf 1499191) (lf 1499191)) (node (lf 67626341195859) (lf 9076707920249398837318) (lf 67626341195859) (lf 67626341195859)) (lf 3506473)) (node (node (lf 84023517438318590189256710) (lf 7600842271570151194654) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 138001260109979) (lf 9224110711864247484442) (lf 138001260109979) (lf 138001260109979)) (lf 7584194605) (lf 3342703)) (node (node (lf 104464276209814) (lf 630578721870413832) (lf 104464276209814) (lf 104464276209814)) (node (lf 5167947781) (lf 9224254832549881741348) (lf 5167947781) (lf 5167947781)) (lf 1684415537855774774) (lf 981874339434151964))) (node (node (node (lf 4764852231) (lf 1135039058432458864) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 107761535320076) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 134154512400466) (lf 120410953392339) (lf 120410953392339)) (lf 3482023)) (node (node (lf 81605370723237347941498886) (lf 7896017195049270280216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101717107859607) (lf 909805197302775822) (lf 101717107859607) (lf 101717107859607)) (lf 138003407790235) (lf 3375425)) (node (node (lf 101165338640520) (lf 7896017203845363302440) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107741) (lf 137449289236506) (lf 8389107741) (lf 8389107741)) (lf 140203907735787) (lf 3219847)) (node (node (lf 99517413531813) (lf 7231862342004387381256) (lf 99517413531813) (lf 99517413531813)) (node (lf 113263121064130) (lf 1125990074984267812) (lf 113263121064130) (lf 113263121064130)) (lf 16712130745) (lf 878297596123529256))) (node (node (node (lf 92369178460297) (lf 7600761203478323494936) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686353) (lf 882782500026875916) (lf 16174686353) (lf 16174686353)) (node (lf 14295916741) (lf 9076680887656518287410) (lf 14295916741) (lf 14295916741)) (lf 3260687)) (node (node (lf 1187857) (lf 9298059816646293913624) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 9224110709665224228886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6376054863) (lf 3260747)) (node (node (lf 120407060603019) (lf 7896044228741662457902) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 9002956948562189631514) (lf 8523341879) (lf 8523341879)) (lf 16175194289) (lf 734172510832263184)) (node (node (lf 95668787273890) (lf 137448081276936) (lf 95668787273890) (lf 95668787273890)) (node (lf 1486237360290619402) (lf 8781532975879558823974) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 140204578857147) (lf 1144008874291871788))) (node (node (node (lf 13624270987) (lf 8855148807692109463576) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 7231799294908138962958) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 9002920942854914785348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3375389)) (node (node (lf 5570256915) (lf 7379454319987958022172) (lf 5570256915) (lf 5570256915)) (node (lf 16711622837) (lf 9076599807470062682134) (lf 16711622837) (lf 16711622837)) (lf 958533) (lf 3359063)) (node (node (lf 1286299) (lf 13153894433) (lf 1286299) (lf 1286299)) (node (lf 1564857) (lf 108862657576996) (lf 1564857) (lf 1564857)) (lf 8389566549) (lf 878300893584719896)) (node (node (lf 11879653541) (lf 9224479997138087886856) (lf 11879653541) (lf 11879653541)) (node (lf 12248998395249496195084) (lf 107764085456946) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2089087) (lf 1135007172595253302)))) (node (node (node (node (lf 872488965) (lf 1144026466477916236) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 738667311950757900) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855776862350) (lf 130855172161606) (lf 130855776862350) (lf 130855776862350)) (lf 3195139)) (node (node (lf 918828892453707914) (lf 6715398552731947221016) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424767508503) (lf 9530343438) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626072629275) (lf 9002956972751445442630) (lf 67626072629275) (lf 67626072629275)) (lf 3195187)) (node (node (lf 100615985504407) (lf 9371783745845017919518) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126003273486450842) (lf 7748380193164053757978) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8389501005) (lf 3506545)) (node (node (lf 270365) (lf 5534662808028219293704) (lf 270365) (lf 270365)) (node (lf 112163609419970) (lf 9002902910864219226148) (lf 112163609419970) (lf 112163609419970)) (lf 140204310192311) (lf 1144003926019784732))) (node (node (node (lf 1122313) (lf 5829855753602429288464) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 9396125708) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954113218) (lf 16375513196) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3178761)) (node (node (lf 96216999387275) (lf 7822239225953552613400) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015642841239) (lf 1071934784022609934) (lf 105015642841239) (lf 105015642841239)) (lf 2072795) (lf 3522881)) (node (node (lf 50031738724379) (lf 9150404808059149271080) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 7453367395972985421850) (lf 16980091067) (lf 16980091067)) (lf 140203907735727) (lf 3342715)) (node (node (lf 98967322140834) (lf 91268592222216) (lf 98967322140834) (lf 98967322140834)) (node (lf 48933166964805) (lf 97867675353126) (lf 48933166964805) (lf 48933166964805)) (lf 69827377979451) (lf 783720904101576748))) (node (node (node (lf 900812294652559497) (lf 6198817661073102192664) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1378133375302656018) (lf 909804097791148044) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 2007253) (lf 8781541989675883348018) (lf 2007253) (lf 2007253)) (lf 3211543)) (node (node (lf 82209907429036952849072140) (lf 9150512885654113337368) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 97866601611286) (lf 3825655861) (lf 3825655861)) (lf 1056863) (lf 3391821)) (node (node (lf 120409073868939) (lf 9298140900131284402234) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 9224470999834437779482) (lf 12819325103) (lf 12819325103)) (lf 16443662547) (lf 918823943845543952)) (node (node (lf 26940786663461) (lf 882780301003620360) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 891803992932794406) (lf 129207314800843) (lf 129207314800843)) (lf 9372081034555501002938) (lf 1135002774548742190))) (node (node (node (lf 24740957921293) (lf 6420223625954293252120) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 7231817309306648477710) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 9224317900536851087428) (lf 135804116066455) (lf 135804116066455)) (lf 3490077)) (node (node (lf 14295670937) (lf 6641584558137745408030) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 9002893895968383074326) (lf 1531963) (lf 1531963)) (lf 16712081577) (lf 3318163)) (node (node (lf 1302559) (lf 884769) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 130852890460196) (lf 1515697) (lf 1515697)) (lf 136905641074869) (lf 963877532842246168)) (node (node (lf 11879653513) (lf 639588120148426764) (lf 11879653513) (lf 11879653513)) (node (lf 112713566560397) (lf 11946262578) (lf 112713566560397) (lf 112713566560397)) (lf 115457138711701987074490430) (lf 981886984287633466)))) (node (node (node (node (lf 4630618117) (lf 1135023665269669972) (lf 4630618117) (lf 4630618117)) (node (lf 105015105872015) (lf 9224110704167666089996) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 115462277578826) (lf 5436416017) (lf 5436416017)) (lf 3260675)) (node (node (lf 43432789811215) (lf 7822203197156533583896) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258007) (lf 7231925395697705566222) (lf 65424633258007) (lf 65424633258007)) (node (lf 16846119123) (lf 1098989367538319434) (lf 16846119123) (lf 16846119123)) (lf 3326259)) (node (node (lf 100066162573463) (lf 6715398561528040243240) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094124077) (lf 107762474844186) (lf 4094124077) (lf 4094124077)) (lf 1957999) (lf 3277175)) (node (node (lf 1368227) (lf 7305550239107557474312) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 909817291930681380) (lf 47834058006599) (lf 47834058006599)) (lf 1144050661371592886) (lf 783715955963707422))) (node (node (node (lf 79790579942186610048679940) (lf 5829873768000938803216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702697) (lf 137448349712396) (lf 11879702697) (lf 11879702697)) (node (lf 1531272257522516036) (lf 135255903092846) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178765)) (node (node (lf 113811198713999) (lf 9297978751853001097240) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968418967) (lf 9076897040647423164430) (lf 135801968418967) (lf 135801968418967)) (lf 1745053) (lf 3227975)) (node (node (lf 50031738707979) (lf 7822320299542938452008) (lf 50031738707979) (lf 50031738707979)) (node (lf 12684992669) (lf 9224254827052323602458) (lf 12684992669) (lf 12684992669)) (lf 140203773255855) (lf 3441021)) (node (node (lf 10846928735012546469894) (lf 107761266884616) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 110514274869385) (lf 115459861659686) (lf 110514274869385) (lf 110514274869385)) (lf 1702429936701104186) (lf 900814494413422636))) (node (node (node (lf 5033271307) (lf 6715326495137909162008) (lf 5033271307) (lf 5033271307)) (node (lf 837769598330101922) (lf 1071933684510982156) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 48934106488855) (lf 9002920932959310135346) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 97316510998665) (lf 9150548914451132366872) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 115458787917846) (lf 8120639541) (lf 8120639541)) (lf 1925315) (lf 3195219)) (node (node (lf 981886983818403978) (lf 9396297740) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 7305658340891777351716) (lf 12819292319) (lf 12819292319)) (lf 16577880243) (lf 878287699444989976)) (node (node (lf 101716168335525) (lf 7748542312855034740744) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634058123378647646346) (lf 7748542329347709157414) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2072701) (lf 1135006073083625524))) (node (node (node (lf 80999653353768227677749252) (lf 7379454317788934766616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702322573477) (lf 6567779558648170446862) (lf 134702322573477) (lf 134702322573477)) (node (lf 135254360244374) (lf 1126007667170312260) (lf 135254360244374) (lf 135254360244374)) (lf 3490079)) (node (node (lf 14228553880) (lf 7600815249972386922526) (lf 14228553880) (lf 14228553880)) (node (lf 94905178124558541550665754) (lf 1107967979624955926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16644964520) (lf 3490145)) (node (node (lf 52228882882575) (lf 16375619700) (lf 52228882882575) (lf 52228882882575)) (node (lf 1663171) (lf 7231925407792333471780) (lf 1663171) (lf 1663171)) (lf 1135041812513849524) (lf 783715955829489692)) (node (node (lf 11068316686594672459788) (lf 6051225687487578062860) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61028331806735) (lf 137450899849266) (lf 61028331806735) (lf 61028331806735)) (lf 140204310388927) (lf 1135009371618508858))))) (node (node (node (node (node (lf 90119) (lf 927853684363739212) (lf 90119) (lf 90119)) (node (lf 103365905588388) (lf 7748326142271943819276) (lf 103365905588388) (lf 103365905588388)) (node (lf 100949364644900102929465414) (lf 130855037943876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204243271870)) (node (node (lf 112709673787531) (lf 8855193843688383250456) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443220149) (lf 9076536752677232869390) (lf 16443220149) (lf 16443220149)) (node (lf 8120901717) (lf 7748542346939895201862) (lf 8120901717) (lf 8120901717)) (lf 3309863)) (node (node (lf 47830836371463) (lf 6715398556030482104350) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015911276699) (lf 7748371185964799000602) (lf 105015911276699) (lf 105015911276699)) (lf 16846250187) (lf 3244399)) (node (node (lf 105014032031887) (lf 6567671468958578475016) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734143692805) (lf 7748515306650433257508) (lf 46734143692805) (lf 46734143692805)) (lf 69826975031351) (lf 918823944650850332))) (node (node (node (lf 4764803079) (lf 1117012565295038554) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410574) (lf 9076545758776975998988) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522263958689046546) (lf 137452510462026) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3350935)) (node (node (lf 43433863667727) (lf 6715425574329711493144) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 9002893891570336563214) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1108019656671527020) (lf 138003407855819) (lf 138003407855819)) (lf 3359035)) (node (node (lf 1253401) (lf 6715425583125804515368) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 130852219371546) (lf 8389107765) (lf 8389107765)) (lf 1648386740367253550) (lf 3449251)) (node (node (lf 3557105701) (lf 7453178234893030866952) (lf 3557105701) (lf 3557105701)) (node (lf 1468220762757849094) (lf 945846088949710884) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 13872528070710125068344) (lf 981874339568369694))) (node (node (node (lf 92919001391241) (lf 6420169582758764707864) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 9076599801972504543244) (lf 16174686381) (lf 16174686381)) (node (lf 16443416787) (lf 882803390747803698) (lf 16443416787) (lf 16443416787)) (lf 3162383)) (node (node (lf 927837190414786698) (lf 7600959361861928157208) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 7010591510958326464662) (lf 7305649325995941199894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376087639) (lf 3162443)) (node (node (lf 87421711769739) (lf 9150548923247225389096) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341807) (lf 9002920919765170602010) (lf 4228341807) (lf 4228341807)) (lf 1974385) (lf 3383707)) (node (node (lf 100617059377319) (lf 130851011411976) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 137450094542886) (lf 50033081294923) (lf 50033081294923)) (lf 140204713140459) (lf 1080958479508570156))) (node (node (node (lf 10403029131) (lf 7822131139562495524888) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 6051207674188580175886) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 9224263857341322543172) (lf 65427317907479) (lf 65427317907479)) (lf 3244315)) (node (node (lf 3422740499) (lf 9297870667660967264284) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 137449020801046) (lf 16711622839) (lf 16711622839)) (lf 958573) (lf 3391829)) (node (node (lf 10478020867438799962124) (lf 11140382753) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1056829) (lf 9224119724561060380708) (lf 1056829) (lf 1056829)) (lf 68727597867093) (lf 774708756306296856)) (node (node (lf 12416524455) (lf 9224317867551502254088) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 9003083055948826001446) (lf 42336231399437) (lf 42336231399437)) (lf 16980599029) (lf 963870386754863158)))) (node (node (node (node (lf 1335435) (lf 1080976071694614604) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 7231862344203410636812) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 111063962566726) (lf 131405532684431) (lf 131405532684431)) (lf 1056881)) (node (node (lf 112711552966797) (lf 7379472332187444281368) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 97866064740366) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 9224281872839343685702) (lf 67626072694859) (lf 67626072694859)) (lf 3457325)) (node (node (lf 84023517546408279848181778) (lf 6863008537417445982238) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 855787295844221082) (lf 91269800181786) (lf 855787295844221082) (lf 855787295844221082)) (lf 68727060930637) (lf 3375473)) (node (node (lf 104464276209806) (lf 9002641686692668473352) (lf 104464276209806) (lf 104464276209806)) (node (lf 5704818693) (lf 7453376408669798318116) (lf 5704818693) (lf 5704818693)) (lf 140204444672215) (lf 1080953531236483100))) (node (node (node (lf 2617434119) (lf 1135043456478969976) (lf 2617434119) (lf 2617434119)) (node (lf 3288719401) (lf 108861046964236) (lf 3288719401) (lf 3288719401)) (node (lf 981902380739748034) (lf 135254024044626) (lf 981902380739748034) (lf 981902380739748034)) (lf 3514795)) (node (node (lf 81605370723245044590043142) (lf 6863008534118911098904) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135802102669479) (lf 9002920913168100835342) (lf 135802102669479) (lf 135802102669479)) (lf 1126020317460381850) (lf 3408193)) (node (node (lf 1269787) (lf 7379517376979811090472) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7231925402294775332890) (lf 12685107381) (lf 12685107381)) (lf 132507192090831) (lf 3244411)) (node (node (lf 810742502202319010) (lf 738665112927502344) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661167575234) (lf 9076897052742051069988) (lf 117661167575234) (lf 117661167575234)) (lf 136905708437688) (lf 837761900606865448))) (node (node (node (lf 109961364504713) (lf 7895909108658213191704) (lf 109961364504713) (lf 109961364504713)) (node (lf 1466419) (lf 9002893890470824935436) (lf 1466419) (lf 1466419)) (node (lf 16443416787) (lf 7453376416366379712562) (lf 16443416787) (lf 16443416787)) (lf 3457297)) (node (node (lf 9346855575561) (lf 9371846792941266337816) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 91269531746326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523604055) (lf 3293515)) (node (node (lf 102815008776331) (lf 8043618181331607306286) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 1098962979259252762) (lf 4228243487) (lf 4228243487)) (lf 16175186096) (lf 878287698908119056)) (node (node (lf 100066833784994) (lf 7231925392399170682888) (lf 100066833784994) (lf 100066833784994)) (node (lf 120410416455883) (lf 9002893904764476096550) (lf 120410416455883) (lf 120410416455883)) (lf 140204578660539) (lf 819750800632234030))) (node (node (node (lf 13624369291) (lf 9150296712871999160344) (lf 13624369291) (lf 13624369291)) (node (lf 11363464596172608782372) (lf 675618016679084046) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164807) (lf 9076707919149887209540) (lf 135804116164807) (lf 135804116164807)) (lf 3391773)) (node (node (lf 5570453523) (lf 9297996768450533867548) (lf 5570453523) (lf 5570453523)) (node (lf 12416524441) (lf 7453367393773962166294) (lf 12416524441) (lf 12416524441)) (lf 958501) (lf 3473751)) (node (node (lf 12684861581) (lf 13288128545) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 111061680865316) (lf 1564849) (lf 1564849)) (lf 8389566517) (lf 900827138058944536)) (node (node (lf 101716168319113) (lf 6051171644292049518604) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124497688531386380) (lf 108863597101106) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 69827243729007) (lf 918836589504331834)))) (node (node (node (node (lf 2483101701) (lf 981897979403911246) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 8781388846397831544844) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071970524325265550) (lf 134153707094086) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3219847)) (node (node (lf 918828892453732493) (lf 6862972505321892069400) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307680295) (lf 134149948997646) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002698) (lf 1107994367904022598) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227955)) (node (node (lf 118208171548823) (lf 7379472340983537303592) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004372998078618) (lf 9002758790178584969242) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8389500973) (lf 3211639)) (node (node (lf 270361) (lf 6051171642093026263048) (lf 270361) (lf 270361)) (node (lf 116561655931074) (lf 9076689887159191650340) (lf 116561655931074) (lf 116561655931074)) (lf 1144050661371822294) (lf 756694358199435294))) (node (node (node (lf 13745036271621) (lf 6641512492847125954576) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583703081) (lf 130851279847436) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 16509747308) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 113809185431691) (lf 7896026202248525037592) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802505322675) (lf 1098956382189486094) (lf 135802505322675) (lf 135802505322675)) (lf 1794205) (lf 3547567)) (node (node (lf 32437673615371) (lf 7379535391378320605224) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685058221) (lf 7748515301152875118618) (lf 12685058221) (lf 12685058221)) (lf 132507191861423) (lf 3375485)) (node (node (lf 98967590576290) (lf 747672312182259720) (lf 98967590576290) (lf 98967590576290)) (node (lf 40136939708425) (lf 107763280150566) (lf 40136939708425) (lf 40136939708425)) (lf 68727731871803) (lf 810742501865848876))) (node (node (node (lf 1138699) (lf 6346391613663047041048) (lf 1138699) (lf 1138699)) (node (lf 1378133375436873746) (lf 9002920912068589207564) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16443416773) (lf 9002902918560800620594) (lf 16443416773) (lf 16443416773)) (lf 3227927)) (node (node (lf 82209907429036952849055752) (lf 9371873814539030609944) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 107762206408726) (lf 3825655849) (lf 3825655849)) (lf 1056857) (lf 3457357)) (node (node (lf 837756402579759242) (lf 9371927876426256826426) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 91270471270436) (lf 12819325087) (lf 12819325087)) (lf 16443662515) (lf 981874338628845584)) (node (node (lf 22542605918217) (lf 9076680864566774104072) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456770) (lf 9002902911963730853926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 9372081034554964132026) (lf 837768497676632116))) (node (node (node (lf 42333143965709) (lf 6641584554839210524696) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058227) (lf 693632415188598798) (lf 12685058227) (lf 12685058227)) (node (lf 135254360342726) (lf 1071964470836559940) (lf 135254360342726) (lf 135254360342726)) (lf 3522845)) (node (node (lf 14295670941) (lf 6715371534432717832222) (lf 14295670941) (lf 14295670941)) (node (lf 33539064487963) (lf 9076680872263355498518) (lf 33539064487963) (lf 33539064487963)) (lf 16174882985) (lf 3375457)) (node (node (lf 17044242358287) (lf 1056876) (lf 17044242358287) (lf 17044242358287)) (node (lf 104466222612656) (lf 134151425392676) (lf 104466222612656) (lf 104466222612656)) (lf 1135043461982863572) (lf 734173611149213724)) (node (node (lf 6789194545579406164104) (lf 9002650696090946486284) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 130853829984306) (lf 13758980237) (lf 13758980237)) (lf 140204578889967) (lf 981891933633462330)))) (node (node (node (node (lf 4630814725) (lf 981902377450422358) (lf 4630814725) (lf 4630814725)) (node (lf 131404458746023) (lf 91268860657676) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965201) (lf 13556875338) (lf 7583965201) (lf 7583965201)) (lf 3285391)) (node (node (lf 43433863553039) (lf 7895990173451506008088) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307581975) (lf 801718806245687310) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569883) (lf 1107996566927278154) (lf 14698569883) (lf 14698569883)) (lf 3391797)) (node (node (lf 117658348617879) (lf 7379481348182792060968) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094124061) (lf 108861986488346) (lf 4094124061) (lf 4094124061)) (lf 69826572574799) (lf 3309943)) (node (node (lf 1466531) (lf 639585921125171208) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 8781559996377811468324) (lf 47834057990151) (lf 47834057990151)) (lf 1144050111280234678) (lf 819744752982736926))) (node (node (node (lf 79791760533807327459983364) (lf 7895918111459421437968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702673) (lf 7231925394598193938444) (lf 11879702673) (lf 11879702673)) (node (lf 1531287650886656082) (lf 137454926381166) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3195149)) (node (node (lf 96217938911371) (lf 9371765728147973521432) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 84672461881366) (lf 105015642742935) (lf 105015642742935)) (lf 2072781) (lf 3260743)) (node (node (lf 85231410240267290920763402) (lf 9150485872852442087464) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16980091053) (lf 7453376403172240179226) (lf 16980091053) (lf 16980091053)) (lf 1144046262788374734) (lf 3473789)) (node (node (lf 1324087980348211239) (lf 108860778528776) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13490512009) (lf 11140956198) (lf 13490512009) (lf 13490512009)) (lf 13946306041455445753914) (lf 918828892922937388))) (node (node (node (lf 1812062219) (lf 6862900447727854010392) (lf 1812062219) (lf 1812062219)) (node (lf 8929061901273753084066) (lf 1098955282677858316) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 52232641470535) (lf 9002956961756329164850) (lf 52232641470535) (lf 52232641470535)) (lf 3408153)) (node (node (lf 96766755192972) (lf 9371909843336049639448) (lf 96766755192972) (lf 96766755192972)) (node (lf 8120639529) (lf 10067214358) (lf 8120639529) (lf 8120639529)) (lf 1925283) (lf 3227987)) (node (node (lf 981886983952621706) (lf 9529729038) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325175) (lf 7453232293481722200100) (lf 17114325175) (lf 17114325175)) (lf 16846315731) (lf 734173610880778264)) (node (node (lf 92919941079177) (lf 909801898767892488) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 909818391442309158) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727732084845) (lf 837769597188259894))) (node (node (node (lf 81000833945388945089052676) (lf 7600815246673852039192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443154611) (lf 7231862345302922264590) (lf 16443154611) (lf 16443154611)) (node (lf 1108003719927611542) (lf 9224444001326417690692) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162407)) (node (node (lf 14228553884) (lf 7822176178857304195102) (lf 14228553884) (lf 14228553884)) (node (lf 11585104751533025091610) (lf 9076897045045469675542) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 16107765928) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 16509747233) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1728707) (lf 801730900873592868) (lf 1728707) (lf 1728707)) (lf 1135043461982617780) (lf 810737553593761820)) (node (node (lf 90673421238059478307602444) (lf 6125012663782550487052) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197556295) (lf 108864805060676) (lf 61028197556295) (lf 61028197556295)) (lf 140204511772910) (lf 1144016570873266234))))))
set_option maxRecDepth 524288 in
private def p24805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aec26ac6170d920f221e9c01907a630346058bff1806158422ec37b08de10d21e9c19f080d0f3e1bc8c311a42311214fc379033e158427285031a3e30aa0fec20f02c204bc00c8017199211740fe85b109aa024404981f907c2146c313829f033e135c1e983f5079e301c6058b6b0a8a1574101827b0bfa0c4c131451b802a001400180010d721aec35f86130c2e187c38186650cb20514085831f0526343c688860f0a3513560cf806916de135c665429f8122024c26a837b09ae0fd414f44d7833e30945b7855d040609ec1318261056e0c4a0fec24f02c200642de86270a3e07f404984d506f6135c1e983f5079e30346038c0b0bee1512313c001074516f600a800500061aec30b866505f7051418f82fb1a4616ae3a386a6892f001400082a314191176245801908ba124c24b837906fa300224bc4970a93067c0094497802201a4612849718010a7e603829f0a0a0f7a24bcc1d0aba347a22ec48b02c2006400a8005000207f41d186c30c4e197408684c708c6117424b83670de21d1c69141fd8a3e024c28f84d506f6135c1fa81fd0a91135e0cf84d68a3f067c008806909af30846128c270aba11ae28184e4853f30040fec409180d06f601c81770006000468a8a47091600e401b8177037a0a8c146896b02c2033400c8005000207f466484030802124424a81c10d0a187c32c810d08b2304c1bd846b181a301c14f8c0a88d730a46908c3683fb00e400081fd0e06184c69443ab8b52166a14fc55d099107f61fd846b065a0d9c52381350916005c00a819901a200e401b8177037a07f4151828d12d600640028001053e100c1e38491092a146c2a384e703821a1430f8659021a11641d5801109ae155c2b08c4289af10d46158c31185e13262fb859e8757067c1d5840786f2004a1d5cc0d180e349c605429f802e00540cc80d1007200dc0de81fd053e0a8c0b0800103820fec245803701a2034c0cc80cd0032005400280010d021a1430b861f0e56196408684591a2e101c264809307c2146c28f85bd099213541bd854909ae0eaa2a4c3f507be141c60644d78776300226acbff07ea303a264c01100d20ec460744078992101c36d86330da61c3c68c85490a3511ae5238017002a06640688039006e05dc0de81fd053e0a4c0b08d111a4605a4319866f0ce61bb4314862d0d5e1b5c2d5803902ee000c0008d150c1e135c26a8039006e05dc0de82a301a6033400c8015000a000468c8d2b0c261c0c28d8cc908d63424086446b880212442354d2b800234a633f81c09a330f1c1f64d158162192c30d86830381332668a8d190125291e01c8177000a000c0008a47063e3322693c5f70a0614fa523c03902ee25ac00280030002332400a819901a200e401b81bd1a4618cc3538293053e3444127800105f6070434086170e5616ec3048a46999333240a24d258c1217d2691c66d02d134463058a47948e0da2522c4e7188125ae0bb8037007203440028001148a344404f896b1a3b0a645064d19983e0fd46024d1580d2307a4b5c161006e00e40cc80cd00320014000896b063e0cb468a8d1b091612445068019019a2fd468a803b006e000c00082a31a3a0e8c691809307c20f2436386130e063462691c01117da2fec5f98d218ab6347e22684329a3b001400180010d761afc30b861f0d9219641e4810d07c21164049801117f62fcc2ad84349a37001400181450cd2187c36683cc9a2b34540498bed07ea2fc268ac06917e125ae4b580050002343c5064d138dbe1cbe38d872e9a2305dc5228161006e00e40028003037a0a644b58d11063e0cb468a814517ea00e401b81bd05320a7c15180010382033401b80d3033200640028003000219fc34086830d0a184c30b861b0c3e1c0c395864b0cb202c4689810c88bb118c22e849709b21bc43a386f69a2711641fd896b1a2e344c04983e11a33146c2a384e717da2fec5f78bf90b52338a68bc4cd080a118c200845d09b21bdc31986f10e8a125c2fa85bc9a2b00e40008cc999921992689c01107622fba688c039006e05dc0de80d10332343e00a85ab148f1abc314866f02d129160688199002a005c0fec32903fa1a3c316867302d1283608586590c3e1a140e145ab85260a7c1b44101948e29145068a3f0aa2115c144857b020216ac0964d0d8336332a685c289036d342632c861f0d0a0702683c6a10c5619c40b441bd800a00040de810b1a0b1a14681c7090cb133ee67d83a28d831bd43604623801a18863118620997b32f41d14d018c4e1a2267fc689074e33f631386c28c931cb43244cd799ae071267dc6c10dea1a1a67cc6c9079933de2158cf599e20e9a679c461074e32c4678c6bb19df1cb436e46cb8e361b2a676c29b04ad33ae0cf856109c933a61be83f50731339e12a8cdd08511b8e37a86e299cb1c243704ce3877613ea670c0330385337e215825719bb1b8c37a869a99b700ac10a81c499b31cb434a4cd78d02185c34a825699ab099c12a4cd384da095231ec7290c791a66384869899a30f2c667c00d0d96333638d8618818f01940634ccb84f606da664ccb50381331e37a86ce998b0f941e54cc380c60f32660c3ff197f0f341d38cbd99721b2265dc065002532e639686ba89bb137426d8cb788e210d265ac72d0d0132ce1ff83a6996303b42154caf80660712656c19d0445) (q (ReplayFast.packedGroup 6 0x58407d845316d5184e430885502c206b404b812f050a09ec07d8613072206f617c8bec835f05dc0978103006e00e404c8019002a005c0de8a1f06da06240b08bbd06ea0dc40b082eb05de1e5c07f8d15035e345e2298a0e9a2b06d41024c5989ee21b250fc035002e005400c8039006e00ec08081bd0206332450f836b02c205dc523875f10aa218462c80f91a2a058407c80fb1a2e283c22b828a9a2f078442b8a23072213dc431886d0a26289268ac27b143a343c5044c59806e00d40818cc902ee00e400b8015003206f40808a1f148e21543af81611a2a06b45078a1d141203ec687845718b1345601a8a471a23058407c4d0f86120acc2b08264943f05dc50f4d0d89f221ba50fc161148e215450f80f89a1307845114a1f943e0a145054a1f943e0ddc0ed8a0a9a0f0cdc1bb496b864a25aa677c1ad040d1a860b482710ce21c9c3504ccb8ab21392664c12f1215317625c809698b306b4100c337051506f60de816102ee04bc08180370072066404c8015002e08041b6837103120c3c2dd8a0d177b21545d9c2e901f1283618f82d305d60bbc17288f511ee25ae1288d0704dd0806100816102ee040c01b8039019a00d4506896b012d291e081812c92d705844b54a0d825e0264506836b06de081a506c189025a03e442a83370486081a49cc33704860dda100c161006a080449c8161019a025c0b0810312d704b425c80fa921702640c548979186027c44b4613861e0624096885e8b7723e4177885e840719d41b4862f0d6508061008203033604040b08177006e00e400c80350b760044045890b020605840cd861b035a0ddc4b58bb70c26073a4b5c453073116ee0b085bb1273066c485c28101f20bbc0da45bb819a05840498035013200e401b8103025e05dc0de82030b760c7c0cc80150c3606b425f890b0c1605a433a862f0e82178c27385e0921704b4445470f97ea1c0e2738bf88de3139c5df461386ba184a376cc5909ce317230fc4e7184516ee30f85bb06da0a040c480f905de23e230fc30f0de20db430d81ad0c2704b442a45bd86a60c3a2ddc61b035a04b443d451f83360a040ee81b487a704b442c42fb9762139c5d641c986f2347a0dec1bd02c205dc0818037002e00d40028001039215742b0856305f62ecc5d48465021a10ac1e3ccef0ca90bee0cf83d2839306f40cf810102c205dc01b8099000a000c00081c905f60f1c04f85ba878f067c0978103006e00e40668017000a000c00085bd051a042c32a86170cca1b240a282f504c6147c170833716ae0acc0c483c706ed16f60cf812f00720334002800304ca098417a86f1028a19a430f86cd0a3e0cbc00b83c716f60c2413983768a3f025c1f083ca89c32e8426ac4e717390f1e11d824311e50bee0de8177033e00dc0028003000216f4146810b0caa185c332814505ea09ec13141bd833e04040b08103002e00d42708491037a15842b18ba917c609ec38181b4837b138424883c7013e122c080816102ee006400b81bd00220bec5b580170a3d0bee0b081010916138424881030032005c01a85bd0c2600d417d86ec837b040c00c8017006a135430981bd0a3d1356066809307c200dc0028003000216f4146810b09aa1952270c3c7041e04040b08103002e00d40e4856109c201a45f08ba505f61c3a270c4e10a911c3e0cf8be1039609ec381c1dd0c35072608080170e0601a40e48a0c85f709ec17d461b825a03e20e4c01712d607221e3c19f02c2040c00b80350e1e12441e385610ac60f4c5d443c78e1e12443818011026a122c0cf810102c205dc0978103006e00e404c8019002e00d400280030002291c146810b0cae186c32580b1078e184c376851f1996022c4858259035a24e2485c19f04c606d437881c71215291e38784910e060044245810102c2040c00c8017006a16f428f86128e1f1c0c034819f020204bc00b8a470e1e15845f08ba503a209ec0db825d04060d541894a47802e25ac506cd0d16dd25ae5dd8b6f054e0acc395c20304020dda387c70300d2067c00b826104f62dba0e4c19f04ca098419785bd16be2e94184827306ee08ec12181c88e0704040b081030e0516f60cf85bc8e07067c00c8017006a101c30946f186ae0622376c3791a3e2ef2340c37909c9184e0cf8bb7181a2dac2b0827b04c20bee07c82a7025906f61bc837f1805040617d81bd007200dc0bb80150c26125c00c8017006a040c0b0868102011b6e1e586d38d961b7a340c0150d011a0e37a87328d03139c52146598162189e0fe86bc8c2700140008d1c85f706f401c803702ee125c0b08103002a005c01a82fa8bfb32d436445f599e210aa2ddc3cd1a361b2417a861704ca1954146810a87a709ec07c81b505de04b21e7c32d1a210bee0cf8a3b1416157413d826101f20aac096429f81620a4e34181fd8e36192a0dec039006e05dc24b8161007603440698199019a25ac0de82150426027c0fe829f05f6005400280030002346c1e6831f0d921b3430b861f0caa1cc4086810b0526348c68886330b761d1430484cf0be90bee127819900060f3400a800500061b3430f866905f50a7e00c848b092212541e98011053e30346018561089210ca14fc039006e125c14f83ce8b7b09ec130451f9a3e2dc228dc56108d50f4e01c8037092e00ec066800301260f841e9862709af) (ReplayFast.packedGroup 6 0x2640ab815906aa096c1e9c3d303b519561bc865487ab0a5404b886d0522006400a801701f60f54337c4b102b50f5606680fb0cde0f540f68d168d230a741518a2087ab0cbc1bb425b865e125c42b841107860df41ea8457109a139412d828a8cdf24e434843d3813e02741e94655896212cc1cc463386c60d541ad865483b7219404d889a812f21b41488101007600dc0688199002a076c1a1809710c2026c44c839186c60d541ad8862812f21b407d829503b6040400c8015002e025c2298a04812f03ec0668097160606b462e409786de0dac1c88cef012d0a5643680f883b721b41488101007600dc0688199013200540ed88611096026c0bd817d013a226446380f902c7058c49c888e82c708f419481630cda19bc31986290e8a1abc1118227038e147429e88b1119e1824692829506d1076e4368291020200dc00c8015002e03e408180cd01f621ec4fe828504f60ddc501823d03b627fc16382991117217404d889490f724e404b839116060a140f6837690db040c01a812c908f2c0c1bc8397160507460e881f68e7f0de41cb46a78be234741b444cf828e004a148c291020602640b6818a892f066c0ce81f685fb0de41cc42918e7e0d941ae83570686133c0808037007203440cc8015092e2114446887b10f2182418f81630cda19bc31986290d4e1abc1b4829105fa16e42da8885096a222a24bc73f06ca0d841ae83570686133c0ba8101020600ec01b80d10332026400a8863108e125c0c5484786ca0d841ae83570686211a431c84b119e23044588609063e058c336866f0c6618a435386af06d20a4417e85b90b6a232425a88cc892f125c431806f082213e41d4859c892f218c01b803900320054007806700de10441dd81d114a2125c511486382ba12c407d4847833223e450f88a5112e211c304831f02c619bc31486af06d20b6427c88d5013e228a32ac655119d215e1bd80128e7f040c04c81908e4b079416746f98aba098a348c06701211a3e2ac85968ccb182430688e08c6318c438046558c12185e45888a9037a2302267c103013200d4523836d032111060e78222887b336432a43f18c561c921f6c4d90cde1cec37c42038406058a1b3c19d03a107fe263843c8203066406980d1007200dc0bb810103fe0264081812f06da06241b3885505e221bc00080050006005c174885b05c6217430681bd027e199430b8655021a121442182d307da0a842b584bd10cd06f61a281bc87db066406980d1007200dc0bb810103fe0264081812f06da06241b3885505d2216c42183270d1d0d9e1698019002e0014001800105d60bbc17282f311c623dc47a890501e623fc2b5848705420c6c09f86650c2e19540d7810c85431834138869f0c521abc39183690542168a0ffc36702ee00dc01a8017002a006406980d1007200ec0808a471216210c430885507da215c1f888630d2207fc62c43f182ee00dc01a8101148e242c260884287db03dc0bb875f0ec206b426083990112283a1b3c035006e05dc523890b10b60fc40bb8037006a005400c819901a603440808a471216210c68f8867096e1304261886b10c621c41b3860b0ae2133c2db85e10e7a1cfc315862d0dd21b5c220849107d910f6240842309b210f437ec6f90dcf1cec37344cf86860014001800110be04fc1a983590cca2174439861705aa182432a8369021a1acc24084cf0c5e1bf426c46d586aa21b442f436787e20d0c4858035002a00640cc80d3006e05dc0808a4702060014001800106ce0c6c42f813f06a60d641aa866510ba21cc1e98617013e19540868481099e161c26c86f70df218cc31487450daa17c41f684951a35347e0bb8037006a0404523890b143312f442140898112004a436c34306b60d8c42e88730db318240de43f182ee00dc01a8017002a006406980d100720404523890b10860fc419c88551272215c1bb824b10da1b640ff84c110c507fe28981fe8db300dc01c8855108624e442b869186561a3e261887087e305dc01b8035002e005400c80d301a200e401d8101148e242c42d886110aa1d7c421868f06320cf41a0816f10ae21c41f888630d220e4443381b70ae2286427c857e8d2306dc50743f18a3207fe0ff83f10d221bfc36c468f81a200dc0bb8101006a005c00a8039148e242c42d884310aa0ddc121824b10ae21b4191860f097a1304261886710c621c42b8851903fe179434787130e7d34763568d198e8e1d12688c66519931cb432a490b825e040c4854a1f9132027c4634a0d8b0a161c46e426f975212445d241bd86360b541288369037a09ba4b5c73b0d3d2296452809f11ad23e644a809f116521360cd8406908f211c04f884c88cf09c41b481bd8d3e1cec35741af8c1a110c37386290df21c8c26c84670b4504060bb812f020600dc01c81990132005400b81af0b620404169836d06e206240de885505d20b8c42d885d12d60c4c2dd41bd86e20db41778a0d062623e2080c10102ee040c01b8039006a33245238855037a287a684c2f910bd287e0b08019002a005c50f8a0f177b114c07d4a1f82c203ec2298d088f2f10a4333c1450dbe184e38d8666837b00d401b8103199205dc00b8019035e291c3098d1106d61e5c2d88161025e09ec18a885f01f6114c0de4613806a00dc664803b0072058406680990032005c07c86130f2f))) (q (q (ReplayFast.packedGroup 6 0x7762b384870b4e10fc373872283b708dc2a541bd833e15841868264835f01841e4417d81de337a0bdc06b02bd040621580f3801a1b84384861c81a70104068c67f019b1ca431a409d8d1233f41d2409788e200e2047c06b00250226247842880770d5c0a7818e80730dec1d84037807600dc01c80d101a6066400c8017006a0a4404b810101e606bc079819901320ba417182f102f6218c0be809d01121dbc465860d0c2e052c42c408990c60bc417182e905a6040c25e80cd011214ec2f888b7115a2374243856b05420c8c44982f111ba0b8c45b877506ea0dc41b68223044e077429e82050b3a237c047858507322e2a044c86305e20b8c174837506e20db41698773115622cc46a88d1090e15ac150832301122242066c459021217c445380cd117505f617882e305d2066442d885d10de18340de817d0b75022611181dd011208120bec7610132218c0be814b8296004a0bec2e305d221620bdc2e301e60a5444581db02f6026c08488990ed20d2c44f417b81e60a540ed82f103322184437860d097a219c3b0834b096e21a40ff886a81e70dd41b882d30332026417582ef05ca0bcc1018863068205f404e817b125224bc49f860d037a24dc079893d090e15ac150832305ba245a0bdc2f305ca0bbc17582d3020603cc1e9848509a20ea42b4817a89a324b44a389450c1a121c2b584d0890b04244938933126a033624380cc87a7218c1ba837105a6250c495893112821834243856b037a0a8449d832305ba24621a0c86305e60b9417782eb06ea0dc416988f511ee241430681bd01e616ec47f84870ad60a8419188f105bb21640b58d148407080c47d809b123d080e101819901e60b7404d891d0f5a04240bd892285bb12dc3cc890511fe240c0bd860d03fe2402101c20301360274490420391e6027c47e4101812e0a4401d80370072034c0cc8019006a040452381af90aa027443f887d10da12f44408765096e05ec44281ff110505ee1d482030785040604b8291020200ec01b80d10332026400c8017006a291c0bd8861013622640d78339047a0ddc1ad88b10ede03dc0b68847072e09ec59781e105322c420d7c23d0c660ddc319823d06660d04466860b0d4e185a0bdc0350032034c01b8291012e291c08181af05ba02740be817b0332026424283d28be322d408488d8890b08f424b833902060ddc1b1835506b613e4242853b11ae230c45988d50b0a03dc46884870be212dc4694485867208f41bb836306aa0d6c27c8665096e03dc24288b711ba237c46288d911b6121c50685f0890b042445a81ff11710f4e04d810303320f4c3b4834b113e03dc242889c89a3136437e8442890b12dc45081ff0c1a13e445142dd83320264314875f090a219429d82dc890b1b5442e823d06720ddc1a1836306aa21cc42f84d109f221bc2c280f710ce121c24285f18c1216e426c85f11a321bda314c19907a61d841a582dd90d213e416e4485896e21aa16ec86f0c1a12dc43581ff01ee219a0d7c035002e006406980d1006e0a4404b8a47033202640d7817b02fa0274337823d092e040c3a2848509f214ec36a82dc8a770ea429d856986fe11e216ec2dd116e237430681bd118a0ccc220c35506ed0b7608488bb05ba0ddc1b18355117e22bc2c18441096e22e216ec2dd0c1a0c641a08369117a1abc2b486290d3e09c2242c23d0daa22cc36c84f911aa18340de848511851b661b1835511ae1b644614745847a125c081876d115614ec4568109114e1b561ad87448a770ea423c847d082a156c29d84e48cdf040c1e9809b0ed2066427c88a30c1a0d2c44f84b7097a22840ff889c88830b743068440835f00d400b801901a6034401b8291012e291c0cc809910b606bc11e86d50e8a21746868097052200dc0688199002e19ba3a2c23d0d4f071c111466f8c1a06f442f848586660dda0d7c10303320f4c3b0834b035d110618d85b90d4d0d2e1d483c3097a080e2608398835f216c27c886f05ba21a424284bd10ce03362b581ae812f0a44080803b006e00e40688199002a025c16980cd040621f447d88ed05d60bcc0bd89290cde24fa101c2d305d20bbc17888a910c2212c3a288ca819b025c1ba836d05a60a440808037007203440cc8099002a03341a588550ec6211404d817b10ea21b4101832510ee0b84220486d8c1a183c44484f3110d0d2e169809905d60b94179834b10c60dd41b6844090c70dd41b68cac90b30dd41b8836d04460c3c189819d0ac209821a5c1990696026c0bd891b11d619bc492434b91c623d448288f711e60c94306834b04051d160bd866f864a18341014295813e027442c40cd812e0bbc5d94097820600ec01b8039006a025c066812d10f9033604b8291020600dc01c80cd0132006400a8017006a04b442a809b013a21d414a887e87ab154c2724295820604b43b18855052a03e45de8a0f050a06cc1c8c23b04150a56081812d052a0d6c43c810911060ea41e18411060f114c6744295820604b407c80fb18ba058e11d8d06812f0a44080803b006e03440cc8099002a21b404b8861013605ec0be809d1132231c42580f90722058a12dc0670025074635d83a4812f0f5414a809710da0a4408180370032005401a80fb04b6019c0e883550cdd0746337836f092e0c1c1a9888b03a207842298a3f0532288a12dc0fb06de) (ReplayFast.packedGroup 6 0x1b4247bc0ef11ed246e14688c49233190430c4917889a0bf2355c4f90af51aa635586a8921b12ac185490b853a039c12b4905865e0c3a481c3fb012d24061bf825a91ff0dfc04748fd8c3a19a40a048fb851206d247cc19b1a1523de14d825291eb091c2a748f384ce06d2478c71d0d090b4601682d091db00bc0e148b381d2119415188b291d71184450488b83e60efc44548e383c20732470c1f3077e13fa46fc3b30e7d2376225843291b7331c38f48d788e2127418548d58d321872464c55f1191234e0728624844f0d6c113472787660e92173c2e70b5d0b462008726859b0b441b682cc8e4f1c9c1d148d188961cfa467c3bb0729233622484329197157c22688c9893a10ca432c48b08b20c2a384c44b08610c2e2af8434860b05ac38480fb01fe0c141858864918f079c15681ce918b099c12948c3879a23063698428917f140c3b948bd843622ee0f281cc91730bd43844875892221d245bc5af09f922d60798426916700bc08948b1854600bc0e248af87821cfa456c3bd0e7d175e1dd83ac8bab175c26d85d49157223c21343a187fe0e82454c01710e5229e6648112914b13a453f48a3833e158434048a180660e9244fc3bb075d227622b873e91371cfc25c8394913313fc27d889785e216ba44ac4e916b5224e136825291230ecc447c4370e7d22362b0819f0a0617c2445c0d900a122260958052910f0444681861c910b008431148838c461a6c129418786ce07340c3888185c60b2a391c72303fe17821fcc3f905f90206067808090ff00c41d2487d886e099c2bd487b88c21194563487988b20fec01c487789220eb41d783fb08b221d61e686d30de521ce011862290db08840e6486b8aa6179c2ec48698042033c00a86190c820202432c2eb06ed218e15c836690c3158415c826490bf0ae40de485d80ce101a42cc50306f61c4a42ac33104151cee09580fa8e630dec0cd825a8e5b158418682628e4f0f2438dc3b307c20e520e8c1d10c29134601684d08e27066c1ea470980ce05ac0ae470186f6096a37fc3e907911bee34e86d08deb158413246f3892232c2268c401074d0c960ca84d085430c9415046e980621cea317c1950c5d077630581dc879f06541e746b780de1cc2331c60b0cc508c630782308b4f18342d345a58c1a16920b3c19502cd05960ca81648be718242f945a38c1a168a06bc19901ad04a60cb81288bc3182c2f045e38c16178a33bc6b70ced1aae37f86f28cfb1bfc33e46258d56189234ec6ab0d391976355865c8c8b1aac322466b8dea19aa32dc6f50cb5190e37a86428c771bd431d46d78e261b5a362c7270dd11ace39386c48cd31c2433446418e36190231bc72d0c6d136638084d88d631bec26c43698d660da2308c6b106d10036308800c8c4b189400646158c2a003237cc379197505fe0c9817e8303064c0c041838326060a2f2c19f0df10c9e19385e481ab066406a42038c1e080a35ac19d1a1d0e561bc839487b70df41ed443186fe10c2217c37f085d0e4e1bc8392875f0dec1d743ad86f60eb2219c37f086510d61bf843487af0df41eb43df86fa0f7a0e6c19d03990f661be83d887bb0df41ee4265833e09920e7c19d039d072e0ce81ca8367066c0d941b1833606c20dbc19b036d09860cf826084bf067c12f425d833e0972131c19f04c50b761bc82dc8c630da426c86310d691ab6356836890970da435b86b4908f103c01c417b830a05ea350c06b0d4108a6230848f0452001c0048845879a1eb6369842a845311842478229001633da114c461091e32fa112c22506de08a2325c05f0c951e660bb890c8ee70de41ea41c7838e13f2327c0330c9d1dbe07784268edb157c27246cf805a32fa341c5c30d061b3a30ec61d00191da606780ac8ecb074c0e04763892610a23a3c49308551d1614f81c48e7711a41d34739892632c230cc61900191cc625483de8e3b1c2438e47298e121cc238bc03319f632ba370c6e1074d1c1e38d87068e2b333c1e64711892233ca382c5ef0b851bf603186f7892a0f32375c1c50c43003431086868cff00cc33f46e18d7a17bc38d87070a551b6623180310d751b562e18d1308551aee1d386af801a1aec396861483a31cb40e846a78536335a350c18501951a7e39687048d130fec1e6467f99fe071233cc459074d19d613d80fe8c9703940bb802901620034666864a83b7183c0ed466f848a037a332c19f056a09941ab811c8cc70cb42f1466189e613d4028431f832a0c7c09a81648bcb182c2b885e48ca315541bf844f0865193e04e81c284731c5437f865081ab08e420f80d489a3134431685e48c6b0dec1de83948c67066c009462f865a17940b2862d8e8218ae37f86748c5315442724617877a014a2f8c37b09c916ee2ab819f04fe098a2cec37b0aaa32da1cbc37b07760e5a21fc62b0dd210fa2c2c32d02d306540b4456b82a2004a2b4c7270cc1152e31786ea87db065409984cb07da059a29ec6ff0cc508c6118854a8a7701b400944d1865a05a2242c62d0c9d0f4e3a3867887631cb438b4399884e337412943718d0a1a64129434b8256048a1a0c1f303690c8e042801285cb0de417242ef89b615da0dac19b03690b9622b839885bb0f041ca42a1832a1a8214ac62d0e210a460348012846f01bc009408b8116004a101c239083e152a0ffc73b0e71)) (q (ReplayFast.packedGroup 6 0x198a256c4ad07b937e62508df89b8300a46e04dfb8cd205126fcc3f707b937de0bb87969bd734a42058dea9beb0a6466d4df38b3637c61af86049bdf0a746b04ded83f621a26f5c4b307bd33160318491198936560318d948db70f9436d4d5180c610046e18d508d9f10043674de9914e095a6f3c4630de537960f4886c873f0e7c3794de380621abc43f4cbd997a0f2236dc06309221b6c49dc43b1275378636881ae9bbf007c00e8a109b9705dc6e5467987f619e2538c05914e137166e2859e9bbb10ec6914ddb8876376643f8cf11a45375e505801d16d5375602c86249ba701643114dd18c9202aa6e7c1450cd61a6a32cc02d0cb20e8a6e6c28d1a2d192e20282150c95372e23481129b9312b41ef4dc7805a017c3114dc58bda14aa453c8a70d29199e17c86669b8700b46e04cf599ea109a6e0c05f0c49251636186e5128936fe14d864e8beb118c2fa887e9b7b11841d24dbb876e0e8a6dcc6dd02fa332409b81128e6b1a7439a4db5806236d2699c49100c634ca6dbc2bb0b3536d62318cf51a4536ce01880f31a4521fe231887e9b630a9c1b34daf88c20e9a6d6c2bd024536ae19b82069b5305840a14da781d23696231803119ed357e0188d5e83970aec0e54da385d603ea6d0c5df0b81367e0b880fa9b3b3374213492982e202520f2c36f06ea0794494488186ce22040e64d9b86a60d541b340e1847e03826ccc3630c09365e2f685989b2b12441e54d2381d2348a6c9c2bb04c1364620483db87be12cc1ed4d8f805e234a4a2ccb1128a0e9a6c6c4b109720f72469c06311a5362e13688f69b130e9c4a2842a99b3353466c4d87877e0eba6c2ccc90221360e248806319a124f6136893c9b0311d41d74d7f84ae170c14685ed0b3d35f62318d7b85f2124c0be492d85f2124c4964d7988120832699c0f308510b4603082d0806f008401b465f8912197a675c0611a6532fe0178cbe890700c467544198832120a689c0631a25199e0768666864b0cb419247098aaa1c226aec0311ab934c61718d30810300540404d778a06332a62cc32b18b118be305862e9aeb158c21a40c580da031266cc50719b113262ac84c899bf156466f4d738066070235bc37f0d6d13361ae84cc9ae30d943014d6f8ac609926b6c56304c508e61bd82388cff101410a867e9ad70dbc1ba82c68437086c1b3403b825600ec08e4d6988d20e926b3c2c506cd1b9e2ae82bd04c1197e09484430dce197a6b2c063092235526b1c06907b917162e2868091bb155446e445d8ab611726a5c40d1a9535862f7858c9abf039c3114d3983e606ca4a0c5a909f513f62d484fc8f5b1eb41e5493f8c560c7a391c93f06d11bde26989408b4f1c8c2d3425f85761574130855d0576140c2fb825f0b320bb437b830906ce086c1bb46f785761a0e2ae826484bf0c0c69c833b04bd135e03182f9092a1bdc2f7868287430ffc39f82fd07660f8426b83a090d712cc4354d5d832e064c231810c9ab70a6408548fd832a064c47e4d598c26050226cc0e50219133608d818c8907120c26684d89aaf017c07586249aab03bc0804875806618923a3c2c51a2d0f360318874806f018420183cd1aa61b2401b86490159199e3a384930ccd354e01084030e29354636883cc9a9f136c2bb82ed0af9342e1a981b71a1606d26a6c55f143d352e28283de9a930eec27f4d4780ae004a6a2c4650da9350e232817c818b102c0624d418b5215e269fc16502fe0f4c336418189a60d440c045e1865a178269ec55704c134ee46a82569a73158418185d29a6f0ba417081ce9a6b09ec0da420d877e0eb2104c20906e60832699c02d08021aea698c2e1036934be2b18d2f04ca0d5c0c74d2f86ba063a3b1c0ed0ec534b626d8d2b86ce073c130826506aa08f4174827984f20dda2cac35f0b2a181a694c06d08160f6a2a1c0390a82150c2818bbc9a4f141420683da9a4b0afc1b34d2388c6109a62dc1df11c606d44978c55839e0d6c1708162989f31542018405189d315662d840118a934861b2818e9a3f08fc05e80de9a3b0d7c3014d1b85fa12c41ee48c3891e230a0f7c1ef0369345e11083669a2b06cc19b81b48c8f03343234d1388c221d2687c4a7061534360f481cc9a170b8c67e4d0786ba046c0c84cf98c9233e267ec24306620dda67dc1e10a0133be372842699d7044c1d38ce78cba1b0a66fc5f70b2d336625383dc999f15841314ccd8ac2098265fc29901ce18840e14cb78b260b9a656c50307a93176239855b0861316603d851902ce18b42f14bbd86be16543014bb3849a038a523c16f01f1288623a8038943f12cc25c8432941b03fc07d8a0385d604b218bc1e7055e073a18ac31506d60c5a2c3c5870a5527fe283837d19d5251e01683a2928b122c1fd83de9287074c0da494186a217ca49fc62b02c924f614c825292771244214493985be169a49bc16b01fd1b562f786d4926b01bc25483dc926701a41fa83da92630ecc200802d197a06ba43bc06310ed16262f78588925f077c0d9492d81de339a479c1d311e524ae0bb80b092530b2c0e74927842a00ac0e04239833a1392101c20304720352040c059010121a602c886887a30f44009415582aa004a492c0c106c1248e2b0827b04c5248619e820a848309042a7436186c2063a48fc6af074524761d984fe8b1716842c546458c8a) (ReplayFast.packedGroup 6 0x39fc53c42e1983204dc5ae41ef89d213c40f78c5b16e507be27884e9070e0df427681ef071e08bc0cd81f3036a38a40d98267125a0bdc621422f89e239820f7c103049e08bc22c8d87182e15442d4859b0b2e0d7c16382e103de2e4a1c3c37d00ae18cc5b9422f806a0df4077822f033607cc0da8e290366099c705827105ef18a427e82471cf909c660b8beb17b226e2117cb770aa216a45b080ef005e382c43e88b483b336e400c801f0062118c0778299070e1a1c34d8caf19c2095c129822f05ee0b6c0ec868d0d1614f44b582711bba376c36e83b51b09335666a8e269b7300c423180ef053238e46dc813d027237a271cc2990062118c077861d1aaa3a6c69d4e1b84ce049c07e4df798aa260a6a1c465053a35ec0778e2d17323a9c54d4c9791a637f2646c47b1b0d2f660778e3897330df40ce850707a928a60f481ce8f3f0dec09781031452154c283871309ca17740c5879f14f128a65b38b991451021600c801f003a02145bc4b65826e119414e8d7b178d04de23280ef005e399c732869b121604dc09e8cc90dba32c2546c24f02060b345e2802f151a309446986d1198a30da546c29906f604bc0818a8d188a141c1ea85dd03162a643cfc1770f3d2a36077829909260be46bd8dfb08b2397c54c495397b200bc64688d30da2331464b40858336272c51d83bf03e6215c0d9808500a104de077802f116604dc73243d186f608341df83d112a5289e0778465053a38b42838ea9152d26e64e48e1b152d222e077849305f237dc3b18d430dca1a7412b8299151a2d94513888b1371298e5d78a631733066c0348856936f040c7408b98923716a403180ef004621cc6b28d330d36116421b859b1236389a42ccb9318b6276a347c9b716c221646f545f997263a544ed44398b521564077824f1aca34cc22c84370d1e166c71385f905c20b1a1f1c3e308711cd62df84370e692f6e2a8849100c603bc75584371c4e099c7058bdb0e6b0be439a4e0b805e382a755c0ef0b7e34cc0178bda9c6f238c0f0824109f937ae1df8e369b2f16a466f479d801e3644112819b16ea2d5c53d8177042a1e722eec00f1bd516fe2d4855105f2124c0778763125a1b7c37282670e5e1a746a082570bba0a346cb85be9d5301b46f54df785f2124c077805f1bed347e10683bf03d2347a39ac5511c4e3a0c13385dd04aa1cd42e04ea7833a3a961be853a9cbf102c01c491d9cbe2472751c4ef17f13a8609381209d3f0ffc68942518d7e1b0c34c8d0111ee09446764cf18066109c67883a4923b00cc65c8cb5074624746b94d8582523612256c507095937262838dc89d3b10dc7284de39d1a00c42318de311693a6e681813b0225379e0188de6914f00c4231829d1cca36e409e8139114e242a6dcc03108c636e46584e998046399274bce971ca22db274bcccb183136762308d9d084e1b743728cb50d3a094447b4e9583e623ea749c29904a6095c128c26704a206d40e98ce09b3b11846ce8cec85830b0410e83669d23064c0cb810a9b4b123c1ff8da49d1f1b04371887f070a348a318c65d1a0218c2746c38f071237626f1c3851bc50e1e36086e310fe0e1c6914de780c603cc6f34e8b8a0a18a2744c4610da935062a88d409d0f13b45e14e8589d2304a741c5510b5215da740cb9710f60a746bd4d43853a350a73fc4651c5939f6282854e9cf712446134e79892612446474e778d0e249a733c02f1cce188a520c06100b22902630c4e909da318273ac491198539ce2748bf49a3f073468f80509ce3116408043c7878e109a737c55709c939b639a85c291ab2354676491d83a62472733c4651ccd39ae17182c89cd30d943034e678cb61b8c459813908553996232829d0c3a35546818699022604ec4854e6389e22d92082c1050ccd39862748b729cbf151c2944e5d8056017c72dc62119b539660bb8215120d395e54d8713152d395614d8cda9ca713a461b4e5188ca1dbc719c2991c65393e2748bbe950b13b454249e589de2792439c01910e539362788b709c9713a461448c1892223046ca4e1f89d230d26f8c50509b630d45b98df1051216a470f4d3b805e0a6469d4e4985f230e2723c257020a0512722c6130285390e2768b289c8313b45714e3f89d22b7a569c4e915a538f62478d5380c2354a5f0c49117c138ee1228daa9c5f1a1c0e14631916218c44594107820e0512716c05f005205dc354ce2f0c39126624c86a905fd37c626d8df10b5238b42bb4e3989260be46fdc05f005205dc6fd861c9c5b12d47164df189b638dc2d483a91be138de2d489411c6b1404125854e9c671b743728cb50d3a23b4718c8f311ed18c60508624887310e43184e2f9a06044a716c4bf07b1383e23a8e0e9c5715447134e298a0e332a713c5a90af538962d485969c4712541e54e218b5215ec70fc4bb0af13876207820c9c37102c1064c5591c607840da8c550365386615181c29be3166c6f885969c2f0d643034e15881e08842a18d169bf3141c6fc4e138042355a6c8c5051b21162e2c5857a9c230be45bd476d8a0e1db23b2c76503651bae01782990dd5383e690859e9c1b00ac6ab4e0b8532220a704c0dd06ed381e0b783769bff37fc5a24e0580c6308a701c063183d380631089269b9f373c12b4dff80c62c926fec4910dca1b44379845900720fec661462d8c5a)))) (q (q (ReplayFast.packedGroup 6 0x50417c848b061626022b5c15512d203dc19c85bd096e258c0cb8193086610bc2af84cd1a1226020aac28d02aa258c2b5827304ee239c47480f7096e14da474c197032a06640c9884310660d7469780db06ed239e1bf819f144e158c0cb8195032603d409584310a6e258422c848b01ca043c688814090e3020c009486f803e25b22b5c4490a6e12dc07f4259825603e20aac563033e0dfc12c8d6d02aa233212cc56306fe065c0c9827f04b225ec53184ab096a26042b588e701ee03c4218886710e232dc2b3886e91cf065c0ca81931086239447380f50b6a10c45de88e88ad7067c2b54a6384b235d429b80f702b605740358d06944f016c02f895b1976257a47ec0ed092223f2494c06907ee24a24f5c0ed0c4526e62ab8d2a85570aac1398260936f087c692496b889e15542188e2b08f910f6129843d0215254e07c84bd01f924ee2308dbe925b24b449d8491092631c249dcc75092a31a2496cb3d166e123c59a426f84de2c34583848f160909be137849509262e6a43dc87b08c62e5a48dc91b17c62c5424a8bdc9237246c249848f1625246e5f08b188a6f158c21942418a6e0902471c18d01851ab618d86ac9183158c13046ad85b61ab2453c24d01bd09f62ab827d11170984685826290fb155421941e183c206d242cc3bf03e622223f0c05d07ce0f2a3e7c17109891e7e1ae82c88f3b13ac5df4797833a2efc0ce819b09d62d5a3b6c31506220d5c0ac45758aea140239ac4f1176d1b4e37986d31b291b6e17e84b308650e561fa83948d9f301c10a8bb68d1f0674009468d892637ea345c0591cb5196e10a8bf6893307f43b4413d83e634d2088c085022204f426f801f003a0df41488499141504f609e8111003a02140cd837d05221262318c4e9138912660cd837d046e280209ec1111d1a04f2165c20d135104f6088801f059604447548085003a007c00c81b909320df409e8012893301a403789fc822303a411781111d1e1a1c34d8e928223044474284ed045e0214318849900de13a459246318a0e14140cd80e9005e11942748c33187237bc3908ea50c622a5224cc22f0a0e06842748df1186d0446042811109322c7c037822f06fa18ca24cc4ed045e03a427484990cb6015c65f88f31c15196e232840901d20f7c2458e33085512661be819b186a18a461b4111845e02141be8111163e01bc31941119d5208bc14c808501d200bc1e2837d09da13a4619811119b60854343868519ae196c37186990e3a094c18d8c350d1611946f784988d1707bc61b411183360a640748a970c52395c54c85ef08ca16343908e9d0221132e02c8a0a893303a4089842b0692132c24c465d8d861b946c445f981da1e5a2eec0ed118116fe03086ce8b2f03b449d453d81de36ca29dc19d0c51147e1be876c895b380c6ff443981da1b6a192c60b06490f460ce8900876b156c6c9438f80de12b21c4c06f1b9104f614c802f01de2c044d48a7b1b0e364422c8225027a2dd434382150dc6335c3e7842b05ea341c0afc48b02bd044614c802f0cba1a740888e1b04a50e1e1bd8cba86b701a46c8433f89d226ba165c4e9172509c61be8e2883df066c31441d984860cfc105413d94f637d45ba4137881200e2082c4931af604146aa408581de13c427484ed010a04dc231803103b23a3c6f18e8d1aca1a6c4538bdf193e00c42318d6501de38142a885a9173a33ec1d98dd90bea10dc09e8cd4826f13a4042813701de0e3c1c688c1183d04de04284e9020610840f78137191a380c138838700462712138c0ef193e3a644ef4137826e021427484f119120e1c011885883df04dc0ce82e103de0dec1658cad1c6e37ac13841ef85c2154409b808509d213c4644891b10b104de17084e903de0d6c5468137177d0e1e0778d330716360a1adc1ef010a13a44a9813717a907be170808509d207bc60f82cb0aa213a427881030872246c017868e85970b2c2d48551010a13c4613891b16f627340f982f7877e1402165c0ef05ed09c62a8808509d213c44d7891b173907be170808509d2040c0f78c0f087200bc5ea41ef81de2f6c73c8735191d02160778271010a07bc6f18e8d00be229c7538a9883df02140ce837d09e207bc165801d0032004c0348df68597021413882cb17323a9c6a18a9917b23112165c08504e213b42788103049e2ddc0f088e3039e0d6c28f82ca84e313a4077808504e2378c02f8ea715290b862768e1e810b13a404281d9177d02160f784ed09d213c4081824f04e20b34170801d00320e3c4f489af0bf20214445829d1ca21e7a170c27106fa13b4278838707122a345b2850705c20f521c4cc19026e2ee21c3cc41182e289c5b2427183de0df427684e909e209c400c838f13d216fc4d7819b1c5227aa138c37d09d213c4077827116e6066c7148c3905ef124c39a42e1825e040c26f85dd03161e72138c37d09da13c45bb819b1c52310c5ec853b152d07be27684f1020610840f7827118b632344db8b99172909c627884e9070e07bc27682e1033607cc0da826704e200741c78389071a24b4144824f02060b341be8c430a0e0bdc531829d07a10bde74b8bd684e3099c01a80ef1c160a246208c17144e09c2170c24f03de040c16684f105c20e241c68b6d077e021414e87e107a10b8607784f109da2ddc0f782e1041a2a34205829d026e) (q (ReplayFast.packedGroup 6 0x122c32844cd88fa35d2181c2bb04b10ad62f5849d056312ec29b4259839e08f41b342378aba364a0f1c24901c506b60d6857c82f7140c2a7412386ba048c0c5414d824606320a5c303199d05261be823682371e843d1801281b712440a0401180222584095817b01b610dc07e828912ca1c9c07d80f789820bf206dc01112c204ac0bd82590aae067c0a68973032e064c06d80ed12c609fc07c826302921d840a540db81b625fc008896104b20ae44b3819f01ee256c0f18965003605344b982b10236133c15a43bd80561cac71742b5832e066441d8775084e004c372805701661894015895e8563065c0ca81931432219a12cc1e312ca05ec0088961025613341468969029a25cc06d897f01de099c129869b0dc615ac3b741e382f60a24008896102a304ac4a940f78022258407b8969056a0aa40cf817b02560ef40cb8199032620d43a5825b1976063a07bc17b002225840cb8195033203dc15682bf02560ef4026883303c6381a07bc01112c204ac06d824f01ee05ec12c835d05920a0c17180fd036a115c0a84259832e06540c9875f0ec221c442140f7832e06640c98835009a0d7473540db82f600444b0814d12e6065c0cc828d057a0b1415882c312d2259c077812b04b2259406d80f712be00ac1de88390c2e115c43743bd81ba0ef414383768c2f065c0cc87490e96004c12d805700d2258c47e897081ef04ac0cb819901b201943a4874b0025036e4b3812b04b225940cb81950332256c00d861704ce0a1c12983770d361cac4af80db107203dc419472b8056374a30bc12b04b22594266c0fd08ae1c9a12cc28911f206d407c872b0363090c490417b92f605344b9817b086e10ec457896c82f700444b0814d12e6065c0ca819302f60af415482b512fe09640d884cd04f609dc4b283770492185c08d886701ee210a30bc197032a185c4b78461109e03dc46c46178c2e1c9e278896c899b0044095896084b300444b0812b032e06540cc8833097a20e20d8c01112c205ec0d8825912c90cf66ac86de84b313bc4bd41b1856a0aa40d88377067a09620bdc01112c204ac0bd826712a50cf619e81b68363091412481b0877b291c704417b802225841468969029a25cc077812b077a259c129869b0dc61dbc214845902f6133c4bf417b823e0a344b480ef04a61a5465a8649032e06540cc819302f61d74419875b002602cc02b895f0056336c05480ab12f2083c1fd803912de10044b8806f0a0a34842a2417b89160a344b480ef04a61a64266872702f605ac0a3895f12b600ac02c861d003a006c4b6884d12c91c9e24589630922124c4b889810a0e156426185d8899b052419985bc877b00444b0814d12e60a3415c82ad058a0afc4bf896912f604ac26683bd0ad71164267c4611b0e25ba1dec0ef077a1dba266c43701fa03ec19c828b06ee077c497824500990ef6372869d04a609b40aacc5512c905464b6810f89e22592008c14d12e603a4146815100ae05544b683bd12de015c008800f032e06540cc81931b0e083422c83fb021e195c32081fd099a02ac4af8cbb00da256c4b8801d07ce01fa266c02f0052259c4af8cbb1a3d0ef607480311aba332436e8ddd12f60ef44b2801f0c290ef614484cc82ab03a40aa896f006235742318d030d7e1c9c0748d5d19921b744478d2282ab03a40cb8193077a05540878cc90dba22aa0aac459075d05460a6897301d2065c1468151033a1a3c42b837d06f225bc4b88c5b12da00c46ae846312ca007c68188870d7e0184659895f1bca25e20a8c14d12e603a41468967005e3a446818cc90d7e1b740a8897b02aa25a40cf885712de377421ecd2310fe22444b6415581d200bc7488cc90d2a094c49e8267099a25920a8c28d029a25cc0748967005e3a44664869502a2099c13f825312d105460a6897301d20a34266814f92ea13ac4b2414d832e064c146837f02aa25a40a78151087a258407384cf12ca09b44bd8555089e194407f843108b2043c32b8613029a1a3c166846f12d5053624581950326015c0a6814112c5133e146815512d2053c21e896101ce13360da81d303be259c0178e911a061a14476443d829e04ac07e844d089e25b4185c4ed12f505460a7815512d20dfc0cb819302a2039c075896112c604ac3b580f9099e216a0a8c28d02aa25a40a7837f032e06540c982530d3619ac0a889810ad62584266843d12c6001c185456b832e06540c9812b0ed603e442d801300ae051c4b1830b85f204fa0a8c28d02aa25a40a7837f032e06640c9855f02a22584095876b01f2216c41b80130166020c08d81471a1e01c20a8c2530d3619ac34a8cc9032e06540c984cd087a043c4b1800708b205042458434829f099c0aa896906fe065c0ca8193051a0c2c2b588e501ee1d6c42184cd12c2004c08d814f02a224344248851130212ec2db885291cb0a340aa8969061615ac47244cd81ce1332472c16d01f513360cb8193099915ae1338197032604ac4b080e7099b10f401780290f2e23fc4af430b84ce05544b4837f032a06640c9828d12c603ac18580f501e21334245856b0282016c02f8a2712b6257c06c874c8ad7184c34b8252899b258c4b48195032610cc217855f099a0c544c082f911c90c2e0aa896912c603ac133837f032e06540c9828d0ad61d6c4218a27099a094c34d866b027e) (ReplayFast.packedGroup 6 0x812104c2eb0b5e137c0cf819b05160cbc27180d509161764316843304121ff409a8b23165a108c2dc88230b1e20c2104c2eb0b5e137c0cf819b05160cbc27180d509161764316843306e60dac0ce800f041208ac099811b031a063c0958117022a07dc2cf87f30f5e1814211885104de246c0eb89c284572cb42d987ff1652163c2ef87f308462d2a104c56d041104ee007848b02ba137c27185d9086603ec0ce819b0f261e243c185b7165a04ec3bb818d0256045c0fb878b0ef2108c5f18ba903ae279a0b0c00f033e066c31680fb05d60a2c197848b02ba03540b0822b0f221e4c2b38788845718b406a832f0406137c271848b0bb210cc1b58135063e19c41f88205105e20742438b2d0b7220c430185811646108c4118bbd0fda0b642d242058b6e2cb2101c7fd0ff6159c3f84161801e067c0cd862d01f60bac145832f0916057426f84e301aa1764262831906e60dac04f816107ee081410487bb0ffa1fec3f8860b090e08ac3ff85b3040508ae00784df09160f7c302840d0a66037c0c787f90ea61e8420f807507d9082609a8b28840b137c271848b0bb2066c3bd87930f0616dc101cca9176207ec5324161801e122c0ae84df09c6176421980fb03ba05843c987830b6e310a0b0c00f026604d408d818d022e04540b041dd968e2d342478b5482c31ff43fd87f10fe61f7c21182d903b90356316819f03360cec26180d51b460a2a06ac4b509be003c25f83dd09c618b421984c30676027c2b285730bce0a0c07d80d502c2080c0ac835702b9080e17e819b125d08063c483830f0d0586271862d096a10cc25f82fd0bce027c19d84c30aca15cc141819f033603ec06a84df001e0f74188815d125d035e50081fb164903560cf87c5104e206c406878d0652121c03d819502d219c4339862b07e21b1414a84430706201406b831101aa1fd206bc60d06860dbc02587b304660b7c1b4404b8096125a06ac3770456035416f87b30492092c11e8757104a1f4c20d851304610356306819d033e0da42d183450b020b243f540c780ea01dc3df409f8336031c04f84bf09862cf2063c3370c5a067c0cd820106ea0bac6cf8204813f18b406a848b013e1f3c358409f833636ac1048161066e03542b284c706de091412180c7013e13fa063c19f0eb2161431587410bc216c42db83110ea5027e31684c7033e0cdc27180d502c20824122823b04861ac410183f704560dbc0ca84c1091610cc2b2800f013e1614339862b090a1d042f085b10b6e0c443fc815d083e2cdc06b409f8c5a138c24584330aca2074416860f083e10fc411809f075213f423b409f8faa20b426f819b0a822064063809f0a4613ac5414203832a138c24584330aca0c9440e882d0eb21f54307841f087e208c27f882d09fa080c23b809f07522062104c4c102c21e3c3c9860b0c5a1e240cf819b066e138c2bb82ed01f6035424584330aca067400782091b5602341fb836f0476090c3a6877d0ef2066420f843f0f1613f4164847b0f02045c0dd8159162905860cd82471b55035606a8161098212cc3c641618d6205c44b540d58aca058406a8829096625ac358c19b041103560b084c7066e003c0cf819b0b0a19cc31582091b5612143a0896b06de091411d82470bc212cc3ab87d3104a16c406a83110132026c0ae818f0f4d131e0cd8073041110fe2638423090210fc3584b1589c6287c0ce84df033e0c3c435891a8c5b066c2298b1500e608243164b15963212f425c819b162a2cf64b58208966f16c40ce819b0b6e09bc48d81d70f5d2c6625e84b9146a25ae007819b012638ec04a462d8c5a12e43df8b1512d6066c26f800f1b1a12e458a862d0f7e24f42788c6a962b18b425d84b90f7e14543e54a6389d62e12316c00f097a12e404a84b10976137c6c6819b08aa114c224862d14c607ec546cb7709da2daa531c19b148e13a45074a4789e228b2316c00f012a18b43c38a27946a286660f896b87ce301249ecb8907ce2e72316c19b001e0254194893d146a01ec4068953174e2e74248848f0c5a05924a9c4f1180924f60cd881300f628542778a5e926316dc61c492f84de13c44964921949a13c450a49198f2614643c34905833e0c7c0b287bb025e0d5c482472d889a1b6a255c4ab037a298c396490d81ca370214fc02b116205dc14f48fd88e22392476c02f038a3414089411f8256047a474c99900ca2612437c86f11cf0eec44d48e58862236625884349157155422586da86470dec0cd8d3903e60c8c447c3bf00a1221e5a284eb160921fe61184ed180121c62788c0290df13c458e439981de03e407d8267086e0e62433c5071d51216e17e873f07c224c2401ccff1ae52006400880309c9214e24787ac8d070af4341485180da352a357c061080200b435789468a770de429d474b8e9600f2427c623109b1a6c485484986f235da421c3ff0df920ee0cf8e6e8f47158c22787a28e9312543a4483988c6040241bc06d1a4d20d623281008933126430c4833878222723d1c27f0af91dd648c807e8edf067c04746ff80ba1bfa3b5c74b0081034e0eb80d303850276657803301391d8601986211ae51d7e2018e748ebb0ffc65e475b87763602296c5990a5a13ea3a5c6370c291d260728dfa8d1b03a4346472781ce382a30bc55d04c117ae1d985008ad706d467e81b6899f))) (q (q (ReplayFast.packedGroup 6 0x8ac51e4109945a0f9451840f1941e0f9450840c78336035c4fe409b8c5a0bf428b819b12a62dca03cc07b1469011e04f80d5001e012c04a862d098a0bf40ce819f065e011c18a8311093e128c0a9834306b20d4c1aa807901361e4c3c487870f2a1e043bb877d1232182c19584d3032608b450c8a4d1486289452a8a59051e0f8a04dc079033e0cbc023831106aa0d641b780d50c5a012c262831502a604bc024800f013e02542b2832902ca19b41e980c701e220c43d487d50302026404d80df0eb103c628c862e818f20543d287d10302026404d80df0ea901e60cf832f008e0c441a9835906860354316804b098a0c540a9849f025e138c0248577013e1f2c3bd87b90f9a1e6c19684d31a7e040c08487c30b5211ea023c32f013e0354316804b098a01242b2819f0b62173c252830f06de0d5c1aa80470f961dec3e6879b0f6a178439b8d190dee1474290854f0f8d011e0cf832f01aa18b402584c5094a0c3c1aa836f068616f425085b101f6027c007809505fa01e40788a190f0e204c3f187d1032a0ca433180c70c1608b43a187551096038c16b80470f6103c60cd81fb018b13a45b54079833e0cbc06a862d00961314252830f06ae0dbc1a185cf0b62012404f800f012a0bf42b2807912320ca40b4866d0c5634643a080c50bc2204a062c5130a3220b441887a90a9e134c28e85f280f3066c490404b89c60354316809f09be067c19c84c1096e05b40b8804b061e0c541ac85d08097137c00783dd05fa138c2ec804b0fea1eec3f7823b018a286452a849514c1012e271843305fa012c3e5820300f1012e26f800f07ba138c21982fd01e201e40258a1912622032078c4df001e0f74271843305fa066c49787c48093035404f862d033e066c0248339098212dc0b6817101e20a2c1b682d305da0ba418781290f961f143b387c10f761f242db84890642159c2d3412989be138c2ec800f07ba10cc17e819d0336080403c82030276012c39e8a190ad2202440687710f62246c137848903ae04a2101c4df001e0f740cd8813105228640fd826e80f3137c00783dd033628d451e8079105213ac13740798a3201e2100c2fd0fde08ec1018a1914bd04ee26f800f07ba0c74104804b1432178c03cc5b71019012e26f800f07ba066c0fd851904de2032024c19b033e035404f862d09c6067400784df01f60bac145836b06e60c641978079032a01242ec85d30966025402587cb103a204c3fe807b040205a4289862b105a153c29a85f70faa0b2411683470fda1e5c4ae8a2b051e0da2025c00f013e137c0cf819b0c5a03ec175828b065e138c06a80490bb212cc04a84a500f20c641b9836b00961d04315858502ca031c118807b0fde1d5409880e302761e92118c7bb0ea204c4071879b027704ac0c6404b89be027c06a819f033618b407d82eb05160cbc27180490bb212cc2e985b100f20dcc33185e102761efc3e0850f0ace1f1c3e4804b0a9d04ee28c85111012203c2b3854f1022012e2fb85ae809301e409d819f033618b407d82eb05160cbc18c837306d6035404f800f009219541fc882902ba1f143fa860b00961d5c03a8209946a082451e404980f2065409d819f033618b407d82eb05160cbc18c837306d6035404f84e3001e012450f84b3105205743e2881b0fea182c1188073012205a433b82330f4e04c45918b2d165210ec2ef8b38846706340c780bb0256045c01c8817103e0f0c20c88048463182c0ce819b00961d5c03a8235147208c409887a7031a04ac08a81f70fd61ecc1a282d7079d08c6502843b140d012e0ca819d033e038c0958047058e06343d987eb0f4e08cc1a282d702621c8a024c079033e066c31680fb05d60a2c19780d5013e003c26280950092012c11d823100f607ec4098b770bbe2dea118c231147908ee3fe85190fdd08c610488130457067c5168a2b07ca0be451884a3140108262ef8a388097012404f80d5001e025403c819f033618b407d82eb05160c641b987bf0f961f0428787c70a9e05840b4867107e208241c187bd009613cc3d587c9090e159c49c4209949e177c52941618f7e066c03b83eb07d21d4406f883714c5012604f800f012a01e40cf819b0c5a03ec175828b06e605843df87c1146a01dc3a880e300921ef41c18c0482c3027c06a800f012a18b42628079033e066c07d82eb05160cbc18c837306d606740b087ef0fe201ec52f8a4d14862894101843b0b5e296462e82c713f60a643ef4161946a01d403d87551026037c07180490c160584095812f026206343d2416189c6137c4008195001e0594062867702ae127c05d8185075a201c23c8419101501e609d819f033618b407d82eb05160cbc18c837306d6035404f800f0ef61e343c987890f0612cc32a860b012a1e1c48c820100f2031424f84a302c101e609780788403195424e84a102c3286452f8a4d08762962062c19b01ae2c2203cc78701f6067c06282010f0a01e450c8a6105f2290a062cc7d05f2311a03cc3c50f0e067426f819f00961de411981610eee064c1a480c502560124163874d0f02106c03c82d707de1b5c30840c58eee067407183c30e9a031403c822313ea026c3be4161831a063c0958d29078504ee007819f033618b407d82eb05160cbc245815d09be138c06a85d906e60dac0b0813b041220743f88205826a) (ReplayFast.packedGroup 6 0x1a3c05a80870321088e1b583730445046e1be829081c3155c08d857c817b02f4070415d836a014c07a873e828f051c08b80fa82b3130407d415382b2054c0ae41818a82060429f422b86e60dd41454209893e2332103c6b90749081607486d88407092c171837684030c242ed835f04c9063e0338065031d064611f80de831b0eec22883f3072506061b1860282e313ac5a741698536220a0b3c6e30849059627f84fb047a0bc41bb41618aaa113c218412d85e604b20a9c357032105361978440826b0ae44dc413181de1a64672872904aa10a42b885c0825303bc0768b30824703bc0768b32821314141fa8d1a81e303b408040d580b629c2062c019003a260a05dc4711b1a10ba04fc0d51701026e216857c812b0be44e6407b89de3102025c1d7002e1d82023c123031d003e00784df033602ec02384b9097612f46c6809b013e0254084804b10261f2c03d8a15018a03c2084c4df008e12ec25c809b013e003c25e80951b1a02ec0cd87870ef6246450a84531279012e02580bb033604242b78b768213115402340c588a6011a04dc0470892026a04fc047097a12e404f409b89be003c0238d8d097a12ec25880bb09c6067c0cd815d0bb203143fa810916d20be45804047808e046c04d40d589da2df204dc4e3008e15f405d800f09be066c5bb80ff02da130425b8b0105fa0f742198b6b16de2dc421c8b72809702ec023800f09be066c025809b098212dc25e87d905fa0f745b583e516dd026e02380ff0252011c25880d5013504a602384bb0237130c07f4109833e066c5c18e111619035602387dd008e12f43bf84b90fb202ec007819b013e1edc04a851900f62852062c4e3001e137c0cd815d0bb209ba05dc4eb033e012c06284550175032e2788bec818b012c02384e3033e03fc261857d01772fd41368c348097011c00784df009603fc0b884c1096e1f6417e83dd144d01e65f68c0d05f22c72025c047001e12e425d84bd09621f643bf809b00961edc04a807881371f6c3bf87dd09c6003c26f87d70bb20574102404b89c6137c0cf8331013617441ac830f025e012a04fc00f03360cc43588093048a081a04dc00f033e1db2025c0470fb21f7419685b118b2198c3db87410d6218ac0398166808f012c04f862d008e28d41fc895280eb03bc12a404b813e18b40cd8a0b07f201260628b72808f011c26f804900ea21ac19784e301aa18b42bb82ed096617441ac83770136012c2a685170a1a20b2025c04b001e011c25984df009201d4435819f065e035427185d106b20c3c0ac862d1d0639a205cc89516c1027e316804b033e138c06a8049008e137c03a886b065e12cc2e88359061e0bd404d8a1f04ce03ec093800f02b2067c0cd8797013e2da45b880ef04aa1a5434d8cc901720a645618185025629ec4d480150e5502e60cf819b16d203bc3cb8175024e02e45618117022a1f9c3f584230fc902e6017810a813f1e5c007815902ea067c00d81fb17ea30a407782550d2a1a6c664872b152a061456f802f1ab501d604d819f0336027c094807501720be45b481fb17e902e602384b30096027c007810902ba026c039819b017501d602580470966026c084809f019604c409a8073001e057427180d50c5a01242bb819b0f0601d43a980b90177035c58040b98fea01cc00784df0266046c6908d7106ca02e405d858f0b2206343028541029a04ac5d9413b89e2303209ac00f02ba1e5441582050ffd04c6065804b008e12cc08481290b6a16cc3fa41298136027c0cd8b7b03f630e2065c00f0096011c259810902ba03543c987fd105204d406588310b722cb2065c0d50c5a207402384b31052003c025810902ba138c50f87fd0f2604d459184231046026c04f80750eb201cc02485770b1e2ef43018d7108f60dbc063c11d0256038a04fc00f0096011c259810902ba026c2718a1f01aa18b40248577013e1e4c40e87fd10520ca409a81671646031c336848d084616e41e988231062163c23d86031ae2040c1a1817f0f51027e04f804b008e12cc08484e3143e1e0c3c685b7018e28f41fb8e7b1861031e007804b008e12cc084815d1659027e094813b001e012c02384b30212057404d84e3143e035431680490aee0bb42b2809f050e0c9428880cb0fea1e8409980c712522c842478b228197003c2db85b5104a1e9c4158131018e024412683770a9e0d8c29987d30196205c0538a72827704a402384b301aa18b402481530b6e16d409d882a82a7012c02384b30212035431680490fea16cc3ff813b9d0635c2094c09b065601242b281288137011c259804b0092159406a809f0f9604ec04d4109801e067c084413b813e03543e5804b0ef60cb402384b30f8a138c0248565001e137c0cf85b110d617442f0832f06b21d04187862b120a056204dc00f033e026c3dd8109865e1db204dc7c50ef616dc2f0893f0e81011e02580d5013e18b400782fd098a0254023809b0f7e1f2c3bd87bb021201dc3a8813b0a1e1f1c12681610a9d04ee09d819f180a0f9c5fa8c39183e0be42518b248277128450c83eb07d23002084c09f01aa026c3e5804b0ef60cb402387bb0c5a1efc0078095098a0bf40248565021216c4094c5e10e8218ac0b44109825228d204dc047013e0354007804b012a18b426282fd01361e4c40987fd00f628d408484a10253)) (q (ReplayFast.packedGroup 6 0x1fc4b780d312c6023c4af80db8802020a069c1950326036a055c0bd0155034603f896f00fa259c021804512da257c068806100b225c44ad8cf107660e52068c07f12de01f44b38043008a25b404183fb080a10044bc89710a0a24cc4ad801510ea33ba055c959033e01f44b3804512da0de4055808b12be1be4009895b00ae0054068408b92b201144b680d300c2016404540d3808601fc4b7804512da034404180150802022a055c19f00fe25bc022896d06f203b44b1808f12be216c0a48970810700cc0cc81930156189c1d3407d80fe25bc022896d06f210840cc8193033a004c02b808301a625a407e895900fa009c0768963011e01bc42f895f12e22604200848f19f202aa07ec34b046e11da069c08301de28a403ec0bd008a25b41bc819d0026015c4ac807d01a301fc4b78027008a25b40cb81990c2a18dc46f803e810702f4022896d06f206740098057008601fc4b7819903260a3400882b912b225a401380ef01a2099c07e80ff0232045441f808312b6005446f81d081a303bc03f896f004e01f444140bd808a114c4b6408b92b633a44b8404380fe25bc22c846308c225844bf8043058a022c4b284ef063e25ea045cc55008501f600b81548087010c022889b12d9010e03f896f12ce00cc230897f08c625840cc83b300860a3400882bd12b225a405e808b00fa03bc4b281d30c9a06d434c88c4808701144b683c1008503060348108815f139c4bd407d80fe25bc019846112fe118c4b0804512da065c0cc80bd12ca066c057808b03a606d413382f112d2094c34a869b197218dc1d1803f07f6005403e80c0811700cc0cb81990116338205ec01701a5010e4b380bd008503064ad86f912bd02f64ac81d712ca074c47d8302815f01fc4b7846112fe118c4b080ef05e225a2021c14f00fe25bc01983b3032e25640cc804300fe25bc230897f08c62584178896901de01fc4b7846112fe00cc18c845900fe25bc230897f0c6e25642cf807f12de118c4b08459008a25b41bc8633024a015c1b28615031e00544ad409181d211941e388b281170344021405380c6014a03fc04511ce25b2029c0ed032a064c248833d0de5011602280050012002c07780ed12d2258c0cf805312de0dec12d895b011625641bd819f02921dbc4b8895f032e06540cc819307ce01fc31f86370c9200fc05583b307f60eb2029c08b00a62562045c04501de25a409e810e80a701140778969001200140458961032e06641db803f019a1ae42788dbd02822592022c05312b200640458961032e06640ef82070f2e259c048896f06f60ebc01c83b307f602bc022863903fa1b2c05e895f1cbe25c473a808f12c502f60cc81930042351c05540af87f625640cb81990326074c0e781cd055a0afc10780bd0182257c010803f0c8e02ba060c1950332064c0608219107a05cc1bb409181162584103896703be0244230897f058a0c2c18fc5510755081e029895901162584276897b021e009400c81970332066c47d81d3007a18dc30a8057040e25bc1bd8632840f015c0cb8019004a066401e80cd0d7218ec3438d731b76083c05283fb12be1a844b1801300c60df44b841df80a61164048896f03be25641bd80250032065c0cc84f109da25944bd88fb0c66074c02b874a83bf259c27884ed12ca07844bd409180a6256400c81970332009c1db803f019a081a029c08b12c204ac0298437087603f44bd8289021d014e045896100220d2c0958459012225bc21386dd197213c44b281f300a60ecc45081cf12cd0506178897e821711842134091821e022c42c8960811706540c980e909e225940cd808b0006007418f895b12e202444b7837b04b6258c2488085028225a4309827d0dbe165c4bd4091811600644ac800109e2259407481970326118c0868cc90dba377474a897a811713c44b280e901162564011809112de0dec085861500ae18ca085c023032e06640c98637199200f408581d3051a34d40e789690532259a045c4f112ca066c074819503260c844b8808b065225bc1bd832512c61244042814112d2184c69a861903be00bc4b3432981d2065c0c9803108c61854664810c812709fc69e4091804603a40cb81990326118c1db810d007e0334329408b832a066402b806100c601744af896312b603640b580910e9e1d340458092864b06540cc825b011e256c4af83e700521dd2190c011064228a44b34321822204f44b4431f803e00744b2895b0336046a18ec4e912e901f60cb81990d8218ec321831d080210144b889790a0a01f44b68019076e00fa03ec195033206cc49981f912b6016400a807c863b06640c980ab128e36ec0308059076625b44b8839512b50c662a8830392f6139c4ba42df84f6157416f827b0bc90bce27484ed13d10bc613d86e685db11d409b42df9a16098216cc48b0b7d0b5e00c801f067d0b4e4d784e713610b2627689b0843b087469241e185120782096c289089e15542bd812d01f90b1e276898e855707b40d942918abe0dfc235428f98520a2e2738c2c85071b0466382d080a307a4028424d80b200840678dd10c2909160ba8459024908de2ae82ab046e0aec1818265029a0d9a11fc46f11c908ee2588430846b01a46fc4233915e12e431a423188de156c46c8396845b13b46024191886e0f842ee4051839a0de41e082dd00a2) (ReplayFast.packedGroup 6 0x15c037818108b213dc1068247087e0f5c062844101da0fac249810109d2114654a802113890fae4e68b7b147a2a6c61c83eb1bd91106282840900d20d6c1d682ed030213dc1238d9100de10b658083db89d62c921ebc3d710de2c0a1ebc20d007211641d680ed181a124c54883d70042020a0f7c4e916fd04de2748aea80d31024282813700d20f6a09bc42d08120bc422881370052008c1068998826f11042748b25088210240a08505026604dc1ed845101d2015c22c845309e204042768493188607bc5bd4453803a0064106898488a310240a085050266110409b83db00ae11641788abf13f22b9c53480ed092600740808021041a268a220c43f15ae0bc4548802902660504606842d163a124c0768409041a3644034813708b20f5a216c06f1b210f5e54889bd145a005402c8100865f2cec2738b3883df14140998421026e0df40f7847a848f06cc68a824685d709941978260856b14141be883a826704cc15a8e4a83030504204850503010ad624d842d10fa0b82099c2eb056a10b421f849b0812025c28286b71582050457c82f107ae14dc43e818b062a01e457a8af10bbe130425f891311de04cc4aa442d8812141409b842d09720f5a175c2b508121414175849b07ad0bae20484b90982040c07d80ff041a280a15ac43f18050aae151836911e21632111ce4b180505062048505028212841eb415982b2006c00a89ac82b3283c00b89888237003c08d4141844635e40a084b914060562111cd7907c2050420483890a0a0bc401c835b096612e41f984c1097e03ec08c82ab0baa17442a280bd0ac2088a155c0fb05d600e42fd8441056a0a1412382ab06ed0ad611782b517da30145b58a2d163a2a444de80eb1bd9110600785cd0be1050622084090a0a12e40a044418812141407f84b709820f5a123c3910416091c2a0443f8812175a19ac3bb06c50a9e15c8d2c84c7155c69688bd054e0acc1bb827504c60cd42be443d8aa617a42bc443b88c2134221cc12b1b5910d622c8d0e878f0184311433b841e1a82087c10f0546339c1e342a984ea0aa215ac56104ca17642ea85030b29052e15a833b0295038613f80e088671004114443181de118432e4425889a216a16cc70911ba116416c4293842a37d4149840c883f003c6bb441b82ea0112052c2e902990236046866e8147136c46385ad08f2166a050c029014223b408984831a06029430e40a181421b0c1d380a70146188465740a19a0221d40508cae8833101437442a982963334153837684e704241bb827305523332048c1770121103e2838772881b017c014892a87ef008c46943f1803627ca1f7ccdb042a0a346e2434585320d121f6c01713790f9671a84fa87c71b3c54843df8b5237cc1b243dd940228ac17c8a3c87a70b1409243cf8876109a1e3c0311b950ed607386ea875f00ac345424d802a093214fc05f053d0eae0748d44874b040c43d43a381ca38b21cac0e90be90e4e0768d82870703b4699437380c6388a100c5610401038622b80e086a30df4745425381de094a0c1c35103050da60178e1886cb154471240c5803e03121b1c40f07590d860738e92800f001c723435f81de36721abc0eb1b9d0d260738d3a868f16a42a88577067638aa1a2c29d17a10d0e2758c1e867f13ac551433d87d201742478cd0867313ac54a4331880a100464d418389a6060a196c4ef152d0cae54b84ef14f50ca62778c16864b00cc401432196d20c7e2758bf4861f122c660422386aa088c187416386aa058a07ac3c1115e0d040f980f4823b0ed415d811c863b127c224842e84f303b42488d5284eb09d413c43199cda242a185c0e910690c0e2e385c485e301b46c842ad8ab610d207ac0f500a909665698ad08497019406c88e2840f12a4037893509b610cc25e815283f70a6c0e141f788d20a8c33f41df88a60fcc17e419f8256013a0cec46119ed066e00b8884833307ec1f48080832f13c457941958ac60ae40c9c11d04c1063e31889bc82e713bc4e44155924609ec6858ccc829f00ac4cc41478b522504280824b03ed050625883d6827f03a46d2411d817a35ba087c0311ad102f61978d9b04b202f2084c277029503f60b580f881b70dd42d7889904961402069c06d19b1034627389c8817b34dc1bb409b8aaa172c04d40af857606f2055c6070ba1022e27889bc81070eec1df89bc80ff11ec1d7407d889a0e5a029c5630e590116095811c8023004418e896c8087113439f4011802225cc226801112e61b6c4ba8555015d00460cb801112c2010c074819300fe25bc018810d19921b7468186bf008a10f2008c00f008a25b41bc8013015625a4077807d12ce010c03f896f0326015c05e89630cce014c4c089710a0e01b44af8083080a0fec4bc801112b2022c21b80d080230044095811d1a420d842a240bd80ae01f44b3804300fe25bc022896d06f2023c0a4895f01b625c2055c04512da0de405580110a92034c07680bd12c60d2c09581470239034e022896d06f202ac2a48057033e01fc4b7807d12ce00cc02180d30d7e187407e897109a2257c047805312c503f6008819f1d4a01a44ad801b12ca00ec13d825c81a701144b683790156152402b8011033e010c0ca81930cd2339406989710292258c09f873905ea1bd44c040d3808a25b41bc854900ae067c03e89670086))))) (q (q (q (ReplayFast.packedGroup 6 0xe9e283837d09d6150428d83a7003606a452e81f508c228ea1d3c50706fa15042b0850706fa0e9c29a85f38a5a10fe2778c08874f03b443a83a704031b9436180ed087e23ac0858405076610dc39f8c0682970a6c1de40ab8296080405545f1894e23321d3c0330c2a192443a86c3187a192c2028e5d042a0e9c14680b108b205d40928ae48bd311844a245e788c203c22f2c4eb13a9178e012802b1335178602f8e00801f046c00745a789de293a207c4f109de2a9a007c5cf001e006c00b85b504662612007c5cf10ce176c03485a701da003c27883cf081e05062778140879f26f460385b9152105064e48a970b7230ea007c5a70b9e219c283837d001e00ac0a08233053f2a5c2768a90801f08341fd83bf0466361c1be85070282219c2ed80ed0c3a339430a864913d61a1c03482710bb603b40dc800f07c6302c54881c5053e02c4146841b15ad003e22c83cf152e310461d8cdb05460a340078ae2829f00940a745df8d0e07ea2edc05b00be27c22eac0251339174e1fa86551ac5173e2758c128b9713c42e545cd89d62aaa2e5c4eb18c9171e2758ab08b6f13ac64845ad9d0a2ffa2d3c50706fa16b40a0851f0b6e169a2e2c29b075d16de433837d0a0e27fc1388141046a2fcc2db84ef156516de075805f0b6e1a1c72a8c2e8b6f00ac2db45bd89de317a2dcc1d7033639da2dbc6230336007c00d898b0466292a204ce0f081116d600f801b145916ce07580e515a916b6283837d0282147c2d6806909de328a2d6c37d0a0e05042d3c4ef1929169602e801b0e29168e3d184b50ca10c3e328830f02c1167602e8a048b37017450044b98aa212e22cac061080200b42c844b98b5212e22c8c457113a0bf41d983e119790c3e22c830e872b359c1628a21124a10220bdc71b0729008e011830a81b7036c0bd458f891e1c522c2c219117515ee01087148913122438a424183d234341df820d048213fa1b1c3631c2a13dc436457984ee0972156c45909160ab2258c6bb10ca1c52239c473096102f62b082b9017a21822bbc49d11990bde0f482f684c715d422382628aeb15542634573853a00a44414571806220e2022c55b0089132665a8cb90bee140c0198ce11ae60a3410784c90cf215122b7c55b089a072462e856d896e28321efc3c11111051e11983bb028d011623783de801f003c022440f801e103a203c00f080d15a600788be86a3003c1a84567801e21220a4c00f02910e1e00783868a9b003c42b4549801e3a922a0c00f199514fe00786288a37003c28d451f801e147a138c00f04e114d600786808a67003c65d452d801e32b2291c00f1201148600788fe8a33003c42e408f801e023a28bc00f0e01096e007825a8a27003c37c4013801e004a272c00f09c9144634f891c8a1f0f8416e43d7922e11c41eb44fb8a8e13ea286c3bb113913ce2798b0a8a03352444b8ce284530ffc11444fd8782010a279c4e7161105c6277817089c713ac5a541a7834e220a0b2c20f02ca0ecc04e423b88e208ea262c0650a91078601583c681bb131406e81e1110d130e2d48551026a11e46db44b98b32166c6cc8d6708f10aa635a82a8894b0f0447a84fe84db005431240dd8986037413684c506db0a2422b8e2a8607118c14c864e85d3115c17e84c10e75051e00783790aa216a431481470a020db417182e90b3214b46a083030c0909b658284c301ba12e4094c45705fa12fc74140dd81ba130c13684a516262d242718b31025209441198b3e89c709b409e80dc84db09b458244d3810e067a136c0dd098622bc22b84b881bb2d2413680dc84a30944269426d898a2c4c4d3802504da2cc42618b13094a138c0e981fb0d0e1b0426988e7167d138e2618b13094a06d413388f70d2a32e42698b3f077615d41cb44d386be0c9644888ea84db038426141f5880a085419241d1916a22440e840dd934e2c1458981d7004a12945a484c301ba2cc40fd86850d3223dc1368b47113a0ecc49d83bb167d03762618b0501c212e2026c0dd03ea0132191c29b1106188c133868709a606d205bc1f3041a0c8c470888f016e229a26fc03308c2042c67886dd076632d444484d383a607ea263c00f0be112c662e84b10559128e13d84a2894b1294262cb4709ce2d1225ec1d311f512965a18555094a12f2261c4a5166912f63968b348477155411d859c897313bc5a341938ac6064a252c4e91689128e4608d0b1ad908fe2ad823e89430b145144497893a1942246c3e107661d72130c4590e1102f605e8260891321e408044878e4a0dda217c471085d12162758c328907118421b88b488f713c4625447789e22bc2220c4e90881114e14c845288eb19f40c1446b9cc62f4222ac4f115ad114e0198cff19c1111627589da88832fd47248b24887f00b46d7440988ea04921ecc2f904a9081e03784a9126a0f6426e820687f3158c4724291801e0a421ebc4b307ad0fce25984b9085d0fae2f78318866f0cdc10543d7889a10ba1eac3f3122d090e121885486b701b424d8a1f07b1081e205820685e3113445642ed888a0fe2124c3bb07c9091e6d480fe83030eec4684141801e0f52071c0e303c62ecc1ba88b681bf1c7c6b040b381de2112027c55b0e59011642b812b008a222402780b30492037a099c4630b7d01a61788505081205040998069075a3644176803906b6) (q (ReplayFast.packedGroup 6 0x177c07b85030266228c4e841338a0608cc4518c5081ef003c04880470bbe005c07b89d101c2279207bc12f01ee04cc1198c928267005c09982150806067c20686490d92143c0d7419f84662bea07bc37901ed04ce643823313b9021e57f84e715f9011e048838f010e12440998001080233cc2c3800f008e0de400b812f033e109c0d18439883e272a0cfc19f138d109e2b38ae483eb140c29a88a30ab22bb20d1c379001e03da0cfc4910266003c5708379025e03de009843900e1021e0078091071e011c0d1808706f2024400780f7083e309207bc0171382001423081a50bea109a043c0170036000c1bc8c21138228c4202829315b6004c07b83b3033e021c16e41a38346003c048838f03ea011a241c01308730b741e084d283ef140c45141f58a06003c4518bf08347003c048838f008e0e6c0dc8417044a07dc0d1403b86f21a0c01d80128347005c5f88c21184a270421c81f503a6068c252848288731164231843915b507de00b800f08c207dc28889e083ef003c00d81f7146114460d481f483ef003c5f88c2103ee013456d4047802e007c00280010a2210042488da719ee116409789bd15ae04ac023811e8a23007c600419185ba064445741a58dca1a7436e8cb5000207ec0d288f6871f1444310862901220e3c3178397919e06441cb462f802e007c31689bc871f140c00b801f000a2ffc29a85690ab20e3c21b88af137d0e3e248842919ba0e3a288c5110121188631080908c5b0efc43b46298122188444686288c57020c43b46298ac2140c29a8627803e2ffa310c5110b0e005c00f8597982a301c11989c68b0f1d7c3648cb50352249a288c00f002e007c2758c8913be08cc63544d195ba1b9c13f85fa81230244192441b8a0614d2139c215080232e465a869f09a2161c66d4091812209cc00780ed0836018c43a86d10dca144473a83ff09de13ac3798ab7156a11646cb45118836018c01984910bce13ac55c4273801e09cc04844df81da12446a843e9880a0854288427381da370c3688343080239d2048c091064901362b0812b0cca0134139439989ce2a5a048c091001e106c2e685db07d20e62048c02b001e137c310839909d603b402f802b0c4a1b443af837b01da187467280911866165c2968c348c43239c306c00f09c5180e27584ef1939137e01584df181e17ce1c1843705fa0f841c944df89be03b402f802b0c4a1b446098cc517fd138e2788c0089bf13c4631441b89d62ab21f4c233029d0ee62778aae87330e0c21b8396871f2fbc60b8d8b18310246048830989de31e20e4c3e9072502461bd852d180d003e28f800f01222dc2007c091001e0e3c6a68324801f003c278809109c6072458e430789e20f3a11acb1f00d22c9a100c3b90d6619ea087ca8514fd0246087809102922c02087c1df012213c4184806f163901b60368012812315242f983070122003c53d40918be6141c306809081ef101410a87170cb20a3420d4091840217cc11a860301d6003c5058b79002a26a407b8ac3021e224404840f78536118409584df073210dc07b42018be6141c2e98603046a17cc00784090a0e18340078b7901d60802308ca7f003a27ba2f9c00f009108d62f982348c1f141c2e945f3801e0ebe4738b6c846b08d41d7800f16d50ebe00785f30c060214007860f01d604bc1d7460f96da01a45ba440980b6017c4f743af94f62db45058ac3075e0a3414d8b790ab21022306c5590a69182e50580151351181e00a8a1a8c0b107c5bc420190ea0802301c603001e2da4283800f0ac214d45b54603801e39822f9c01d141517c65ca84e7172517a62758c728bbf007c601442389d6311a123c0ed086e108c12343ed803e0fb2184c37d00250ade2b082b706120992007c11b001d176e2788a90824305d409044a789de296a0a5c4ef1471003e00780d389d628d2007c14b001e034c192400f8296003c00d805b006603b4283806d10ea17a41be85410869066e36086e303350e9e2758c7a8393129c2af81c8864b13ac61442018dca1b0c076819b864a042a0a5c4f1001e00cc283837d074e052c2ed8a91151e27c4075801b0a82188c54c86870d360a6c0fd889303ae2a5c419899882970e9c2ed84f1001e08042f8819b029628ac4c28a3301d616e41488a36829717c4283837d0a82006c2f9855f17e6270c61780eb03ae052a0cdc00f074e13c410085f10a0e0df42a085db006603b43018a2b130a28ec0eb819b0bbd180e076800f074e13c410085f10a0e0df42a0803300361cac343869b0a6a154c18f860303ae13ac0fd8c368c07272c6c589c88be3141c1be85410bb622bc21b85f10be6157c2a985fb89de30b22f9c5070a6917c607685f1145628ec04884df13f117c600d88750dca042c21ac4eb186d08062ed837d17da16d407582010be6300c0198c07080a10d435d42019c1a0df42f9850706fa08042a08c0a8157158428384a711ba02aa1e7c4eb180900ee15e803a874f0e9c2b084f10a0e14d41e74483880a08544a443cf8ac217c460143a78ac2176c278800f0a0e0e9c241833901da00cc00b861503ae158428385fb0a6a13241e745fb81da005c2dc887506fa146c1008c3c890714d44de43a78bb613c400783a70906006c27589f48907141c1be85410066176c1d380ed090517d621b88ae89072a4454c8483115d) (ReplayFast.packedGroup 6 0x8b20c9c4f117da302c6038ad7137a0a746b080e711521c7a05cc5630e5a064c05c87350327079c0c9823f07f2158c13181a5038d079e1e285630a12131a0f0c4b50561071e0e383a9113214bc11c41c7875a071c27b82390a6207320e3c1c70a8507564528a80839f0fcc48b41c588e20c720d2c5af05ce079c0e7417f8a1215d20b5c49f0ca105960f28a29044e34320a5c06301da120a0a3c3a1086e36d20a0c0250be504ce0748de6823f2ffc70e89bc82170ffc2c840fd8076300206dc4ef15c5022e70e83bf0115013607781d080230c1c008804d01a701ac203409b89d63272026c09b009a0044069855f0e5a004404d804d01a60dfc29985b481a7005c00d85df13860de4457853308ae129a04dc09b11960134192409b89e2036c069842d01fa03ac04d842281fb00cc0078c0100c6109c27580fc8137026c21f40fd852231da02dc05b1461034e2e580db092e157c472846f11ae034c216860d00c613c44de81d7004a03f4072829281fb188c3438ad706d2302a06dc04d10e1034e026801109e2172c70e83bf1b0e300c045c55f08de232424e86510976022c06d88988117174470b85d8809b10b40088099009a006c00b808b01a60de40c888e90025034e026801f079d022e026801b003e003c0698010809b0134216808b0b7a03f4248806306f203b4085803310ea179c36884eb09a230cc20f84ef194d042e0858d6508b2227c2e740fd81160de4296842d0b7a018c07680fd10ea1b4427584d1186503f6045842d0b7a03f4085c02503220e5c4df40fd80c603b431286d10922018c1e583e1119e173a045c04d085a18340318491011600cc6b285e709d6116407e84f10612365c63d40fd81da018c43a86d109a2036627584f118ed022e306842d00c603b42e5862d1bfa1894012808a815b154c263409388c2118c57b404d801e10b400880ad003e006c0268bed0a2628aa026c0170036007c00180010212034c248804d0c56042c04983790a3603642318cc10a6628da06cc53313f1024e00b801f0b6a2b5c4de84630126027660484e71809024e06c80930b760a341a9809d0495013600d804d01c2144c0a5404d802e007c2da804d1379034e6008513146102b6007842d002203f406980ad01a6124403180ed09e2047c085803310ea179c36884d11bce2b5c0fa8ae0823f239c56b802f192d042e5ff80e1065102761078165013a198410185ea81fb003c216801101a603f4056c4f1015903f6248806301da13c407e803310ea179c30c86e50da2184c268810b0d060af417a814502ea049422c86f28217302c0fb8c3c81fb03f419488e7079d03f607083ce81a72fc42788c0101c2180a056c49100c603b45f68513145602b45f7803303922fd2056c2330bae26ec1fd80250e2900ee2748c1e8023004401d8017015a02c6275899e815b04cc4578457065900ee008803b085a02b428c801b01a502b6008803b085a02b400d801f145a148c60140ad8022005c00f85e5001e00ec2168011003e02b428880b1003628b46008c0b080203f456b84630352114a07ec16b003e00140018001037204ac39d80fd086e099c67a84590696047c146817504a61d1434a81a909920f8a058c4210736006c00f8005049e06e42c081a505361184085867f085610dc2458a2d02d60c1449b873b1ad608ac23f8c070fd214b2056c0ad0022005c00d803b085a02c447389be81630de4119825b145d02b6008803b085a189c050c5170b69012e55984e71561004619c8141060e1444007803b0022232c192401180560e041bc80ef002202841a1806108021abc1e38ceb0c2a1a1c22d845f09d619240258215186e107c619404b8056012c0e280b1015a0a5c0bf841d04010046077846103360a6c077802b0b621a1c34d871f03f6071447b8ced0b1a0754109826b0c120bfc00885ab0d59050618385bd0a22050447388cb18210506030803b01de0784343869b0b2e173c1198379037216e40a3841f028116e64e585b9187a14b403d459781de00ac1c083790b620a6c0b481fb1caa362c67681c504d607540eb821305fe00442cb85ab0a5a25f435645bd801e0d0a2c3c3b30d5d057e0ba815e81430a6405045118a220c7a23dc4ef08f508b6275822d186915de56f84e915ad144601d842d061a16ec287c4eb09de30d2050c0e908c60282269ca9d09d22a7a268c3ff1ce912961ff8714890718943688e74879b11641e641af880606ba213c3ff0961105e07580e514d5103653684e914dd026e32881610b7609fc04d43b989d22a521c7c4ef09e231b215bc55f0e5a022a149c4ef15e9069e30a8cb50536069c0fd427388060a4a0d1c4f115dd067e238811e8077011c01d40919ce62fb2023c55f0aed00ee01d85c70076024400b8047133104ce00f833e808f00ec048801f001e011a07bcaa109ce2a7a023ca9105ba22bc1f084370bba0f0444e83b88077011c04880171386003c04880470076007c6018c1d01ee100400d8a33026630ac1bc852d051d04ce1bc829309062b7207bc091008e007c6018233182100ee0238091002e270c02380910bbe00ec28183790a5a228c2de403b8122011c07b800f0bbe06e4112839b082e04cc60e8401025e30bc5f98c2b00760adc268821503121e62099c00f183a000c20082dd07c20f243648273185503de0238091002e))) (q (q (ReplayFast.packedGroup 6 0xee11283e30b020b8c1678b1c807301f401c8c01007200ea182c55f05e31c4c47c88fb089e19442e481ac85df01f40f742e7965a30fc0728e5c859300ac46a42bd80d2138a0f7c3070091029e073805f05f2029a0cfc05f05f20d22087c0cb03de2df2053c029109d02866ef8a4900362e1201cc8e7033e029c05080530142128c05085a30072043c15e801f00320b2215ec039021e044a0cfc4a30141043e17880a10946148c05085a31a5e067c2b1842d119a112425b848b01f6049c14980a10072043c2b188e508b2000c000817709b2195c36586890419063e15e818e85c731345978c4917920a8c72c42cf868a05dc48340a1808e0282053c2010071028611f82e701420f5c0538039014211c40b082e31521029e05082cf07ae02dc05342db98b611c40cf82db0695029e1678c55059e00e4050847105de0c14398830900f22fb4002800300022c746058c0d0536029a184c039014211c40b0801905e50c160b082c705ff060400a8a2c858f006400e82c685df00e44da8019176d0b3e16782e781420b5e2388d86859f02841eb803905ae044e4de801716d5028616780b70142044c01c89950032239c53642cf8142044c01c82cf14ce007c1198a6c8227239c08980b702260284096829e85c7006427689a082270b3c11980a1007200141718523085a0bbc173811314fe29f45448a8705f233b41c6869b198e0dca089c01f1552044c54e42ef84820b3a173ca79003e2a2a171c611003e0fc2167c0a1007201f41678997003e266a167c017003229fa053c49519da335c1ab869b014e331c37e42bd803200744c3418f939e005451f40a1814202dc0c7423189ce310a0d5c1ab13b200744c941ab802a0064529418f814200e4473818f03530064096809c834f069c4eb801d1321069e00a801914a106064c2801d1379028601c80a11586239c00f8ad682270a6400281a903560dc41b440a191ce00e408981a717da2dac14c8003181a02840c041a78072007c7304181885a05dc05cc2f90171044e01c811303022f245be80170482273a0c0c01f00322d6412089aa822700e40c081a7022608c414e83a7171508c600182010a4610b403c8177099e0d5a089cc0b0072044c291823082270a7401c8005000210b418a818b00f205dc485890f0d2a34741738cc9122a24442c181128463090406241a780720dec166834516b6006c511825b085a0c540c58079034d06060c08038834f05dc4874181803e000c1008b5716f62de41e8829d085a05dc70880b9892a0d5a01cc0b90072069c0c0823b0819069e01c88e7053d02e60d384a3017108464558164817300e405c8181052d02e601c81a70172084411880b9034e0af401c84d2857b12f465f429787322a52108c21104630ee413542118502318454e41c59c820af201cc0390946069a043cadf09ce2b8a01cc0870072021c10881c5046209462ad88fd15ad07162ad88fd1c81021e1088087038a060411d8250838b021c6308296810f08440438181047615da043c211010e0b3c0e242db9a621e7a0e2c0eb05b60f5c0e2832e85b7239c15e42cf810e03ac1678471063a390a167c2111c81021e05c81a704220b8401583c70d0e018404383d7059e32042738c7a859f00ac16740878d0e021c167c16911e607ea15ecaf509ce2bc2140ccbf03a606d41338726835f142c0d74211847e08420d8c1b5036206da108c2bd0172069c108828103022fb215ec0b9034e0844140829791ce312c2738c46850300ac0738061050206041918c0a850300ac07383c70d0e01843938267052e2914140429792860da2140c8e718f5084611f82111ce5084e14081b4842302e401580e7078e1a6c3438061034e13a461b82990056039c30a8cc91d2206842b9890b11620da418d89770422084c16d84ed08cd069e14b85a3034d07567298c0a834f069c14b8039878a11bc01c8364834f069c14b8b690302032a0d3c1a7052e22ac0ea88ab0bb5069e0d382b196e613a4157c8e716d5069e14b823b00c202e427582af0056069c0738ade855f30dc27488ab18150a4e15784f105250abe56584ed1589027e23d809e821f103c0874251826e2ba201cc55b08de0dec272825100710a5e47381c6850f017403089f084d7018454842639a620b3a128c5390825092e24a86fd05f21b3434c87291afd06960d28b8c817302e462a8e4f00fa2eda05bc37b016e004a05cc0b91196012427588cb12a5092646581e6847b2f442748be484731544710422b80561782113c2e3090d087e077825081470abc051420381d215c2100c5b51bad0566031859a818b03140ac40a5847a0292008c1a10021001e0318cc30e2a1b343348699000d02e603e80b882cb1404124854f06ea16ba05cc0b902ca079e7278bb682cb239c0f381650859079624a83ea834b13bc641416580c6059423880391b0e0fec0d28b6916f629ec4d480eb092a15ea0d2c47100720fec6c38449085e122c66186d109e22a445f68e131379064e26b8c0682cb064c0d2816483272da47088b7b14f61d2456141658bb6239422c823f03ca16cc03181e702ca09040c985750ca2111c24584b505de353c2be828706ee087c0e6836709ea0a342a183a307f615ec4d14193887e064c0fac4ef1885064e06d84410e9105960318165032604ea0f3c16b038f08b454641a58aaa) (ReplayFast.packedGroup 6 0x96c2a6808f00ae300c6068201152203bc247802b1ce2361a0b0c12f016e00445b5412f848204bc27484f1016e2d820a9c08b027302dc216412f84822eda096c48f091102766c38a290b260bda045c2330115025e01583bd11e6220a045c09d0116025a04ec4f10116300204bc0b716dd022e119862d016e00e404580391c99022e2f48b8680fb0e2c1c940458d3a34040224047879a092a022ce3103f500e602284710072397c03e8047025a21fa023c0450272011c045812d18c1022e023812d02a613b4594804500720274023808b025a025c1fd837b0a660b1c0758063089210bc2458715004a0bca023c04508e2227c5f6804508e2227c02340b980c602e2023c153163a02740458153007201141bd8533025e011c11f80eb02c2275c64281a7004a1254481871482c302740a98047008a025c1fd80eb00f233b434d8cc70dfa30320a9c039013f0dec047409d808a11c41fc809f025a02740238039008a08fc238884709da2fac5e58be917ce025c1fd831d09ae2c5a04ecc55008a08ec04e409f808a027c09cc56311f9027e0228471113e027c0238039008a08fc238884718aa2f4c5e68bd11792025c1fd831d09ae2c42096c23b0089047e07583d8813f00e40228471108e08fc108823b013e00e40228471012e0c7421683fb0476011c423811f0326069208fc23f1815022e16b8045847e239c022811f007201142b188cd091604e41048153085a07843d183870116083409683fb08d605ac0b0838f174505ae57b8b8b14a231bc01780e50b4905865728b79040228ec6c7801107ce1b441b98c4482a7128c022413780ba28b2097c0630b39022e02284a30116011408fc563089215b4466408b80720e1c08f81391c3a361c106845901160fec0978b6b14162dbc5618b7516f60f9c02e82a30792236c6b0412f9b0e00e410683fb011611641df8e1d09e2301c6068ad70bde0a8c1558d6103a61c6427f87070a8e149208fc039070e04e470e8d87041a0efc22c808b07f604b408f812f026e13c45af413780ba0f9c1e486c90d3e0ec42788b6716c616242f785a109f61492097c04516b613bc2d18bce825b00e41c38d1e823f28242788a22814f13a45c24045808a00e405383351c3a047c27484f118c204b45bf411f988e13ac2738b7d025a312a053c2110122011601c8045066a075401c8045066a15dc09b804502720a4401c8e1d066a0e6c05380fd03de047c2748c39164a04bc4e2411f823e2c7403c806303520d2209bc039008a0cd4171823d0072011419a82e304b2011417180391c3a0cd409c8bbb176e26d41488bc7025e2c3c0b58e86825f039c03182f9025d0116022821103a90116022813705360b8c1668ae102c217fc57385ef02a605ac0b281c482a72b9c0a98abe82c3232c2bb4045826e04e417182cd008a05ac0b280a782d600e4035837b014e18cc04e40a7807205ac035837b181213bc3198b6a808b05841088045062a039c0bf817909da30ec5948c43014e27220bcc0b7013901160228c0682c3232c0b0849705c10586008837b180a2dac2738305181104de1718bc505c604dc56741398072102c75484db06b504de14e82e3059a2f041248bc70bde04e45e185ff02c204dc069803882c32f1c5878153862a0be44a84139978209245e385ef053a05ac587831505f217fc4a84045808a2c7209bc4ed176d04be439884c8177310c4498b7a813b13b42788b76808b04bc03c8c0d17da0794600403985de128c01c403b85c2027201cc03b0072126c224842e807700ec01c80bb07aa09c40348045053d02ee47380bb0076054c53a84e914ed02ee473803b151e00ec01c806901762a942748ab4817700ec20b82e3059a02ec20682ef016e00ec2d8812f062a2a444cc8a99014f0be42d885ef1216029c18c869b027221ca05dc03b0072147c54d403b91ce00ea053c29d0bde243c6b889508077029c01d813702f200e405d847109da0584594417982a62afa09bc0a7007600e40c48b1d017712a403784dd0175029e171803b059e04bc18a818b026e156c47e8ad50ab623f4097846f014e00e40348225084203ac2c0806907362b3c5708ae70056085417c8cd7129a242414681790b3e11b42f686ef052a067c706822b0e1a13a4295852707fa076a0cfc01d023627e209bc18b1ce604dc0c5819f09da08ec620419f81d604dc01c82ef0236062c167805f05c601a40cf82070592006416d8180840f08ec743419f81d604bc17c83dd178e30fc00e85c4826f062c167812f062a00e403482e300760b3409b8225159e2b945708ae70536085417c894a83170b8c01d82cf007201a41f18251025e01e45f680eb176e302c01586a68313054c560403b807200ec24d845c814f34840c4835d0b3d00ee081815300762cac16782e30076302c5fd80e500be00a401c8069014e188c3438bc5033e37d465540a7803a0c2451d403b873600e403482cf05c6040c0a9803b059a08940538b1b062a0a74587818b0882252a0c5c2150469029e171810302a600a4167803900d2017c072818b0c461a1c0538bb50cb622c2053c29d014e0b9c5e3418b82ee00e403482cf05c6040c0a9803b003a040c16681530612062c1034309823600e2103c31507ba1a444874153807201bc10384a90982054a01dc103059a062c01d42e398aa0bba167c51f0071)) (q (ReplayFast.packedGroup 6 0x1c03b850e81272db4003802301be345c15980bd04be21b4084822680ef16141544065973208b202dcb990a1d008e011805b16e221c45b880070ad217ea011c02300b70c8402d85cf16d9016e032800700ee016c28740838a2607ba03bc06501de3a9c156842d0686124427581ef1866144c02883ff146a2714013823a808f0884023406581be001c5b984e716ee016e2b481ee808f06140c34023864a0b12003c02301160ab40118ea7085a011c00384ef09e230b40708c02800f12bc18a800700b6345c14682210a3a02640dc804d18622fcc6088a33183a0be407580b90036125412b894f0d361a5c1a78d5f0e5e085c2e184750d25001e003805b89e20192003c4f1186201346018bf3182228cc6158c1d05f203ac00d83ff092a13bc38a8007185a009c56e82e91385011e5b88023845e0ab4023823700b60e1c2a4842d009a01dc473892d180221dc0498c0b0b6a2b5c01180828127218c15c821d043208341164077855e016e0238237055a3a9c257805b085a01dc1108d1710da36c415c847f016624b45ff82b9046e024c41084c50572013405080bb0b4e006c05a40bb85660ae413f85bb06260ccc0f4861a816b04cc56b40a18142080c57740b39a2e0ae4070840700ae07d4194860302f6036a03bc23700ee02d45ff82370166300205acc6718e231fc74f8c8480ef08dc070851300ee0ca403d84ef184608a461d407780ee28f400d814a80ef13bc64c405b9d4e011c02d82a316d6345c15c840700ae2db45b7817b158501d600a85e680b72e3407082fa808f06340b080bb055a063475384af013206e418a8065008e14741108d17085a0a34026831f092603b417c82571af60d5c4a7869b069e085c37186930ec6152c24084ef0885011e156818d1d4e019418a80bb085a03b4249804d008e2fdc5f68bef17e228ac1ff813f0b4a13bc56a802717f20ba44dd404d80c6016a023c2f9092603b4257804d024a011c5ff8a2f080e006c03a8ad9020a01dc335810713d501de34d8cd304ae305c14684b880eb124c0768d67017e02d41e9884108b21ce442986df00ee3912023c58101da01d451b804709de154451c407585f2124c07680990372006c14e81330d361ccc03a82570b861704134834d054a1a9435184eb0cfa07fc0c183270bf1049660084ef0252308a026c2f9092603b40be804d182a306436a85ef075611644ab812515b10136059804d0036005c51d8293130902ce60382291815013617c829d0d3601d413380b3187a0a4c0268027138d02ce17c849301da0ffc42180b311861b34334824682fb303c6108235184902ee156818d1d4e01946068c1b165a309c5fe8a3d01da1244031801b02662b9c0a58d170e8e0a34622846101e232c40be80270dca025434e82e90175052e613813315ce30fc1ff814b1a26009c62284a11399019618a84af00ca144c0098079125a1fda0c6c2ad052a0e1c2a484af04de0d8c2168035062a2da45bd8a0b16ea2dbc4d4818d1bfa00541fb8ac2852b0ab415f842d052a2db215fc2ad16f62da45bc8b6d1602118406f8dcd1af504966b88601057e0492163c48f00450b1606f8b9085830b040c281cc85830d9c440835d03990ab603582ab880e07ba0e6c06b0186078c0e642a381be2db214fc2c10b0a0c5c1a38376853b018c66386e313d60e7c37e429581be2dec5b48d170e8e0a346be8ac28527344c1ff84f10322301a13ac3bb00fd057e23286a902be0c2a0c6c42d05f20e542ff89570bde2de2085c021021504e6247813882cb06343ad816484b30c3c149425180ba1d72125c05d048909261bf806c848b1aec1568714847f136c39640d5881203544fe423581de08d211ecba5175a1bfc50e404787fe011a11dc05d002a1c52085c059021508d624982f91d1108ce461822b886e216a026c46100990896290842c842314cc062420d84ea34f2104c02d080a1aea03ec07d0705081e1e183e481bf07bc06f8b7482f7118c074848f02f6214a0f2c6c30da20b420f0c6071365076e02e844d05fa123439f41af851a0912085c0150931037e0858b5716e600cc06f8b6f07fe076c0f08a7b042a0a0c38583e90a521b240d741e181a62c020edc06309ce16445bb41d583fa192435e86c905a1042e5b98193021601444d4410b81be2dbc1bc810b00c60174216825b1415042e013810a828f118c0a340f381e61d8a0e2c0eb01de2c1c0dfc06f080d06a623081d0834f10dc3b140df834e037c0d2845719d2282c4558b7101de01444d48129004e00545bc846103a201647538a7a834f069c5b4419b858a12e206fc1a716d22d5c5ba800f16f606940948b79053622ac5b880ef08c2066c06f41a781c206920cfc19f175506960c98b72833f139c5d7419389ce2dda0c5c033080a0854370418988ae33a20bfc40500be247a0bcc44d0a6d05ae1fa891682c3239c1834153841e06fa09cc06100421222097ce131bf902de02e8984811700e45b88039064900d611980b7021e02dc119803516de13c46008035846602dc045816102a600d41bd825b01de13c45bd8a0b1b0e123c02e83e708b21eb2045c0b7007239340b04035816e04bc0b0808b027200d4008809f14f500d6015816b01de0dec12d8011006a01841008a0b059618941f383fb1bc105ae05b803900222dc20b0c0b702c2054c097803906f6) (ReplayFast.packedGroup 6 0x7c07786190d960f142c7823c81e7007c07980ef16e103ce01080db00c200b400f86190d9603cc50980d7174d03ce010802d01b6018430a8cb9003e10ec1bc860501bd039e26f842c81b7007c5b7801f0996007c5b88021003e071401680df0a0a06a45b98b790a76064a06cc4010e21035e20086fe818b01bc34740bb984638ac612401f83de014400f40a7805a18940f2401f803e005c05880a707da007a053c021014e100400f801700060004059c59102e5029e00f80938036005c0b984eb0126277a00fc01f063d016e1fd8389189d007e19c850f003e13ac27888ab1809007e287801f004213c402d80ef1806115c42d81491839016e010850f00b602562ca81ee80b713ac61481ef09d60084287801f00b600b460f806f06a2141461b85d30862375451a405b8a1e016c275802101170e6c60f8c33011611842318c3703362b7a045c405005a082467a8059086e33a451a405b89d6016c60f405580b228c200fc31f00aa005c05880550042022c00b801f1382044c2ca8172812706244c6408b802e006c00f8113130a13bc0c489c880ab0ce4010808b085a02cc02a84f1005a355c36880eb012a024c0348c0d0b0e234204ac37f01d60254053852d0909029e016805f061d025660080a70ad2308202ac021011602cc21684f101d6371c34d802d1aae1b4402a809500d2137c618409581d6307461382f9023e099c05d4055805a355c36883430802015404a8e75180502562b484df1855015601680eb012a01541d9889d180502ce010808b085a031427880eb005a355c36884ef00be308c60489c900d2310c2af841b016630ea062c021011610b42778c2309be30b204ec37d0189022e1ed808b09e2008404e81ef0aaa03ac1be80a7090a031628284e4814f017c1308208813b0f5421f4085934602144de408b83de0084045809d02e2115c67482fd07c2029c0778b22814f035c4348a00813b00b40758d570d86143c44e8457076633a417e83e1012a03ac04e8a331bda30a204ec0eb005a36f41be809d0a0a14fc61b8ded147502766198ded146d0256016817e8117269404a8173138622741d98565005a03ac02f861d0cd2371c34d8d570dca1b0c1c0837d1b7a022c13480a7134602740948b9913d9029e01680eb00be187468181770a7a118c32f810c812b269401680eb02fe0ecc44e8172811703ac12a80950872271a034c4010df901560318491094900c6202810a8043029c5b680a716d20154010837b04b6029c018842d11ce2dbc06c89a900322daa018c11b0043015405380db004201a404589a914f6039c077813916dd008601080ef0115008606d80a7004200c404589a914f6031450b8b9f002a04e2062c0c501cf005450540c59c7a2dba018c06f055500860538a7b0062029c06d80d51352008401c88e7018a189430e86e516e22c0433486991c221a3404e8ac281b7029c0188b7a80ab015401a40d9811637f453d8e131351028633486990141032e64588ab18c502fe37f8645033102ee02f86190c26124c05a82470201029e05385ce816b017c07940a199ca027607782f909261ce4050825680cb00840324055807202746c381e914520efc646811900aa13fc08d88a6814f239c0f740a1835e0512032c05900c901de02885ca80cb033c3b5403180622fbc01888e7021d012600f801713a500c60f78031075d011e4d78015142900c601888e70b9d00c601885cb06f6022c0238a4704b6046c21684f1152226f4089812f180100c6018801b009213c46018a91137a03bc02c802109de18646048c050c8206645cc8c008093172c023c065006900c62af872d017d002e005803101960122018c007009e011a013c4eb0e5a11da005c00b0442343403b81ee8017001c00580eb0449002e0058049014200c40138051000e0dfc299804709e2138c06c83ff040204dc12240a1800e002c02384730092014422a40278492001a005c049008e001c01380090016039c0508473009e09640cb40a1800e011c2ad802701ce01243968ea708e6068a013c04900ee036403b8047014201241ff800706fe08442398533004e00c412284f1026d009e4d189f9004e092a050c049008e001c75384e309de308c225829e8093037c1108d0d009201de023856f000d011e0038039016a2fbc05a804716d213c40534047800e011c14880b51376001c02380a117ee032c01380b500ee001c28981db145502e601c85ce816b02d405c8007017602fe01c85ca8177011c46580068173001c01c8b6c816b001c0238291016a01440f740b5816a121406f40b580ee001c02382ad085a037c03180eb056e02ce1ff8017004e12c2023c0b3008e001c06588ab1d4502ce0238b68814f01445f64047808e001c0f780839156143a023c077000e00e404180a71a2e0a34023842d01d6384412b86970e5e2dec5b98b77092a3682023c0070072020c05382211a1a0dfc02385330399029e06f85f0810701dc04183c5000e10b4708837f0aaa13942848d17051a03ac12b86970e5e1a6c6638b7b16e612541b985150b81020e03b83c5000e0dfc2aa84e50a12088468680830581026e0c2815680ef01dc75384ef09a901de03b8ea701362e82050c29101bd024e4558c0080ef01dc75380071156138a03bcea7173a029c4558007800e07ba011c0150391001e47380230126)))) (q (q (ReplayFast.packedGroup 6 0x1a601985d48013239c024823100120de41cc808f0a66187c2738123182e28e44e4803300d10026118804911ce0de416f827b1a6a06dc0e983990026023c2998057048606c40f1825d0cea03e41468437022a139c0048c230112230c36e83fb196a054c0644009801203b40e18b5316820774343846102cd007e00f800300db0de4036401f803e064c5bd8457025222bc5b8889d0766000c1bc807317462e3c47584610d7e339439c808f01b901ce17283e100060de45b68033011e14cc21686d3072611840f04065823607ac13d81b70362090c10580f904ba0dac095826280bf0264001807b00c60a2c015806300e60264473861f00ce01942738c41182e2724230818b1876030451c801500be0524594407380c60a2c1e288e700c6139c6208073182d01ee04c807b000500c66508c8b13c6295c10a803080f7018c032807b11ce01fc145809900ce03bc04584e71846305c4e48c3b080a0fa410a86dd021628e428c8ce9034e2ca2045c0ef0132019c01584e71846305c4e480c11472016400a809705020744006808680ff0b7c381407b80ca018c16f88e700ee139c5fc8c2d00430184077802080ef139c60b4069802a0cf2033c2dd1a72023407a40658462018e22b889d11f60b9414484f9097e15fa028c4e718ad01260f983de808300e4065403f82e60b4a01ec01500c900d603d819e801700a42b5400180160002016c3c5006900a60f88212800f001c000400394f6000c1588b6c804f336c2fe875e803f14340d2401b81da02d2001c00316e2069404a81ef00362dbc06f8379034a141441d8b68803706940948b6f01de069401680df0182132c5bc81a91066182a006c459051a00b400680cd0c3207f40678005073a010401f81bb024e04840544005851a016400a800d019a033c085824d037605d4750803c800707bc4558003007217c2001c00307aa07ba001c0db03dd000600281ef000608dc000400380ce07ba000c001000629ea00bc06302f5000e0008b71000600045bc400391ce005c0008005004e07dc014801b000603a40798b6e8007000c00f4029804e0de4062402791ce0de400b8001000a146c0148027085a09bc00f80ed057226dc10d88c7080e0ddc038827702de03fc21b80490851009e00b800500a2239c00082b5018203545b684f3005a03b40134029802e0de4002851b11ce00041d280e9005210b4137842b00931b7c365806916d900a60748029002e01444738001018203545b680278c1606a200fcac7159a10cc564401b80022db200bc1ef0002037c1d740018092176c00280170002158c04e807703de0d0c16c850e802f00140008017032a158c0134017800a000408e843500ee000400280170072040c23485bf0916133200bc4f109d6005c0248c6a802f01dc23480050002005c00d84a902f2301200dcc0508d205ac00d8c3308321af435f84ef0e5e1c746b0828d1ade0bd4382848b11ba30d200dcca5003e2d44530801b1219005e2558cd90156015c00b8b1d180e0394104407789e2000400284eb0072158c3968c6480cf014c0024049800a014c000c4f10001007e3618418802f046c1004003857226dc4638076800307bc00f804900a2005c058801700060004049840101650126192801f0736001402480670aba0aec29a80a30436185c13282eb029a0ddc0e583590b3213e444d40678672007c024806706f200140fb850f0aae1394153807f15ce2b942198ada80ff03a42318ceb068501de45e80e706ed019e00282b50a1d012600f804900cd01ce61184331885019e002833909d6143c60f8331026a01841028ade8093012400280e10659012600f8005009203b400280e1037e05c2024c9ff078a13ac045850e803f007c033807300ee0122039c01700a21112033c8e7003e0904089401f803e173400f88e7067d007e03985b700e6007c0578004803f01cc033801f00fe172a02fc05f092603c203fc00500fe04d4194407f80a20de400280bd0a0a01fa05ecc1b1832303c56c89bf00c20b1a039c07311ce21c2039c067003e001447380bf057a02f403940e7860215e205fc8e7027502f6030802901d204b2057c4c30651019e03385ce80ff20ec1944067800a007c03388e710e201cc01480e90276138c030812c80cf019c0f7407388aa04d40e34067800a0eec11b816500fd007e0028561003e019c20d8bfe80cf2234002401f803e0f3c00280bd00a201cc6088ad9137e303c6098c15005203a413c8061080610b405f80af061a06f45178c19051a019c0af4073800a02f411b8274803f27fc002c01f16d2007c0028a7a80d32dec0348b6e800b007c730801f16d601440024021880208ca002c073000a008400f80db884a2dba053c0eb09e501ce1ea8005803e2dc407380a7000a000c06d807306f2008400f810104b610b41378e11020a100473a86cd0cd21a640a1825704aa0b545bd813105410416080810481e7100401680f2820b007c5b74101820a036a073c0e7003e2dc2073c021005a036c053800502360de412d842d003e037c2b3856909c21004248819d033d029e06d837901ce04140808021003e029c5cd40e781b604141bc8021003e096c0738b6e820b008400f80c101bd0406075825b0859029e03080a681b7007c30580da81e711841158cf481b7007c06d80f316e200842008061005a) (q (ReplayFast.packedGroup 6 0x93c0168387029e00d200cc387049e00b41e282e109d223ec4e28a950036074c00c8061197e2b7a019c00d004e00840198029049e00b4077803789d2007c01289c4806b03bc00fc4e9138a007c61b4033804e00ae17088f911f60a240ec8d40804f00340138387005500c600189bd05fe302c01283228057000c010800d06f6009c047824f005a26f40128030804f003401080ef004e00ac127802d06f6000c019800303720f8c2f189bd1522301c56b803704e60a642458b1d1172335a015c00304d6093c01680ef0056093c016837b083e000c0dc83e304d60bfc1da8ad680630bfc5168c0503922c72013c00d004200c439883c50036000c1bd8027006714b401d402780062a446038c0b163a0a6c01340318006093c0068021005a09ac1e280ef0036000c015c01714590086010800c8053015c2a640218006008428380ad0075008e51680591521008600180fc803f0064191401b86f6288420f8412802f0bfc6058a910536025a00ac02504d900460778428801b0014001800d0b5a23ec0e982890aa6000c0198223001e302c14d835f08c2011421b87210b15003647d81ed03e60a242a980290b52003466f843d0bee0ddc2cc82c308f1003e729835f070a24ea006c5a9040d002e0148355001602940b181b2801300640c040058076000e00488cb000a000c0048011075d0016001800900a2239c00f40038012004400280df0a06228c0028003001200445b440058012055400180510e1d000e0018513001200441bc800500a214b406f400586f2000c0478009000a10b4007801116ee2dc4006819109a900362738046800b013c0048379000a141c2a0400580120de420f804d000600cc0158017051e03bc0028b27146e00544e3400587fe051c002801b15bd001606884e71472008c5944003806a1464004801100060144002800d00120044001815500a203da006c03502920024008800302aa01440028035001a00845f98a2b17f610ec35e86cb01ae2fd2010c0090022000c02881550dd900360048011000605541cd8379083e016c006837900120044001841f02aa290432d80510066019c37681d514561da44dd400d882a0e22002c009006a00840a480050022000c025821f0081001601080090022000c0338029006600141478267043e06c430d8a3b001a272a002c03f03ca1a74680836110b610dc2008033051e021c10f80ef19ea094c51d89cb08b20012010c29706f200240088003083e09c42ac8067051e03bc019839b0042100442d8283086e1a1c3858cf51b6a116404383ef146e00344e34021804200c201ac04900120044001803502aa00cc3078043151e2fc45f98b1b01b22fea021c009006a183c0248011000605541bc841f06da2a3c004815500862fca024c0090022000c02480518aa6115c44e88fb05121aaa024c0090022000c024804f851e087c62084e7186d012614b828f06f2002420f82710087010c61d84e71865010e1f484050d92010c2738b291cea308a021cb251cea307a020cabd09ce2ae200ac491002900fe60e821f184900d60ef8071080d004e1b582850015002600482ed002500ae611802189ce307a009c02b0012008448b844d0946004c45580d30072130407f826707aa0f8401a8b1f0082306a01ac381007d00ae0048021122e113439f804f0026012445580e301a60fcc01c847d098203ec08b80ff050a0f5422c804d07660f84019802b114232f436183fb1a02032410783910ec900ae0048021089a1cfc48b88ab07aa0ecc25180dd07e6130422c80ff1142099c35f86990dda047c6134013801200e44558013003f01dc609401380121134010873f122e00d41ea803900260ecc251804f115608fc0e784b30086116426088a101fe03ec3618285022e3404203805700e2056c188835906aa0dbc00f83370366074c028885b074200ac2738ab480a31bb40fd8c24808301040288c5280830dcc37d811e807f00e464484e7008100d603380218042014c00440218042144c00480210a9222ac02f8049089a0de417e804f0982023c07f804d04ce00fc01a802516d2182c053816880bf020c004404989fa0022010c009115611341ea80208087113445782fd09822832015c44d05fa0f8402183b3115610944fb82511575008600180390c06000c195885b0651007e2088544802700ac0344009803e06840048012803f007c024850f10660082024c0e10a1d0086473801f09d6143c5fa8c29138a304c44e812903ae0ecc49d8c36802b005411d85f307fe2c9a009c1df002500360778059002a025c00681d08027239c0098c13187230a460f803300362b7c0bd80d30959006e61483790092023c29989c5164a017c51a40138026239c6098c3917ea30a460f80211529004e0398549037201cc032806d09b609ec1bc85d3036219d421b801300de30e46148a9508a227145928a35002a006a039c8e705be0de409e8073182630e46148c1f186e2714019848f0026023c2998057164a01d451a407385be239c6098c391852307c54a8433186d0136026815901b901b613d888a80ab0a1c02a8a9280bf00542f94047973a011c0a089ae803f2dcc004c05f0012007a032c2df04f601940da400980c6002403680630731005e0f983c102b90026145800911ce08c41cc80d30c3e139c5718b29002e305a004c0090515) (ReplayFast.packedGroup 4 0x1a1437286990022095c21b893700f10026004800b8006088a004c00505120d0400c88f903f20034001801d091e00245f68a2b031e26ec1f3805d0fc2009436386d1072618f43128b1b010203a4547800b15a9002600c800505120d0400e848f11f6074c0068021001201740ac802900aa02dc51783b70606002c4fc400980060a241a0848f004200240778027002a2614012862506461b940098a3a802b1f843688625002a21d40a7809f137d009e0048027130a2804012807c804f03bc24787e10d9a1b4400a89a501420212010c0ef05120d040018a2d137a04dc00a80310dca004e0098e2a803b23ec0e988f903f200340018c0d147a2ff40d589cd07ce01740778025002a21a465f86230da22a6c5738687079236540e083fb06762cb200ccc1d17e203bc0018c01146200740068c27000a23ec0e982890682270400c8021181e00a411c8036804330745f880ef00063004518800d076e0c0c01e8adb00162a4a00cc341138200940778a310aca013406e80150646124c37280bb002710dc008400b80320614035801300160c44061836f06a6031a00cc06b02da026a006c00d000600ec2af837f05e100360aa8019001a39ca00cc00d02aa000c5f6400d801a392c0068003180500360068021004e00cc1c38019003701841dc40198032))) (q (q (ReplayFast.packedGroup 3 0x7ba002c009000a002e22788f911f619442aa84b503590026004827d0009002600180091806392c004c00511f6074c1448009001a000c0058bed01de003c0a88ad7005e0a640e186850d32095c0a48078801f000c0058bed000a03bc47d81d30012000c2a4811b152226f401281b9145a008c17f80170e560d4434383e30381002e0028e730012044471f8009023613a42a48a95051205442a4814f01de13a40158a3500b2007a004c00504fa002c0018091000a00241448239068223ec0e9800301fa004400785ad070e053c00d8034802303bc006828904720d0447d81d30006303460589bd091e0a6c01281c3008a) (ReplayFast.packedGroup 2 0x600580010031002e000800b1786139c5df80018002065408e8563002e2392000c01118aa0002008c039002202e400a40118022000c0068010803300645ab401183ce22ac008401989de2f0c4558734802f00e423e401598aa2db2009c4e700c62f0a008c6f11785003e0038b56801b00140f740098006)) (q (ReplayFast.packedGroup 1 0x40018bbf0012004c00740078002315400340098002068400380090f3900060058001000a00342748b6b1156064a006c001000a2dcc005c083001a) (ReplayFast.packedGroup 0 0xc00280071c9e0002001c22f000300240038001176e00145b54001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24805 : (runProg 6 (evenMask 217) (s24805,get4 s24805 0) p24805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h74 h85 h110 h111 h115 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s24805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4554,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1133,(R (R Z6934 u21 21) u85 85),Z1133,Z1133⟩,⟨Z1990,(R (R Z7644 u21 21) u85 85),Z1990,Z1990⟩,(R Z3259 u128 128)⟩,⟨⟨Z270,Z4945,Z270,Z270⟩,⟨(R u74 Z1347 74),(R Z7090 u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2243 48),Z7766,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3500⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5202,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1498,(R (R Z7399 u21 21) u85 85),Z1498,Z1498⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3764⟩,⟨⟨Z748,(R (R Z6489 u21 21) u85 85),Z748,Z748⟩,⟨Z1712,Z7519,Z1712,Z1712⟩,Z2999,Z4142⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4676,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,Z6960,Z1193,Z1193⟩,⟨Z2083,(R (R Z7663 u21 21) u85 85),Z2083,Z2083⟩,Z3325⟩,⟨⟨Z314,Z4974,Z314,Z314⟩,⟨Z1379,Z7125,Z1379,Z1379⟩,⟨(R u110 Z2329 110),Z7812,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3566⟩,⟨⟨(R Z561 u73 73),Z5332,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),(R (R Z7426 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2796,Z3857⟩,⟨⟨Z883,Z6745,Z883,Z883⟩,⟨(R (R Z1786 u33 33) u51 51),Z7543,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3052,Z4210⟩⟩,⟨⟨⟨Z164,Z4854,Z164,Z164⟩,⟨(R u96 Z1236 96),Z6984,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2161 u10 10) u46 46),(R (R Z7685 u21 21) u85 85),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3375⟩,⟨⟨Z346,Z5002,Z346,Z346⟩,⟨Z1404,Z7297,Z1404,Z1404⟩,(R u112 (R u110 Z2389 110) 112),Z3649⟩,⟨⟨Z640,Z5390,Z640,Z640⟩,⟨(R u96 Z1561 96),Z7458,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2836 u115 115),Z3878⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z6821 u21 21) u85 85),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u116 Z1860 116),(R (R Z7574 u21 21) u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3130 u53 53) u57 57),Z4342⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4927,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1304 u73 73),(R Z7030 u118 118),(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨Z2203,(R Z7724 u118 118),Z2203,Z2203⟩,Z3434⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5055,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1440 96),(R (R Z7339 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2518 113),Z3703⟩,⟨⟨Z671,(R (R Z6245 u21 21) u85 85),Z671,Z671⟩,⟨(R u96 Z1606 96),(R Z7496 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2937 113),Z4056⟩,⟨⟨(R u116 Z1019 116),Z6859,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1924,Z7611,Z1924,Z1924⟩,(R Z3181 u46 46),Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4594,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1144 u85 85) u118 118),Z6946,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2015,(R (R Z7649 u21 21) u85 85),Z2015,Z2015⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z281,Z4949,Z281,Z281⟩,⟨(R u74 Z1353 74),Z7094,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2255 48),(R Z7771 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3506⟩,⟨⟨Z531,Z5224,Z531,Z531⟩,⟨Z1505,(R Z7406 u118 118),Z1505,Z1505⟩,(R (R Z2731 u85 85) u118 118),Z3823⟩,⟨⟨(R Z771 u80 80),Z6721,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u50 Z1728 50),(R Z7526 u118 118),(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R (R Z3020 u51 51) u57 57),Z4162⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4702,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1200 u85 85),Z6970,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z7668 u21 21) u85 85) u118 118),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3331⟩,⟨⟨Z321,Z4981,Z321,Z321⟩,⟨Z1389,Z7135,Z1389,Z1389⟩,⟨Z2339,(R Z7847 u118 118),Z2339,Z2339⟩,Z3595⟩,⟨⟨(R Z591 u10 10),Z5342,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1533 32),(R (R Z7431 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2810 u51 51) u53 53),Z3866⟩,⟨⟨(R u50 Z899 50),(R (R Z6794 u21 21) u85 85),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1796,Z7551,Z1796,Z1796⟩,(R u116 Z3080 116),Z4246⟩⟩,⟨⟨⟨Z185,Z4910,Z185,Z185⟩,⟨(R u96 Z1244 96),Z6993,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u110 (R u74 Z2169 74) 110),Z7693,(R u110 (R u74 Z2169 74) 110),(R u110 (R u74 Z2169 74) 110)⟩,Z3384⟩,⟨⟨(R Z351 u67 67),Z5016,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1408,Z7312,Z1408,Z1408⟩,(R u48 Z2403 48),Z3663⟩,⟨⟨Z647,Z5423,Z647,Z647⟩,⟨(R u32 Z1575 32),Z7466,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2865 u52 52),Z3974⟩,⟨⟨(R Z983 u67 67),(R (R Z6826 u21 21) u85 85),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1894 u33 33) u53 53),Z7578,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3139,Z4358⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4931,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R (R Z7056 u21 21) u85 85),Z1309,Z1309⟩,⟨Z2209,Z7741,Z2209,Z2209⟩,Z3446⟩,⟨⟨(R u1 Z421 1),Z5072,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1450 96),Z7343,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u50 (R u49 Z2528 49) 50),Z3710⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R (R Z6449 u21 21) u85 85),(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,⟨(R u32 Z1642 32),(R (R Z7501 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2959,Z4068⟩,⟨⟨(R u116 Z1025 116),(R Z6875 u118 118),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1934,Z7630,Z1934,Z1934⟩,Z3191,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4610,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,Z6951,Z1154,Z1154⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7653 u21 21) u85 85),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3317⟩,⟨⟨(R Z294 u66 66),Z4958,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1363,(R (R Z7108 u21 21) u85 85),Z1363,Z1363⟩,⟨Z2313,(R Z7777 u118 118),Z2313,Z2313⟩,Z3533⟩,⟨⟨Z536,Z5265,Z536,Z536⟩,⟨(R Z1514 u85 85),Z7413,(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2749,Z3829⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6729,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1749,Z7532,Z1749,Z1749⟩,Z3032,Z4178⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4730,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1210 32),(R (R Z6974 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2133 u73 73),(R (R Z7672 u21 21) u85 85),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3339⟩,⟨⟨Z326,Z4992,Z326,Z326⟩,⟨Z1396,(R Z7153 u118 118),Z1396,Z1396⟩,(R u112 (R u110 Z2375 110) 112),Z3617⟩,⟨⟨Z621,Z5355,Z621,Z621⟩,⟨(R u96 Z1547 96),Z7436,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2817,Z3870⟩,⟨⟨(R Z931 u114 114),Z6803,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7565,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3105,Z4278⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4916,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1255,Z6999,Z1255,Z1255⟩,⟨(R u110 Z2179 110),Z7698,(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3397⟩,⟨⟨Z359,Z5029,Z359,Z359⟩,⟨Z1412,Z7322,Z1412,Z1412⟩,(R u48 Z2409 48),Z3670⟩,⟨⟨Z659,Z5662,Z659,Z659⟩,⟨(R u32 Z1582 32),(R Z7482 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2921 113),Z3990⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z6832,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1901,Z7595,Z1901,Z1901⟩,Z3152,Z4386⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4935,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1333 u10 10),Z7068,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2230,Z7747,Z2230,Z2230⟩,Z3454⟩,⟨⟨(R u74 Z497 74),Z5193,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1457 96),(R Z7357 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u50 (R u49 Z2532 49) 50),Z3733⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R (R Z6461 u21 21) u85 85),(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u96 Z1648 96),(R (R Z7505 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2965,Z4086⟩,⟨⟨(R u116 Z1030 116),(R (R Z6889 u21 21) u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1950 u46 46),(R (R Z7635 u21 21) u85 85),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3234,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,Z6956,Z1180,Z1180⟩,⟨(R u48 Z2035 48),(R (R Z7658 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3321⟩,⟨⟨Z300,Z4969,Z300,Z300⟩,⟨Z1374,(R (R Z7116 u21 21) u85 85),Z1374,Z1374⟩,⟨(R Z2319 u46 46),Z7795,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3559⟩,⟨⟨Z548,Z5319,Z548,Z548⟩,⟨Z1519,Z7422,Z1519,Z1519⟩,Z2754,Z3853⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6736 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7538,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R Z3047 u115 115),Z4192⟩⟩,⟨⟨⟨Z153,Z4744,Z153,Z153⟩,⟨(R u32 Z1221 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2138,(R (R (R Z7681 u21 21) u85 85) u118 118),Z2138,Z2138⟩,Z3353⟩,⟨⟨Z334,Z4997,Z334,Z334⟩,⟨Z1400,(R Z7165 u118 118),Z1400,Z1400⟩,(R u112 (R u110 Z2385 110) 112),Z3642⟩,⟨⟨Z633,Z5364,Z633,Z633⟩,⟨(R u96 Z1557 96),(R Z7448 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2827,Z3874⟩,⟨⟨Z936,Z6816,Z936,Z936⟩,⟨(R Z1844 u52 52),(R (R Z7569 u21 21) u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3121,Z4322⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4923,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1281,(R Z7017 u118 118),Z1281,Z1281⟩,⟨Z2189,(R Z7707 u118 118),Z2189,Z2189⟩,Z3427⟩,⟨⟨Z380,Z5036,Z380,Z380⟩,⟨(R u32 Z1420 32),(R (R Z7334 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 (R Z2471 u46 46) 48),Z3677⟩,⟨⟨(R Z666 u73 73),(R (R Z5981 u21 21) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z7490,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2930 113),Z4042⟩,⟨⟨(R Z1015 u52 52),Z6847,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1919,Z7603,Z1919,Z1919⟩,Z3156,Z4434⟩⟩,⟨⟨⟨Z263,Z4940,Z263,Z263⟩,⟨Z1340,Z7082,Z1340,Z1340⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7760 u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3460⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5197,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1485,Z7361,Z1485,Z1485⟩,(R u116 Z2674 116),Z3759⟩,⟨⟨Z739,(R (R Z6477 u21 21) u85 85),Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7510 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2994 u114 114),Z4126⟩,⟨⟨Z1095,(R (R Z6920 u21 21) u85 85),Z1095,Z1095⟩,⟨(R u110 Z1968 110),(R (R Z7640 u21 21) u85 85),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3250,Z4538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4556,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1138,Z6935,Z1138,Z1138⟩,⟨Z1993,(R (R Z7645 u21 21) u85 85),Z1993,Z1993⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z275,Z4946,Z275,Z275⟩,⟨(R u74 Z1349 74),Z7091,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2247 48),Z7767,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3501⟩,⟨⟨Z512,Z5203,Z512,Z512⟩,⟨Z1499,Z7401,Z1499,Z1499⟩,(R u113 Z2718 113),Z3810⟩,⟨⟨Z749,Z6717,Z749,Z749⟩,⟨Z1723,Z7521,Z1723,Z1723⟩,Z3005,Z4146⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4686,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1195 u85 85),Z6961,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2084,(R (R Z7664 u21 21) u85 85),Z2084,Z2084⟩,Z3326⟩,⟨⟨Z315,Z4976,Z315,Z315⟩,⟨Z1380,(R Z7132 u118 118),Z1380,Z1380⟩,⟨(R u110 Z2330 110),Z7827,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3574⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5334,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1530 32),(R (R Z7427 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2797,Z3859⟩,⟨⟨Z895,(R (R Z6767 u21 21) u85 85),Z895,Z895⟩,⟨(R (R Z1788 u33 33) u51 51),Z7544,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3075,Z4212⟩⟩,⟨⟨⟨Z166,Z4904,Z166,Z166⟩,⟨(R u96 Z1238 96),(R Z6987 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2162 u10 10) u46 46),(R (R Z7686 u21 21) u85 85),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3378⟩,⟨⟨(R Z347 u67 67),Z5004,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1405,(R (R Z7308 u21 21) u85 85),Z1405,Z1405⟩,(R u112 (R u110 Z2390 110) 112),Z3651⟩,⟨⟨Z643,Z5394,Z643,Z643⟩,⟨Z1572,Z7461,Z1572,Z1572⟩,(R Z2838 u115 115),Z3879⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z6822 u21 21) u85 85),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7575 u21 21) u85 85),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R Z3131 u53 53) u57 57),Z4346⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4928,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1305 u73 73),Z7034,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨Z2204,Z7733,Z2204,Z2204⟩,Z3437⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5057,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1444 96),(R (R Z7340 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2519 113),Z3704⟩,⟨⟨(R Z692 u10 10),(R (R Z6301 u21 21) u85 85),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1607 96),Z7497,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2939 113),Z4058⟩,⟨⟨Z1021,Z6860,Z1021,Z1021⟩,⟨Z1925,Z7617,Z1925,Z1925⟩,(R Z3182 u46 46),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4598,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z6947 u21 21) u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2016,(R (R Z7650 u21 21) u85 85),Z2016,Z2016⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z283,Z4950,Z283,Z283⟩,⟨Z1355,Z7097,Z1355,Z1355⟩,⟨Z2295,Z7773,Z2295,Z2295⟩,Z3509⟩,⟨⟨Z533,Z5226,Z533,Z533⟩,⟨Z1508,Z7408,Z1508,Z1508⟩,(R u50 Z2746 50),Z3824⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6724,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u50 Z1729 50),Z7529,(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R Z3023 u51 51) u57 57),Z4166⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4706,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R (R Z6971 u21 21) u85 85),Z1201,Z1201⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7669 u21 21) u85 85),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3333⟩,⟨⟨Z322,Z4983,Z322,Z322⟩,⟨Z1390,(R Z7140 u118 118),Z1390,Z1390⟩,⟨Z2340,Z7851,Z2340,Z2340⟩,Z3613⟩,⟨⟨(R u74 Z593 74),Z5344,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1534 32),(R (R Z7432 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2813 u51 51) u53 53),Z3867⟩,⟨⟨(R u50 Z903 50),Z6795,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1812 u115 115),(R Z7559 u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3082,Z4254⟩⟩,⟨⟨⟨Z187,Z4911,Z187,Z187⟩,⟨(R u96 Z1245 96),Z6994,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2170,Z7694,Z2170,Z2170⟩,Z3385⟩,⟨⟨(R Z352 u67 67),Z5018,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1409,Z7317,Z1409,Z1409⟩,(R u48 Z2405 48),Z3665⟩,⟨⟨Z652,Z5521,Z652,Z652⟩,⟨(R u32 Z1577 32),(R Z7469 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2866 u52 52),Z3976⟩,⟨⟨(R Z984 u115 115),(R (R Z6827 u21 21) u85 85),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),Z7585,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3141,Z4362⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4932,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1312,Z7057,Z1312,Z1312⟩,⟨Z2210,(R Z7743 u118 118),Z2210,Z2210⟩,Z3447⟩,⟨⟨(R u1 Z423 1),Z5074,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1451 96),(R Z7348 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u50 (R u49 Z2529 49) 50),Z3713⟩,⟨⟨(R u74 Z702 74),(R (R Z6451 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1643 96),(R (R Z7502 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2962,Z4070⟩,⟨⟨Z1027,(R Z6877 u118 118),Z1027,Z1027⟩,⟨Z1943,Z7631,Z1943,Z1943⟩,(R (R Z3206 u118 118) u128 128),Z4494⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4614,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1165,Z6952,Z1165,Z1165⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z7655 u21 21) u85 85) u118 118),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3318⟩,⟨⟨(R Z295 u66 66),Z4960,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1368,(R (R Z7110 u21 21) u85 85),Z1368,Z1368⟩,⟨Z2314,Z7778,Z2314,Z2314⟩,Z3542⟩,⟨⟨Z538,Z5266,Z538,Z538⟩,⟨(R Z1516 u85 85),Z7415,(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2750,Z3830⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6730,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1759 u114 114),(R Z7534 u118 118),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3035,Z4182⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1212 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2134 u73 73),(R (R (R Z7678 u21 21) u85 85) u118 118),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3341⟩,⟨⟨Z328,Z4994,Z328,Z328⟩,⟨Z1397,Z7155,Z1397,Z1397⟩,(R u112 (R u110 Z2376 110) 112),Z3618⟩,⟨⟨Z622,Z5356,Z622,Z622⟩,⟨(R u96 Z1548 96),Z7441,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2821,Z3871⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z6804,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1818,Z7566,Z1818,Z1818⟩,Z3108,Z4294⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4919,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1278 u17 17) u57 57),Z7000,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u110 (R u74 Z2180 74) 110),(R Z7700 u118 118),(R u110 (R u74 Z2180 74) 110),(R u110 (R u74 Z2180 74) 110)⟩,Z3422⟩,⟨⟨Z360,Z5031,Z360,Z360⟩,⟨Z1413,(R Z7327 u118 118),Z1413,Z1413⟩,(R u48 Z2411 48),Z3671⟩,⟨⟨Z660,Z5663,Z660,Z660⟩,⟨(R u96 Z1599 96),Z7486,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2924 113),Z4006⟩,⟨⟨Z989,Z6839,Z989,Z989⟩,⟨Z1905,Z7596,Z1905,Z1905⟩,Z3153,Z4402⟩⟩,⟨⟨⟨Z247,Z4936,Z247,Z247⟩,⟨(R u74 Z1336 74),(R (R Z7070 u21 21) u85 85),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2231,(R Z7749 u118 118),Z2231,Z2231⟩,Z3455⟩,⟨⟨(R u74 Z498 74),Z5194,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1458 96),Z7358,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u116 Z2671 116),Z3739⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R Z6465 u21 21) u85 85),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u96 Z1649 96),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2985,Z4092⟩,⟨⟨(R u116 Z1031 116),Z6891,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u110 Z1955 110),(R (R Z7636 u21 21) u85 85),(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3235,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z6957,Z1181,Z1181⟩,⟨(R u48 Z2045 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3322⟩,⟨⟨Z308,Z4971,Z308,Z308⟩,⟨Z1375,(R (R Z7117 u21 21) u85 85),Z1375,Z1375⟩,⟨(R u110 Z2326 110),(R Z7808 u118 118),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3560⟩,⟨⟨Z557,Z5327,Z557,Z557⟩,⟨(R u32 Z1520 32),(R (R Z7423 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2758 u53 53),Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6738,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z7539,Z1765,Z1765⟩,(R Z3049 u115 115),Z4194⟩⟩,⟨⟨⟨Z154,Z4745,Z154,Z154⟩,⟨(R u96 Z1229 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,(R (R Z7682 u21 21) u85 85),Z2144,Z2144⟩,Z3357⟩,⟨⟨Z335,Z4999,Z335,Z335⟩,⟨Z1401,Z7167,Z1401,Z1401⟩,(R u112 (R u110 Z2386 110) 112),Z3644⟩,⟨⟨Z634,Z5365,Z634,Z634⟩,⟨(R u96 Z1558 96),Z7450,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2829,Z3875⟩,⟨⟨Z941,(R (R Z6818 u21 21) u85 85),Z941,Z941⟩,⟨(R u116 Z1847 116),(R (R Z7570 u21 21) u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z3126 u53 53) u57 57),Z4326⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4924,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1287,Z7019,Z1287,Z1287⟩,⟨Z2191,Z7708,Z2191,Z2191⟩,Z3428⟩,⟨⟨Z385,Z5042,Z385,Z385⟩,⟨(R u32 Z1424 32),(R (R Z7335 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2515 113),Z3680⟩,⟨⟨(R Z667 u73 73),(R (R Z6053 u21 21) u85 85),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),Z7491,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2933 113),Z4050⟩,⟨⟨Z1016,(R Z6851 u118 118),Z1016,Z1016⟩,⟨Z1920,Z7604,Z1920,Z1920⟩,Z3157,Z4450⟩⟩,⟨⟨⟨Z267,Z4941,Z267,Z267⟩,⟨(R u74 Z1341 74),(R (R Z7083 u21 21) u85 85),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7761 u118 118),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3463⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5198,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1488 u21 21),Z7363,(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3760⟩,⟨⟨Z741,(R (R Z6481 u21 21) u85 85),Z741,Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7511 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2996 u114 114),Z4130⟩,⟨⟨Z1114,(R Z6927 u118 118),Z1114,Z1114⟩,⟨Z1977,(R (R Z7641 u21 21) u85 85),Z1977,Z1977⟩,Z3252,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1142 u85 85),Z6936,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1996,(R (R (R Z7647 u21 21) u85 85) u118 118),Z1996,Z1996⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z276,Z4947,Z276,Z276⟩,⟨(R u74 Z1350 74),Z7092,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2248 48),Z7768,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3503⟩,⟨⟨Z529,Z5205,Z529,Z529⟩,⟨Z1502,Z7403,Z1502,Z1502⟩,(R u113 Z2719 113),Z3820⟩,⟨⟨Z761,(R (R Z6719 u21 21) u85 85),Z761,Z761⟩,⟨(R u50 Z1726 50),Z7523,(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z3006,Z4150⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4694,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u85 85),(R Z6966 u118 118),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7665 u21 21) u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3327⟩,⟨⟨Z316,Z4978,Z316,Z316⟩,⟨Z1385,Z7133,Z1385,Z1385⟩,⟨(R u110 Z2331 110),(R Z7845 u118 118),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3578⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5337,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2808 u51 51) u53 53),Z3860⟩,⟨⟨Z897,(R (R Z6781 u21 21) u85 85),Z897,Z897⟩,⟨(R (R Z1789 u33 33) u51 51),Z7545,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R Z3077 u52 52),Z4218⟩⟩,⟨⟨⟨Z167,Z4905,Z167,Z167⟩,⟨(R u96 Z1241 96),Z6989,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u110 Z2167 110),(R (R Z7687 u21 21) u85 85),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3380⟩,⟨⟨(R Z348 u67 67),Z5006,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1406,Z7310,Z1406,Z1406⟩,(R u110 Z2399 110),Z3654⟩,⟨⟨Z644,Z5397,Z644,Z644⟩,⟨(R u32 Z1573 32),(R Z7463 u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2839 u115 115),Z3880⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R (R Z6824 u21 21) u85 85) u118 118),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1871,(R (R Z7576 u21 21) u85 85),Z1871,Z1871⟩,Z3132,Z4350⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4929,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1306 u73 73),Z7035,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2205,(R Z7736 u118 118),Z2205,Z2205⟩,Z3443⟩,⟨⟨(R u1 Z417 1),Z5062,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1445 96),(R (R Z7341 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3706⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z6353 u21 21) u85 85),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u96 Z1608 96),Z7499,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2946,Z4060⟩,⟨⟨(R u116 Z1022 116),Z6866,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1930,(R Z7625 u118 118),Z1930,Z1930⟩,(R Z3184 u46 46),Z4486⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4602,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1146 u85 85) u118 118),Z6948,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2019,(R (R Z7651 u21 21) u85 85),Z2019,Z2019⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z289,Z4951,Z289,Z289⟩,⟨Z1360,Z7105,Z1360,Z1360⟩,⟨Z2307,Z7774,Z2307,Z2307⟩,Z3514⟩,⟨⟨Z534,Z5227,Z534,Z534⟩,⟨Z1511,Z7410,Z1511,Z1511⟩,(R u50 Z2747 50),Z3825⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6726 u118 118),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u50 Z1731 50),Z7530,(R u50 Z1731 50),(R u50 Z1731 50)⟩,(R (R Z3025 u51 51) u57 57),Z4170⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4714,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1203 32),(R (R Z6972 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,(R (R Z7670 u21 21) u85 85),Z2110,Z2110⟩,Z3335⟩,⟨⟨Z323,Z4985,Z323,Z323⟩,⟨Z1394,(R Z7147 u118 118),Z1394,Z1394⟩,Z2341,Z3614⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5346,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1535 32),(R (R Z7433 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2815,Z3868⟩,⟨⟨Z920,Z6796,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7560 u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u116 Z3087 116),Z4260⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4913,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),(R Z6996 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2171 74),Z7695,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3386⟩,⟨⟨Z353,Z5019,Z353,Z353⟩,⟨Z1410,Z7319,Z1410,Z1410⟩,(R u48 Z2406 48),Z3666⟩,⟨⟨Z653,Z5536,Z653,Z653⟩,⟨(R u32 Z1579 32),Z7471,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u116 Z2873 116),Z3978⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z6828 u21 21) u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7593,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3144,Z4366⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4933,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z7058,Z1316,Z1316⟩,⟨Z2215,Z7745,Z2215,Z2215⟩,Z3451⟩,⟨⟨(R u1 Z424 1),Z5078,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1452 96),Z7351,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u50 (R u49 Z2530 49) 50),Z3716⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z6453 u21 21) u85 85),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u96 Z1644 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u50 Z2963 50),Z4072⟩,⟨⟨(R u116 Z1028 116),Z6883,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1946 u46 46),(R (R Z7633 u21 21) u85 85),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3211,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z6954 u118 118),Z1167,Z1167⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7656 u21 21) u85 85),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3319⟩,⟨⟨(R Z298 u66 66),Z4967,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1370,(R (R (R Z7113 u21 21) u85 85) u118 118),Z1370,Z1370⟩,⟨Z2315,Z7779,Z2315,Z2315⟩,Z3555⟩,⟨⟨Z544,Z5267,Z544,Z544⟩,⟨(R Z1517 u85 85),Z7416,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u50 Z2751 50),Z3831⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6732,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7536,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z3044,Z4186⟩⟩,⟨⟨⟨Z141,Z4734,Z141,Z141⟩,⟨(R u32 Z1215 32),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2135 u73 73),(R (R (R Z7679 u21 21) u85 85) u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3351⟩,⟨⟨Z329,Z4995,Z329,Z329⟩,⟨Z1398,(R Z7163 u118 118),Z1398,Z1398⟩,(R u112 (R u110 Z2377 110) 112),Z3619⟩,⟨⟨Z628,Z5360,Z628,Z628⟩,⟨(R u96 Z1549 96),Z7445,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2822,Z3872⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R Z6806 u21 21) u85 85),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1820,(R (R Z7567 u21 21) u85 85),Z1820,Z1820⟩,Z3109,Z4314⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4921,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z7011 u118 118),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u110 (R u74 Z2181 74) 110),Z7701,(R u110 (R u74 Z2181 74) 110),(R u110 (R u74 Z2181 74) 110)⟩,Z3424⟩,⟨⟨Z377,Z5033,Z377,Z377⟩,⟨(R u32 Z1414 32),(R (R Z7332 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2459 48),Z3672⟩,⟨⟨Z664,Z5745,Z664,Z664⟩,⟨(R u96 Z1600 96),Z7487,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2927 113),Z4014⟩,⟨⟨Z990,(R Z6843 u118 118),Z990,Z990⟩,⟨Z1911,(R Z7600 u118 118),Z1911,Z1911⟩,Z3154,Z4414⟩⟩,⟨⟨⟨Z261,Z4938,Z261,Z261⟩,⟨Z1337,Z7072,Z1337,Z1337⟩,⟨Z2235,Z7753,Z2235,Z2235⟩,Z3456⟩,⟨⟨(R u74 Z501 74),Z5195,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1466,Z7359,Z1466,Z1466⟩,(R u116 Z2672 116),Z3756⟩,⟨⟨Z724,(R (R (R Z6473 u21 21) u85 85) u118 118),Z724,Z724⟩,⟨(R u96 Z1652 96),(R (R Z7508 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2988,Z4100⟩,⟨⟨(R u116 Z1034 116),(R Z6896 u118 118),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1957,(R (R (R Z7638 u21 21) u85 85) u118 118),Z1957,Z1957⟩,Z3236,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,Z6958,Z1191,Z1191⟩,⟨(R u48 Z2048 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3323⟩,⟨⟨Z309,Z4972,Z309,Z309⟩,⟨Z1376,Z7118,Z1376,Z1376⟩,⟨(R u110 Z2327 110),(R Z7809 u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3561⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5328,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),(R (R Z7424 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2787,Z3855⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6739,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R Z7541 u118 118),Z1770,Z1770⟩,(R Z3050 u115 115),Z4198⟩⟩,⟨⟨⟨Z162,Z4751,Z162,Z162⟩,⟨(R u96 Z1232 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2158 u10 10) u46 46),(R (R Z7683 u21 21) u85 85),(R (R Z2158 u10 10) u46 46),(R (R Z2158 u10 10) u46 46)⟩,Z3372⟩,⟨⟨Z336,Z5000,Z336,Z336⟩,⟨Z1402,Z7170,Z1402,Z1402⟩,(R u112 (R u110 Z2387 110) 112),Z3645⟩,⟨⟨Z638,Z5375,Z638,Z638⟩,⟨(R u96 Z1559 96),Z7452,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2833,Z3876⟩,⟨⟨(R Z957 u17 17),(R (R Z6819 u21 21) u85 85),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1848,(R (R Z7571 u21 21) u85 85),Z1848,Z1848⟩,(R (R Z3127 u53 53) u57 57),Z4330⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4925,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1301 u73 73),(R Z7027 u118 118),(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z2198,Z7709,Z2198,Z2198⟩,Z3430⟩,⟨⟨Z391,Z5044,Z391,Z391⟩,⟨(R u32 Z1426 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2516 113),Z3699⟩,⟨⟨(R Z669 u73 73),(R (R Z6055 u21 21) u85 85),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),Z7492,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2934 113),Z4052⟩,⟨⟨Z1017,Z6856,Z1017,Z1017⟩,⟨Z1922,Z7605,Z1922,Z1922⟩,Z3158,Z4462⟩⟩,⟨⟨⟨Z268,Z4942,Z268,Z268⟩,⟨Z1342,Z7084,Z1342,Z1342⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7762 u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3465⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5200,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1489,(R Z7390 u118 118),Z1489,Z1489⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3762⟩,⟨⟨Z742,(R (R Z6483 u21 21) u85 85),Z742,Z742⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7512,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2997 u114 114),Z4134⟩,⟨⟨(R Z1116 u21 21),Z6932,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1987,(R (R Z7642 u21 21) u85 85),Z1987,Z1987⟩,Z3255,Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4590,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z6939,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1998,(R (R Z7648 u21 21) u85 85),Z1998,Z1998⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z277,Z4948,Z277,Z277⟩,⟨(R u74 Z1352 74),Z7093,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2254 48),Z7769,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3505⟩,⟨⟨Z530,Z5223,Z530,Z530⟩,⟨Z1504,Z7404,Z1504,Z1504⟩,(R u113 Z2724 113),Z3821⟩,⟨⟨Z764,Z6720,Z764,Z764⟩,⟨Z1727,Z7524,Z1727,Z1727⟩,Z3018,Z4154⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4698,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u85 85),Z6969,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7666 u21 21) u85 85),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3328⟩,⟨⟨Z320,Z4979,Z320,Z320⟩,⟨Z1388,Z7134,Z1388,Z1388⟩,⟨Z2338,(R Z7846 u118 118),Z2338,Z2338⟩,Z3589⟩,⟨⟨Z565,Z5340,Z565,Z565⟩,⟨(R u32 Z1532 32),(R (R Z7430 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2809 u51 51) u53 53),Z3861⟩,⟨⟨(R u50 Z898 50),Z6785,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7547 u118 118),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R Z3078 u52 52),Z4234⟩⟩,⟨⟨⟨Z184,Z4907,Z184,Z184⟩,⟨(R u96 Z1242 96),Z6990,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u110 Z2168 110),(R Z7692 u118 118),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3382⟩,⟨⟨(R Z349 u67 67),Z5013,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1407,Z7311,Z1407,Z1407⟩,(R u48 Z2402 48),Z3661⟩,⟨⟨Z646,Z5405,Z646,Z646⟩,⟨(R u32 Z1574 32),Z7465,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2840,Z3881⟩,⟨⟨Z967,(R (R Z6825 u21 21) u85 85),Z967,Z967⟩,⟨Z1873,(R (R Z7577 u21 21) u85 85),Z1873,Z1873⟩,Z3133,Z4354⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4930,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,Z7054,Z1307,Z1307⟩,⟨Z2208,Z7740,Z2208,Z2208⟩,Z3445⟩,⟨⟨(R u1 Z420 1),Z5071,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1446 96),(R (R Z7342 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u50 (R u49 Z2527 49) 50),Z3708⟩,⟨⟨(R Z695 u46 46),(R (R Z6401 u21 21) u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u32 Z1635 32),Z7500,(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2958,Z4062⟩,⟨⟨(R u116 Z1024 116),Z6868,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1931,Z7627,Z1931,Z1931⟩,(R u110 Z3190 110),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4606,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z6949,Z1148,Z1148⟩,⟨Z2022,(R (R Z7652 u21 21) u85 85),Z2022,Z2022⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z293,Z4956,Z293,Z293⟩,⟨Z1362,(R (R Z7107 u21 21) u85 85),Z1362,Z1362⟩,⟨Z2312,Z7775,Z2312,Z2312⟩,Z3531⟩,⟨⟨Z535,Z5247,Z535,Z535⟩,⟨(R Z1513 u85 85),(R (R Z7411 u21 21) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,Z2748,Z3826⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6728,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u50 Z1732 50),Z7531,(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z3031,Z4174⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4722,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1206 32),(R (R Z6973 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2131 u73 73),(R (R Z7671 u21 21) u85 85),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3337⟩,⟨⟨Z325,Z4991,Z325,Z325⟩,⟨Z1395,Z7149,Z1395,Z1395⟩,(R Z2347 u111 111),Z3615⟩,⟨⟨Z618,Z5353,Z618,Z618⟩,⟨(R u96 Z1546 96),Z7434,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2816,Z3869⟩,⟨⟨(R Z930 u66 66),(R Z6801 u118 118),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7564,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z3101 u108 108) u128 128),Z4270⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4915,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1254,Z6998,Z1254,Z1254⟩,⟨(R u74 Z2172 74),Z7697,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3395⟩,⟨⟨Z354,Z5020,Z354,Z354⟩,⟨Z1411,(R (R Z7320 u21 21) u85 85),Z1411,Z1411⟩,(R u48 Z2407 48),Z3668⟩,⟨⟨Z658,Z5537,Z658,Z658⟩,⟨(R u32 Z1580 32),(R Z7480 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z3980⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6829,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1899,Z7594,Z1899,Z1899⟩,Z3147,Z4374⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4934,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1328 u10 10),(R Z7063 u118 118),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2229,Z7746,Z2229,Z2229⟩,Z3452⟩,⟨⟨(R u1 Z426 1),Z5146,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1456 96),Z7354,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u50 (R u49 Z2531 49) 50),Z3721⟩,⟨⟨(R u74 Z714 74),(R (R Z6457 u21 21) u85 85),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u50 Z2964 50),Z4084⟩,⟨⟨Z1029,Z6887,Z1029,Z1029⟩,⟨(R Z1948 u46 46),(R (R Z7634 u21 21) u85 85),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3222,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4630,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1174 u21 21),Z6955,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2029 u111 111),(R (R Z7657 u21 21) u85 85),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3320⟩,⟨⟨(R Z299 u66 66),Z4968,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1371,(R (R Z7115 u21 21) u85 85),Z1371,Z1371⟩,⟨(R Z2316 u46 46),(R Z7789 u118 118),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3557⟩,⟨⟨Z545,Z5317,Z545,Z545⟩,⟨(R Z1518 u85 85),Z7420,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u50 Z2752 50),Z3852⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6734,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7537,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R Z3046 u115 115),Z4190⟩⟩,⟨⟨⟨Z152,Z4738,Z152,Z152⟩,⟨(R u32 Z1219 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R (R (R Z7680 u21 21) u85 85) u118 118),Z2136,Z2136⟩,Z3352⟩,⟨⟨Z330,Z4996,Z330,Z330⟩,⟨Z1399,(R Z7164 u118 118),Z1399,Z1399⟩,(R u112 (R u110 Z2378 110) 112),Z3620⟩,⟨⟨Z632,Z5363,Z632,Z632⟩,⟨(R u96 Z1556 96),Z7446,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2823,Z3873⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z6813 u118 118),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1822,(R (R Z7568 u21 21) u85 85),Z1822,Z1822⟩,Z3115,Z4318⟩⟩,⟨⟨⟨Z194,Z4922,Z194,Z194⟩,⟨(R (R Z1280 u17 17) u57 57),Z7013,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u74 Z2182 74),Z7702,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3425⟩,⟨⟨Z379,Z5035,Z379,Z379⟩,⟨(R u32 Z1418 32),(R (R Z7333 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2466 48),Z3675⟩,⟨⟨(R Z665 u73 73),Z5746,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2928 113),Z4030⟩,⟨⟨Z992,Z6846,Z992,Z992⟩,⟨Z1918,Z7602,Z1918,Z1918⟩,Z3155,Z4426⟩⟩,⟨⟨⟨Z262,Z4939,Z262,Z262⟩,⟨(R u74 Z1339 74),(R Z7077 u118 118),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7759 u118 118),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3458⟩,⟨⟨(R u74 Z504 74),Z5196,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1472,Z7360,Z1472,Z1472⟩,(R u116 Z2673 116),Z3758⟩,⟨⟨Z735,(R (R (R Z6475 u21 21) u85 85) u118 118),Z735,Z735⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7509 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z2993 u114 114),Z4122⟩,⟨⟨Z1036,Z6898,Z1036,Z1036⟩,⟨(R u110 Z1959 110),(R (R Z7639 u21 21) u85 85),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3248,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1192,(R (R Z6959 u21 21) u85 85),Z1192,Z1192⟩,⟨(R u48 Z2050 48),(R (R (R Z7662 u21 21) u85 85) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3324⟩,⟨⟨Z310,Z4973,Z310,Z310⟩,⟨Z1377,(R Z7123 u118 118),Z1377,Z1377⟩,⟨(R u110 Z2328 110),(R Z7810 u118 118),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3564⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5330,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1522 32),(R (R Z7425 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2795,Z3856⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6743 u118 118),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1783,Z7542,Z1783,Z1783⟩,(R Z3051 u115 115),Z4206⟩⟩,⟨⟨⟨Z163,Z4778,Z163,Z163⟩,⟨(R u96 Z1235 96),Z6982,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2159 u10 10) u46 46),(R (R Z7684 u21 21) u85 85),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3373⟩,⟨⟨Z340,Z5001,Z340,Z340⟩,⟨Z1403,(R (R Z7295 u21 21) u85 85),Z1403,Z1403⟩,(R u112 (R u110 Z2388 110) 112),Z3647⟩,⟨⟨Z639,Z5379,Z639,Z639⟩,⟨(R u96 Z1560 96),Z7453,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2834 u115 115),Z3877⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6820 u21 21) u85 85),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u116 Z1854 116),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z3128 u57 57),Z4334⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4926,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1302,(R Z7028 u118 118),Z1302,Z1302⟩,⟨Z2200,Z7715,Z2200,Z2200⟩,Z3433⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5046,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1431 32),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2517 113),Z3701⟩,⟨⟨(R Z670 u73 73),(R (R Z6121 u21 21) u85 85),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),Z7493,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2936 113),Z4054⟩,⟨⟨Z1018,(R Z6858 u118 118),Z1018,Z1018⟩,⟨Z1923,(R Z7607 u118 118),Z1923,Z1923⟩,Z3163,Z4470⟩⟩,⟨⟨⟨Z269,Z4944,Z269,Z269⟩,⟨(R u74 Z1343 74),Z7085,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2241 u111 111),Z7765,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3498⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5201,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1490 u21 21),Z7395,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3763⟩,⟨⟨Z747,(R (R Z6485 u21 21) u85 85),Z747,Z747⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7517 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2998 u114 114),Z4138⟩,⟨⟨Z1121,Z6933,Z1121,Z1121⟩,⟨Z1989,(R (R Z7643 u21 21) u85 85),Z1989,Z1989⟩,(R (R Z3258 u111 111) u128 128),Z4550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24805 ok24805)
