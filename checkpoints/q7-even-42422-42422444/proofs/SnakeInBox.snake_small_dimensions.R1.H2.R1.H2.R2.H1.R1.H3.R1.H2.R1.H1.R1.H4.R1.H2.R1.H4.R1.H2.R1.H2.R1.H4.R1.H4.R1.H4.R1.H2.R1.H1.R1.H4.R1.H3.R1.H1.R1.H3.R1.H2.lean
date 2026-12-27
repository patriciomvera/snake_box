import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s33201 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7527046284777389129752) (lf 1071947978162143270) (lf 1106053)) (node (lf 34636696838159) (lf 17247862817) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105535) (lf 639585920856735752) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 1125977980356362254) (lf 1810593) (lf 1810593))) (node (node (lf 42334217707533) (lf 8855419025868775440412) (lf 130849266565188) (lf 42334217707533)) (node (lf 31888924573739) (lf 1125988427059118094) (lf 31888924573739) (lf 31888924573739)) (node (lf 1679437) (lf 74774039003144) (lf 1679437) (lf 1679437)) (node (lf 139654621479094) (lf 81371109064724) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 7674566190327676371080) (lf 7600959370658021179432) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3288719377) (lf 1071945232335880218) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 1125976880844144652) (lf 16174948553) (lf 16174948553)) (node (lf 3375385) (lf 747682203089272858) (lf 3375385) (lf 3375385))) (node (node (lf 31337759301653) (lf 9372080996614564446262) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638576050203) (lf 141300532297778) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844770185242) (lf 9224047654872394416142) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3375485) (lf 93465736462372) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208351879) (lf 9372062965723380514840) (lf 7453376411968333201450) (lf 11208351879)) (node (lf 1318945) (lf 891801246032773128) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 693635713455046676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 7379508364282998194206) (lf 1071967769371443274) (lf 112711552835717)) (node (lf 59926403964965) (lf 81371108483092) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960038027404) (lf 1125974681821478920) (lf 120960038027404) (lf 120960038027404)) (node (lf 8523833435) (lf 891795194289356822) (lf 8523833435) (lf 8523833435))) (node (node (lf 46182978224149) (lf 7379535393577343860780) (lf 46182978224149) (lf 46182978224149)) (node (lf 16174686377) (lf 141300532297764) (lf 16174686377) (lf 16174686377)) (node (lf 12544200349672429617172) (lf 9224137725765430362124) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3457325) (lf 8781397861293667696666) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 9371927876426256826426) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486385306) (lf 17247830084) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369947) (lf 891790796242845710) (lf 8389369947) (lf 8389369947)) (node (lf 6346382602065745772560) (lf 909835981346619428) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 110510650499207) (lf 9371657643955939688476) (lf 111055641018418) (lf 110510650499207)) (node (lf 29689901285415) (lf 747686058225090572) (lf 29689901285415) (lf 29689901285415)) (node (lf 44535120453701) (lf 74771354386440) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654084813006) (lf 7453232284685629177876) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 42884040736783) (lf 8043681222930297585694) (lf 42884040736783) (lf 42884040736783)) (node (lf 1433647) (lf 909815645481811990) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 7305577262904345001996) (lf 131405666967751) (lf 131405666967751)) (node (lf 14020102025498287898684) (lf 765694404588814358) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 7822230220957885309074) (lf 9371873825534146887724) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307680295) (lf 1157533967026012198) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967038103) (lf 8781541968785162420236) (lf 14967038103) (lf 14967038103)) (node (lf 3391829) (lf 891797393312874522) (lf 3391829) (lf 3391829))) (node (node (lf 8043492070650799079562) (lf 9372062992111659581512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 111061479784522) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 765690006542303246) (lf 6376087631) (lf 6376087631)) (node (lf 6862963493724590800912) (lf 765703200681836582) (lf 6862963493724590800912) (lf 6862963493724590800912)))) (node (node (node (lf 7379454317793767399558) (lf 8043600157037493141532) (lf 137447141605426) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 747686058359308302) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211819656) (lf 7305676339897124077576) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2072825) (lf 1071938082557018132) (lf 2072825) (lf 2072825))) (node (node (lf 7600842271574514024582) (lf 6420241649148895789096) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 1157518573057687578) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 693631312992616460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105599) (lf 1071939182068793366) (lf 2105599) (lf 2105599))) (node (node (lf 87421443301511) (lf 9372080992216517935150) (lf 87421443301511) (lf 87421443301511)) (node (lf 8120639541) (lf 1157533967294447658) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 6272559595874242691086) (lf 14564384981) (lf 14564384981)) (node (lf 3440993) (lf 1125984577426128922) (lf 3440993) (lf 3440993))) (node (node (lf 103914386186381) (lf 9372081013107238862932) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 141304022384748) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 78072573886478) (lf 17114587295) (lf 17114587295)) (node (lf 9372026932528314974224) (lf 91266444984358) (lf 9372026932528314974224) (lf 9372026932528314974224))))) (node (node (node (node (lf 1204359) (lf 7379517368183718068248) (lf 891806189405749290) (lf 1204359)) (node (lf 86441664234464075638292494) (lf 725160912994074632) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105533) (lf 5534689829625983565832) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 675621311321653268) (lf 2105553) (lf 2105553))) (node (node (lf 41784394776589) (lf 9372026939125384740892) (lf 909835983628353606) (lf 41784394776589)) (node (lf 3892690987) (lf 88520618442772) (lf 3892690987) (lf 3892690987)) (node (lf 42336231399437) (lf 891787499989942280) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693423836756377656) (lf 1125981278891245588) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10134659219) (lf 9371864816135868874792) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 91270269943844) (lf 7583703085) (lf 7583703085)) (node (lf 14430150803) (lf 7305658327697637818380) (lf 14430150803) (lf 14430150803)) (node (lf 3522841) (lf 891797393312612378) (lf 3522841) (lf 3522841))) (node (node (lf 84628054252200188107210760) (lf 8043699252721969889338) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 10805379122) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853147) (lf 693632411296284686) (lf 14832853147) (lf 14832853147)) (node (lf 3473789) (lf 108856349179940) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13356032135) (lf 6641539521041959993372) (lf 9224263843047671382058) (lf 13356032135)) (node (lf 270353) (lf 141296371826696) (lf 270353) (lf 270353)) (node (lf 5235081287) (lf 8781325793804024987656) (lf 5235081287) (lf 5235081287)) (node (lf 68177036410924) (lf 765693303332306964) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 7527046280383705464964) (lf 6863008537417445982238) (lf 1126030756914511976) (lf 7527046280383705464964)) (node (lf 59927477723173) (lf 1125988427461771284) (lf 59927477723173) (lf 59927477723173)) (node (lf 61028331806735) (lf 6272532573176966791180) (lf 61028331806735) (lf 61028331806735)) (node (lf 140204713140411) (lf 1071939182068531222) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117108257235091) (lf 9371783753541599313964) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 17247830052) (lf 3959857203) (lf 3959857203)) (node (lf 14832803989) (lf 76972793675788) (lf 14832803989) (lf 14832803989)) (node (lf 3391803) (lf 7305676349792728727578) (lf 3391803) (lf 3391803))) (node (node (lf 49481915793435) (lf 9298276008120105762874) (lf 49481915793435) (lf 49481915793435)) (node (lf 4094124061) (lf 137449758998596) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 1071934784022020110) (lf 8389369933) (lf 8389369933)) (node (lf 7600761199080276983824) (lf 1126008766681628708) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 84122371432581) (lf 6862963500321660567580) (lf 137447141310514) (lf 84122371432581)) (node (lf 3624255527) (lf 141296639967244) (lf 3624255527) (lf 3624255527)) (node (lf 57729796874311) (lf 1125974681820889096) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017433774) (lf 765693305077186580) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 113809185431687) (lf 8043708244528061857822) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026049810471) (lf 82472029978646) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717255) (lf 9224038646573628030988) (lf 131405532717255) (lf 131405532717255)) (node (lf 2089087) (lf 8781415873493153955862) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 9372062976718496792620) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 91270270484518) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038151) (lf 8781559983183671934988) (lf 14967038151) (lf 14967038151)) (node (lf 3539285) (lf 1071941381092048922) (lf 3539285) (lf 3539285))) (node (node (lf 8043618172539877081226) (lf 9371900864724097204300) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341815) (lf 1071967769371164705) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 765690009226657806) (lf 8523604055) (lf 8523604055)) (node (lf 8043555114444149587984) (lf 765703203366191142) (lf 8043555114444149587984) (lf 8043555114444149587984)))) (node (node (node (lf 11476770955) (lf 7822257242551085383708) (lf 909835981346619460) (lf 11476770955)) (node (lf 57727112224777) (lf 88520216051726) (lf 57727112224777) (lf 57727112224777)) (node (lf 49483258363979) (lf 8781415865796572561416) (lf 49483258363979) (lf 49483258363979)) (node (lf 16711852213) (lf 81371108769812) (lf 16711852213) (lf 16711852213))) (node (node (lf 44531361898509) (lf 9150368779262130241576) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 141297579343898) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448841) (lf 693631315676971020) (lf 5436448841) (lf 5436448841)) (node (lf 3416479) (lf 891795196839772182) (lf 3416479) (lf 3416479))) (node (node (lf 100615985488019) (lf 9371864822732938641460) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 1157536166317735978) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 7453151216593801478158) (lf 16711885013) (lf 16711885013)) (node (lf 3539297) (lf 91264028819492) (lf 3539297) (lf 3539297))) (node (node (lf 6936696433977169445004) (lf 9298276025712291807322) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819226783) (lf 630578717978099720) (lf 12819226783) (lf 12819226783)) (node (lf 729169) (lf 891790798524825614) (lf 729169) (lf 729169)) (node (lf 7379400274593406222360) (lf 7453376409769309945894) (lf 7379400274593406222360) (lf 7379400274593406222360))))) (node (node (node (node (lf 10000343173) (lf 7822320290746845429784) (lf 1071950177184923690) (lf 10000343173)) (node (lf 87421577519247) (lf 88519813136392) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 7453151213295266594824) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 675621314945531924) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835723) (lf 6862963501421172195358) (lf 1071965570348154950) (lf 112711552835723)) (node (lf 102816082649227) (lf 1157518572655034388) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 909801898499457032) (lf 59928551661581) (lf 59928551661581)) (node (lf 2039993) (lf 693636809342795798) (lf 2039993) (lf 2039993))) (node (node (lf 1237139) (lf 9298140890235679752232) (lf 1237139) (lf 1237139)) (node (lf 11879702701) (lf 3355738145) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461330) (lf 8781397853597086302220) (lf 119861130461330) (lf 119861130461330)) (node (lf 3473693) (lf 1071941381091786778) (lf 3473693) (lf 3473693))) (node (node (lf 6789122479188201341064) (lf 8855364999165921312826) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393243) (lf 141303216980018) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070875) (lf 693632414920163342) (lf 14967070875) (lf 14967070875)) (node (lf 3383707) (lf 130849266090020) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 7526983236581629083676) (lf 9224281857446180896810) (lf 40134926016521)) (node (lf 1319057) (lf 725157614727577612) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 693629112761401352) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129856700463) (lf 909808493555646484) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171471) (lf 7600896314765679738910) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 747686058896179222) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271330891) (lf 7453124193896525578252) (lf 61029271330891) (lf 61029271330891)) (node (lf 139654890217658) (lf 747680006079299606) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 99516339658901) (lf 9371846803936382615596) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579237) (lf 141303216980004) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641372183) (lf 909804095509397516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473729) (lf 8781415875692177211418) (lf 3473729) (lf 3473729))) (node (node (lf 120407060603027) (lf 9298077857433082495048) (lf 120407060603027) (lf 120407060603027)) (node (lf 8389107757) (lf 108862456528966) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 747675608032788494) (lf 14832853197) (lf 14832853197)) (node (lf 6862900443329807499280) (lf 1126010965704917028) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 110512261111941) (lf 7379481341585722294300) (lf 1071965570347876402) (lf 110512261111941)) (node (lf 100067236446375) (lf 88520082161676) (lf 100067236446375) (lf 100067236446375)) (node (lf 99135754527527676485877768) (lf 7305658325498614562824) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 111225898279995991730552880) (lf 765693307761541140) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113810124955783) (lf 8043744273325080887326) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123585063) (lf 82472030011414) (lf 61027123585063) (lf 61027123585063)) (node (lf 131406606491847) (lf 7305586270103599759372) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114816751) (lf 909809593067388950) (lf 17114816751) (lf 17114816751))) (node (node (lf 47832447049751) (lf 8043618181331607306286) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282290327) (lf 141298385125414) (lf 12282290327) (lf 12282290327)) (node (lf 8120901719) (lf 1125976880844701708) (lf 8120901719) (lf 8120901719)) (node (lf 3359067) (lf 891797395863027738) (lf 3359067) (lf 3359067))) (node (node (lf 51129237069845) (lf 9372062994310682837068) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228309023) (lf 1157562556744679498) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 909805195020877838) (lf 14967070935) (lf 14967070935)) (node (lf 7379517363785671557136) (lf 891803990382493734) (lf 7379517363785671557136) (lf 7379517363785671557136)))) (node (node (node (lf 13624270987) (lf 9150422815860589019164) (lf 1126008766681628740) (lf 13624270987)) (node (lf 828759099802173576) (lf 909815644944941070) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416455883) (lf 909801896485994504) (lf 120410416455883) (lf 120410416455883)) (node (lf 1745077) (lf 891794097059708948) (lf 1745077) (lf 1745077))) (node (node (lf 82209907429036952849072136) (lf 9371765736944066543656) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131404458746023) (lf 1157533966220705818) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965201) (lf 765688905285795852) (lf 7583965201) (lf 7583965201)) (node (lf 3547567) (lf 8781559988681230073878) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 9371783759039157452854) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622761) (lf 1071950180607967274) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 9224038647673139658766) (lf 16711884953) (lf 16711884953)) (node (lf 3391859) (lf 91266713174052) (lf 3391859) (lf 3391859))) (node (node (lf 8117414157133615890572) (lf 9372081028500401651824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516153) (lf 5534662808028219293704) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 909805197034340366) (lf 1827037) (lf 1827037)) (node (lf 6346391613663047041048) (lf 9224263840848648126502) (lf 6346391613663047041048) (lf 6346391613663047041048))))) (node (node (node (node (lf 10134560903) (lf 8855355973274968883224) (lf 93465468239914) (lf 10134560903)) (node (lf 8191075032088930599054) (lf 1157518571849728008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 9224038644374604775432) (lf 46734412161093) (lf 46734412161093)) (node (lf 61579698176040) (lf 693635708891643924) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 95118293082253) (lf 6862972508620426952734) (lf 9224444002425929318470) (lf 95118293082253)) (node (lf 102266259726474) (lf 891794098737430548) (lf 102266259726474) (lf 102266259726474)) (node (lf 120960239378634) (lf 74774039298056) (lf 120960239378634) (lf 120960239378634)) (node (lf 69827377979451) (lf 693636813235109910) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 9372062974519473537064) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686313) (lf 10805084196) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 7453250294686092181516) (lf 1744981) (lf 1744981)) (node (lf 3440927) (lf 7305658335394219212826) (lf 3440927) (lf 3440927))) (node (node (lf 7969822190145161560200) (lf 8043744288718243676218) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855787295844155546) (lf 141300532297796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16846119067) (lf 747675606019506190) (lf 16846119067) (lf 16846119067)) (node (lf 5829855753602429288464) (lf 6979878948) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 39585103085577) (lf 8043492070646436053020) (lf 1071950177185398826) (lf 39585103085577)) (node (lf 3489988645) (lf 725164211797442572) (lf 3489988645) (lf 3489988645)) (node (lf 113263121064070) (lf 693629116653715464) (lf 113263121064070) (lf 113263121064070)) (node (lf 69276682272814) (lf 6272640663966070390804) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 43433863667727) (lf 8855274911780210950174) (lf 43433863667727) (lf 43433863667727)) (node (lf 96768634470540) (lf 88520752775190) (lf 96768634470540) (lf 96768634470540)) (node (lf 100949364644900102929432590) (lf 9224011624975863758860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072701) (lf 747680008763654166) (lf 2072701) (lf 2072701))) (node (node (lf 117110136316053) (lf 9298077842039919706156) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 91264028819489) (lf 1499191) (lf 1499191)) (node (lf 14564384919) (lf 1125976880844406796) (lf 14564384919) (lf 14564384919)) (node (lf 3424585) (lf 909811792090644506) (lf 3424585) (lf 3424585))) (node (node (lf 102815008776331) (lf 9298086864632337252424) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107357) (lf 1071965573770756166) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 747675610717143054) (lf 16980353229) (lf 16980353229)) (node (lf 9371657637358869921808) (lf 130849266565156) (lf 9371657637358869921808) (lf 9371657637358869921808)))) (node (node (node (lf 6198790635083801870468) (lf 7527082315773431414812) (lf 1071967769371164722) (lf 6198790635083801870468)) (node (lf 1384489) (lf 725160913396727822) (lf 1384489) (lf 1384489)) (node (lf 118761216090310) (lf 8781397851398063046664) (lf 118761216090310) (lf 118761216090310)) (node (lf 1153054011731607728) (lf 891794094777843732) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7600770206283894702214) (lf 9371927861033094037534) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 1125988427595989014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297862) (lf 9224047653772882788364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1056895) (lf 891795194289618966) (lf 1056895) (lf 1056895))) (node (node (lf 47282624118807) (lf 9150485876150976970798) (lf 47282624118807) (lf 47282624118807)) (node (lf 3825655833) (lf 141298653085738) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 5534689832924518449166) (lf 5973385241) (lf 5973385241)) (node (lf 3490139) (lf 8781559990880253329434) (lf 3490139) (lf 3490139))) (node (node (lf 85837127663781805736280084) (lf 9372026966613175435342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 137449758998632) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 1125977980355887118) (lf 14967038159) (lf 14967038159)) (node (lf 7600977371862391160848) (lf 1071947978161668134) (lf 7600977371862391160848) (lf 7600977371862391160848)))) (node (node (node (lf 7453250302387237781643) (lf 8855355975473992138780) (lf 1126010965704917060) (lf 7453250302387237781643)) (node (lf 828759099802173576) (lf 78073983467534) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 981897982156300426) (lf 1125974681821003784) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16711868599) (lf 909808495569223700) (lf 16711868599) (lf 16711868599))) (node (node (lf 114908697059469) (lf 8855274917277769089064) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781442908838841073806) (lf 141297579786266) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 909804095509135372) (lf 14027448465) (lf 14027448465)) (node (lf 3440913) (lf 1125982378402840598) (lf 3440913) (lf 3440913))) (node (node (lf 7896026205551489900678) (lf 9371900852629469298742) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 10805084210) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 7453160223793056235534) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424633) (lf 93463052107812) (lf 3424633) (lf 3424633))) (node (node (lf 52228882915351) (lf 88520619204628) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 639585917232857096) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 78072574181390) (lf 1826977) (lf 1826977)) (node (lf 7526983234382605828120) (lf 9224281855247157641254) (lf 7526983234382605828120) (lf 7526983234382605828120)))))) (node (node (node (node (node (lf 1138821) (lf 7379481339386699038744) (lf 1125991174495895590) (lf 1138821)) (node (lf 52228882882575) (lf 725156514947497992) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548473) (lf 639585921125171208) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 9224443971639603740686) (lf 1777873) (lf 1777873))) (node (node (lf 42334217805837) (lf 9150566931048665137180) (lf 137447141638212) (lf 42334217805837)) (node (lf 31888924573739) (lf 1157562552718147598) (lf 31888924573739) (lf 31888924573739)) (node (lf 44535388921925) (lf 1071931485487398920) (lf 44535388921925) (lf 44535388921925)) (node (lf 16644751542) (lf 1071938082557460500) (lf 16644751542) (lf 16644751542))) (node (node (lf 7674638256168252850316) (lf 8855337967672552390696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703087) (lf 1157555956453589018) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 6272640659568023879692) (lf 14027399313) (lf 14027399313)) (node (lf 3408153) (lf 765696601867190298) (lf 3408153) (lf 3408153))) (node (node (lf 48929945346057) (lf 7600959380553625829434) (lf 48929945346057) (lf 48929945346057)) (node (lf 67624193450011) (lf 111055640870945) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357895706) (lf 693632410356760590) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391869) (lf 1071950177184858148) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355835527) (lf 9372080980121890029592) (lf 891806191687614506) (lf 13355835527)) (node (lf 270367) (lf 1157533965012746248) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 7453160220494521352200) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792233005) (lf 693635713723482132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 7527082316872943042590) (lf 1126010965705195594) (lf 112711552966797)) (node (lf 59926403964941) (lf 88520619032596) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960239378572) (lf 9224443968341068857352) (lf 120960239378572) (lf 120960239378572)) (node (lf 8523833403) (lf 909809593067274262) (lf 8523833403) (lf 8523833403))) (node (node (lf 46182978256917) (lf 7527109346167288709164) (lf 46182978256917) (lf 46182978256917)) (node (lf 16174686353) (lf 111061479538724) (lf 16174686353) (lf 16174686353)) (node (lf 1777877) (lf 76970377756684) (lf 1777877) (lf 1777877)) (node (lf 3359023) (lf 9224119719063502241818) (lf 3359023) (lf 3359023))) (node (node (lf 50031738740763) (lf 9150666026733141884986) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998013082) (lf 10805411908) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869853) (lf 909805195020763150) (lf 6241869853) (lf 6241869853)) (node (lf 6420169578360718196752) (lf 108858631045156) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 92919001325703) (lf 6862945485923151052828) (lf 6979878962) (lf 92919001325703)) (node (lf 29689901285415) (lf 765700456734605324) (lf 29689901285415) (lf 29689901285415)) (node (lf 48933166964805) (lf 891787497707962376) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654084812974) (lf 747678909252026388) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 87420906365067) (lf 7600977379558972555294) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189316623) (lf 1157536164975558678) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 7453151215494289850380) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980599005) (lf 7305676347593705472022) (lf 16980599005) (lf 16980599005))) (node (node (lf 7822230218758660702340) (lf 9298239971626505338924) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307680279) (lf 909818394999078950) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761479) (lf 9224263826554996965388) (lf 1761479) (lf 1761479)) (node (lf 3424597) (lf 909811792090791962) (lf 3424597) (lf 3424597))) (node (node (lf 8043618172539944263826) (lf 9372081006510169096264) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091053) (lf 141300801011786) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 7305676343195658960910) (lf 8523604059) (lf 8523604059)) (node (lf 7527046280379342618640) (lf 7305676356389798494246) (lf 7527046280379342618640) (lf 7527046280379342618640)))) (node (node (node (lf 7379454317793767399556) (lf 9371765730346996776988) (lf 130849266565170) (lf 7379454317793767399556)) (node (lf 57727112241161) (lf 765700456868823054) (lf 57727112241161) (lf 57727112241161)) (node (lf 118761216090248) (lf 7453250292487068925960) (lf 118761216090248) (lf 118761216090248)) (node (lf 16980582613) (lf 891794094777991188) (lf 16980582613) (lf 16980582613))) (node (node (lf 1187857) (lf 7527046293573482151976) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 84665751052314) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 7305604284502109274124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105597) (lf 1125982378402545686) (lf 2105597) (lf 2105597))) (node (node (lf 100615582834823) (lf 9371765743541136310324) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825541145) (lf 909820588183601185) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 666610813532012558) (lf 14564384969) (lf 14564384969)) (node (lf 3473761) (lf 9224443978236673507354) (lf 3473761) (lf 3473761))) (node (node (lf 121506572230797) (lf 9372026971011221946454) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 1126030759531855982) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 1071934784022282254) (lf 778329) (lf 778329)) (node (lf 9372080975723843518480) (lf 91266713419814) (lf 9372080975723843518480) (lf 9372080975723843518480))))) (node (node (node (node (lf 1204363) (lf 9371765728147973521432) (lf 909820588183666730) (lf 1204363)) (node (lf 86441664369572614550798358) (lf 666607520298729480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 6124985639985762959368) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 675621312529612820) (lf 1712289) (lf 1712289))) (node (node (lf 41784394874893) (lf 9372080982320913285148) (lf 8781560015069509140550) (lf 41784394874893)) (node (lf 102816082665643) (lf 141297176576020) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 891787500258377736) (lf 59928551710733) (lf 59928551710733)) (node (lf 13872528070709319761976) (lf 9224443974938138624020) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10403094675) (lf 8855364989270316662824) (lf 10403094675) (lf 10403094675)) (node (lf 3288670225) (lf 141298384551972) (lf 3288670225) (lf 3288670225)) (node (lf 14698586259) (lf 7453232280287582666764) (lf 14698586259) (lf 14698586259)) (node (lf 3375389) (lf 909811792090529818) (lf 3375389) (lf 3375389))) (node (node (lf 84628054252200188107194376) (lf 8855355991966666555450) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 17247830066) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139083) (lf 693632412504244238) (lf 138003542139083) (lf 138003542139083)) (node (lf 3506557) (lf 111055640870948) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 6715326497336932417564) (lf 909820590197129258) (lf 1122313)) (node (lf 1319071) (lf 88519813726216) (lf 1319071) (lf 1319071)) (node (lf 5771952199) (lf 9224047651573859532808) (lf 5771952199) (lf 5771952199)) (node (lf 1957999) (lf 81367216193556) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 8043600158137004769310) (lf 1126030756914511980) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 725164212468531222) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104534087) (lf 639588116256112652) (lf 52232104534087) (lf 52232104534087)) (node (lf 139105067032763) (lf 1125982378402283542) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99516339626131) (lf 7527172396562072010796) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 10805411876) (lf 3959873587) (lf 3959873587)) (node (lf 1745045) (lf 76973062111244) (lf 1745045) (lf 1745045)) (node (lf 3375425) (lf 7453250302382673575962) (lf 3375425) (lf 3375425))) (node (node (lf 49481915809819) (lf 9372062984415078187066) (lf 49481915809819) (lf 49481915809819)) (node (lf 8389107771) (lf 141304022384708) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 1125977980355772430) (lf 6241755165) (lf 6241755165)) (node (lf 8043483056850111528976) (lf 111057654333476) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 92918464454789) (lf 7527046286976412385308) (lf 909835981346619442) (lf 92918464454789)) (node (lf 100617059377319) (lf 891801246301208588) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 6272640657369000624136) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 7305676346494193844244) (lf 1974385) (lf 1974385))) (node (node (lf 113810124972175) (lf 8855364983772758523934) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585067) (lf 141297311350806) (lf 61027123585067) (lf 61027123585067)) (node (lf 113813078204559) (lf 5682272791614206427148) (lf 113813078204559) (lf 113813078204559)) (node (lf 14093889002893577404478) (lf 9224137731262988501014) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 30238650343447) (lf 9372080991117006307372) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639143) (lf 91268123000870) (lf 12416639143) (lf 12416639143)) (node (lf 14430036119) (lf 9224281840953506480140) (lf 14430036119) (lf 14430036119)) (node (lf 3359063) (lf 1125984577425801242) (lf 3359063) (lf 3359063))) (node (node (lf 1286173) (lf 9298140910026889052236) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 1071967772794011722) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 9224137726864941989902) (lf 6376054815) (lf 6376054815)) (node (lf 9297933711458680799248) (lf 8781415882289246978086) (lf 9297933711458680799248) (lf 9297933711458680799248)))) (node (node (node (lf 13624254603) (lf 7896044218846057807900) (lf 108858631045188) (lf 13624254603)) (node (lf 89464347826477860678582280) (lf 141296774184974) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5235114059) (lf 9224137723566407106568) (lf 5235114059) (lf 5235114059)) (node (lf 2072789) (lf 1071938082557165588) (lf 2072789) (lf 2072789))) (node (node (lf 44533509398537) (lf 7379508369780556333096) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384971431) (lf 88521021358106) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 8781343810401557757964) (lf 7583965261) (lf 7583965261)) (node (lf 3449251) (lf 9224263832052555104278) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532435) (lf 9372026952319524274228) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639145) (lf 141298653528106) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 666610817155891214) (lf 14564368537) (lf 14564368537)) (node (lf 3457393) (lf 891803990382395428) (lf 3457393) (lf 3457393))) (node (node (lf 8117288054694580748428) (lf 9372063002007264231514) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325167) (lf 7453115184498247565320) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 891790798793261070) (lf 1056857) (lf 1056857)) (node (lf 7526974227183351070744) (lf 891803992664358950) (lf 7526974227183351070744) (lf 7526974227183351070744))))) (node (node (node (node (lf 10000375941) (lf 7896107267041817853976) (lf 1125993373518676010) (lf 10000375941)) (node (lf 105014031999119) (lf 747686057956655112) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105521) (lf 666607518621007880) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 675621315213967380) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720901) (lf 7527046288075924013086) (lf 1126008766681907270) (lf 86321394720901)) (node (lf 102266259734699) (lf 88520618557460) (lf 102266259734699) (lf 102266259734699)) (node (lf 100344827939109294114947084) (lf 909801898767892488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056315) (lf 693636810550755350) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 9371927866530652176424) (lf 1269907) (lf 1269907)) (node (lf 11879702697) (lf 10804936740) (lf 11879702697) (lf 11879702697)) (node (lf 14363033746) (lf 765688905822715916) (lf 14363033746) (lf 14363033746)) (node (lf 3490077) (lf 1125984577425539098) (lf 3490077) (lf 3490077))) (node (node (lf 7969714099905612644488) (lf 9150512904345811009594) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001528610987) (lf 137449758998578) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003676356811) (lf 693632415188598798) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408255) (lf 137447141163044) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40134926082057) (lf 7600770212876601507868) (lf 93465736970282) (lf 40134926082057)) (node (lf 29140078370853) (lf 725160913262510092) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393151111) (lf 693629113969360904) (lf 118211393151111) (lf 118211393151111)) (node (lf 69826438094895) (lf 81370840072212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 25840603766799) (lf 7822257243650597011486) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460059277) (lf 1157516373765963798) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556239) (lf 639588119879991308) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144052860663316666) (lf 7305658333195195957270) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 117108525703317) (lf 7600977387255553949740) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661834789) (lf 137449758998564) (lf 33538661834789) (lf 33538661834789)) (node (lf 1540282755513507862) (lf 76972793823244) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3506497) (lf 9224137733462011756570) (lf 3506497) (lf 3506497))) (node (node (lf 102814874558603) (lf 9371864833728054919240) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107741) (lf 141300532576326) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 7305658328797149446158) (lf 14832853149) (lf 14832853149)) (node (lf 7379409277394614468624) (lf 7248609316) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 92919001391241) (lf 7527055294175667142684) (lf 1126008766681628722) (lf 92919001391241)) (node (lf 95668787273862) (lf 141296640294924) (lf 95668787273862) (lf 95668787273862)) (node (lf 99135754527527676485861384) (lf 7453232278088559411208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 111225898279994892218925104) (lf 8781415872393642328084) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198697607) (lf 8855419026968287068190) (lf 113811198697607) (lf 113811198697607)) (node (lf 61026049777679) (lf 141297311383574) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 7453160222693544607756) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114816703) (lf 82470351814678) (lf 17114816703) (lf 17114816703))) (node (node (lf 29688827412503) (lf 8855274920576303972398) (lf 29688827412503) (lf 29688827412503)) (node (lf 855785096552431766) (lf 1071947981584711718) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401625) (lf 1071933684510982156) (lf 5973401625) (lf 5973401625)) (node (lf 3391835) (lf 9224263834251578359834) (lf 3391835) (lf 3391835))) (node (node (lf 51129237069837) (lf 9372081008709192351820) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341879) (lf 10805411944) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 78072305303566) (lf 14967070927) (lf 14967070927)) (node (lf 9371765723749927010320) (lf 909818389160411174) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 11476885643) (lf 9297996768450533867548) (lf 111057654333508) (lf 11476885643)) (node (lf 101166882300070) (lf 1157536164438687758) (lf 101166882300070) (lf 101166882300070)) (node (lf 113813212455051) (lf 74773770420232) (lf 113813212455051) (lf 113813212455051)) (node (lf 138555109834932) (lf 891794097328144404) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 82209907429036952849055752) (lf 7379535391378320605224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 131403384938639) (lf 909815645750247450) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 76969169682444) (lf 14027448525) (lf 14027448525)) (node (lf 3383707) (lf 9224281846451064619030) (lf 3383707) (lf 3383707))) (node (node (lf 7895918115861830975622) (lf 9371846809433940754486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1157555957527330858) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 675618012786769934) (lf 1794139) (lf 1794139)) (node (lf 3424627) (lf 1071947978161569828) (lf 3424627) (lf 3424627))) (node (node (lf 1302559) (lf 9372081032898448162936) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 5682236760618164142088) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 909805197302775822) (lf 1827033) (lf 1827033)) (node (lf 6641539518842936737816) (lf 909818391173873702) (lf 6641539518842936737816) (lf 6641539518842936737816))))) (node (node (node (node (lf 11208302727) (lf 9298077831044803428376) (lf 93465736675370) (lf 11208302727)) (node (lf 8191210140627843104918) (lf 88519813251080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5100863557) (lf 6272568599774962565128) (lf 5100863557) (lf 5100863557)) (node (lf 65977744687144) (lf 693635711039127572) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 112711552868493) (lf 7527055295275178770462) (lf 111057923014730) (lf 112711552868493)) (node (lf 1417261) (lf 909815645347594260) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 1071931485487693832) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389615707) (lf 9224065673668950442006) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801155093) (lf 9372080988917983051816) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686289) (lf 8657600548) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 765688909446594572) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522847) (lf 7453232287984164061210) (lf 3522847) (lf 3522847))) (node (node (lf 1269787) (lf 8855419042361449857082) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261226) (lf 111061479538756) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003407790235) (lf 765690004797423630) (lf 138003407790235) (lf 138003407790235)) (node (lf 6346364587667236257808) (lf 7248314404) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 39585103151113) (lf 8855148809891132719132) (lf 1125993373519151146) (lf 39585103151113)) (node (lf 3490021413) (lf 1157509776025010188) (lf 3490021413) (lf 3490021413)) (node (lf 117661167575174) (lf 9224065665972369047560) (lf 117661167575174) (lf 117661167575174)) (node (lf 140203907735759) (lf 747678905359712276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 25290780835855) (lf 9150422816960100646942) (lf 25290780835855) (lf 25290780835855)) (node (lf 846773498580123788) (lf 88520752922646) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912858300615) (lf 666609713080860684) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727732019261) (lf 8781397859094644441110) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 117108525670533) (lf 9371864818334892130348) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796967) (lf 91270270189606) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384967) (lf 7453376395475658784780) (lf 14564384967) (lf 14564384967)) (node (lf 3457353) (lf 84669375070234) (lf 3457353) (lf 3457353))) (node (node (lf 120407194820747) (lf 9371909869724328706120) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091067) (lf 1157555959406379078) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 8781397854696597929998) (lf 14832738461) (lf 14832738461)) (node (lf 7379454313390888255504) (lf 137447141638180) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 7379382255801213173892) (lf 8043591149838238384156) (lf 1126010965704917042) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 725162012908371982) (lf 26940786663461) (lf 26940786663461)) (node (lf 972891882211819656) (lf 9224119709167897591816) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140753663295664) (lf 909808493555761172) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 7600842263877932630150) (lf 9298239963929923944478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 88521021095962) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 693631310845132812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1056893) (lf 909809593067536406) (lf 1056893) (lf 1056893))) (node (node (lf 87421443301523) (lf 9371864819434403758126) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639543) (lf 93469293445162) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 5682263785514463297550) (lf 8120901705) (lf 8120901705)) (node (lf 3539291) (lf 84669643948058) (lf 3539291) (lf 3539291))) (node (node (lf 85837127663781805736280076) (lf 9372081009808703979598) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 141304022384744) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 891790796243107854) (lf 14967038111) (lf 14967038111)) (node (lf 8855355968876922372112) (lf 1125991174495420454) (lf 8855355968876922372112) (lf 8855355968876922372112)))) (node (node (node (lf 1155085) (lf 9371864809538799108124) (lf 7248609348) (lf 1155085)) (node (lf 101166882300040) (lf 141296774479886) (lf 101166882300040) (lf 101166882300040)) (node (lf 113263389532298) (lf 891787497708224520) (lf 113263389532298) (lf 113263389532298)) (node (lf 17114521783) (lf 909808495837659156) (lf 17114521783) (lf 17114521783))) (node (node (lf 114908697059465) (lf 9150422822457658785832) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781505959783715651726) (lf 88521021685786) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 76972793561100) (lf 14027432137) (lf 14027432137)) (node (lf 3457297) (lf 1071939182069121046) (lf 3457297) (lf 3457297))) (node (node (lf 7896026205551422750854) (lf 9371909859828724056118) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33539064422427) (lf 108856349179937) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626341195803) (lf 675618016410648590) (lf 67626341195803) (lf 67626341195803)) (node (lf 3449251) (lf 891806189405683748) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 88521021857818) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 639585918440816648) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 1071934784022577166) (lf 1810649) (lf 1810649)) (node (lf 8043492068447412797464) (lf 91266713714726) (lf 8043492068447412797464) (lf 8043492068447412797464)))))) (node (node (node (node (node (lf 1204357) (lf 6862999526919656341528) (lf 9224443984833743274022) (lf 1204357)) (node (lf 52231030431767) (lf 725157614459142152) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548465) (lf 8781289765007005958152) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 6124994653782087483412) (lf 2105561) (lf 2105561))) (node (node (lf 24191134990349) (lf 9298140883638609985564) (lf 1126030756914511940) (lf 24191134990349)) (node (lf 3087368235) (lf 725162013311025172) (lf 3087368235) (lf 3087368235)) (node (lf 51132458688581) (lf 1125974681821151240) (lf 51132458688581) (lf 51132458688581)) (node (lf 17047404726) (lf 1125981278891212820) (lf 17047404726) (lf 17047404726))) (node (node (lf 7674638256168252850312) (lf 9298059825442386935848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288703017) (lf 1125988427864424474) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 747674507313201164) (lf 16174948497) (lf 16174948497)) (node (lf 3424537) (lf 84665751076890) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846101) (lf 8855337977568157040698) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 111061479538738) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853195) (lf 6125012664882062114830) (lf 14832853195) (lf 14832853195)) (node (lf 3416479) (lf 1125993373518610468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 6346391615862070296604) (lf 891806191956049962) (lf 11208417415)) (node (lf 270365) (lf 909815644542287880) (lf 270365) (lf 270365)) (node (lf 47284235075655) (lf 675614717875765256) (lf 47284235075655) (lf 47284235075655)) (node (lf 68177238007884) (lf 9224065672569438814228) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 6346382602072256233604) (lf 8043591150937750011934) (lf 9224444004624952574026) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 81372518383636) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 5534662810227242549260) (lf 1695823) (lf 1695823)) (node (lf 69827243499579) (lf 82470351699990) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86321931657363) (lf 7600896322462261133356) (lf 86321931657363) (lf 86321931657363)) (node (lf 32439284441139) (lf 141300800765988) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368533) (lf 891789696731332620) (lf 14564368533) (lf 14564368533)) (node (lf 3506479) (lf 765696602404110362) (lf 3506479) (lf 3506479))) (node (node (lf 31887850700827) (lf 9298239979323086733370) (lf 31887850700827) (lf 31887850700827)) (node (lf 4094124085) (lf 17247862852) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 78072305188878) (lf 8389369941) (lf 8389369941)) (node (lf 6862891436130552741904) (lf 108858899480612) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 110511187370119) (lf 7379454319987958022172) (lf 7248314418) (lf 110511187370119)) (node (lf 3087335463) (lf 88520081686540) (lf 3087335463) (lf 3087335463)) (node (lf 57729259987013) (lf 909801896485879816) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436039342) (lf 9224119715764967358484) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 87420906365063) (lf 8043699237328807100446) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060943) (lf 82470351675414) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967695) (lf 666609717644263436) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980598973) (lf 7453250300183650320406) (lf 16980598973) (lf 16980598973))) (node (node (lf 7822230220957683957892) (lf 9372026947921477763116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 30239992635415) (lf 1157536166049300518) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 909804097522712588) (lf 14430036119) (lf 14430036119)) (node (lf 3473749) (lf 84669375217690) (lf 3473749) (lf 3473749))) (node (node (lf 8043618172539944263818) (lf 8855365009061525962828) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980091037) (lf 111061479817290) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 7453250295785603809294) (lf 6376087583) (lf 6376087583)) (node (lf 7600833256674315042832) (lf 7453250308979743342630) (lf 7600833256674315042832) (lf 7600833256674315042832)))) (node (node (node (lf 9597722763) (lf 7379535384781250838556) (lf 137447141638194) (lf 9597722763)) (node (lf 57727649128485) (lf 88520215904270) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 765686710423339016) (lf 1663051) (lf 1663051)) (node (lf 16980582581) (lf 909808493555908628) (lf 16980582581) (lf 16980582581))) (node (node (lf 9346855575561) (lf 7379481348182792060968) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221903) (lf 88521021210650) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 7453178237092054122508) (lf 5436465225) (lf 5436465225)) (node (lf 2105593) (lf 7453376400973216923670) (lf 2105593) (lf 2105593))) (node (node (lf 118207768879239) (lf 7896044232040197341236) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639529) (lf 909820594022334506) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 666610814739972110) (lf 14564384921) (lf 14564384921)) (node (lf 3490145) (lf 765703198936973348) (lf 3490145) (lf 3490145))) (node (node (lf 121506572181645) (lf 9298239996915272777818) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 1157562559160598638) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 1125977980356034574) (lf 778321) (lf 778321)) (node (lf 5829873772398985314328) (lf 1071947978161815590) (lf 5829873772398985314328) (lf 5829873772398985314328))))) (node (node (node (node (lf 80273610948740) (lf 7379535382582227583000) (lf 93465468092458) (lf 80273610948740)) (node (lf 86441664369572614550798350) (lf 725162012505718792) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 666607516205088776) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 7305586274501646270484) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95118293049483) (lf 7379454321087469649950) (lf 9224281872839343685702) (lf 95118293049483)) (node (lf 96218878664843) (lf 747678910661312532) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928820162629) (lf 8781541966586139164680) (lf 59928820162629) (lf 59928820162629)) (node (lf 13872528070709319761976) (lf 693636808403271702) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1220755) (lf 9150512894450206359592) (lf 1220755) (lf 1220755)) (node (lf 7583703081) (lf 93469293232164) (lf 7583703081) (lf 7583703081)) (node (lf 14698602643) (lf 747674510937079820) (lf 14698602643) (lf 14698602643)) (node (lf 3391773) (lf 84669374955546) (lf 3391773) (lf 3391773))) (node (node (lf 84122774184073) (lf 9298077849736501100602) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 10805411890) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070923) (lf 7305604285601620901902) (lf 14967070923) (lf 14967070923)) (node (lf 3539325) (lf 6979731492) (lf 3539325) (lf 3539325)))) (node (node (node (lf 22541666230281) (lf 6862900449926877265948) (lf 909820590465564714) (lf 22541666230281)) (node (lf 1319069) (lf 141296371859464) (lf 1319069) (lf 1319069)) (node (lf 5772001351) (lf 693629111821877256) (lf 5772001351) (lf 5772001351)) (node (lf 69826572574799) (lf 81368424153108) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980775231620) (lf 9371765731446508404766) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59927477723149) (lf 82465788272662) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197556295) (lf 639588117464072204) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204578660539) (lf 6272640665065582018582) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 117108525670547) (lf 8855337969871575646252) (lf 117108525670547) (lf 117108525670547)) (node (lf 31889461510195) (lf 17247862820) (lf 31889461510195) (lf 31889461510195)) (node (lf 1761367) (lf 1071933684510507020) (lf 1761367) (lf 1761367)) (node (lf 3408193) (lf 765696606027989018) (lf 3408193) (lf 3408193))) (node (node (lf 87421711769739) (lf 9372080998813587701818) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094074909) (lf 909835987185123398) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 6272640660667535507470) (lf 8389369885) (lf 8389369885)) (node (lf 6346391609265000529936) (lf 111057922768932) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 110510650499205) (lf 8855211860285916020764) (lf 108858631045170) (lf 110510650499205)) (node (lf 100617059360903) (lf 909815644810723340) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 747672308289945608) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946281) (lf 7453250299084138692628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113811198713999) (lf 9298086841542593069086) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049810447) (lf 82470620110870) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439694991) (lf 675616913275142156) (lf 122609439694991) (lf 122609439694991)) (node (lf 14093889002893577273406) (lf 82467935895574) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 47830836387863) (lf 7379508373079091216430) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292327) (lf 141298385092646) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 76973062553612) (lf 5973401685) (lf 5973401685)) (node (lf 3424599) (lf 7453376403172240179226) (lf 3424599) (lf 3424599))) (node (node (lf 15944730714125) (lf 9371927886321861476428) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1157555959674814538) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 78069889384462) (lf 6375989279) (lf 6375989279)) (node (lf 7527055287578597376016) (lf 9224137740059081523238) (lf 7527055287578597376016) (lf 7527055287578597376016)))) (node (node (node (lf 10403045515) (lf 8043618171436002656284) (lf 108858899480644) (lf 10403045515)) (node (lf 97318121824393) (lf 891801246435426318) (lf 97318121824393) (lf 97318121824393)) (node (lf 6040420427) (lf 74771354501128) (lf 6040420427) (lf 6040420427)) (node (lf 2072757) (lf 1125981278890917908) (lf 2072757) (lf 2072757))) (node (node (lf 82208726765350394861289480) (lf 7527082322370501181480) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 141297579491354) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965257) (lf 9224065668171392303116) (lf 7583965257) (lf 7583965257)) (node (lf 3482023) (lf 909809595080851478) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532423) (lf 9372080995515052818484) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 93469293772842) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 666610817424326670) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 909818389160312868) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615939732) (lf 9298276037806919712880) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325151) (lf 630578721870413832) (lf 17114325151) (lf 17114325151)) (node (lf 729121) (lf 8781541969884674048014) (lf 729121) (lf 729121)) (node (lf 8043483061248158040088) (lf 891803992932794406) (lf 8043483061248158040088) (lf 8043483061248158040088))))) (node (node (node (node (lf 81373256810629) (lf 8043681219631762702360) (lf 891806189405896746) (lf 81373256810629)) (node (lf 122606218043535) (lf 1157516372826439688) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105505) (lf 666607518889443336) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 8781325800401094754324) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95117487743109) (lf 8043555122140730982430) (lf 1071965570348187718) (lf 95117487743109)) (node (lf 95669055742090) (lf 88520618704916) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082829) (lf 8781559980984648679432) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523849851) (lf 7305604289999667413014) (lf 8523849851) (lf 8523849851))) (node (node (lf 1220629) (lf 9298239969427482083368) (lf 1220629) (lf 1220629)) (node (lf 11879702673) (lf 8657453092) (lf 11879702673) (lf 11879702673)) (node (lf 14631469202) (lf 765688907030675468) (lf 14631469202) (lf 14631469202)) (node (lf 3522845) (lf 747682203894595610) (lf 3522845) (lf 3522845))) (node (node (lf 7969822190145161576596) (lf 9371873833230728282170) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001528610971) (lf 141304022384690) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119115) (lf 8781343811501069385742) (lf 16846119115) (lf 16846119115)) (node (lf 3506559) (lf 108856349327396) (lf 3506559) (lf 3506559)))) (node (node (node (lf 21991843299337) (lf 7822131141761518780444) (lf 1071950177185366058) (lf 21991843299337)) (node (lf 28590255439909) (lf 725162012774154252) (lf 28590255439909) (lf 28590255439909)) (node (lf 117661570236615) (lf 7305604282303086018568) (lf 117661570236615) (lf 117661570236615)) (node (lf 69276749652046) (lf 81371108507668) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 43432789811215) (lf 7896044219945569435678) (lf 43432789811215) (lf 43432789811215)) (node (lf 846773498580123788) (lf 765700457405693974) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 61028197523471) (lf 639588120148426764) (lf 61028197523471) (lf 61028197523471)) (node (lf 138555311210682) (lf 7453232285785140805654) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 99516071190661) (lf 8043699245025388494892) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 141304022384676) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384967) (lf 76973062258700) (lf 14564384967) (lf 14564384967)) (node (lf 3522881) (lf 84666959151130) (lf 3522881) (lf 3522881))) (node (node (lf 102815008776339) (lf 8855365006862502707272) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 108862456561734) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 7453232281387094294542) (lf 14832804045) (lf 14832804045)) (node (lf 7526983229984559317008) (lf 130849266532388) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 110512261177481) (lf 7600842270470639566876) (lf 111057654333490) (lf 110512261177481)) (node (lf 100066833784966) (lf 1071945231396356108) (lf 100066833784966) (lf 100066833784966)) (node (lf 114912455614601) (lf 747672311913824264) (lf 114912455614601) (lf 114912455614601)) (node (lf 140753663541456) (lf 9224137730163476873236) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 113811198828687) (lf 9150566932148176764958) (lf 113811198828687) (lf 113811198828687)) (node (lf 61027123585039) (lf 1071945232067444758) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532684431) (lf 675616916899020812) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445881521099197104318) (lf 82470620250134) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 47281013456919) (lf 9371783754641110941742) (lf 47281013456919) (lf 47281013456919)) (node (lf 3825655861) (lf 1125991177113255974) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1125976880844734476) (lf 5973385289) (lf 5973385289)) (node (lf 3440987) (lf 909811794104107034) (lf 3440987) (lf 3440987))) (node (node (lf 85835946946058649289785356) (lf 9150666037728258162766) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228243487) (lf 17247862888) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 78072573739022) (lf 17114587355) (lf 17114587355)) (node (lf 8043618164838932889616) (lf 91266444836902) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 13624369291) (lf 9371783744745506291740) (lf 111057922768964) (lf 13624369291)) (node (lf 96768366002312) (lf 78072305164302) (lf 96768366002312) (lf 96768366002312)) (node (lf 120410416439435) (lf 74774038855688) (lf 120410416439435) (lf 120410416439435)) (node (lf 17114800343) (lf 8781541973183208931348) (lf 17114800343) (lf 17114800343))) (node (node (lf 79724190736521) (lf 7600896320263237877800) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010555477762724118670) (lf 1157536165243994138) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 76970377641996) (lf 14027448521) (lf 14027448521)) (node (lf 3375377) (lf 82470620692502) (lf 3375377) (lf 3375377))) (node (node (lf 7896026205551489900690) (lf 9371864823832450269238) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416524441) (lf 1125993376136511530) (lf 12416524441) (lf 12416524441)) (node (lf 51133398212635) (lf 675618013994729486) (lf 51133398212635) (lf 51133398212635)) (node (lf 3473779) (lf 1125991174495322148) (lf 3473779) (lf 3473779))) (node (node (lf 17044242358287) (lf 88520082333708) (lf 17044242358287) (lf 17044242358287)) (node (lf 499769) (lf 6124958618387998687240) (lf 499769) (lf 499769)) (node (lf 1827025) (lf 8781559984283183562766) (lf 1827025) (lf 1827025)) (node (lf 6862900447727854010392) (lf 909818391442309158) (lf 6862900447727854010392) (lf 6862900447727854010392))))) (node (node (node (node (lf 13355786375) (lf 9371864807339775852568) (lf 1071950177185071146) (lf 13355786375)) (node (lf 8191210140627843104910) (lf 88519813398536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5637734469) (lf 675614714251886600) (lf 5637734469) (lf 5637734469)) (node (lf 68727060930637) (lf 7305604288900155785236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049477) (lf 8043564129339985739806) (lf 1071967769371410506) (lf 95118293049477)) (node (lf 33538124898341) (lf 88520618999828) (lf 33538124898341) (lf 33538124898341)) (node (lf 114362968260748) (lf 1125974681821446152) (lf 114362968260748) (lf 114362968260748)) (node (lf 8389615675) (lf 82466727821334) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 7527055302971760164908) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 17247535140) (lf 16174686381) (lf 16174686381)) (node (lf 51132995510293) (lf 765688909715030028) (lf 51132995510293) (lf 51132995510293)) (node (lf 3522857) (lf 747682207518474266) (lf 3522857) (lf 3522857))) (node (node (lf 32437673631771) (lf 9150566947541339553850) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 141300800766020) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 78068681310222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 7379382255796850196496) (lf 130849266237476) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 84122371432583) (lf 9150296715071022415900) (lf 9224443987032766529578) (lf 84122371432583)) (node (lf 1368103) (lf 88520081571852) (lf 1368103) (lf 1368103)) (node (lf 117661570228358) (lf 765686706262540296) (lf 117661570228358) (lf 117661570228358)) (node (lf 140203907735727) (lf 747678906567671828) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42882966880271) (lf 9297996769550045495326) (lf 42882966880271) (lf 42882966880271)) (node (lf 103365704237196) (lf 891801246972297238) (lf 103365704237196) (lf 103365704237196)) (node (lf 131405666967755) (lf 6272559594774731063308) (lf 131405666967755) (lf 131405666967755)) (node (lf 14020102025499227553852) (lf 9224119716864478986262) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6641530511650192507012) (lf 8855364991469339918380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796951) (lf 91268122705958) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967038151) (lf 891789699013197836) (lf 14967038151) (lf 14967038151)) (node (lf 3391821) (lf 84669643505690) (lf 3391821) (lf 3391821))) (node (node (lf 120409073901723) (lf 9298239987019668127816) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 1126008769299300422) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 9224119712466432475150) (lf 16980353181) (lf 16980353181)) (node (lf 6420241635954756255760) (lf 1126030756914511908) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 7379454313395251101828) (lf 6863008536317934354460) (lf 7248609330) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 725164211931660302) (lf 31338833174565) (lf 31338833174565)) (node (lf 114362699792520) (lf 765686706799460360) (lf 114362699792520) (lf 114362699792520)) (node (lf 1007667) (lf 81370840186900) (lf 1007667) (lf 1007667))) (node (node (lf 7600842271574581174410) (lf 9372026940224896368670) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524510351) (lf 747686059164614682) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781587041621250719886) (lf 6125012663782550487052) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1056889) (lf 82470351962134) (lf 1056889) (lf 1056889))) (node (node (lf 100615582834835) (lf 9150666020136072118318) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639465) (lf 141298653233194) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 666610812592488462) (lf 5973286937) (lf 5973286937)) (node (lf 3375457) (lf 1125984577426096154) (lf 3375457) (lf 3375457))) (node (node (lf 85837127663781805736230924) (lf 9372026969911710318676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 141303216980076) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 909805195021025294) (lf 17114587343) (lf 17114587343)) (node (lf 9298077826646756917264) (lf 891803990382641190) (lf 9298077826646756917264) (lf 9298077826646756917264)))) (node (node (node (lf 24740957921293) (lf 8043735265026314502172) (lf 130849266532420) (lf 24740957921293)) (node (lf 1400875) (lf 88520216379406) (lf 1400875) (lf 1400875)) (node (lf 119860459298954) (lf 909801896486141960) (lf 119860459298954) (lf 119860459298954)) (node (lf 17047683286) (lf 8781559987581718446100) (lf 17047683286) (lf 17047683286))) (node (node (lf 97316510998665) (lf 9297996775047603634216) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715618958) (lf 84671053266970) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 76973061996556) (lf 16174948557) (lf 16174948557)) (node (lf 3490065) (lf 1125982378402873366) (lf 3490065) (lf 3490065))) (node (node (lf 1253401) (lf 9372026953419035902006) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 108862456250418) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072629275) (lf 675618016679084046) (lf 67626072629275) (lf 67626072629275)) (node (lf 3506553) (lf 909820588183601188) (lf 3506553) (lf 3506553))) (node (node (lf 52228882915343) (lf 93469293944874) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 7305550239107557474312) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 1125977980356329486) (lf 1810641) (lf 1810641)) (node (lf 8855148807692109463576) (lf 1071947978162110502) (lf 8855148807692109463576) (lf 8855148807692109463576)))))) (node (node (node (node (node (lf 1138823) (lf 7379508360984463310872) (lf 93463052173354) (lf 1138823)) (node (lf 52231030431759) (lf 1157503178686709768) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548449) (lf 9224011622776840503304) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 6272568606372032331796) (lf 1777825) (lf 1777825))) (node (node (lf 41783321034765) (lf 9371927859933582409756) (lf 909835983359918150) (lf 41783321034765)) (node (lf 3892674603) (lf 725164212334313492) (lf 3892674603) (lf 3892674603)) (node (lf 59928551710789) (lf 7453376393276635529224) (lf 59928551710789) (lf 59928551710789)) (node (lf 2039929) (lf 1071938082557493268) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 9371846801737359360040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288702993) (lf 1157562553523453978) (lf 3288702993) (lf 3288702993)) (node (lf 14698602709) (lf 747674508521160716) (lf 14698602709) (lf 14698602709)) (node (lf 3490073) (lf 84666959036442) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252200188107210772) (lf 9371846811632964010042) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 111059332055090) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846135515) (lf 6272586617472006963214) (lf 16846135515) (lf 16846135515)) (node (lf 3441021) (lf 4563812388) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355901063) (lf 6420178592157042720796) (lf 8781541985277836836906) (lf 13355901063)) (node (lf 270361) (lf 88519813693448) (lf 270361) (lf 270361)) (node (lf 47284235075655) (lf 675614718144200712) (lf 47284235075655) (lf 47284235075655)) (node (lf 61579966644268) (lf 747678904554389524) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 7526974222789667537028) (lf 8855247890182446678046) (lf 137447141638248) (lf 7526974222789667537028)) (node (lf 33538124849165) (lf 1071945231933227028) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139655) (lf 5682236762817187397644) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255135803) (lf 82470620135446) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516071190675) (lf 8855274919476792344620) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 10805379108) (lf 3691421747) (lf 3691421747)) (node (lf 1810645) (lf 909804095509250060) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 765696603612069914) (lf 3359031) (lf 3359031))) (node (node (lf 49480036745243) (lf 9372026955618059157562) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094124077) (lf 141303216980036) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 78072573624334) (lf 6241820701) (lf 6241820701)) (node (lf 7379400270195359711248) (lf 1071965570347876388) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 110512261111943) (lf 8043537106642709839900) (lf 130849266237490) (lf 110512261111943)) (node (lf 3624206375) (lf 88520081833996) (lf 3624206375) (lf 3624206375)) (node (lf 40136939708425) (lf 74773770305544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262788145326) (lf 765693303869227028) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 96216999387271) (lf 9371864810638310735902) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 88520753217558) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439695047) (lf 666609717912698892) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153060609606779068) (lf 765694407273168918) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7822230220957885309060) (lf 9298276000423524368428) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11437260579666835849238) (lf 91266444738593) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1761431) (lf 909804097791148044) (lf 1761431) (lf 1761431)) (node (lf 3490133) (lf 84669643653146) (lf 3490133) (lf 3490133))) (node (node (lf 8043618171440365453450) (lf 9298086866831360507980) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298010295745849426076) (lf 141300801044554) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376054863) (lf 765690008958222350) (lf 6376054863) (lf 6376054863)) (node (lf 7822194185559232315408) (lf 765703203097755686) (lf 7822194185559232315408) (lf 7822194185559232315408)))) (node (node (node (lf 10403029131) (lf 7600896313666168111132) (lf 1126030756914511922) (lf 10403029131)) (node (lf 57728185999397) (lf 141296774037518) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081294923) (lf 765686710691774472) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040021) (lf 81370840334356) (lf 2040021) (lf 2040021))) (node (node (lf 26939175854093) (lf 8855220874082240544808) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015105904807) (lf 84671052791834) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465169) (lf 693631315408535564) (lf 5436465169) (lf 5436465169)) (node (lf 2105585) (lf 891795196571336726) (lf 2105585) (lf 2105585))) (node (node (lf 118209782161559) (lf 8043618184630142189620) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 909820591874850858) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 7305577264003856629774) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 91262820859940) (lf 3514795) (lf 3514795))) (node (node (lf 121508719730829) (lf 9372026973210245202010) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325175) (lf 6272523563778688778248) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 7453376396575170412558) (lf 761945) (lf 761945)) (node (lf 6862891440528599253016) (lf 1125991174495567910) (lf 6862891440528599253016) (lf 6862891440528599253016))))) (node (node (node (node (lf 9463472261) (lf 8043618169236979400728) (lf 93465736527914) (lf 9463472261)) (node (lf 86441664369572614550765582) (lf 725164211529007112) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 7305577260705321746440) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 7453160227091591118868) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093899) (lf 8043537107742221467678) (lf 108858899759174) (lf 112710479093899)) (node (lf 102815948431499) (lf 765700457271476244) (lf 102815948431499) (lf 102815948431499)) (node (lf 59929625468997) (lf 9224263824355973709832) (lf 59929625468997) (lf 59929625468997)) (node (lf 2040025) (lf 6272586621870053474326) (lf 2040025) (lf 2040025))) (node (node (lf 10403111059) (lf 9298086847040151207976) (lf 10403111059) (lf 10403111059)) (node (lf 7583703057) (lf 141298653020196) (lf 7583703057) (lf 7583703057)) (node (lf 14631485652) (lf 747674511205515276) (lf 14631485652) (lf 14631485652)) (node (lf 3440925) (lf 84669643391002) (lf 3440925) (lf 3440925))) (node (node (lf 119307280490633) (lf 9371864826031473524794) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393259) (lf 17247862834) (lf 138001394393259) (lf 138001394393259)) (node (lf 16846151899) (lf 7453178238191565750286) (lf 16846151899) (lf 16846151899)) (node (lf 3359103) (lf 7248166948) (lf 3359103) (lf 3359103)))) (node (node (node (lf 40133852274697) (lf 7379409283991684235292) (lf 8781559999676346351658) (lf 40133852274697)) (node (lf 1319065) (lf 1125988426656464904) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 6125012661583527231496) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574767) (lf 891794094777729044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980976582788) (lf 7527109338470707314718) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421238059478307651596) (lf 88520752660502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 7305550241306580729868) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654890217690) (lf 747680004871340054) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 117110136283283) (lf 9298059827641410191404) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 130852689133604) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 891789696731480076) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440961) (lf 765696606296424474) (lf 3440961) (lf 3440961))) (node (node (lf 102814874558611) (lf 8855355999663247949896) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107765) (lf 1157536168196784198) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 747675606824828942) (lf 14832853205) (lf 14832853205)) (node (lf 6641539514444890226704) (lf 1071967769371164708) (lf 6641539514444890226704) (lf 6641539514444890226704)))) (node (node (node (lf 92919001325701) (lf 6862972507520915324956) (lf 108858899480626) (lf 92919001325701)) (node (lf 819750800968704134) (lf 88520082128908) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259970569) (lf 747672309497905160) (lf 57729259970569) (lf 57729259970569)) (node (lf 111225898279995991998988336) (lf 765693307493105684) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 96217938911367) (lf 8043735266125826129950) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637770711055) (lf 88520753250326) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 675616914483101708) (lf 131405532717199) (lf 131405532717199)) (node (lf 115457138711704186097745982) (lf 891795194289471510) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 47832447000599) (lf 7600896323561772761134) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292311) (lf 91270270517286) (lf 12819292311) (lf 12819292311)) (node (lf 5973401673) (lf 1071933684510949388) (lf 5973401673) (lf 5973401673)) (node (lf 3539287) (lf 891797395594592282) (lf 3539287) (lf 3539287))) (node (node (lf 33537051025429) (lf 9372026965513663807564) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 1126010968322555978) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 891790796242960398) (lf 8523603999) (lf 8523603999)) (node (lf 7379508356586416799760) (lf 91264028917798) (lf 7379508356586416799760) (lf 7379508356586416799760)))) (node (node (node (lf 11476787339) (lf 8855274910680699322396) (lf 1071965570347876420) (lf 11476787339)) (node (lf 101716168335497) (lf 1157533965415399438) (lf 101716168335497) (lf 101716168335497)) (node (lf 6040436811) (lf 891787497708077064) (lf 6040436811) (lf 6040436811)) (node (lf 16980287669) (lf 7453376399873705295892) (lf 16980287669) (lf 16980287669))) (node (node (lf 82209907429036952849072140) (lf 7379517376979811090472) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015105872015) (lf 891801247240732698) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 747674506507878412) (lf 5436416017) (lf 5436416017)) (node (lf 3514795) (lf 909809595349286934) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 8043618185729653817398) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 141298653560874) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 8781316789903305113614) (lf 14564270233) (lf 14564270233)) (node (lf 3506545) (lf 91266444738596) (lf 3506545) (lf 3506545))) (node (node (lf 8117414157133615939724) (lf 9372063014101892137072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516157) (lf 5460875831733246869512) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 9224263827654508593166) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 6198817661073102192664) (lf 8781541983078813581350) (lf 6198817661073102192664) (lf 6198817661073102192664))))) (node (node (node (node (lf 9597689991) (lf 9298059816646293913624) (lf 909820588183814186) (lf 9597689991)) (node (lf 7010483411371519295630) (lf 765700456466169864) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445588753034933305504) (lf 8781316786604770230280) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 65978214719560) (lf 9224047658170929299476) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 112709673787525) (lf 9371720695450234617886) (lf 1126008766681940038) (lf 112709673787525)) (node (lf 102266125508746) (lf 891794094777704468) (lf 102266125508746) (lf 102266125508746)) (node (lf 121509793849485) (lf 9224281838754483224584) (lf 121509793849485) (lf 121509793849485)) (node (lf 69827377979483) (lf 7453178242589612261398) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 9372026945722454507560) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686383) (lf 4563697697) (lf 16174686383) (lf 16174686383)) (node (lf 14631485586) (lf 7305676342096147333132) (lf 14631485586) (lf 14631485586)) (node (lf 3359007) (lf 747682205102555162) (lf 3359007) (lf 3359007))) (node (node (lf 7969822190145161576584) (lf 8043735281518988918842) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260044443) (lf 108862456250436) (lf 138001260044443) (lf 138001260044443)) (node (lf 14698504347) (lf 9224065669270903930894) (lf 14698504347) (lf 14698504347)) (node (lf 3539327) (lf 111055641018404) (lf 3539327) (lf 3539327)))) (node (node (node (lf 39584029343753) (lf 7895918118056491204636) (lf 1125993373519118378) (lf 39584029343753)) (node (lf 2953117733) (lf 1157507577001721868) (lf 2953117733) (lf 2953117733)) (node (lf 963883583378350214) (lf 693629116385280008) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 61580100878382) (lf 1071938082556903444) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 43433863553039) (lf 8043618172535514284062) (lf 43433863553039) (lf 43433863553039)) (node (lf 103365905588394) (lf 1157518572789252118) (lf 103365905588394) (lf 103365905588394)) (node (lf 61029271330831) (lf 8781289767206029213708) (lf 61029271330831) (lf 61029271330831)) (node (lf 139654822838458) (lf 747680008495218710) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 117108257235077) (lf 8855355984270085161004) (lf 117108257235077) (lf 117108257235077)) (node (lf 103366442524820) (lf 91270270042150) (lf 103366442524820) (lf 103366442524820)) (node (lf 1777879) (lf 1071933684510654476) (lf 1777879) (lf 1777879)) (node (lf 3547567) (lf 891797393312727066) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 9150512912042392404040) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 141300532609094) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 747675610448707598) (lf 14832803997) (lf 14832803997)) (node (lf 8043492064049366286352) (lf 137447141605412) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 110512261243017) (lf 6862999529118679597084) (lf 111057922768946) (lf 110512261243017)) (node (lf 100067236438150) (lf 1125988426924900364) (lf 100067236438150) (lf 100067236438150)) (node (lf 119310502125705) (lf 747672312182259720) (lf 119310502125705) (lf 119310502125705)) (node (lf 140753663541424) (lf 81368424267796) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 6420178585566483398790) (lf 9298140884738121613342) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 1157555956185153558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606491791) (lf 675616917167456268) (lf 131406606491791) (lf 131406606491791)) (node (lf 2105473) (lf 1071939182068645910) (lf 2105473) (lf 2105473))) (node (node (lf 47282624069655) (lf 8855337970971087274030) (lf 47282624069655) (lf 47282624069655)) (node (lf 3825655849) (lf 93469293297706) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 9224443970540092112908) (lf 8120901717) (lf 8120901717)) (node (lf 3473755) (lf 909811794372542490) (lf 3473755) (lf 3473755))) (node (node (lf 85837127537679366701088780) (lf 9298239990318203011150) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341871) (lf 141303216980072) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 1071934784022134798) (lf 14967070879) (lf 14967070879)) (node (lf 7822320286348798918672) (lf 91266713272358) (lf 7822320286348798918672) (lf 7822320286348798918672)))) (node (node (node (lf 13624500363) (lf 9371846795140289593372) (lf 1071967769371164740) (lf 13624500363)) (node (lf 101166412513416) (lf 88520216346638) (lf 101166412513416) (lf 101166412513416)) (node (lf 119860593524939) (lf 1071931485487251464) (lf 119860593524939) (lf 119860593524939)) (node (lf 17114800311) (lf 9224263830953043476500) (lf 17114800311) (lf 17114800311))) (node (node (lf 97316511015053) (lf 8043618178033072422952) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651750) (lf 88521021653018) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948559) (lf 891789696731217932) (lf 16174948559) (lf 16174948559)) (node (lf 3408145) (lf 1071939182069088278) (lf 3408145) (lf 3408145))) (node (node (lf 7896026202252887867526) (lf 9371873831031705026614) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 1157562554597195818) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 7305586271203111387150) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408249) (lf 93461844148260) (lf 3408249) (lf 3408249))) (node (node (lf 34636696870935) (lf 88520216551438) (lf 34636696870935) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 6272532570977943535624) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 9224281842053018107918) (lf 2105567) (lf 2105567)) (node (lf 7379409281792660979736) (lf 8781559997477323096102) (lf 7379409281792660979736) (lf 7379409281792660979736))))) (node (node (node (node (lf 10134610055) (lf 9372026936926361485336) (lf 1125993373518823466) (lf 10134610055)) (node (lf 8191210140627843072142) (lf 141296371531784) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5637767237) (lf 675614715459846152) (lf 5637767237) (lf 5637767237)) (node (lf 68727060930605) (lf 7453178241490100633620) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 6862999530218191224862) (lf 1126010965705162826) (lf 112710479093893)) (node (lf 24741897609229) (lf 141297177133076) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 1071931485487726600) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727731871803) (lf 82467935780886) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 28589181566997) (lf 9371765739143089799212) (lf 28589181566997) (lf 28589181566997)) (node (lf 11879653521) (lf 108862456250404) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122708) (lf 8781415867995595816972) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 3391789) (lf 747682207786909722) (lf 3391789) (lf 3391789))) (node (node (lf 50029859676187) (lf 9298140900131284402234) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150619963546) (lf 10805379140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 78069889269774) (lf 6241869909) (lf 6241869909)) (node (lf 5829873768000938803216) (lf 137447141310500) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 92918464454791) (lf 9297870667660967264284) (lf 108856349327410) (lf 92918464454791)) (node (lf 30239724216359) (lf 141296639705100) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 74770146426888) (lf 1646665) (lf 1646665)) (node (lf 140203773255855) (lf 7305658332095684329492) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 42884040622095) (lf 9371783745845017919518) (lf 42884040622095) (lf 42884040622095)) (node (lf 103365905588364) (lf 1157533965952270358) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300559) (lf 666609715228344332) (lf 114912858300559) (lf 114912858300559)) (node (lf 14020102025499227422780) (lf 765694403380854806) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 7822122132367603810436) (lf 9298086849239174463532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 891803996489564198) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 891789699281633292) (lf 1827031) (lf 1827031)) (node (lf 3359055) (lf 1071941381091901466) (lf 3359055) (lf 3359055))) (node (node (lf 6862900449933387776138) (lf 9372026963314640552008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 1157562556476244038) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 765690005334343694) (lf 6376087639) (lf 6376087639)) (node (lf 6641602564839673528336) (lf 765703199473877030) (lf 6641602564839673528336) (lf 6641602564839673528336)))) (node (node (node (lf 7379454317793297612932) (lf 7379517370382741323804) (lf 130849266532402) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 88520215789582) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760746303624) (lf 765686708007419912) (lf 118760746303624) (lf 118760746303624)) (node (lf 24831279154) (lf 81371108622356) (lf 24831279154) (lf 24831279154))) (node (node (lf 7600842271574581174406) (lf 9372080983420424912926) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403519221931) (lf 765700457674129434) (lf 131403519221931) (lf 131403519221931)) (node (lf 8781650092566125297806) (lf 693631311784656908) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1056881) (lf 82470620397590) (lf 1056881) (lf 1056881))) (node (node (lf 118207768879251) (lf 9372026949020989390894) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 891806195512819754) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 6124985643284297842702) (lf 8120901657) (lf 8120901657)) (node (lf 3408225) (lf 1071941381092376602) (lf 3408225) (lf 3408225))) (node (node (lf 86322065875085) (lf 9372062998708729348180) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 137449758998636) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 78072305451022) (lf 14966972575) (lf 14966972575)) (node (lf 9371864802941729341456) (lf 909818389160558630) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 42333143965709) (lf 8043744272225569259548) (lf 137447141605444) (lf 42333143965709)) (node (lf 32438747504683) (lf 1157555955648282638) (lf 32438747504683) (lf 32438747504683)) (node (lf 119860593516682) (lf 74773770567688) (lf 119860593516682) (lf 119860593516682)) (node (lf 17047683254) (lf 9224281845351552991252) (lf 17047683254) (lf 17047683254))) (node (node (lf 114908697043081) (lf 9371783751342576058408) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959233624260750) (lf 141297579819034) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 1071933684510392332) (lf 14027432081) (lf 14027432081)) (node (lf 3522833) (lf 9224443976037650251798) (lf 3522833) (lf 3522833))) (node (node (lf 13745439023113) (lf 9372062982216054931510) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115755) (lf 108860308766770) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844770185290) (lf 8781325797102559870990) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3539321) (lf 93465468026916) (lf 3539321) (lf 3539321))) (node (node (lf 52231030431771) (lf 17247830049) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564833) (lf 7453124191697502322696) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 1071934784022609934) (lf 2105565) (lf 2105565)) (node (lf 7379454317788934766616) (lf 1125991174495862822) (lf 7379454317788934766616) (lf 7379454317788934766616)))))))
set_option maxRecDepth 524288 in
private def p33201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c27880f30abe0d9c3bc86f880a31b8437289d10dc6274c37389cf0bfe1054209840f081224ec30f8bd50c1e18444d98909115a09ec015805500a21f7c39d887b0762453c8a5914903dd0ec637386e1139e1f7c27886e313a624ec30f8a0107620c2436b807b015203cc034806b00ce1bdc3e986e90f061af248fc609082a104c05780ad00ca041247cc77b0e1d23c61fb872f0ef31bac3bc8688915b18243028413081e011c88c4863805209e2381c70d0f0a1c0a3b5c6ed0ed5202e01081048fa71a4c37086e313a617fc2fb840908020e7c2ce898f0d3e273239ec41308120afc03482b68e77072c14d861f00fa02bc529471f8dce1b9437186e113e627bc4a4861d0136274238eca23143e111451444b18eda1cea11ac413081e09ca0d7c6f10e39024637086e712fa1b944bf809112e6183c2ad86e3130218242ff8bd50c3e187448f8975094601ec04d80a30fa6218c0d7836506c208d2249c61d08322e92048c091005618243028462835f1b8c3708981076616b4373897d09e20c3c11486e512fe1b5c20a868d0eee1de437486eb0e1a1be43b081db01de17bc0cd81fd016244cc45640918c12181423186e10dce25f4372897f0122184447886e313021b5c8ae8057008e0154028880b0fa6089c2af84f1035e25d42d4861d0e3e01ec07986f70df61bf437486ed0dde1cf43b1876f092617bc32784b112ee42b4340471f8dc21b9c4be86e3130218742ff841508261024529807f0102218c48f914b03de452415d41af8dc21b9c4be86e512fe024430888f100aa1f4c02b880b00a2011c8af915d0c1217fc0d784a2840b01d400641af8dc21b9c4be84f10dca25fc2af82270dc6260436b85ff082a102403d80f30dee1be437d86e90dd61bb4386871f0f061c1439887630316062408a820510c6028c04781ed123e00340d7861f07620abc5c78971070e1af2102c1490dc61b844c086d70bee105420085ad076617bc0ed83f7040a066c10d88ac81231b84372897f0dce25f437189810c1218142ff8415081e2f5430f861d123e25d404889790932128c035807b0136028c3e9886304520c3c2d683b322ae1bdc374870d03b6077408a91590aa2157c4bd880b0a12456c47c819481231b84373897d0dc6260430e89750c3e247c372897f0c0a1054209840f08120d941b3836122be23c44058963226a06648838135057e00940848091001925e651486e10dca25fc4bc85570dc6260436b868d0ef21bac37c86e712fa2f5430e89750c3e247c30485ff22ba128c8abc07b01361f4c1149156a2bf0d941b388f100ae202a8aec30d061e23c402a87d2a2b71b84373897d0dc6260430486050bfe10542078199220e116c51681370252009c30f861d001a247c4ba8091094545660cd86e10dca25fc373897d0dc6260436b86090bfe1054204811503da218c34686c1039a1de430f861d0dd6247c4ba86f90946026c3e9830f22af13c407946c1876616b434686c10eee45563c28782a2a7147c3a08776846b08d459447878ef61e1a384c6f10e1145462d681dca29f2dbc529829f165945363028415081e065400c8198a29717fc20a840903e2042c0f7514980e600328a3cbbf095a2f928a2c06d0391450e10881c0a2831824302800f08c544fe0bf803aa27b104c200802900460bd289dc65d171d44e6089806d00192e4632e8b90a26f1b842ee860c83730f7c0dc821ca26b0c64138510fa21e0772893c5f70dc2449a899c4010bee08720d9c1b3035e0032898c5ef0d9a1e3c3ae512f862644b61258278838b08b41dc83db082d070e0e2800b0385447e373911e9493291c52484168cb71b9c32d4a8b95162a2420b512b8e5a0fda894c64d0c6d10c6218800ca24f190c270512580ce0292891c6f10ed144863758778a21f17bc38687850ebd075688781d4a23f140432d47418f0a1d023b2c6ef0eca17ba88ec5f309b51e3e3c8878ea23700ac13d511984f200a423043f58aae169c29087410e861ba437587770e1e1a341fa81dc947f0e248034a3d947e28f420b4b3596662cd420b5117845e441c3028416a22b0ff415b4191845e064210bc22b042d444e2b384fb08c544462578428a21f1c4c1fb86ef0e651fbe115822f0fdd44367e783851f81442e1ed8398a21315ac8834a91951e2a4420b5107845e065a882c22b07be085a881c3b321f544062958514a1ff1b4434250fd8da2192287dc6db0b5a0fdc0ee872d21f31e1438650f78dbe194487ac3f70ed61db439850f38a5e15fc2f787510f221d723a5c7910e951cfe3c8873e92b70b1c12248fb8dce1b8c370896112be18744ad48f98c1217fc00c800d001e128a479c6e70dca23ec479860f11f143c61638288a1df005c06c50ed83e606aa875c1f5035543a60f9817aa1cf0a6c11d50e5839a06a2871c019001943861648284a1bf042400650dd85a6092286dc3530cfd436611e90d4a1af111421450d58dca1b8420784010cfa19fc2a38352a1a7073409150d181ea005c867c06501b5432e03290caa19b121c23650cb80460032864c4ad08dd431e37286e10a8619f2862c01f0019430e155848b2183073404550bf80ca005c00650bd80ca003285dc487083d42e62a28516a16f12b421650b595ae0b2455b50b38dce1b841758642a1630b2414450af89da0c343098650a15b1824302842f08b1) (ReplayFast.packedGroup 6 0x1b5c20485ad076616a438686e90e5a0d6c4a28207122e0d9418283f707a20f34048910b134d081e37086e50dce27bc02b8053137e1f84183820686b701a42098409056d081e37386e10dc627c42d684ef0dae156c112875f0bde172c4f1872d0dee0ecc302840f01e603bc015802f040e207c1fb910706b6059c048470380f6128a37fc3670d12062c3be86fb8ece1c1a35ec0710d79154630985508ddb1b9c37082f30c851b065d98bc3095a2f5a35ec02100191a360b391068b530ecc0ee4557821a144a09cc1390e3a2e642258ba082671b9c37081330c1e1cea099c6e70dc204cc4df43b18c220ec2275c2d70eb904ae095800c87eb1bb437d41618c0a17dc20a840f080205848838017043d0b5e3c8871683ab1e1c3a141358dce1b9437186e10c1218142958673065e04d45d28b2d17aa431c5db8459088a27044df8611047104d629586e30dca19cc09a80110056075408a80510dc217dc20a841308121004096829b0f060afc15b873d02160424095812700f6029c10d871f07ea088c275861d05ae208c44589e10ab20d9c0c585ab0e0a23e40eb44eb8dce1b8c37089f113ba222440f85a90aae0ecc1b3849383161c0c0ee42d7844609f4028812d0dc61b8436b861d1046222c4f0855906ce062c0ce87010e0e26b437986ef21b20a2c391877d11f61a3418183d50c9a0b5a1fac6e70dc61b8446f861d11b90c360c6810902ed04e638e844f0dfd04b637386e30dc204b436089f0826b075408a80510dca1b8c37086d70c121814209840f0812100423184eb222e04c408486bd061a1f7c09a81390fa618744f989c31116124c4f0860f044a01ec20c83f48fbf1b9437186e10ce604dc3e9861d0c421e0c4a547d38dce1b8c37089f1025a1e0e39e800c861b182430284630dce1b94370830d17aa27bc4df873b8c2a245a35ec413081e09ea275c413081e09ec304860508c61b9437186e109da0c3430e89f31386208c1b0c91b0c1e0d82186c6090c0a118c37286e117aa2e94516844f026627020eac0510dc218243028413081e075418684eb08c604c435e802904f213b430e8bd5174a28b45a88263089e241a35ec30d03aa04c427580510826103c13d86090c0a118c37084ed0d7a187439d8bd50267184448341318dca1b8c09981310ce515460188a2889d71b8c37086090c0a1054209840f09d6008c0138105220e1f8c41186e30dc21b944f986e713e2182430284631386183c0178a2889d71b8c37086e513e61b9c4f886090c0a116c39d89c2861b1b94370840f0802006c00c90da83ab014437386e50dc61b840ea89f113e6222c27582250b560c3400e8019002e154448d83650c221b8c37085f70802105410f88df0dca27cc36b86090c0a116453d8ba117662b2c4e1820308861de62f7868d22421d82360c621129515461868235803608d2186c1d5000e0004028830d014e124a186c6e30dc21b944f986e713e2182420a8413061a041448d80c7019218444b0864713b618c45eb44938dc61b8437389f10c1210542098409020e0afc3f1894b0102188452941d58012000402886e70dca1b843048605082a104c2078409080214ac09f877903aa445c1388027003e05940b1845b020a02442a889ef1382124c4ef41d5800e00040288413081200f405381d5057e04b637386e102591546302860908b61b9c370835b0aa21c7439d891700621f822a8c6e70dc21b5c4df890710ee26ec30e86110aa21b023bcc413081e1024200801b004a445a39dc60f0e3a2e8437fc44717651af637286050c12116c37089c110422464019871c89db1b9c37286e113de207c48b89bf0c2a0d860198a28825b1874311894482571b94371812d025619ca186c609082a104c207803f101609c20eacb8f081e100400d801916a20d4c5698345012104be37886fe80a30d8427680510e7a1b842048413057e004c00681150dca274437389cf025e242430889ff16520c341b2807b0dc6274c36b8609082a1af40cd81df10f6029c1d981d50e76006c405473b9716103c2008b4d04be0d04514809100320d4a35ec6e50dc2274437389cf025e242430886bd21b22d3235ec6e50dc2274437389cf025e24243088af90bee1054200802500422b2c10d8a7b03ea231a276c6e50dc2274437389cf025e242430889ff061a0d94204841300a20afc03d86e313a617dc20a8401000a00241b081150216042457c8acb0436231c0fb910310f6026409287df00b220741d8c02d14510d8637286e113a21b9c4e7812f121218445c58b29081e102454f83370d7904be02884130dc21b944e886e7139e103c13d83b11366183c5c5873b0dca1b844e886e7139e0144209840f04f609cc00d83b11366183c4ff84ed0ab6102415f800f0e7a003403d86e313a61b5c2fb841508020d8419b8127022a04bc095810900b6272443d8acb043603d42d383b3221e231c1018a7a86c310242098051057e01ec207827b0dca1b844e886e7139e09cc00d83b11366183c4ff8b290ab6003c39e800d0dc6274c36b89690ce60ebc1b083350d1a2a7c3bb812d0dd221ec38691508e771b9437089d10dce273c0288413081e09ec139801b076226cc3078b2908120afc007873d001a042c54f833717161af619a89688763102420982bf0dc201ec01586e513a21b9c4e786d700aa015c3ef881d0452)) (q (ReplayFast.packedGroup 6 0xc6c081445f8392145c2ed821e88bb1174301845e8def13ec2d8860c8ca31b7c32841f18606193a0a3c22d03e105060a3800502811bc62b185d909ea18322d5c01f01ad13ae2f784eb041d1546114807f0b560772284c10d22010ec6035847886c30ba414c4235802601a400641978232169c11a41358ede04b63b386fc81330c3c27880ee80a71b84372867c808f04d437186e10dca04b41b081970ce225b4029894b0e7a026444580470f06142433e40478dc61b8437289f3007e1824302914d1046045c54f860f0c22270c48d804708c502661b086e30dc210542ff84090132028c0f687e3022600342a880558b2e11f2029c6e10dc6065c338896d025a0d8409a86e513e6105430486050bfe104c20784090762014c0f680670226003400e801b08b209cc02a43b18dc61b8437289f30c121814209840f04f6118c02ac91b02661bc2029c12d06c20a6c30485ff0762126403580a50dc61b8444581970ce225b409a86e513e600fc02a89c30c1e2ca454f8233022e246c029882280ab1b8c37086e513e600fc02a8197123619c4308896d0de308cc59443b185361b8c37086e513e600fc4e9891f015e18845ea860f0c22270c02a891a825b04d437186e1082a17fc2048305025607c44a589d3025a020c44543618dc61b8437289f3007e104c2079141024e003c4e1882304f60d820cbc409026a103c37186e50de104d630485ff026a065c0958499002601ac37b41978dc61b8420a860908260ec4011801d020a065c3f143b187621b8c37086e513e600fc3048605081e100422c89c30272183c00d8acb169a2e2c1a9834513010ec637186e1082a1824209801f0032009c08283b10fc5154637186e10dca27cc01f84150c1217dc209840f0802065c1d8801b0032005c13984db043e246c4ed88df0c2202d453d43b1807e1b8c37086090c0a104c207827b08c2246c2a889c2832f1b8c37086e513e600fc20a86050826103c0148027003a09cc0cb891b0762208a37bc10d0019031e03380c68de715140b9412d825a0142378c3370ce51bbe3c586eb8ece1c4a374c40908020e721adc35b110e21d40d1884086b70d6c45f819f13411b5e581864d15f1194e37186e10d61191e08890b889db13b4323838907162d62323cb77070a2e522adc6f10e3513b65708b07070e2ba2249d0f50ca510c601f86e50dc226ac30888fe86b706840ce88d8860b104c20482be840f0e2c14340918dce1b84320403f807e17fc04886090945024637086e7082a00fc2ff84090122222409a81f0825b04b45294091812200fc095c6090bfe128a048c03f0dce1b84209840900a20afc4a2812d0106294a047c0170085011603b800c808701bc006403f8dc61b8437389f10dca27bc048896b008a00fc021881f06ce157c03d86d70d121ddc374870d02562224047816780ce044c006412b844e16b408b85a8811f011401f85ff082a10240f6812b011e04d2048c09102ce1824302840f0812118c0158207066d08d61138492840f1b8437286e713de010c40f855f044e1b5c08a86fe82cf011401f804300be13b2048c091022a1b8437386e513de010c40f855f044e1b5c209840f22361bfa0b1c10f01db019c00640cd8ef61c12064c609082a104c0668104808b104c207800f04f6003c0218044818f004c085800c818b1cbc1fb4091881e102419b4045a28213b2020c27300b100fe37086e70086207c0038045007e008c00f8021018e03244af89d90c8e010455f8ab315ae42d42568ac3052a026c23d40418dc21b9c0228043103e00fc06288dd0042007c2078401012100fe37086e50dce27bc30485f7082a104c2078401020a006400d8041007e087c09988dd01222b2a022c045046a03b2098c6e70dc21824893864681db011437086e701da04c4456804481db104c2078862808b1b8437387e10012001c0008043103e089c03d8917005a0c2c0b184ed02ce1bac37c80f301da139c05889d9086201120b3c02d0dc21b9437389ef06ce157c11386090c0a1c140c4814908c2002400380010dce1b842fb8415080210c401189d9140e087c05a88dc82c7010c000801d00c60586304860508b1057e382877b0df102460a58353012105763778746826304e44df40458dc21b9c3048413082a04143f0860509de116c4df40438dc21b94021804502c6059434040458086011437086e502be05743404045824e010c0a4807b0dce1b8420a840908020034034806500ce01ac0229133111223740b0809102ce278c2e581310dc61b8437389f1076616b411286d7081210040ed870b0e261bcc37787170f16082c35f83cd0d260e7c4d341618dc61b8437389f1076616b411286d70bfe17dc1e8816103b61c2c38986f30dde1c5c3c5820b0d7e1714349859d13cd058637086e708121004098c19d0732269a094c7910e4d049e3028415081e004c00781988087104c20784090802010c88b40458bfe10542048067011e04d40f64043801e01ec37386e10dc627c437289ef0c0a10542078195022a04c4093800d008601140b0803d002e245c09988dd0fc20d944ff8acb14f60c2c10081f522062be40ef8888824f10542078605032a1b8c3728129024e19ca098c415081e18140ca81150dc21b9c2fb840100ca087c46e820702622222103c22300ce01a403d86e30dc21b9c4f886e513de) (ReplayFast.packedGroup 6 0x16640898514920f0b0448349dd895a11aa4edcacb158e105a4ecc6bf22aa44aa4eac487083e11b428c85730a29274e19c825493a3044476b49cf8a5a273628c85129393146428749c58a5a270e2cc81130a2d270633786b4937f1804305822d0462126405349bd8916121c69149bb8916121c68349b99b9a111c5fc49b783e605624dac447186d26ce27b8438935b113c48a46fd89fe1bf24d5c2a30111269e296843a9347003c006497584f6093a486c9751e3902be486841a815702bc00180aa93430b0403149939326029a4cac0a70622264e1e082b69323068c060498f8d721b2435749818a32107a4bfc10d0a521452486c43f121925f62b9897b8a5a145a4bcc5870b1e18324bbc37504e525d61c28fd492e703dc05249718c9a18624b6c875087925ae12f823692d30b3414249638ae611ba4b0c2c70491257e0c6801100bd25762b9846c92b30a8411d4957858e0a124a5c6b90c492526225842a928b0ce449dc25904a924ce2278c34923f05fc0ab491b80da08442d545bd872216f2082c4ff020916f61ca8416878b16f41e2814692330de41434917a2aa1afa48ac4870835244e1508908921f111c215490b89ee242a486c8750871242e190865a921309a411b49078672095a480c52d094a10f247fc25904a523ee179825291f3095c47ac2c1050923ce36186b491d3039404448e7846e237e14288dd84b20b041294875894a11aa3c8c06d021e43123c2c0670216077c0e3477b891611aa3bac6130c4d1dce257842c88bf044c22f47718b7e43ca3acc1090eb11db603a88e68ed3089487d41978ab2065a39bc07510e907c636f81f08b5308942d4468b8dba1a2a0edc22503b5076611281d883af08940eb41dd844a0772366c6d90d991b3e36c86ce8d971b6436546898dba1a22079c22901e503be11480ee8317089c0c54187844e061a0c4c22703111afe36d86be8c9f1b7c32747158e6e1c52390c76d0e411d863bd87608e9b1dec3a647438ef61d0a39cc77b0e711d8e3c287628ea71e143a947298f0a1ca23a8c7910ea1197e3ba865e8ec71dc432f47618ee6197a2f7c7690bdd1d7e3b185ee8ebb1d842f747338ebe17ba398c75d0bdd0fde39983f68dff1cc41fb457f8db6170c34b85a10afd082611182088417088c105420d84460832078c22901e1083e111820e813b027437f46fd84621bf204cc229013106e611581b8820f08c4083410184620402082c231020907b611681ec820708c408141eb845a07aa0f4c22d03d107be11681ee843f08ac10f421b8456086a32cc6e70cb1195e37386568cab1b9c32a481f8dbe42ba0ccc22f0331064e1178192832b08bc0ca42198456086210ec22b04391b5637086d48d8f1b8c363481d80ee11fa3ecc16116c10c3600c830c8fa71ae435a473587ee17bc89187348e571cac1fb478787ee1cdc39a47478422036238dc4d5004610f2329c06501ea02a230ac10f04224512271c06d0f0d137616982cd1f850bfe27185f509b90be617c83fd05fd0c16050800c82c3221c37386e50dc61b8420a86090bee100486c816116822ecc30a86af0b32165457884d90cfa151c55f8305043e29bc40e81f50fa6232a30ac1610fb10c1620a85f70826103c200806f05d20084182825301b6086c089800d009609ea0b0c6e50dc219f42a3852d110e1b8c20a86090bee10040b086530d5e43541cb85950436136418288dd14fe2074216430580de0ba401080e082c3058440f8bda82c317dc304888721aa0c14270871b0dca1b8433e852d0cfe102420088e900ee21d41ce81610532092c3a388df0c2923a644388dd91ba10b2182c413081e1024200806f05d200841b0829504a60e74089830504f51c6e443871a86c301bc1b048e788fe06f407048df896a2a0a182c00d001e0c1246ec81d095a29ca463c02502f522b6174802104ad222e03780e09113039405f4887a166435243dc4150c12104c082800f02051f4e5dd864d176d185637387d310f6185430889b490f71b9c37289d50c2626da43bc263048d21d62cb847e90c71b8c37085950d5d1d66006813702e51d1e3a381330c5a1d62405c6e510151f4e37386e50fa51d663a386e50dc61d6434c88f50c22264a40ec87510c62eea405c80b103a23a430788e490eb12cc25a8bae90c712bc5e64849812a0afa420c6e50dc200fc4f5861112251d9e37386e3007e279434c899a8eb3243c30989b88aff15fc36687590ece1e52411c0e301b120862be846e8fb31f645df480b8dce1b94405481f8cba2e2a3f1c01f0fc51f36541865d14cd1d1e09986e70dca1d1c34c88f3134618544c247478dce1b94371874682671b94370803f02661f3430989c0903b1844309895890172574473861512ad1f8e087821102f51f8631886e70dc2264431789948fbf1a5c23747d98cba2e023e9c90b121a183c48047cd8dca1b8409989188f0f007c10880e08f0714b4216474793da245430a89bc8e7b1a9434f80468e771a8c34e80468e5f2f742568bb68e5b1a544cf47278dc601444c6869713111c8e2438aec8e3f248c38ec84900fe1f0238dcb9117c91c5e15182868c67111420d46318c6618c401f471396060e2c5f2470d8f9a1f6405c87b48e0f02d405b889c8e0b014437386e3138a18b4499861f138d018e0fa80c080c3018c00080608dff04ec1e081468dfb))) (q (q (ReplayFast.packedGroup 6 0x2c94150840908260adc09c86e70c12181422c86c113fe193449640478812104c0b082b701a204e437386e305ea12b48a387d916420a840d980470c5a250a0d9c05301a204e40d986c08863188c20ac4990e090bd6204841302c20adc02986090bee136406886e70dc60bd4559893f127a187423542f593e611ba068c053178e431c397884101a1093621f841c82732f740298bcd0c1217fc5d38499090e431c5d38bdd0c121814209840902c2116453782b7135e24aa098c02721bd04ae00981df0216051201fc03f0c3a011a029c05310c6034689d8be08123005c89c40538e7a218c204840100a607cc20a80908197097c12340918262024439e812b019618bc326828916d5032e431873d012204ac2008409073e1b8420980470c3e0adc494409180a607cc39e809110c61024200845f073e032c23880d103e6117c095c8630e7a13b2068c6e70dc6104c20489a51316188c15b8926819707cc22f803f07b2218c200873d08120e7c23284ed007e1b9c37189a50afe266a029c73d026218ac04880530dce182430285f70826103c200824d05ea10c423a821f0436032c06a84cb01a2015489c812b001e116c13d81391016240a23ac73d10c6102420084150dce1b8c46d840908020e7c5838699117110c612681310c561b5c17a81310c5e1934218845f8e7a218c2048401082b01d42cb8113082910c639e81310c56024402986090c0a17dc209840f0802087c10d80cb01aa132c0688055227204ac050800f08b62dac594827b0542202c47042f58e7a024402986e10c1218142fb8401007e011c30e861f00a20bd410f821b0996034489c812b0142003c22d813912610bd601f80470c3e1b842098409056e225a126c73d00a6218c37085f7081210040cd821b073e093427688be849b218c200873d0812066c1cf80530bee086c09886e7049a13b445c424d880210240cd839f0bee086c371864d17b62dac1c58695117906ce32689a882630244218845f012204c423a81b300aa1b9437080b10e7a1ba438982f50f9a093433f47cd8dca1b84006850d0cf91d9e00d800c8e2702c43738609218e449a374c5ff08261024009887b03da11ce15b80aa88bf04c42b981b300aa014c43184090802117c39e839f09da104c20482bb0c1202c408185ff03de1ba48758aff147611cc57046e98826102415d8ad3156e28dc239c2a30e3d117e04884318862058453384cb14fd10c643181b300aa13b48638091130e133c3e6413183660154048805310c61b9437084130812100423e807100d601dc15d839f0862132409882c105ea19fc276824b05121d9a218c5f70802086c56b8b0314fe07d4389405580ea01520d9c091090211c421881130a2a14640d984cf083e2e9a20ac39b039106ce30485ff012211c408984a30a2e11cc02986e70dca1b8420a85f70802087c22f81c1013e06cc2198161224e19fc12682f488630244238805310c61b9c37186e10c1217dc204840104361ba40b0839f09da10c4058912705820a245bb8ae1156e07d43f0443181221ba423889870dca1b8433f8863080210240b0839f0122133c0b086e70c12449c5418a7b05ea092c2184983916a22a40a787f48dd3014c2fb84010436024423888630812299c2658ad7160629fc0fa86e9073a1c4e5f286e30dc20c145b987130fc322dc45e873b8d2e22fa374ca670122132c53f8b0310c6014c56b84a50826102437482b713422ba2048c8630812100439b80910e7a0e7a182c077052d024604888630fc2260c39d816115d228a4182843c8e771cec5bb49838fc21cdc431827d09d91f8602985f708021cdc10d80910dce1b8430486050bfe104c57887e1130a09f417b82fb004201c406c847f08f6128c07a8097001a143421e845b0272260a4c2caf10fc2014c2fb84010e6e086c04886e70dc2182430285ff0826431c0b087d905ee0bec5ae802100e2036423d84a301ea116c50c84471307260c4c243058826102403b881d052e11ec2868305057d2bc604890c7130d2bb6286843c95d301dc14c498797ba05845b98b31129f0a8414347e18fc2253a4c1c9830c5a261a029c54700a526c615b80a4935f1b9c37189af0c3e26c2565c52d08551bb637690d916892b0e014843a957f009c2a5843a9567104c207840908022f8459a82a116ed2a7e48b873287af1d941eb87950d9927a65e8848717551c8e3918af493531a5401f48418dc61b84420491184c20912420c9630d5d1d9e5b5843116ed1cf6863816088631d9c218873d108123f600e89a28ecf1b9c37286e30ece1cf434b89a51352184447e47678dc61d9c4f4861112221a6447b49e98dca1b8c4f48699133929be5eb844517750bd637386e10826100417b82f5099e1902535c259046d299e37386e109921902514c4130802008c01482fc944709841234a1f85a6091250ac01d140f0044006416982d2086a4aac2590c31254e03983970531253e4a786e70dc22554316895294030d4412b49ff97862ebc2228b9c93e71a6c350804693e3006c129480b84a6202c4f889f290172c2c5948b31161e0b2440549f393e628a41308a1493e7097c1348b4c93e3003c02e43bf83d607bc1df814293df16dc1dc81ee93db16bc2ce49eb80e200324f3c02904ad27961f4821c80af015c1ba819893c7159c2b0843493c329a4535860c93bf) (ReplayFast.packedGroup 6 0x10441ff8a3d14a6280c0088a3314521fdc51681511026141c408811d0471294e52383ff082210342038a3d00560054524c239143308bc116832f02720502446c22b045e22340a587fe8f770014000840d046208ac203841107fe08bc5208a1900c2280c51e825f0f7622343ff8a3704820ce40a58171146928ee28c832f028128de0008003046208ac51b4a2d845e08ac3fb8005000608b40e08815033e28e23e8c231045e23bc404802d0fa128665208005000208ac1178a19146628b419c8171146a0d145224a2d84b200040018231045608bc516879d0fee090c51bc2c10166035c5184a2d948e28a608c841c94331034208801104e127fe015840d046208b4208822f0f4e1fa4016884513e644b442fc22f045a1fa4115882f000a00040b8885f029628d24f9c22d045620bc11887a70002000c06b8851016628c24f4c44f088a288206fc37106d2095206ec0dd000e037a15ec06d0422185408781bf0b66051a15cc2b9080a0af24ecc05f00b2158c281841693af12d486b49c7861e13c4328415f86ce157c0c4815f01e1083e05983d5041d26ce24184850eb926be1b5912e93530d9c34449a5803205ea4c5d10507be08742a085d70a2d261e2b3856108752616014806505de035c1f289e692f301c4265847a928f447c4d9865a91f7008447d4943899e11ea4a0c47d09f2174c270493d927a17862f084b3096a412a2f0d059095e41421f6c3ed0bc2087249fcf3d1e7e193479d493d9bae373c2568dd08b730dbc1d143c38b720f0a49bc65b0c850fae1f583e115d124c61f183db15d10f0e1e186c707760a5a18bc649062e196a497c4a1103a24b621c843d0fc317443f0492b8c9a189a494c4890835249e1608294924b122420f490b8b76051a482c44f08352406014843891c3039401c489780420bcc12b4887a09a111c821487b805210f2250c07708f5127625085fd0939218e2ee86d49093111c20d48418ba6206e2ec85168fbb01bc174836180421f741b048198b2a145a405c299076e0a52190c2db06420c74129800705291f862b1857e8fb700a43ed47df871e0a5a3edc2530fb60a623eec2530fb70a541ed836b0e791f362ed821e8de312cc237434980d20afa0dcc2eb0fb21bc41ef81b9043e0a54012825704a60d2439e46f185d61f64378829907ca1f323ecc5df0bc219223e6c07304391d1e25280e301b51cf618c83b707451c9e01087268e5f08c4115872785d2035a391c259087e0182389c39b037d1c1612f82448def111430c46f185d60a64003825682c700640b146ed8ac21ba62ec84168dcf1b4433e46e58c86192448582528dc70014000842b0076091c296817d067205da370c59508f91b5e243846a837b0f7c2eb81bd04351b0618d88488d2b0d14123465380ca03d40078283014e18c61e081ec8c5f01c423e45ed8bce17ac2f68699079e2762316c1110a8e144a311c3c906aa44aa1e1c3c30d8d15c62b88377033105e62b8819482eb05d400481788c1b165423e800b0a291826034829507ba0a5a302c5b30b6e14522ffc5b10b6a14522fbc0c11202056201fc03f12f116f601f85bc8aff00fc37b44ed807e1bc20e2c03f0389105e01f860c874700fc20b43a187420fe41d144758a5a109a22fc04711ad10c60cf8872882b044c2cc81c08827248c425819d1125103e20a884a8813209444a81a11121100644987c305eb02d4235418181ea016a099c397052d049e0ed809907ea1c42069c1810e690326007816680a70e2c144405180da1d1a023c99f033a221201fc03f008e014c02886ed14e5014602986090dc21b9c02386410bee02c486384da807f011c44386e10dce011c32084a508d61b8437380470c82129442080530192102420982b700a2034c17a86e70dc2011c32084a500a61b943718821024e121c01f872317422c743ef8167054245044a189470c1e24ba093c6e10dce011c32084a51042034c17a86e30826103c5d28bd5165a2bfc0b3800f2282049c516827b0fbe09a42278904824f104c207800f228209ec09940c993d22f82028c2f516ba182402985ff0932117c5b786e70dc2011c32186410c0a014400781270192286420084750c3e206421887da88eb1b8437380470c82190c064860900a617fc24c86e30c0a206c3ee8431805e118c4d744019432102420982b70f862004017841a80a30bd4028816701a71b9c37080470c86190402986090bee44f406984da80a3117c02986090bfe17dc204840108622b845bb859d073e15f424c86e300a2272c34c872688bf2dbc2438b5c88631b8437186b10812100439e8398882b067c44942f585ea1b9c370804710ea190217ac413081e102420082f50916292424382f5974a12245294283801e194a0d9c48b126d0586890875c8273146420e40d18eca1df43444047a18e034402981390dc61b8402386b106f206cc31882f502c20a84141416182c22da425687d885eb2c942568b20836710242098161056e014c30485f709b2034437386e30bfe06cc49f89d70c4212644e341b38812104c0b082b700a618242fb84d901a204e42ff84310812104c0b082b700a618242fb84d901a204e437385ff127a187420a40478812104c0b082b700a618242fb84d901a21b8c3708401008e2c945b48bd1054206cc49f89410d320e6c49241b381a2014c0b0804716d2)) (q (ReplayFast.packedGroup 6 0x8b4117845f06fa19dc33a817501d615dc1c48779029e067443f886102a22ae20a7c22b045e05d445588d1029e2ae22bbc22b045e180420386930d8e08c4110822d0c16104445b87d5133e21b4407899912de1b6c2d683b30aa6172c1ac83d10cb6266c18784f10e6903ae34985f907fe1b5430084070d8e08ac110822f0aee15ec57a87ed08621b6c075819f0fea260c45a85530a671d743a6853281d71b6c115822f02ea08c4110822d105a1e9442e886b02960d641e885530a662b3c3a7874b0d761c24395873101d6062257ac22b045a2be21bec45f0c02101c34986c7045608b41be8af515f3068c0d0869f107d2bd634985f907fe1b54118822d10e22bd43fa819f0f4a13c4273886f0c76219a57ac7ed0abe0d9c30084070d261b1c21886db0af615dc578c22101a122ee118822b0f620c3c45c4871845608b445d819f10e110c6115822d08611fd6118822b0f6213c427388b90c7622c23f6c22b045a08bc3f3819f0fe90df63498601080e1b1c118822b0442182c208822f0cb61fb41be88b70faa267c407899d13361b6c56bc3b306ce157c1878ad7025e1c243c381fb03ee0e0e04c81cd030d0df6118822b04420df41c18779033a235446b87b715e2234a3f6c231044208b4117886d110a220c3d587ed11020df41c18af18db60d9c2af8ae1861e23c256bc77f0d111fee0ce85ad11ad1de6115822d045e1fec0ce87ec8e5b1b741b3855f0ef11bfe30584110cb5117e115822d08be0d6a352c0f107ea1bfa22fc601080e1a4c363845f15ae1cb222fc22b045a1a9434c845e95af08ac1168697086310c445e4ad395e628e42458afa956f002400585950dc2143c2da8ab3930e105a556c11d083d26c62088407045a08c44d84a8386220afa479c5b111e529fe2d9863094f70a7c11b4223844e088c0888aad16220d140a94a73844a088c0d34a6f8ad60662533c2e904a52926166863682df05bc51bc5db043528b618d810694530bb414c4a19887613d421e4a03877a0cda4ffc47d09e611fa4f9c5190289278600280032285253608985970a2d1bb614d8379052d17fe27985ff0a2e1bb428a48eb8022438a450c00f217d217e1c983eb0d6d214601180d8908b0014053481785ee035a40ac2ab046d204e36886409023180430585f90c0e278403d800f08c6281422781d6901b0bac3224809846208ac87748078c0e08c4305822f08b20182401c23104560bb426780dc8fef08c4115802309960362120c01d0c0e08c4305822f08b2090403047e98a8610f23ebc54308691f3e28986670cf91e9e118822b045a001400487a7014d1eee5778447141d1e9e23880d88f3b111c0eb4711941a1c3e12f8aae8de708ac11781110de501062068231082208bc00780408df32f3c32e8b848d57295c32e8a448bc72d0c512896b164516a6118822b045a035c06e800108e2029a120c40d082209ec00d827283af08c4116822f03ae1e9c3ce82410232045c3eb86710f9d0e7e06680c4848310341208013080e0ffc2088a8b001e282454a85a904d22a720ebc2410026003c37c8a0903ae00b4203840d08220ffc545839f152916a6203840d08220ffc545839f846208b420d84810f7608da0ebc24100261be4116822f0fd2178c2d386f903ae08bc11587f7045a1fa40cf819d101a20542d4824100261be454a822f045a1fa411587f703ae066c0ce880d00060004355840707fe08c41cf828b0156120420d46ab845e08ac3fb823101ae200c0598a588b531aac40b85a90dd61e2c40341d7845e08b43f4824100261be42f185a703ad178e20e8a9483af1be4117822d0fd2075c38883f50e1e1d0c38582d70482004c543822b0fee0014001851f0bc617a4404820d07e603ba404c22b045a07042cb8a9b0ae608bc3fb80b508dd201e34986ab102e1ece1d986be8df3090437c8013001e1ecc117822d0fd2201c08e841c900f1034203822f066e201a3ddc29b01551ece50e8b19007609a45cf46f98482003c0028001045608bc37c8a1d02fe00b455d817106721eec1238b3a8df3000c00080050482004c00788090f651a2e34591210df12026118822d0836120420e80ab0236439a3d9c40d046208ac1168411045e28440bf802d155e05c43d9882f108a09c412580d7101221423d9c22f045628440bf8aaf02e200b420682310822045c3d988eb114209c412580d7129a20260598a5e8f6710342038336848308ac1168a47101209044178a29046208ac12087b3101228b4523840d080e10441ff8a4914651eee117822b14dd09064048a47081a08c4116840708220ffc50c824110261e9c51689fe848328644048231045a090440887a68483202451b8a2d13e629043dd885f067209024ffca53147927ce4048a19148e08c411789ff1406018451489f30496217a4ffca19101227fc408c81114cd28665198011140627fc4098a1894df0d440b84a49949228f250cca330022280c4ff881114320cb45224a199432291a533ca4b1489294e20e811b0471292e08b832c945b08c41178259005a01845014809800208c4115822d045e1e743f487f70f7620444048351146a055c296843b149610a40008003046208ac25280b501b228c249dc4a501b1204e0028003045608b41bc819d037e28e2408c7bb00020ce449d8001000a08bc115833902e228d4523840d080e) (q (ReplayFast.packedGroup 6 0xd9c066822b045a00b441685a3044204b4068412f8e1204bc35d412d808e0314438822b045a00b441685a30fda03ac2038601082215e42e088b1025a22e40a7863f0da21b1c5ef8bcf0862187c57482b70811053e2af822b045a20b42fc83ff0daa1ad4336866b113e26a4459811722a504b630584110c761962062c0cd045600b4023822d025a053c06285bf0b8622d433a835a819b08ac016860b08221b7c066414f845600b4116882d008e1fb42ac8553116622d433a835b0dfe22ec0a786690cf2198c44f88a908620ebc08b835f07a61da20a7c22b04621ec4116882d0c16180403d807f094622ba096c22b04621ec4305841101e713c406640c5808e08ac116802d105a168c110860b08221d9439985ef0f1643e43a0812f0e120314066c65b11710316023822b045a00b441685a304621ec43f680eb061e08ac11887b1045a20b43d988bd0cc61994459889f06be0eb436d8520805b101c30080c506fa00b41168047033e1bfc43780c501d61acc5ef8be30c9a2f62016c231045a011c0cf87a50dfe21bc278822b018a0d6c36c802d0b8a1fb40758221080e180431586cf0f2a1adc36384310b421d942af88710f2645543ca8221045a168435f8765075e156442b866910d103161168047033e182c20880c50cb621ba062c02d045a011c0cf87ed01d608ac11780c501e6033443886770cea21740ba814b0da22b62066c62b046208b40cf87a5109e02cc278830f0dbe17143f682210abe03343b287310e4a1dbc16b82d90ca2083c308814b048d03ce023819f01e503160168047033e0314079c0f310e2033402387ed0abe0d9c118822d033e1e9427886df0b8a2bc2079c3ff045a067c3f6840d0456101c208822f0cee19d442e817502962b3c56a864d13b50316118822d033e1e9427886df0b8a1fb4110862b0c7e219c05a80cd018a21c433b867510ba21ac0a5855309d503162af80c4819b08b42d0859f10e619ac43440c5846208b43d284f1061e1b7c30382210c161d9439885ef0ede1cfc0978651097203c4307842100561184432402d846208b4023819f0f4a1fb411583f307b207ec0fb83d507a20d6c427885d08be19dc437887109e2057c016824b1085011e062860b082203cc11780c5101e03344ce855f06ce0674116886d04621f5411588b704420c3c2788ad7008e053c09683ad0cda259a0a7c22f101e08c43ea822b116e07ec0fb83d507a2057c4a8896f005600b44d788f6825b053c278830f0e6a0fdc0e881d3025a1bec04c81f5030d053e18781ff03fa07e41fb812d0df60e0a066c19d018a08bc407822d04621f5411588b701d6053c066835906be25bc4b386ff0cee266c1ad84f10b9e08bc407822d10da08ac45b82210cd219944cb80470b4e156454f419d818a182c20886df01e7196c4cd40cd818a06740a780cd04621f5407586ff01e613c44cd419d845622dc11683d907a20d6c33b896e829f08b4062886d045622dc1d683b312ce199402340f3845e203c116886d045622dc11083f722561bec8aa80f3132e169c2ac81190e6a07e40c340f38cc6011c2d686be819b08c43ea830f0dfe266a062c0eb046208ac1108779029e06741d487b7018a17ac2f385590abe233c46a80f306160d8c066878686c708ac1af866911490c2e115878d0cc61d2a079c22b045a0f241e788ab0cee0d6a062c22b029e067411887b707521de40758221045a0314447802d06160d8c1f8835b0aa2234c36f84f1073e0f24455867711aa18442bb868b01e515de115822d080e104403d807d057e10221cfc363061600b41fb839f025a172a2a8c23104561edc110860b0822196431d845f1192037444e84e70e0e0f2c4fb86a487e31de41b18231045606743db830b005a0ea4110860b08221b641e7839f0f0e0fdc0e68797025a03cc2f284f10d9e234c3158658818b08ac0a7819d04621edc3bc80eb044208b42bd80c507e20d641b3835f1156235445286ff11a613c433b835b0cf223442e486cd0f2a1d9433287fa818b053c0ce822b018a0f2c1e4889d1156092e125840d082209ca22fc60b082218f432c40c5829e0674118822b0f6e0314066c30f0aed03160a7819d0456117c452877904621edc110857b0752031406683f7025a1b6c37587870e921e343a6866f119e169c290445f8442053c0ce857b075203140668779022e117c0c545218232154420d85208e9b053c1d4819d01d608ac3fd874b8d7e235a36dc02f09de1aee0c585cb839a03ca2bdc22b0dbe15de37f88d288bf053c115819d0ef208c43db802f118200ac303860b08c5053e3bc840d046208ac110822d082208bc41c87ab079a053c442845f0cca198c42d814110fa0e941af811b0ab227e41cf88470dfe220418780c5019a446c0c5439f805a0c2c1cf818a88bf08b40a78885045620e41e687790c161044441865b1102117c1d2866d10b5117e11682310f560c3c2af83670dba08843c3877f13510df635b86c6829f08ac1168839079a1de41d5814f11060d9c2af86db045a08c43d582210c16104432d8ae11101053e1d586db0d7208ac1168839079a08c43d5877901d608843058411029e1acc1ad8bdf0cb62f64440864d061e1b2c3c9879722aa1e1c35f835f0b4a216c334887c829f1ae4115822d10721de4075822f0cee19d4430817502961ad456c40eb8456) (ReplayFast.packedGroup 6 0x10ec21a8009094a258c28b43ab80d243fc15985b90dcd0ea60868234873f37441c1c4871ba90df6222841c86ef0de4160829886cf111c20e42b385661f7a1b1c2c10c910d7e24b841686b71f8423f4359827a44240a2434783960a6c05642df85620b7c14a41838452060a187c3a50c450c2e3ed89e6808f0c3c023409987a2026216cc00b0f4d0b5e03585a8857704244754163801e058a0c0c00f030109de2d687b284eb0084533424b84ee102c13a420f8fba225a104c06f0e5d07fe1518284837308ac0dc41fd80de1c9a0fdc2eb0c91076e0128a0082df0f940b741d780de28a20e9c0270de5074603887f6826701cc099417986ee05e202bc56f00ad02762db809c8387120423d41a1889e10720cec375032904d603b847c81df0ff42058352808f13c40778135008d061e20386010d521b1a097c02f09de04bc2f74183861e13c4249414b85820a4a08bc06b08f903ce22c805a81a3150c28b40cd899e11fa04cc14b06b20d1a023c30f0c9d00b6115822d038600b457d80f315be0334079840708220adc08b807b013200b4115822d0386011c11880ab0f821f243d08481079a171406885a30752076c349870b05ae1d441068583018a2c04093c6d10d6d045e04c802d045608b40e180f315be2bec11884070c1618042088a3905760a8c08b849f15a61f0a08bc22b045a070c016809901e6104420382bb15f62b7c51c82a304621f043e480d10d261e841d485a3008e1714117879b08ca160c3ad871503b2045c08c87bf13821f1a068c231080e18043638b050d3e1f2a04cc02d045608b40e18afb0132034457980e900d628e42488aea81d3120423e4099845608b40e1802d15f603cc56f8099019b0a8456d4099805a08ac11681c3008e2bec3058601019a03a4579849f05ea01ec52e80650132283c43a8808813311b417a89fb0b8a18a431385a1044208b411784f101321bd41fa82d70ebe0824106818307de0f3409387e6830b2bac303860b0f76057e22d81d681d308ac11681c3005a03cc56f80e914ba0a14038823104560b0406e80d7099e008458082c915b903a6016822b045a070c0798adf008e02cc14240cd805a08ac11681c301e62b7c02389fb0442101c208822f02be28e415d884b100224d449185a30b8a0f341d480cd15e6061c349862f0b0629743ad875301ce03a438a87870e6606140ec4187880e18043638b050d3e24e2066c46b019a0a120afc231045a053e203841108e503ce079822b045a070c0168afb029e08c414d80ab14720aac56d40f3845608b40e1802d01e603ac0af86b5160a053c0c3869d0d3626220c3c15f0d6a00b4115822d03862c140a780f301d6263435389ca82bf08ac11681c3005a2bec07980eb0d7218a20a7c0f3025b182c300849881e708ac11681c3005a20740798afb16022ba416084a522522bda079c07708fa120440e822b045a070c01684c915de2bac3198af681d72bcc068cafb090e2baa062c4b308d5011e06880eb0da208ac023822d038600b40628afa81d71adc068c02d045608b40e185f907fe2c1406880eb0daa03cc34f869911b103ce39d88b681d708ac11681c3005a2c1457d80d1008e187c30e84070c16180420880eb025a22dc457889111321a5c07988be825b08ac203860b0c02104434f8699118a225444e88d901e718fc24c881d056d03ae115822d038600b45828afb01a2011c30f861d080e182c3008411058203cc34f88c501d62252079c2c1045608b40e1802d15f60344023861f0c3a101c3058601082222bc44880eb89322ba415b40d1845608b40e1802d160a180420386c711ae1a9c45e40cd858208c411584a50199011e208860b0456180420380470d8e00b411681c3160a196c45c88d30d3e236a023c047005a08ac11681c30fa6182c208865b01a1033606e80cc81a308ac46d822f0ffa08b4336866b114e050408b8a86818b2c043268af6808f08b4115802d0386011c062883e819b02dc52e40c5845a08ac11787e50cda19ac41488350282046c5434047845608b441c882d038600b435c869f0d6a2c12016c22b045a101c30080eb008e00b40d181a1018a033431580d106b61adc1e786c70d9e20fc3c985a10756245a068c047005a068c0d080d1019a0314116823104561e7c37f883b09e21b7c0758221080e180436886c7107e16841d58a9e81a308b4115822f0fca154c2af88370cea20f2066c0c5045a011c01681a3046208ac0d0879f0dfe20ec278830f0dbe08bc3f280eb0442033441f85a107561afc3c587650ab2154c2af8835106e20f4334867510520d6c1af85ec819b19b4062822d008e00b40d1822b03421bfc41d822d045620a4118879f09e208bc3f282210cd6198441a8141107a167c08d8aa30e5a193455340c5808e00b40d1822d0456068411787e50bf20ffc2df85c3106e0d6c06286d50cf620ac35a866b0cda20d4414814102360c9454940c5845a011c01681a1034608ac06283ab074a20fc3368828818b00b402381a3034208ac11685c306b61704419863f104e0f2c315822f0fca16fc41b8675107a0d9c118879f0dfe20ec278830f01d6088487b860f105e10bc3688425177900b6118822b0c16104401687b101e608ac01680470fda08b441680c510e2157c06685a3044203441ad85c30eca1df44d440d1808e1fb406288710abe))))) (q (q (q (ReplayFast.packedGroup 6 0xa14143895704b220be1608253221920ae32e87fd001220ac4178335047608e412c8261106a0e14150832d13a63f8a41ac00b000a26c480f873f8b961b442ca873e905f39a43d28e489057386c79387b71e8d209e0868009104e417480682a1046e0a14143895704b20b04129890c904f197441388299e8a40643d2907a904f002c40787f78dc216543fb480fa06e3a143db90a68f8f3cb47ad87b71c4116ce19a823a875716cc3e3880100160b7c32e87fd16320eac7cf47c780160b7c7c68b270cba0eac7db45b3821a10841f880f30b661ff43e387fb1f9d1f1e21083f101e619743e387fb80161eea3e3c00b05be3f9c59d83aa81e7002c16f8009000a17b4175822f0462181c079877e8b67044c3e385b320851f1e1f8800b05be196c2d98b891e7604442f687fb1da63f5421f844703ea31cc40782c10c861b443e3480f8012001412280bb04b21796071805c8b67002c002865d0222203c413833504760a6c14a82970b660b042f280a501c602fc05d84a503ea11fc2ca8ef8904f002c16f8a9d07563a12407c00b05be2bdc7ae83ab8b96165442f83aa900b0a8447348019f0e1ff622287fb8016070a3fbc48108fe107c2528519085a14b428747f58a46143a3f6c4810c65046e08d81548fcb0a844ab47dd8896240a3edc4b5085916ce002800b092e045c2d980ac8f27002400587928fab2e7c1b08fe08fa7133c0eb82ed08fe1ab4324466f87e2133c33747cb87260eaa3e4c2c112211f1e14c880b0c860f861f0839c8f7f407c7a5838520911eee1308237079e24423dbc33512b11ece1a28a228f0f1e1c23f47b18d9218e23cac4a50f291eae07a80a48f4f1b4432147a585421e861c282868bdb00242f682eb0f370d2c12b47958012030448381588e5f05f4090415b88360024005843f088e111463980f521a2060406c872f07d2175c0ad821a8f2708241b0c2e906c222b23c6c447088a311a3c3c1d705da06f407047658ea6002c23d84a50eca1e1c370878b0852112c821865d20fd1e2e636865d19091e1e005847b094a002400280f5014e06c409281810efb10fc214476f8cba3e7a3b2c00b08f612943b2876f0dc21ba4005847b094a435c3be477f84a6095c1b5827a8efb31cc32e8c9c8edf002c004800501ea0a0c05381b10536049453580588ecb002c23d84a50eca1b84374876e8ef33e341318f668edf30fc3b4c65d18911d9607a810d03611bde32686f68ebf09a433c475380161ccc5368dcf0ebe125c24a865d0ea637ba3afc7331b9e002c370875b8cba37ba3a5c4a5062d1cce3998495092e002c3a58dcd14d219743a98de48e9712043a58633092a125c0058a770ea7165423f85cb0a1e199c291874fa26e19f23a6c29704aa0de419c832c8e97120431987419ba619746fe473f8dce1984357473380161ccc6e686e10e7719746f24733801611ec25286e10e66197486b8dfc8e67129486b8dd283db19746d541b1800a002c0d880a9014e0f040f647318012001407f84f500b51cbe004800b08e206dc06c41b1800a002c08b81b1014d1cb623886ce8dab03d4002800b022e1b5432946978d2e17d42f984590e0f03d400480050e0d1c9e22584288e4b0024002800b01ea1bec17280d70bbe086c1fc83fd0e170adc33242e581ea002400286ff09e612642fd85fd08b20bcc172818112ee017237dc00b0df6177c10d83df01aa0a62383c181033b067402e46ff81ea0014005899505051bee004800b01ea035c17685fd0c76194a2fec5f10bfa136237ac66900b11bce14d89088d9f002400586ce8dd3111c21446db8542081a36ac5b3014d1b3e07a86970bae0362276c4ed03011b1e1e786268d77112c13489028d2f002400586968d73189c3098236862f1b4418b88128d4b193431a86c90d491aa622586a784d244fa352c47d0d5e12044a5466f85da0b7c32d8644838719bc0e1469f88fa1a6e240841e8d3311fc23e84a5099e12047ce864d0c6a263c312469781ea434406c868b87d2086a0e1c1c3083519e622282370c66188430c4677888a18cc240847b0cdf1294214466d85d6095a0f6c1ed014616cc08b4669832206542b7805c8ccb029405485bb03d919462e989ec876b0ed414b464f84c2097c600463f83be04fa31ec487015d18ee2798498820b029408280ac86e70dcc2b291068c6308b411880a48c470a8447c43bd877a0ed4182461d81fe02a20f2c1e5015918462b9850d08de129443d460f8b7602921ddc67b0d6e1abc1dd910a8bdb0024005855105d60b7c12b829907b60e8a1afc49506bd13e6035849508f613e40538631015117ae286847f13fe13c22e5c06b0a1a14dc23e84970b95179e1cc910b07ba279a2f2c3b903d914d629a89870a25172e03585c988fe27fc37445c585e2095c1f386488b730e8c1a585b88b871b4435745c1803616e613782548b53259444f814d100916862eb82188193006c064458386da06522bdc22f045a04f22bbc3850511154e0e580ac8aa30bac405452189f21382278c5d909c113ae368867e8973132423f892d08f5124e164891088e70e2c858445f8b5e16d423e443182fa0fca212c111021a3562204c44508550fce009814287e301ac25e849508f50fbe0a1817d00750f6629c851287a7003c87143cf8536249a1e6c5950dc217fc23f43cb8b5e105a1d7c41d087e) (ReplayFast.packedGroup 6 0x109611d8329050d04a6440811110e6044c094810d1da615bc4078ed4831304340888e0710ae1092094c10d0222044c4408873025222147498e0b01323b02094c00b0cee220432e887c8133073419a800b04761eec14d868f21a6047c14b826904ce15641bc8189065a06943808129013122060208873110204443fe8cce9103044466a4873821a044c4398881112a15be8218421001200140058f351cae073482282ab046e2424045808504b231b424080e308f6017402c84f50ade116244ac88110e60104691488f8bbe086a440c88f1102043443988951c920cd4441901a912b043408980410016197444a87bb11320cd435d823b05360aac14a8fe305d2378244cc10d001638f47368e69107e1d9473548959c360cd44418f46911f2204086811310e601044474891894a1e0a447cd1519c232fc19a86bb195a1e4c3d98d06910304344398881110b399c19a907b11070aac11d488190e60104699487390e621b63fe804110da34a2439c8730cba002c33b887d80161fdc43e833510ff08ec15590a690fb04342f248738cba01040058113021a21cc43e833504760a6c3fe800b1a361aec14b8cb306f21e4c19683451a1921f666486e10fda3312439cced0dc21fb467348718226337a437c4910556022a436d05d0226043424882ab0bca430479d45e58012001474084910556106c11b843f088e1792434cdd50f263f5a433c26114f5219615586b890c30b040ff485f853e23e23d8c7b10d09217614f8a7b050a096416082531e2a3f5c0e684910115213e806884f1ba5216e248841e90af1e4c702484f8f263f52423c1e907720f0414b484385e61b9241fc00900161f723b6c1d705da133c3b6483d8922106a41dc31d0cb520e636886e4906f237c53d4835998a1edc6a6482985d61b92407c4910c65179612c8c130bca0222400cfc90556340a3facd650f2638f23eec2eb0aa20a541298319057d03a600581ab034a15cc0748aac8fab11fc3c5c2c10ea7129403146bb8016187c0fa84a5047611fc14d8573052e0de40d542d9896a056e1698062822f12d430f40418842002c0ad80410d76044c08b848105b23e1c7838f991f363de47ce83850e661d4c3c586998b2a1a623b2c59508fe1a9625286a48e670b34144472d8b3611fa35dc04102b610840898117092a195416c8f9916323e6c7ce864d0d761e4c2768f6908ba092c620844b04c6240a35dc15b00820b647ce8f9b1f323e1c08b84950222044c210800b0e6617ac40742d982b6045c24080410c66045c24081131f1a2c9c16c84ed1092311a16cc8370b2a06c632e8fb68083056c002800b05b2044c088810d022e01044d881b109da1ff435d87650e5a200480347659dbe1aa4640472d8f6e3b043548c5e8d7739a472489131819142e19a868f047609a463482a1193d06c60ad811700820434088811305b21ccc3fe81b1096a142c79a90071d9a148616680628a17056c08681170082108416c87fd001617ac24a865d0fea165480f90830f6e39b20d8ce6b2102411c3db901c822f0434210800b022e11ec3b281b10b1a02c429040418e5a043408982d902b6108400584950caa142c3c98041049611743ea88290c9a1f7435d8c6c90531eec7f147dd8c9a1f7435d8c4f104f098434747dd9c7a303413087dc8fab1eec7f2450b892a1204396811102260b640ad87330faa3cd482390451d9a12d4326850a8fab002c21085eb021a044408987d5096a203c7348edf1e8e0cd430fc00b0c3d203e25a86550842193432e87f50b2a16842388ee31e9607d446547f5906a11fa3eac42100161974842859509e11cb63fe82d88d8f390c75c86a918ad1a3e19a823889e311fc278882a8a17002c363806285b3108408982d9104e1d4c3b2850b1052410a285c00b000a26c427684810a162124639450b801600144d884ed021a19743fa8595101d13e6347867c89db125c088800900161cb423f84cd09d90b6608681130842002c27c80b10f261d9402082d918fe399c82187d5066a0da612f823885b310840588765021a002c3fa858d05b21654286850b06be0f0c34786730d060ef41b483368feb10840588765001611fc25284cd0dd2289c1af85cb0fe90106088872d001611fc266849700120104276c35f0a46143c2b284ec89f3044c0ad84f88c3f08ec1e7806289f31084399810d0222001441b85730b1a16142ca85a109f21954270800b08f60f0c30f905f1e763b4c83084b503ea233434e81aa8c3f19748538ef91eba3a1485481f5066a12d446588cd0c3e08ea41bc00b084217ac23f89ff106b143c27086670bba19f2415c47f13fe1384337c5dd0d5e198433e43aba1ce04ca0adc42100160eac3a98765099e120423f815b0cde16543c586331f0d1e2e319876e8e7f3ddc367c65d1f0919be7cc811302221b3c3c6841a82b7002c21083ab0ea6133c23f866f02b6044c088810d0d9e1cfc3c587fd208a20064898c6c8f17391c75f86a918b91cfe21083ab0ea6044c267800b08fe0444367866f0b2a056c3b284810cba18cc3c59083122620d20adc00b08420eac3a984cf08fe19bc3b2815b0cba1654086880e82b712040ad90428757001400583ab136220ac41b8801001600144d8865d0ffa1cfc7cf48379f1a197439f8fb6905704341d58113104e002441587fd200e3cd482282a1046e)) (q (ReplayFast.packedGroup 6 0x1e8470d4129821a197404c812902c2392473685c70a5a1ecc0898e1b152a052402084211c7a1fd43c98151095e07d417f8e6b0c9a17b42d088cb0642195a2f6c50f0cce19ac341867d0d6a0d341a583ed071e0e8c19088ca8b8f02643d987730fe90a96898863482c30264020810d1cc905462f6883e825302640868e66813302640b081290b0102662e38445054a0584094809909560e14215841d0a5a14642878573035606a40a8811d06590a960b081290549171e0b081291f6505862e3844502c204a402089150f1b044475145c782c204a40888ea486cb044c0888e8c82c3026440f85c70f421e342228633083a10ac247848d0c42146428d852d0a62186430b850f0dba0d942b9868914e605823c6c099103e171c3d082a3033604540a4812900823eac24386d708360644252812919f610843c686971b49207e094881f090e106c22281131e19207e02085ef82263c2a2e3c5c7088a04a402089150f01171e13581298222026409480410bde1edc3ea87fd088a2b4456685c68e4b1c9434b45c788361214241841d0a36171a3fec1111de91f560888eee8f97044c0888e968b8f10a421585c70a65089e1128227023d17be0948335013200242f7823b05421a3c12c87cb070a0a2419682c1047e094c7fd84450c6610a4215846702a206aa3e5c129013217bc19a823b05420a6c41a87cb088a1aa43198429090212bc0898ce918720a0c6c947cb813204a419a823b05421b1e0898f5a8bdf04a419a8099008217bc363838521361114196842b083a14b40a885190ee306ac3aac5730a1d1b1e2f7804102263d5a172c1131ea90b7e08681111c1d04a636384450132010409482df021a0b92094c2a10f4204a43a1c10d0226387a363c1af0bdf02642f2c2a108490d8e0868e7886af04340888e1285bf043473d42a5821a38d204cc09906ae0d8c22282a51f0210ac20d865d0a5a122421484af095a002c67e8b2b1b4e3ee416f8fba854b0d8c15280990bca17bc0888ec68bdf1fec08887571d7117961ab85e503360d8c22282a5013205243d9841b091210a434784af095a09642f78fc91b9223ec81c45ef822a1d5c3638d0f0df636e22f2c0990bde1794312c11302223a622f7c1131e5d179615283630f66026408987571e3d0d8e04c83631f6516060888ea68957044c7874363854a026419a903302221d5c3768ffb068a3bd21abc357054a0264020902d02223bbc7d687b300821d5c7fa43578132010484d42a5821a02640d78445054a0b965528aa10222384c215841b0a6214bc242841d13661d0c28f42a58132010473d41af821a3a0204cc099090e18cc0888099090e16040d782a50322106c223846b094a3dfc08a819b218610846e38c650d2e346a152c10d08361114727426b821a38ca0d7c2e5013219742438191083e106c28d851d088a111c220846b13ba12942558111035e3edc6d287551f6906be19a87570dda1a3c11d835705520a940d7834506822b245628734835f2d1c1358b4b035e17ba172c099090e0b94086841b088a38cc2f28cc485cb04342c08099090e066c20d84450222106c223846b182612bc37d8d6a832312bc2354117839a216204cc1170082026468c880f2055026608b85810082064422282e506c601043ab86250222010404c8cd28c4b111441e87b31a150d8e41e8cf885cb1114020810d107a330a0c8c11700823eac6a282ab021a16cc73c4117822e111432e858103360104312811503223df45b18b67066a044476283631b8a19e41308fc500823df4210800904b209a41298c6305ca1a5a1b1c005001607d420d823b0902123c246829b08561dc405681cb034d064608a84450336010421087cb1f62044475187d51eda0d141b18da30df611741258c4502fe098c3ff88ef06da06421b1c2d908523ebc25282490da20d8a3eac04116461e4c2f68da313ae3eba3e5c00b02221d5c3dd8335022a066c0208ff91d6a1f2c6da86fb0d52314a3e5c4450082187c20d823b0dda12d4310861706723fdc34384ea8eaf0cd400486ed128a1a3a312c0410f021d5c08680410222383c312804115361e4c2f68d6913ae39f208bc58100823eac8158111021a3bb473c8335022e3fcc1a286ec8df7010421086fa822f01045e087930bda37c408b909c8f0304347184757821a3932312c7b31c810b7e0eb82df0f95160602087570c4a044c3c084870c6616023c0c04119ca203c7aa4625808218943abc1131e16121c3198f0c8eab1b4417686488ea3121c31946fb8df61a5a376c00b04761bb419646999e56363c3c98f1a8c4b044c2c08041025219e45798f2b04c23c6c3c985ed1b1e275c7ac458180823d54094c48708d6277423690bb08361974255859f0b02110c3aa87570ea21d0c3b587810a3e0cd4347823b103e0aa435f862480831f540948f870faa04a4020869919ea3e6c08982a3050e0e1478346998faa04a47cd87d5022204a474f88570ffa1f5408981290082002c67a8f071ef207342b78d9f0cba1a647cf48578faa04340948e2c8ffb1f540948f988fab1f5409487fd1f191f563fe812900161fdc0d8456f83ea002c0d28379034e0a642b987d4825304a402088571a46044c086856e90af04a44364835853e08ea094c1290082043441a87011a6a1edc65f483582521c04086812900821ff441a4701853e) (ReplayFast.packedGroup 6 0x35c1e091150435247e1638910922f1224236490d8012002c07a86ff130a035c44790d091e723cc20b49018a92134421e48f78b3611f22dcc2db0b7123be1e7823691d701040058fd11f121eec82648df8082379c3c98fe891b73c2c79587870542255c78d48d9a0163e2c3c382a112ae3f4a2dcc2e70b7123167c888c520221f947ec48d7854201043c389571fa1235600581f5083e120423e847b0ae612940d5837786ee018a297c009001614ba469c487115d1ae635c841a91a30f5c38348a79626002400588a7125e3674252912905820b4c1858f668cc300240058b370cc236ba467c8cb1f7e2336169891091970a844b448c985420d72462c787202123067928f3f0f0e124c78a48bf970a0024005883f0f260c2c82c8dd1058219340fa8063094a17dc21c8339087e255412a48bd914e24fc5728f3f1b1224bc16984a50c6d22ee18584a5058244a245cce471cc21e1c2498e3a916f2a2416082d30616389a45ac92f0f171e2c18548b3a01a41547c682a1103e417c87087871fa922c616085f6836b00240eb82ed09aa06d444548af801202ba455c385216122a629d8457087514be4bc84cb03a214ba247c1d1091d229e26581d1125d05be004800b0e360bcc44b84d502de038241fc005001605444df883e914b00240058b0d0cc2366a44fc3850e6522761a290dc8df711fc37d847a91330e24814480d801205442648411128e203244ac009001613540eb871b05da03841ef8a36910b01040799090905f01047f587931bd1207e00480050016132425c847b0c02182c4d884a28f0f0a8434346c98012002c267878681e7054441f860b01e51a1e00488e68c2f185c31a86870d9219f233fc009001619fa398c68307ce218a37dc47112021f8443d46c3855623a233fc45f156519864bc84cb0a5f24b423f448f92f2132c480835b10f5123638384f508b10f5e2fd86030932194a08dc263048902660888e9c8083010408d80991f1d010608d80410132044476a404182361234020811b091e0f5c22281150292026421081130836122421486a91a5612942578c750d2e3752247c099021a397a246c09920890f5e04c905c8083046c04c804120ad046e020811b01323e2c7c687511f0d0e0607a80090016434406b82990bbe04a61ef821a8237026408d812906f70444766435d84c208da094c129090e026431982ff82223b4a094c09900820444768411b82360bfc04c8009200e0a8482181131e6a08dc142828704b20984417411b85fe04a424380990cc2107c20d844508da11ac211810d1cba40344a789590346046a094c2ff013201045c38b8320160a8482a8445025208ec20d867906ba123c246842b050e0994298852f07020dec39a42ff8cfe0f5c04c904302263cd43fd8fcf0f260bfc6e64691895e11ba33fc3d7090e052404c86610336106c222844708d612bc0868e5d218602646398dd30df634a2330c0990c66160e0898f3a87af0264020904107ae111404c80410016160c6e887930f763f4a2c1c09900822e1421080b10ff63f4c0a8893d08510f5e04c804120a904a60208099020b044c79c40998252041404c8f9a820b0264094810502223a7a0bcc42d0a6214bc23785750c9a10a4894863508920f5a082c1290132044c78385831ef20e140208f9702923e6432e8f9f02f214b40828f9d095a19344b186c2820b3de40898b190012001400586d10dce43fc27c86610d221ac435783db221600fc1a98405076e0ee438b86e519ea0bcc08280ff014905e6094809900823e5c33f81290132044c2c1865d1f3e1b440bc86af0cd613aa0bcc1290132044c78385831ef219747cf86d1070a04347168b19029210842b9850d0e2e1b9c87f84f919ea05e419c803f123e43ac6208d9f0e621a5a275c6d10a1e1abc1dd866109d5160e094809900823e5c32e8f9f163205247cc85830a5a0e4c7ce84ad0c9a258c020812901323e5c361c4ad0a1e199c33e86c90c69160e094809900823e5c32e8f9f0b0619fe85b8f9c8b0704a404c8b1902920e4c28685828727054436886e721fe198434886b107260d4a2c1c129013214fc29b852d021a38b458c8149001200140a886d11ed21abc1a286c30cc2247c123867f188209642c189d88253044404c8129103e3b7a440c111021a381a439c111021a381242bc111021a384240fc0990252044c40f885710e6044409480991dba21f63fd8eb0903f04a404c881f0226215c439c7a510db0444760481f8eae207a42bc1111d25207e09480990feb04340888e0a8bdb044c7a34129813204a42f6907b0f663f8a2f6c5ed025202643fa83350012044c7a3868f04b2095419c832d070a406a3fac7570bdb04a404c810d1cd116864a2832c85ff0024002800b095e07d423580bd0182120407182c1052a0a64405825704a60c6415f836b038a029a0b0ce410f2635a2094c12902c20cd44ac82ff02261ecc08a81490132010421080090b423c9c7e0823b05561a3c3548d1504b2317c12982c10b8e1c946e045a18252058419a895905fe044c3d981150292026400585a104761d5c14d82ab0d520a546838c4f05821bec6d885c7895e018a2d0c0990eae3c5a17fc335013240643ab86ed068a3f820b0c1290132010483987b302c20a843d081131e85058604c8041202e1d5c7ef4129821a044c09482a10132))) (q (q (ReplayFast.packedGroup 6 0x1a3c11d825905560954129833905820cb41bc85830012142c5b8903d1a3e150c22688a90dfe286447944b1882e00fc293850e85531e9415480090c7a37121dac7a50552002431e902a855314bc531865d03ba372a112c225021a002431e87a51c990896086852f0f4a35820b0c10501e605740cd8161066a0aa411283b50962153419a83a7021a16842a945bb8cba3fe22d0c009001608ec14d82950582160e24191288aa700140058c590476197414d82ab200a34443ef80f50cc91536004863d1fe512c6004863d1b690ed60cd8149112a1bb419c865d1b7a0e062a190fe8687002400580df066e280c1da42a9820a03cc0ae82250a5e298432e81dd1b790896079810502ba1d5c0b042178456085c173830a82c3043400482250c7a0582112c10d0a5e296432e8d7103bb150c113415d821a07d41c0815d03ba0cd434782590ab20aa47fa823b05360024002800b1f920e1441a80af034a089468742a9903e3f2444f900083bb07d4721855903ba096473d823705360024002800b1ca20e1453d80af034a331c112c4810aa507767288939113e3a1a0aec381021a002425881f5035e057473d818b053608dc12c85591c85062e0fa800b052e0a541bc82c10356018c23388ae82bb07d400586bb11aa15bc0ee833106660aa411285a70a3e1d240ae87090a9a242411b818b04b209940a9855906862a341fb454d853601f414a82c101750e060fa800b11a60e042a6868f0f6e09642ac8fc51f8e207c7e587650cba3f322acc00904aa094c19c88b08a9b0e04469810d09d6153472087871c991536086800b103e1e94729876509e3197472a44eb8f4a393a1c0c009070212c619a84830c3d0e06469810d05ba12c4720838103b912c646982dd021a0024005838103ba2a6c18582c100c6120e25287e883bb07d435d88d50ade0ccc15485a70a3e0774228c7150e910e06248886510790b760fa804106c61aec46a856f0666169c154851f0e921d1438a84b103ba124415586c3107a02242778450855315342ac815481e70434082819b02920104079846505520b748478e73074e160c8128385050e0a7c0208deb19161c9469f42dd88ca066c0a4804105ba0c6c3d284f11b860e9c63087252186345a18dc7a520450b76243846503360524020800b04fa20bc27883a70eae36cc628831b05ba0bb432b8fef0c9a1b5c2528697093a342442381cd10f10c6e004800500160a544058381057e102c18c831b0de90aa6082810d008200241548e730d1e09647f6875704a6409419ec2c10aed0aa608280f303ea066c02084872176106c235846d0f4a146425985730afa143c296815902aa0cf4154902709d640a2154d0bb090e002c24189ad0d72219414d82a9052e065c242c3790349120e02088851fd503ce0868041090612140798e730b0640941d383850082066c0058bb51bd6422464582870cba0a7c84b8d3f09da1b822c1c0411fda1e4c6f540f38f4a0434241848503360524020800b09e203cc6e1902116be3f0c2a490270c9a197481486e10b2a12044ff86550836160c22784ed18c1160e68b82b909460aac0e685bb10991526004800b05e6133c372847f0b8a03842ea821a81e7043424184850082002c46f865d01e63fc46d985950fa611fc3528fee81e7010400580f30f2617ac6f78595105513c60208e3f1c961e4c6b34485821a010400484851ce60cd434784f104b240941c2832d067209547f644f180820cd43ab86bb1fd112163d2810d0906010400584850cba13c419a85491fd21d5c81045498082002c3b286bb205113c673787651ced12160208485066a08ec15584f11fd21aec7e144f18d1e096402080090eae094c81090271a2e197416083f120521d2c0314485808238fc72580f31ce9120e0208e711fd6421c241882f20460e144a7908e89070cd402080090d76408c1c285a10d1d03de004800500161a1c14d8289050602a416080f70efd11362a484d308790b96227826912e108063c586fa820b0104004820102260b942c18f3d1e6e113431e8104889b010479b8ae50012002c25c88bd11810b9617287b30d8d0b96020844d001218f43d98041089a1974172444d8f663d3a100c041001208040898f151e322b7432e8f1f1e46150c21d843f044e245478d4227801224fc21e42018082002427881130d321b1c79e8f510cba04347118afd0402364c11383a784d21a3a113cafb1ec230e4101c5431152286421e803f09a6143c293841684030cd400488af04761214241844d044e1a3c12c826504ce0954129833905820cb42fb83a70406080439a4699822613c4086804111a61e1c79b8e1d0eae3ca2226c44d0a361072278c00b022613c434c8f571e7a197457d87c71ec11a6608984f10012002c34c8f3915ca160c3c384b90df63c9445d8f3e8d33044c278865d0e8624d446d87b70d31236e005852f14ba1f1c6cb47438f0e25143a1875711b52516005894515be1f1c79949458eae25124a3c5190a86143a4a2c10d00162a1c71287c78df6150c26384bb156d0b96086800905ca3d743e38af70a8624bc49fca19098e2ada278c0411ea23cdc7a6865d021a3d4c70e84f11b1a1e4c3db8f2889e3002c020859513fe3d44058878709e203cc7944939901a207a49ac7430a5e04346ad492d8012001400586ff0506194c07a85f1014e) (ReplayFast.packedGroup 6 0x247d5864d05bb150c21d843d087e129430b42178b2a1a7a074c113015a0024005821701d22c247808f6d1ece12e41c287331ee50896004800b083e1074240843f08fa143421d418b83ea00241c28289034a0b0412b83391496054a074c0ad0012085c07485ef1f1607d41c281ab0ae6150c21d850f087e04e2074c0ad042e0894004800b05ba12ac0fa80e9162612e40c542dd815a085c112827d0016207c15481f501d22c4c0c5c18b1f2103a61c280e905120b9c19642a9822602b416e8f04844b04340898009001638c47158a891c3212e41c287331c6d085e0868113015a01047d08b1f1e1238bc7c4838503ea06940e68cf7035603a42b9832d0b960ce434186670a1d06d60da810d022602b4020800900163dac7b68f011eca389c584852f125e366425284c7097623540fa80630cfe15bc1608119053205541bc852d0ee106d611281b5015a0aa46d380ad0552043408981490012002c2558fad1f0207d410b83431c6a23542b7811d023215640aa87f30a5a015c21d42e785820ce44f341b5836a0892154c52f0f263df20dac0ad05520b9c0da83b5114a3df21dac7931b460d8e52f865d063707746d541b5815a0aa40da82e79f163ddc7c688a71f2106d6056800905520b740fa855904b20b9c18d81b512e10c6e056800900163eac7bf8b2711690b9e056800900163ebc7c18b2f11690b76089800b1e1a3c44785865d0eca3c4a154c939107e3df2135d12904d508960868113015a01040058fa1163e3c247bd8e2f1f120d840a88da10bd607d446a856f0a32046428781530ae60cac0d541b5887e10ec21c852d0f29062e16687530df504160da889481ef0a8414240f38a861c6a056c14900820024082819b021a03cc07b80ad0316417472f904f1baa14bc82b900f040608941ae80af053e120463a892d1a550896020904f201e04340cd852f00123f5c63a88e705360a7c0f38d2a8407113c35341e7800a002c0f3418b8012062c31e80f301ee0894154818b0406232480542a98316002431e82a883cf243407a83d70cca029438381e708aa1262154c2a9044a062c05680f701e604140cd81491ba23f4c80582a1122631c435c84810922243469342a98316002431e8202844b062c05680f701e60024232852f040636fc150835d100a36ba0c5c0ad01ee03cc0828149008240248268dcf0542244c1ae8c6f1fa2062c82584870d71062e0208b7d0336062c2a48d2520a20586248892a815b03dc079822520ba02b448882c7201d02b607982250552415c0868e5f02c204140fa80f703360024002800b1fae403c457868710ba120414d8d2b015a02a40e580e3034a09fc05d42a9844a058407b80f3020a002c7eb900f171a207c37d9063094a1482112c16101ee03cc46988d902c2234c101810503ea03dc079810d0016207c45c88c51196233c326876516ae156437d901304b2129411c86350d4603a2101c0f701e622ca0b0c0f701e6010480488d7209d03de079800b01ee058410187bb20ba374c29780090c7a4152101c0f7047a03cc4754201889e44fa0c5c10d09da1b520b0c0f7047a03cc086810500161eec475905d02c2397207bc0f301ee21a411280090c7a03cc101822501ee062c10081048317002400586610a5e2034532830b125e0b9c26384bb0cfe150c113850f10c6161427c841681ef0894079810503ea03dc154905703160a6c11b82590ab23f5a154c0f7044a080c079810511a6080645f8fd281ef0894079810d020a002c07b8e3b15260802112c0f3021a04140208fd11cb22df43c981511b9e413c07b904b0bc21b5a101c27d01e60434082804120ba213c72e904d02c3234c82a80f78d76235408e856e81e70414079816101ee0d1408687b30406089429782a91d020cd4196838520650aa6004863d09d61edc81542259ad637e43db8dc684071ecc07b8345021a00240fa85f7113a054c0ac82c7206a14b421d843d087e132420e902b0a32234c2878e810ae604640d34161820a03cc07b810d02c106be53b81dd0e8105861a2800900161eec3768335035e05846b5852f0c7a0d8a0b0c1af11a60b7207bc04101ee05743d9831a81ef04341a280f682bb1ecc84740f78082002c3dd86ed066a39c2079c10501e6058407b810d1c863fec0ae82a881ef153408280f302ba058411283b501ee0cd40cd800b091e04340a48009074e197410185430a16134c1178407045610345b685e7066e0e142d444d38012150c21e84d3143212c42a9450b8012142a2a9c65d03360024002800b207632841c282871152150c226829b053e28646aa8417121a03d43074203978a324c10190a281ef40cc1c282870cba0a7c005848f0012429c5e98d4d0a86113450c84b10bf6126407b454d820a03cc0ae8161076a002c247810d1cf604340048aa30cba3a242a1844d143212c4285c9870c22143a1dac10d1ada37e40048a7d074e300c32e8e010a8622a450c843d007e143c29386670e9d08960b0810501e6057408682251ff6390c154cdb9074e00245a78c570cba080c801422582c20414079815d021a1e4c3ab8d6c82c30414079815d021a066c0a48009000a002c0b0822505520cd43d28dad1f8e14bc1d38c4b0d1e08ec12c829b0556340c1eb80f50cca0164201819485531e9471c4225833608943d283b5055205bc19a80090cba)) (q (ReplayFast.packedGroup 6 0x40e19181028ab3097c529803a824305fc09045538ac21722023c4ad008d099613282388a9b174c20b4549a03a0b4c7e0452f85560d72285c2c705a64042276c25f12d60f3c12244eb853e255a269c06b00ea336a265c07500ee3c0a113c2271031060e36f8182889b008c2264181802e060225bc07511ed083e03a872c8413083c010820880bb003c07a801700b904be114812e89570b0405f44a9818215cc1bc81f30391010e0108042891f0bac12943b580961dfa082c029041201bc08243af8cf61b921c9c04b01b50d8e227826911c10d86264843c86af0084104835686b701bc14b435780de0d82112c0710996008c11242ef869a0bbc12b424f86720964127431b8a06118a17fc1f50bed0b9e1c4903a85bf0a7c14342dd871643c2159c9c908390aa60fa8158844b10e4112843c84d71cc433e42438ab61e5a112c1d109960d6c4bc42238afa11b20f3c65d1de50416174830a81d303a408241dd88be143a0c4c48712d905d61648131868a0922056c54310f5015e02080ad00ae04c4088810d1c1904c602080ad00ae04c408881131d2904c602b8131008202b40b5c1111d9d04c60888057015a01047738057015a01047748057015a010475087a51d8604c43ab8eb2826301043d287fb1d85047614d813281fb152c38d40578222015c0568ed500ae02b417f8009001603f408e8aed08fd047605680570016002455c84b913a214bc6b984a50c9a2ae452491291d7e0b04169830b1d5d03f602b80ad001218f4768405780ae02b43128057015a03f446987ca81fb015c32e8111015a044c74d8aab03b903a6004816a80af0474074805708ca02b4005835710ae1e9444080fd10e620fc09886d70966062207ec261047208dc193829b124e090a074c11103360454074811d00ae0e14143829f0536197405687a50ffa09f42328009000a002c5678cd71dfa150c21e8a1912da120434780a904b209841348eb9184e142c129825503ce03f425883e309a20bea074c11101d204740568ec71dea02b456780570012002c32e8efd0a8625b42448cd705661a3c13082691d72309c2dc830a823b02b42c080e9801218f402bc057015a1f5432e81111dfa2b3c0ee405781d2015c056865d023a1e940888ab503ba3b2a0a8c38521e103a602b80ad0f1a1e940888ec480af03a41118151033602b402b8872826304340888e1480af02b40ba8009000a002c112813106a2152c02b8abe844b19740868a8503ba385a111c151015a0b7a0b5c4d505da1c6c0b5888a82eb14bc004800b045624bc18584c713c9056e21f864d0c2d015e12a805702e905460a880e9015a197408e875702b506d612c829b0e99056e0888ab103ba3af20a8c0e9015a04443c687571d6903a605680e90222002c32e811d0f762b1c0ee8ef8823b044455781dd1d5503a6088800b0f1a1eec77640ad82b602b40208fa5015a056c02080e91ef606d47b587931b42047458f848702a211ac2598fa6836b056c02080ad023a3e240748f7b00160d147d1869504923e941608487052a106c14d8774823b0104056815b1f4a01040ad80e9036a02b40a48f7b1f4204347178f89068a044c784811d1b421b247d3800b0cba3e8c7d485950d4a20720adc0e902b6088c0da415b82b6088e0048543035f10f41d784a50a321d54237415b81d202b411181af021a02b471a8113015a08940ad8f04844b06bc056834509563eb4297811d1b4d06be00480e9035e18f40da41af91a6043407480ad0012002c0d78a891c521e04497852f097212946ae8e37116e09aa0d7c113015a002400581af1e0a2b6c785852f0972360c44e8f10835f02b407481130446056c11281490cba06bc16e852f112a3ebc32682a885bb368c52f831a8553002416e41af815a3eac29781ae844b02b4074822302b60d140a4811d164619747d8889d0a860e4c7d7415b8012002c5898f8b125e14bc25c84a51b3a056c7c842238012002c5868f7d1eee229425c889d1f05085e16980c0823b07d446a856f0232054a079c2d3225103a6056804101d203cc0868e2e81e703a4056810d1c6a03cc07480ad021a38aa074c0e9015a010408e81131e123e241c2834521623e9c32e896104923ea43688da105823e9432484a5099e1b5c7d0411d81d2085c1a280ad0012088c2558385065a150c21d843f083a146408e850f0ae606a2111c21701e703a413e80ad11a603cc2f7881f055103ce13e838521e242c41118da301e63eba111c52f103e36a210bc2e701d209f405688d30226088c7828f8b162a14bc40f82251b3a3e4428e851b058e085c25484b70eba014c3b043438226362210bc2c700c503a60568041021a03a471780e9021a02b410b8e3481d302b402083431f4a02b41a180411f1203a47b581131e12062c6d0838508ca043413e8149090e3e8c4828c430e4a127467b82b9039a0a8c4258923077207a21a1c0ad042e3dc410b80ad068612ac0c58da7042e0d0c05680e9001219742a1844d14322cac7dd850b09610d0e10b82e7815a3e3a10bc8d301d303a40568041042e36647b5852f1ed9085e056804100160b9c1a182171f4a002c2478da686873e242478d9c842f044c056804100160d0c58f8f090cba3ea42ca82170a321e8428782a30b9633da1a1c0ad0016123c1b142e7815a368c7d680ad022601047d0816f1f5e) (q (ReplayFast.packedGroup 6 0x74c0cf8ac1000a09e451a840d080e126c5068011155e2a1455c8337066a127c32c8aaa893f08b43058601039a128c42c449b83a609e451a80e50056067c560807709362af4474829b052a0b0405f84b515aa0bac55887110489126e0e98279146a0394000819f158201dc55d841b11d210fc14d8439052a1294255427983a6067c560806b157609c413c841a880308c411686ba84e3003c3528740833f08c41168465033e183c138812d015509c613886c308ca067c30781d3046208ac305860114b6126c20042718d8611940cf860f03a61034305860108221b1c0108017156209c4388849f11c51b1e0cf86c712ba00b2363c2310456101c1ff839908d601b449d46c383a628d40cf8ab5053e2aba0cfc1d308ca1034115822d080e182c300846d0ae61b0c0168ad9072e2ae45558509150a2abc19b8499066a21640cf88a28d87074c2b9857d1556044c3844659845608b432c46bb814e1a960c38630831301bc0c446598b2e01d40e04655894a1df2217c38505010f3e0e98aeb14d243ac55d435383ea2baa13cc1d3081a101c20883ff141a276c2278aba831309e4118822b03fa103420883cf045609e44048017046207f42068411045e07441a9827300c210bc5bc8b8503122e321a9c1d104f208c411581fd03a61034203860b0c0210441ff835315622b044ed8abb00ae28544508273066e2abc542849b146a098419a848911d90d4e118822b03fa09e400b80d705da0b0440484a502620d4a1e7c273100d09e6118822b04f2008c06b82c101b2129435281fd06a608c411581fd079e09e401180d70caa1186160824486a72d4c5a49129169d09e61e78231045607f40e9840d080e182c20883ff0d7611841a98ab104f2276c361844b04c62b5432c89030c9a2b3a1a9c6b9079e08c411581fd08c2074c20683ff06a6103420882790e2a195444646c38c16104417686c288c3181c30584608d770f3c118822b03fa2df40e98abd167e0d1443b8bb0879f074c5068231045607f45098a1b144e1ecc508415f80f6181c305815e83a71aec0e98b7d00821aec5bc86bb0daa286c0e98b7d088e04e41e74475894a11d21e7c6bb03a62df436a8a1b088e1b1a042c0bf079e02123a0c231045a003c0534731890211aa386c5470a2d1956386865516911c3612f8263164d1a9e118822b045a1a9c386872d123a01f4429472d816602dc461445b8c0e182c210845a8e270a7c589445b88b61e7236ac111045608bc36a46a3880e0ffc2ca802d07321c4c3514349880e1044175829906920a4a392c33521a51c8603686a28e2b181c206860b0822118413c87d08e27101c1ff807500ee0e62384c22b045a01cc0e0470794b20cd452f46ff943a2cec2768b188ddb2a5419a8b188d93096412346bb8d7608ac117811103a61b2451086d58a8e00640b946c982221aec32e822b045e151c0b98517003e00642b98a05145e20643488a248d8f2b2c28946bb8cba1aec088822b045e151c3168173003e146432e86c706ce2ea2363c5170ae620641b38b9b0d2229a235dc1d3022217e4115860b045e151c5de881902e6145c5d6801f0ae6136c18b86ba8d871b4449b46a7846208ac35386c30d8e020c3d680b90f791b1e118822b045a1e8c05c879e8d8708ac1168081016a01fc41246a78d8601fc35346c3846208b43e280830f511ae635c8611172d1aee53686f117711ae63088b9f08962872330c6b9175a19845dc46b9895e12d45e546a7845608b442a80b310651a96118822b09aa2142351c22b045a101c1ff8113082a1c4a34cc231045a002c4224661895a12cc53646258bf218042ce8624886710342088974830f015c0c34033846208ac11781f5083608ec19a8237141200cc0188798848308c4117841b087e29ac03041878c1e061c0968077080e104415f80a1048200320c3c40708220afc096818708e2183c03b829b0902028400686610052008c01384330d3201dc00680290d4625ac39b8adc8d471cdc56d443388221034138857308661a7c52f8aaf21d607d41bc841b05320b0405d802f00621fba34fc231045608bc20d896b046e29845588031006607d43cc46998e6e283a219ca11143608ec197833508651a1e11d8325049115ee4d08298830f183c016828f051619fc0508186886715ec5044187890208ac11681c10d0e2074016840707fe061c1ce800d0866206234bc90515ed061e01685f90c161044270865b0c86061c2e1868d880e0ffc1ce468783a2198233fc40708220afa330c611083519561348263161118f61cc802c8c4b00b420383ff0735187e32e8b748c2327a451384471761183e2038411056d17ee2b98379005917de00b89ea832b15940ca45ef8ae614222f5c07101c10b8613682e113e115962b2856b0a25179e6da8dbb095a36ca2f0c38b070e3c122eac06700d6167210cc3e502ee08620b8c01902e1172e020800c8b8b01ac00641ad835a08720f4c1e9002207ba282c25306a5040e28281028b03151c4e143d58a5a144a184c5270a290abe1b6858083e30c24390876b055e0b240f841e580d618c420b835f03c908361ea820c8b530b2412245a18a32050a2c1c351004a09520f7c13d028616dc0f740e980de03a400645818aca1a322b7c3210c8514fe29f85168aa7117c2a9456180ee0a522adc00f0ecd0c8e06b888f01b5) (ReplayFast.packedGroup 6 0xce017814d046208ac019818901062b7c579846b094a2bec43080dc810708ac11680d280ff020c03f40d380da1052019c14d005e00cc069812f0c1e053c5b28bc505460a144d580b300fd053e307814f16da11ac23684a50ae61a9c01682c106f20a220a7d0bb0a32277a097c60f15be2bcc23584a515f6218435340d3829a00bc069812f15ee18cc20f894715dd04be4ae8af281a708ac11680d2806708ac1168a5d0066034e039839700ae06fa019ca7114c611b42b98a7d005a0a8c48c402f829a00cc0698189005e053c244812e829f067c54d8a71039a05060fa81a50bf609e2097c12f14be296453890c314f904be0cf822b045a07d4041883111d207345048241151100be0a680d3005e00ca041c231045608b4041883100fa1ed2041c231045608b404180810f3d00be0c4819f005e29c40fa812f00fe2f141558b22825f01ec33f402f83121224116822f083e106c28c8141065e00bc595810d13a900be21f819f046208ac117823b04720aac12c8a7d00c207d451587f9005e1ed2069c033045608b430780d3025e2d945b68b0d09120aac207846c825f04bc2f78916825f08b41178bc51646216c51d883481a7183c11680d3025e2a6c5e281cd09220a8c425412f8336101c1ff89170ae618f2069c60f033e08ac110822d045e27f45b28a8f16da12240e6885b109620c404387eb0a3614742358307055a07e40fb84e701a500ce2068231045a101c20883ff069200cc307814f01560a1c51e82a114a100ce0a681890692067c20682310456101c20883ff045e00cc4fa8a4d146228f40fa90eb034a15cc2bc8575148a14245198337149e073c19a868f04d2099413387f30f5e065c097841c806705340c4834900d2100401981d3102229da0e9c06908020004118822d01561d040cf81d3081a10441ff90eb0ae600b4219828b04f61412019c0690802004c118822d01561d0414d8189033e1034115840708220ffc117849f03ea17540198b2314222a2c243817f0ff100ce0cf850d144a286c24380328a1b074c4b5869f090e2d0a24fc1d314e2297c53e8a05090e1a7a1a4c14d06f2127c0a78349046208b42868699015601a414d87410baa27542f145d594562cac4b58b4e8a1b1034203841107fe28f4520850d05820afc149450d9222293a1a4c14f06f200b42b9850d149a11bc0c48a3109660d2452a450d831200b42b98231045a02ac034840105360a64000801305820bac286823b046e09642ea870714c917560cf80630cc2274c17f450d94be2c8c3788b2e893f08c4116827d070a183c0558a44830b00040578184829f08c4116814f148504be2ae812e893715f4875445b80e2250a03fc231045608b4449882500fe1eb213cc1f5034d053622d814d0d761be20a6c14d08b609e424d8487171a19745ef4433846208b40558271014e0a2c00084328937044c4ae870888b7116c13cc27916f1116e1ff8407073a05342fc8601005a167457482c1094212940cf8231045608bc22d8ae500c629940fe81d1166e2df42148245087e111c12c80611435116e1ff8407073a05342fc8601005a167457482c10cba067c25084a5046208ac5828063150207f40988b54856b00443b3414d880e0ffc1cd802d0ae617e4115822d0c02053415a81bf0cb21754355845b16f2245c5c2445b805a15cc32e8ba9122e2f3a15ac40707fe0e6c0168573033e08c41168625056a126c24f8b5b16ea290c56f806b04e20e240538a1708b62d7c87581d114c5127e118822d093e143451c80ab05360a1a286c279005a15cc0cf8231045a197452b806b04e2029c517845b177a43ac0e88a80893708c41168b9316ae291457280ab0536081a15ac40707fe0e6c15a8b9316ae2b943898206856b187c03d840708220ad424f8231045a1974599829f0e3d09e632e8ba8829b1a64355810d080e0ffc1cd802d0a1a044c0cf822b045a08bc13c8a9317262d5c57281cd0716053213cc02d0a1a044c086849b04f1127e1c283871609126e2b9865d160a2aa41c290e484f3067c206822b045a101c20883ff045e2dd45488adf071207340a6c7e7105a0534435419f83a609e4560819f1576121c567427983a609e451a819f157612445674279833e12040e98231045a01ac3a080ab155e283414d8909158d067e0e98279146a127c52d8abb0c6e074c55781d309362b5413c8a35033e2b0414f8ab500ee1a9455887bb158d1aee08986588d4b074c14d829f156a195617582948937074c24f8a5b033e2b0424d82c1059a2ad403b829505362aec0e98279146a18de4748a0d04822aba255c29f0509126e0e9849f14b609e451a8acf03fe2ad424d8abd096a44a4563449b83a6127c52d8abb03a6067c560849b00ee09e451a860b0c02015c251800d0942007425288891419127e0e982310456127c0fe8ab5033e2b04038802101ae0b0413c84ab1469127e0e9819f158209e451a82310456127c56a8803099e2ad406e82c1095707fc567449f83a6067c56081d1157a01c4315849f03a6067c5608071046208ac20883ff0002126c40b449f846208bc24f80171012195402d449f83a62ac4118822b141a127c25280dd05821c3c122449f83a61c9c563449b83a6067c5608077046208ac000849b14b607f406b81d101b2200c55882c1157a129456a8245085218dc3098ac68937)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc2b8868286bf13441af437386e60dda177c02105dd0bc617886e507ce095a2fdc4b5225117e603289728bc7180c88e45d58bae27922e7c00500020e962a184a2871b10f450c85d30b5e261c0c3430f874a0c9418787290719075635f81d50a3d172603581f88b7b197481d45b989220a8c31445a18a2a144c2c28537030d162e29283d88aff176c4a6456d839207041dc890a8ad712cc244846a816f02dc12245578f92254a2a9c547103115362a68445136915364998f4e8a7700644af451b803200440c6851a8a3b01dc0fc451b80be01642818458845f25fc117450d83820f7c0e34139889e04e2273c9c51f61130629689cd083912e60b681c8813b01cc4ef859902660e5c04e81c68963098411c44718b2e11c428b414f8a8e053c31644698a8a11a2251c15f0a2d127e2a185471dc90efe29589de827f0efc09f43af85d60ebc336437386e604fa238c59700ea00b428a40b7816e00e2234c517004e057a10fc5950a29087610f821d0032043c102422b803608aa219c5d309bd105e1ce83a107ba0a521edc89705e60eba0e7c3db039d104e2958556882341c41c39014881f007c084840d802642f2203c5d704390f7e1ef821e880327843c843ff8b6a13ec0c3414d89fe05321fbc2a1053e34fa1e7c009000208e420e832f0b41035603782130422035414c880b07390f362b684f5030d0f2e33186ae87831de412f82691fa90e8e636844518dd0e666368c6f088a31ca1bfc8870487112c227903e84170dfc2e78385070e082c12186cc86ef14ac289436d89ee061a1afc4c1030d086610c821c86a738d41518cba86931bbc0ec43378b1611f2185c29f1a1d0c1e32e8d5485eb0fdc37581d885af14ec27042ad853e20da0f4c87b1432174c0c3408d8016000c0c6813d011a0f040f4428f839a09e2097c17302f615ac097428d803e08440b9428b83820ee41cd4271821206340b9426784da09bc0c242658a26194428b424188060dc40f7423189ea1404409402d805a154a117c02d0b9108b601686fa845700b42dc4227805a12c2110c02d044d07e601683cc83ef00b41af41e5805a12e20e9c02d0fc1074601685fe839f00b439e41bf805a24ba0cfc02d061500fe016803e833300b42de4197805a15fa0c4c02d226d061e0168416830b00b41d1415f805a10f42e98a190a2614d41e5414f86a2199c34140cd80e203320a6c09b145903b600780ec828300b42d785431432153421e412f86da0662096c29b0b65047e2a189c281d70e1c14440d390321654005847e8143001c02d4033895a2082017c54306c100b606986bb01a600bc01684810c161804251806b04e200cc34b8a0e806700b406986010c1600bc251806b0c0e061c2fc80330142120420d8631000203ac4828a9d033e05fc09681f5023d04b621f819f134e055208fc0d303a229da075c02f0902034c303802d030e17e43058601094600cc03582710142074420f85190c6200140cf8a09140a07d40a0811907aa0552050c0d3005e00b40c3860b0c02128c03582710c6218440af407f82fe047a019c01303c900b603f8573005a101c1ff8033094a0284069881d041e0e6a069c12d005d0286017860b0c02126401984a500fe15cc016840707fe20741cc40338c02182c01784a301a62e6c05080330d762baa050c06b03a20284318800f01d50286035807f0ae600b41bc823104560a6c1438b5b03fa0a2c06b80170dfd00ce0698b9b005e067c118822f14d2018c0fa82c1025e0a6c0508b19046e09640198a1d00b2018400e843f08522e5a097cba300d6067c115822f0c62004c0078a95163228740bf87f105420a545ad40d38e6200ba03fc02f025a034c534807f03121a8a03fc07f005a1aec346407f81a629a403f8a4700ca00bc118822b08e20b5c06c88090582008450e8b3b048a097c58c40d381a61aec57580b1079e0de4016859516f20e245d440d3805e12042368b9a80ff18043058703005d00ce4848b9e805f053403f84b7080e0ffc0178573005a04d41cc402f805e2de401780d314d2053403f84b715d6067c1e7838516b601dc25084a50065034e03f812f029901fe0a6807f0c1e034c017814d00fe183c0c48a690536053c523819f0bf208c4115822d0c162bac0fa81850f6a20c447481cd143a2a540cb802d051e0a2c44d872d021a285426d4197805e2bac0cf814d00fe183c0c48a69046207d411581850f6a053c523822d1062073454a829b11d228745cd857308d2043425780b7172e226c1468a14830b00bc5cd814f148e122c5d141418282067a03fc02f029e291c5bc8231045608b420383ff00fe06145ad8197037e2bac1cc83850e3a104a0dfc02f1736053c523819700fe06141188ba309161f0c17a872114d1065e017807f030a2d6c1518ba2830b00bc0a6819f031204cc1a98a68829f00bc5bc814d033e1034118822b045a08bc055814f0c1e004c007818901a62a5450186ed143a29a4575817f03ea1fca0a7c231045a02ac05380690c1d00be0a7814d0d4600ba0a7c14d005e165409a412f80e21b82075c6b902bd00ce1bb90ea805f08c4116802f006604bc51c8af30156183c03484010e8203ac0c2412f829a034c0198231045a183c0558a4d046208b4055814d13be146485d8a5081a708ac11680730829020e4c089de806700cc24484911789) (ReplayFast.packedGroup 6 0x10ec0ad80570012001400581f504760a6c3478297052a09641bc82c1065a069405d8339039607340718255014a341a0e9c0f300ae3e743508f68833f0dec0ad83cb020a10ec08684df0226015c3d98f0703ea0d1400581310582054c14c8379149606920adc27d022203cc02b800b02b63a7c35f8eb082df0ce40b786a10702407a0b7c33907023f9a0adcee10d423b02096cf270d423d22079c37b0796015c082843b033e04340ad8111045605bc09680f31d6104b602b81050876067c26f815b045605bc315800b113a44a416084bb052a04b47b4419f833e074a17dc0570bd9074e08684de833f0f2c0cf833505f5067e11581050876015c0058f9b03a644a416082cd033e3de20e9c22b020a10ec02b84a50966074c7cb42fb822a0f2c115862b020a10ec02b8009001608ec14d868f07b6096412a825306720f8c160832d06f20a5c17d840b062a00240028113022219a40568059094a30cc0318c1e8457015c020800b0a92044c08681111e82137c76c906d07963e543d983351fba1e9480a83db047631ec32e829b20e20a5c14a838f045505be004848282b741ec7cd88cd1fc504160ad81130796115c0b7810500ae3e7402b810500123e6c32683cd0a8615ea22bc10508ae015c7b44457820a04441bd823d00ae010474f865d1f2a3e7c26186070d29056e02b80411f2a041608286b90796197402b8041021a137c19a83db02263d047a584c31865041635c8105021a056a082c3cb0d72197402b8041020a41c43128ee321061ecc3d28fe706ae407a082c6b900ae010408884571dbe3b643d2886d020a21f222bc6b9066a015c02087b307b6115c2618fdd20da0d5c3d2901489870f3422685430d46130c11344579902313c3d283570ba510ee02b80410012376c1e58d9f06f619746f2810d0a86137c21d8a19087a0cd41ed8bfb08ae089c01f866e86f7015c36185dd200e0dec7e787fb07950dee02b837b0d7237340898f350bba401c020903f00161a840cf90470582185c03146c380ae3e1a35cc0570d723f3c00585dd1f0e401c35fc7bb07951aee12c88148d73015c1ab85dd200d1aae07180ba8c2f129425981d32081177602b8f87001241141e582a101ee08dc1ae82c111fe3f3a2bdc4a5087610fc30b454980ae010481f44df80ae395c0adc0570082398c004815b1cd6240432e8e6d0a861b4450c84f9044d056e02b80411cc6002426f8e3d079602b42a184a50876056c73444df80ae1fd473387b31c5910ce19c87b085ff002417f43cb80ae0f2c219901920860e142a4443380ae410c02b8005008241ac219907d01d2377c3508fe1001600241e5837905320b0408986251e8a3b741a282fe8867015c2a480570866015c26f8ddf0012010483585dd07960de4005857a8bbb129425981bf20e5137e1e5837900160a64160805706ae3f8426f90428a93044c7a244df80ae04c4219c1111db90f2e02b81111dba04348218e670a920f2c7f0834506590f2e02b83cb0d5640621e5c05702263d140888edd008241ac00486a106ae377c056854303ba286487590730866137c2be850f0bba0f2c83f46ab80ae41ec4a78f988a930cd47cc41d3801210e4004800b087a11fc0e9847a8977152416382cd1fc9100e2058403057e0dce20b8296828b0dcc0a2422f821a128c29e8077037e08bc25d83e58b0a061a0b4c3e502d1199618883150cc916be1a888c683d316bc4c381e88d4f122448243db84d208e21d1c02107b5033e2cc80ce8487090c1d140e9804603a20eec4c903b907a601481e88ca3004c328409d800a02722c5c10d0b150a36087828c84e30064138456f85b615ba345c4d50d151a96089847087ff159c1ff46a3803a22a20dcc2090371140e1c2832c86330ae418c8992806f05fc01b41018a060402350c0090016073e33682eb0caa094c3cd81cf0531182617c83150c120bf22d6c4f70c9116966d982c91b85135e1648d988793036426b85a485af13cc16b81868767101417b435386a60a7c1508cc686930ecc1a4430f87920c3a1a4c2770b5a0d222d2c4c5030d07562d281d4869b181c63f8261189d0d2e1a6834b03091a7e00880908ad3003c86544c7801211de22384c108550f3601187e884d7165423b42218966264437841dd80ee150c110826b079a16140ee43cd8a86131c25d8187079a15a421d80090b411a6601f850e8d2f111c25684288d1b0bb40378295029a036a345c023087119fe00b806501ea0c8a330c34510ed196601482528ca3077c89243cf807605f41e7463d8d4218e2050c18d014118de3f686e08c2b036434580da819f01cc04e839712a600340e480cf0c2918c6045841f039627ca30ac3e90f99028600180a08c0f31047cc82631ed1174e2e98c6518be30f460d86310c2a181c62587b318b9181e62f80570052181c251463198be015c30385128ba7317c02b84690c0e185428945718002000c2e985d701c104de002800106a21a0c0bb81370ae10f2e1e5867c8c4b0444234461f98ba1974635461598ca14641be8c608c2301c40fc460f814e29fc054460b89ea140c06c46078a5a150c6308c650856111462f460180ae17fe22284c10811134625f847a884f111c213846f0a5a15cc20e85190a210f7e2ed83de87cf04441dcc06b07a505c60c68170805b00b428b4147880218541dc814686ef)) (q (ReplayFast.packedGroup 6 0x3cd223aca3f1e4d0796005800903c9115e24888e88877097c303442384c6186220ccc5d17f20b1c6264285850a0a8c1508cf487c70cd441a43d5814a21021b8c0a5055225f487541e9896a018a0d6c02903d1030e296881880bf063400c80a100be0c7c061827307f60dc40d6813c845f08bc69a43cb800e0bfa117c3cb17da0f54687822f015e21dc1938d2a87ab02bc1e58bed02720f8c69f83cb17da02bc05283d512910f8e052802907c60fbe2e7800c87c70f2c5f6822f015e113c67e82691a56000c19780a5066a0fbc66343cb862a0c8469f437b864e091a190c601015d0c5600e82ff814a0e92117c0af07b633f2116c075022607e20aac59901a1054e2c5851a820b029405ac46f12fa10b2057c085213601fc6fc80af211e12bc237857300fe37e4057908f010a426c25780a512f610b2057d05d1f6602bc0148ffb003a326412f80270d2a3bd2057d05d014a02cc6a68105206608d47408fb320f6054c64c80b5015d04160a98c99015e02cc6a68fb320f6041482e85771eb6031c74080b5866a00dc05a4105a0ba04147fd82c10cb209644f383390166353403f8df91f6602943478e81018e05547ad4153820a3fec0598d4d00fe37e405280ed1eb6054c16089e70672055625186250a5a0aa477a41538166353405288fd00d240cc07681531eb504160598d4d00fe37e40528105193203b40aa88fc820b02cc6a6807f1bf20414033815580d23d6c81982c702a715dc82e4105814a00340828153206502be0598d4d1f6602940aa903300d223f464c80af05fd055603f8df91f6602bc7fd822d003a0c5464c40af810a426c83d8029015d02ce042909b20f61224059822f003a00a40138c991ff6055477a422f810a426c83d8489045e02ce059908e845f41ec042909b091208b683d8085015e426a059c085213601fc6fc907b014a1dcc4e7841e80ff3ecc0598ffb06ae0084819807f055a353203fc07f01663fec010822d1932021484d907b109202bc847407f81663fec01080a500ca00340098e81045a32647d9907b20ba0cd4347803704b2160c77a4037890208ec090807f053610640e580370157038c055422d81663fec1ab90331f6602944508d4d038729ec12c89f1058212aa059c085213641ec05280b3193222846a681a78912107c28c85150ae6245a059c0b3206601bc0a941559f66097c34a905c82a713b47d940b38166423c7d9825f014a29ec6a690cb020b3ecc12f8a7b1a9a004c1908e80816741ec043c447014a130448740858d4a08b48198077014a3d6c0828087211e089400e88fd142a37e40df8d4d1d0212940e680850166018c05ac6251de9021e7ad8105045a40cc05280b51bf2228400b85f71a9a004474081cd010e1294216852d02a643942b9851682a708b481983571ff63ecc1bc8ae906b6417408cc2c105361a1a043c077103a11ec2b98481034e021c0f98822816b3d6c082822d206601dc7d9907b045e070c21f80b51d020aec77a811908460aa41a2905c823304644778062816b41ec116903300ee070c21f8105014a0dec05a842d0a5a046477a801907a635340e6808501660924060833921d1046612c81f500c602f411f80e302a605f403040b5a0f60414116903300ee02942528423103a11ec2b98481083e02d46a683d31dea07d413c811902a902d60e680b4845f3d6c082822d206601dc0528ffb056a1d9c740800f1a9a073411784a5103a11ec2b98481016b069c05a8086845f0414116903300ee02947fd82b51d021d9c0078d4d039a02140598063029e3bd2059c2c10166121414c410599320f2c7fd822d20660d5c6fc907b014a0f348478029020a14d41178e80879b02942238849083a120428c84a108ea144a1e5cc991f6608b4819807709d90dee7d983218d1e4172116c22d19323ecc05283211ff60dec6a683cb1bf217dc0088e81106a0cd482e43cb89d63eca1bdc3211ff608b464c80a5114201ac6fc83d3058e3bd4098905c864308b464c80a500360c846a68323801e1712190cfb3053e08b464c801b014a20d453d825913e20b04140905d070a0cd47ad8e8100220812116cfb3045a001c03580751a9a3d6c18e8ffb20ba0a7c1c28a7b11ba0a0218ec29f12d508b618e8df91f6608b47fd831584be256a116cfb3063a37e40528315211e00a4116800d094a041474080131a9a039453d80bf04b20b0432c410580520294352862509463d6c77a852d02090c5618a907a863b41ec1128071211e0c5622381c285ff13b47fd41eb8c0a07aa0dec0a513a9053600f80e08137026c37e40f387fa03ca06ec077019a116c26781d705da06f414a814d01b9099e13389f085f70d144b0422b8642196a0e9c077052a202c18e883b07e20afa0cfc159085a02e4124418b899a061a0b7c5230a6e143a0adc38b21d504b613185a8820b07d40bf815481e70c7c19140a586f6041421d8057014a04b4079815110da0f2c3d98f78825b029408684df06f6044c02b8f2705f61edc78340f380ae041421d811306f6029409680f3008200240ad901510da407432e816f203e0bfc36882c10dc9056e082843b021a137c1bd811100ae056c0c58e9e82b70dec1c2810d09be002419a8289120e140a096cf171f823f8c3d28f68814b044c079805704fa067c052812d1e2d029608684df033e074c1bd8335020a) (ReplayFast.packedGroup 6 0x1bb603886ef0dda1be614f90e10f42411c2ca80cc8ddf01c43fb46eda032401c3d988271d820aec724442f885e1b4c04246eb821a1472369c0410a3910be369842f1bbe37044338cac885f1b4c36e842f02a2348a36ed007041a4062217c2c7123e0a7c21790428c6f18dc00586c28dab14ac10f40b784be1ba422380b68c6318c411d46d3810a1b3605286c28d8f038c39146c39032087c2968519085a107c252848104d518c619786308c13182414a46bf8026171235ccee7119a35da356d04d1b9e247c8044687a09a23346e744dd802e281a042c4dd01091a0e15581608cfb097c50f44dd8b2a029406884dc8ce7165406844dd814a07e428e8611047a13743398dc3119a408a339c673092637a2339c91f0aee4132042c5870ce6021233ac0770f7519ce05286110a3a19bc6f6891f204d19be2ca80a50c2f087c2e1c66b0b8502162c390910b2a03340528de90b92147469e9023058e07fc04245878b2a0294068455f80de0bb414a455b80d2156a01fc111007d0f4e03483d2815b02b4284444d89122772115c6d105d607ec3d384f704550d9605288fc815b15cc86440a1815a19bc05680a106ca113433087510c2d11362fd83b5814a10ea0d9c4ad016902b60508365015a06cc1ab80a51b1610ec7a0830f895e02d20d9c0ad1e6a3d1c7838f27054206cc08685b31c35089e2a186a3089a286411341b381423c1c7a38f451e4e244c619801b054206cc36882b391ea1b920d9cf471e0e3c9c1508f4501420d947a4864d12d2362c45082e1093a338415c8657036502b605080a506ca0acc056855f076a1b442c389d5061d161e0108842876b0d943a884831ebd0ace05680a5076902b62a180ad05662b0a2afc9d51eb50ed64ea8f50863f25f423741fd83fa0ba40378275063e0ed4006435980d2268a192c58712fd0c3e7ad8f510bda364a0e2c32515ce2b8c1874139838a0d62050c0a10abe0d9478b8f1f090e04e43198f188ccf144c2dac6670dcd04e605283150a8630bc09c85128abf028478e44238da2091c1228339058243fc44886488607098422583db0076108c30d855f060616d2334c65d1b2d19666cb86591875028605086690cdf3d2c32e8f348cd30d9405081bd0c2d19867ae865d1e75196e61d865d186119664508cec8c2f3d8432e8f3c8c0f111c89f43e5888e1562159c4a5087e0aca1c6c54301a20994289838d13da00741f246059ec6197479f45fb9ea6197479b45f39e66197479245db8a5618b2159c46f0ae60aca2ebc25f0d290836130837a814308340508f4504c23cd41bdc37b047102861b2820d014202942eb82610bb6121c33c8f370d2a121474a45db84c23cf41bd84b08baf06f47ad4483895a435a050c365041a0bfc01180070a86029428980d10c4a199c34186e70cfa1b4c35680ef05fa0a6424180a08a770ce4269c54721fd120e1868f270fca362a186c48700ae120a050cf5f1d323cbc16481311e79017e0508171061a176c02f4191890e06420f7c4af084d057e244863282871514323811102bd04f60be81ee811b000c034818d011a04f40a189ef05250286050853b063e0dac1394365814a134c1b28f4d0a2614647aa837d1e8516862eb827089a73d0c1b28f4d08aa3d521b2cf431e723c2c7aa854306ca3c6c2a180570f66144c28b8e97004e0e321b2c057035908361b28f0b0be63c2410685a11e2108363028f0d041a30b41b28f0b0be63c2478780a519b6134c00788a10ece360c78082d30bf50d9678685f31e120d941068c2c8c0b3c3c7838f0d0be6203c78445a19e1e18142c2858d1e1a3c1c052880f19b60fc40c385230b4118167868f07014a115428b43659e1a3c1c78780a50bda360c450836488ab14b420444398b0e0c221afc01d030e0d7c22a84388be73c34106831518590d964078cda841b3c1432e8f13041a3c0413185f30cc23a341b2862510323c24785844b0852091c256833921fe3c422f9c2630a8e1a54746420d841a14b42a189491e1108360528f050cba3c4c21d851710323c242b98f0b089611bc88884ad1b063c440cec2f3004220e202dc19d00b502e605c820c8bdb111488845dd8cba400a145c21101ad072614581c88ba7197460345d18cba3fc22dac6dd066623c22d8c65d1d95169632e8efe8af7148c25f456585420a7c6954173843205ca016c02d0a290b9e2b2857b05ce3cba2bdc387070a3d822b2d00f20ca0e2c79e41938aca064a0bdc54b02f5152620282fc897f16842c68514831712fc0c5451b8a360b4c1668fc48a3736d41648dc48a2304442a0801f042a04ba26ec07100ee13742d243e58bea0f9223ec47b08fa12f40f244ff8222007c0974051803e0142083c5b10b6a144204bc31f09fe025c02581068a1f008c86744df89be402444c8f2889bf137c1c4838b20a5137e79b83871ea513466a181cd1ea50e261c483852051132673d82ab1985117e0c3845f0b41130e84d8fab05563512260cecf1b9e07d479b44bb80e2134201fc187007e150428b44858a8e257428b448392ba03420d6c513035a145a21dc0d10a8606b4289434d869a181c21d82691fc1118e33a867287ff120448243e58be61744231843486c30a8c3d041e58b1a0f92017c4c903ca11ec003802e83cb0794264854306c210d400384fb08fe16341ff85a088eb1efc23a838b070e))) (q (q (ReplayFast.packedGroup 6 0x17c11e82310cfa04e414080350c4a0da4077896a806b19f412f819b20be0f6c48889090f760cbc160829b000601a414980351a590a062c3828110ee0ce41c042818132403209cc25f0336413435683db122224243dd832f05820a6c00180690526349401ac38f01ca00d2077c32f0536150c2e782ff0dce43fc003836f01de04e414b425b825e144a046c08d00be096c18782810553097c1bd428182961ecc4138c0f0c4a30220a5cc890c4a150c0a585130b6a326a12dc08d061e0234118825b050221dc19c83810d5a1eec034903f06c63492140c0af13aa410a12dc67d04be417c4ad90110f7601a482383631a5908c602f823d18de31cc488841902f70f2c3dd415d8a86199a046c05f033602040ae825b02f608c412f8695084602341e8425b8102017c0b8815d82ba08c412f868f1cde39e431287b31c1d08c664888271821068e33e88cd1921057612d8280820731f433e907680fb1b442d687a680bf017c187807c817f00440d1407d80fa017c05f832503360c0c0a5815d0462040c83e87b31dc108c676c87b3059d057619289d502ba040c1188efa82bb27540a8835f05520574773808519a10aa64ea8489083e1464289852d05523ba21afd0230f663b0a181c32505f700640c6858b007e17d42a38172817f017c03e830f017e052c0a082cf0f66209c70642cf9dce42440a9c2a90da214b43e7414b913a1bc435c857301a102fe0a88019017e0d642a3862d0586145c28c85730de2050473a87251a8102fe00c819b0a8e18b416185170a3210bc2c783350e5e05ca02fc08100fa02fc0a5819b00be054c0bd835508460984776823185520866296841280bf0c94040805f05f6040c1aa88cd113a3bb2081c01d0205017e1928011010208f4251858b0576017c10c8231007d052e0cd82cf02f60c0c1aa842304c239e47768335068a052c19643559de21ecc84e430382920b0c046414b86f2052a167c2cf02820bee77287b3210d0b3e16186250433422c4669086817f01f40408219017e0f4421182c304c23bb417d902a8587151c2da862c843302040a0830280fb0b0c187807c82a70c940088019031a162c0a98235027e00fc1f6898b0bea1adc28382188587020403e817182f6132a0a5c23b0536052c1244153884205c40a983390d910a9e21f8aca80fb050403e41038a6a00741af407d8b2641341308b7f16f6066c34986870f7608e482880691222091c11b8d2505820b3c161833906aa0a6c153872b05261e3c1bc898b0b3613040d286cb00fa1b443d381030f71166e2a389a48b270c5435645878a16244482f4141803a03442a186a30282144a251c01d0945152e2a184128947191c2a2818d0946163c10c44a38a8a09c21afc4a30a7a0d7a27bd03f09b72754827433b89ee136a181d087123e40820d1c05f057504f6163846f027a068c144408da13a2f24778826114461eec488882704720cec1a082c1060639f4197808d1929132e82a905904c2108a0bdc4b505a60b6433e88cd21ba10b40608c9102f63bb21e8d02f123e427205fc0bf119a40aa140d05504d7247c805425ba0ae415413087bb102a01a4693417b867214b40f989a481330b1c37d408580d21eea040c6ff038a0294040808503f201d46c181f900ea021426582c70b2a145c78281310a8e3a32040c17b013202040208595010a145c3618d9f058e151c0988e9e82f702040208081010a14743618f788103026412d8385010a16540bd88ab0b261c1c16380a50502145428c841f090202042a5826a84b7029412d42a9868a0aa20bdc099010a05ec7ca425b810a14743398f7a8133026404286cd1f0d02660428f89005e3e440428f890b2a19cc005809908fe36740fa84a5042d074600b80dc810b02140e2c0a50c21021637f822d010a07140e8825b19c1074604281c503a21b4c79341d1810a074437c811107a107460428f35038b08b40e880850b3607142c3825b194d161e163813109d6332a0e2c587038a0d0c36141c5838a21c436145878b0e1c246c68ca7005e0a7c387470989d6338c665802f068a437467545878e12161c6c64709923e3cea2cdc6cd03a202142cd86f98e063a3c388889d1b0d166e04285951e4a20740ee8f3683a3074408886c2896f1654107c1110e19074637c820f096e166c08781d08df3021438485950c8d0f4628e8f290b2a42e20c1c6f91b99027e3c8809f080102fe4ab84b505420b244ab813d12b6233486e829d07a209745248183017d1c46794802f1e611a3679b802f1e7d037606e801f0d19096e4338d91038b0a7c34982c712b62584140825b038a20d2384c7110e123ca2388c0770f763d3a387d0e11b291c266c6891f1e9d04f616380c0806b04f401a468d899e1a3422d468590b63e922a5c4a5017d05ee0428d9f005e3e74169819b21ba04c419c8e9f004e152c34280a507da05ea383cda1005e36a22c9ccf7005e33fa266c0711f0e19dc7c64337866e11ee2ca816e866f01ac19b847b08fe164c0fb433780d613340c581f7066d1c0e052851c8dff01ac37ec0a503f1021605285c901091bee48880f720b91be616386ef9222410a217cd611c9e23347294085810a1b4c21746ed866a220a217c42f0dda1bbc68a8d230b2a03344558d368ddf10bc37780848ddb10bc03880850dda1bbc37c8c5f200e07e412f869510d9) (ReplayFast.packedGroup 6 0x4a4041808105f605ec1358633090e403a0bdc245201904e609c886702f504e609c831b02f7410c09cc17b10ce04e20bdc129010204e4135815f201504e60408138825b33144508c128253020c140812d02f609fc1ae82a1025234aa140c27f02f604b4041814b1226413a13fc17b10ce04b20bdc12d010605ec13f826b0252344a13fc12d010209ac12ed00b034e401a0bdc12d04d64022096c08120aa4134041812d201a05ec14f84ab21c20b0482f84d50c8a4174325848b0c4d05ee0948d28825b020c01182ce8253173c8654093814a024c76982610252020c12e8ebf10ce33344508c1d025a05ea12ec09304d63b4a049c08301020a04130825d014216644ef813b01250976094828106060974041808104fe0c0c1308083003e108469180651142003412186e318d909fe222801f068224542148d2b00ca106c233827e8683349c450847718e10c0e433825d84ba0c0c18dc26b200d0c0e041826b1a26228423b8c5c85f7402c693806f09da2284638425d81060bec12e900685f7057c040826b20150a9e2cc89df025f04ec09742818102410c09cd05513aa4172094c0a501060a0409c80230c4a3b4c76b82610d161c6c26a85630a7a04a475f8a7b199a15a418d87c90a1d04a602f82ed03ae04a4445413981063b3c15382f5029604e41bf8e590ab240fa17ac86720990a9e04182a720990a06140849305e9052e0a58d2485eb0a0404182f504ba3afa17ac625054d0b3e03783ee854f09748044139881e04e469242818502020c769904d003e151432385130ae6146423784a5086e10fc20e90428503020c04082811da2412c07e905885030a04040808304ba124c805427f84c211bc252823712220b0413f90ed01c10a06040905484d7020c12ec06f0f75091603784ed046334a44508c72840335144508c9083b3346c4508c648347348c4508c6c82f7108c76b416d853608da0a5c8a118dd051e25689dd216e11bc21484e90b7e15d42a785330dbe1b6431a409981320cb209dc79102761002099c1cb068a26dc20a409380da007c1088791080204bc049846101ad04be20085b7028d0476150896b18d904660d38d1e81cf15dc1bd87a1047e08cc28140bf890e277204cc06f06f20d6c08c8298811b0aac24886308107029401ac099010200d40508083011a0efc6b288271bbd02360738081006a028404c8083023a023404e812e811b02fc4e18547011902fe1f180be823b37740aa8de7026637c2073c083010200d4050811d010200d405080e700be371c099c4551385039e04080350142017c073411d80be3702073c1551b85020e0bd8082813b077c00980670139020e04080350142020c07389c30a8614b43b981a281cf017c80b4083810200d405080830132047402f80e7104e270c0aa852d0ee6408a073c3bf01ce1ecc727411d80be270c296811d18c6243c0aa9020823b019c47e816320423b141a2819e813b16644e18167082a1e140b683de810702640b98099013a04744138335010200d405081d90476020c14d8133029507661d590188347017c80a411d8132027419a8081006a028408e84eb0962351208ec335096208ec08e902a82f702640b9c2c705120cac4b0414b841a346a02fc39700e6166402f89c2813b02740408035077e0282041c489010503be24582ab0c520d24045409d813a03bc65e835312ad03be04080350142155c662409d89d60272073c0ef01cd02fe14f8489122e08ec045841f0836167c19981d90aaa114428f409d810200d4050809d0132020401a80bf014103be72485ed1c9d039e7258e070a8a270a05fc0bf138a1dca05fc1551c96398c54b8a9912a604cc24482c10536022c044841f048a092411d83ad0b4e039c12e834105e9027672685571cf102660408035014202646e9809d0aae36fa04ec0991baa23246e94099810200d4050809904c2155c135895b0aae403c2ab89d5200d02660408035014216644ef8099201a0e5c33586b480bf027406784b9001900fe1648248806b0294040803500be00fc05b84770366097c2118de2816f11dc6ee403f807e00d404080ef016e27546ea81a30f6637e205bc2011ae900fe05b805f006a066c0a583250b1600fc2fa823d036602fc3278423180902fe00c818d017e0a9c0b9414b810200d46f8820d1ba102de01a808100be02dc0d9814b0586378a0a5c035025f27546fc814b04c205ea05bcd691be2209c6e8405f806a017c05b854b025d08066e687b31bbd068e6ba89d51af904be05b825f0056066c09781a30d1e097c6b98dd3040237320d1cd591ac61ecc6b5412f804e191c2a2858f0a2605cc0978a6f07f6101a0bdc9d50d1e37520a5cd6513aa35b205bc2a91b9d017e01a805f016e2ff209cc545082502de5fc8c010f6618945f8405f806a017c2a580b681df35e46f887b31ba102de192819b1b9e37a4130869505f635da02fc0350282017a046ccb30f66329202fcdcf1ace209c6f44035811a017c040803501de02dc081c2190ee502de09c825f048e0ce434a80b7020504e618781a3192232543d98a230a76308a081cedb09a6040a077c03500be020415480ef02a204e40b8817b029505c663287b30c4a306a09ccc8904c223343d98247191a14ec61040ef9922321c3d98625184500d602f8081006a10840b8911106fe10841cc4035811a)) (q (ReplayFast.packedGroup 6 0x116169867d18da0074191804503ce401a0adc23f02b61894757415b814a056c1268f1482b703440cb857302b508fe7ed88cd20c1009e1da8035004e08fc32e8fbc847f07b432e8f7505a608fc08881311d5508fe44e84691d55009e1da8035004e09ac088865d200a08fc77f426b8cba401411f84691dfd08fe3d990a8804f02941da8035047e197401341dd8b2e1422013cdbd074a009c00e8d810bae301a0cbc54301a20774289858d094210d44f18196847f19741da80a7006a09ac11f824d04fe0114013801d1d7a19f4615427f8c4a3a6c44f8eca847f093413f801d0292227462d8fff047e0a06134844f079d09fe022889d1e46227c7e6426b9fce22742348ee2849b165c06841bf849a07740df424da00e11d439941e78956348a053c035010a0ed41268111014e3f4c82c8dd11f16233482a40a783ce029c32e8ff9113a4292126c085049a410404282678a860e94289801d0a3231c40d09054849b021401a82270a860e94289801d0a3219740428c970342427a113c65d20f1085e7c5811f8cba3ec2083c3870e65029e32e8df6806b029433980a5010a029c21d803508d2089a01ac08501c6041c01a8fdf1a16150c289851910b63fd2083cf8b1eda22747d740e39b6a01fc6d140bb9d4601fc75a40a7814a1bfc042843b049a150c1d280d10c4a047c0038573044e0284875827903ea0de40e580bb0532041c16086ab014d02ee37f811f0142021418a8625044e0934068857304f2072c1d280070a86144c0fa8625010a085c28d80630176129407187d72226029a126cdb5006a368a113cea3006a3ad210bcff720b20d547d742018cba35c20adc15b1f7d06be32e8dca82bb197477e40858402021403f815d1b3e0804042807f02ba0c346d3415d84020574042807f0a8618940d78ea909660b4c21990dc835f119408f80a100fe07d410b8f91035e3e7210bc4b3042d06be03f8345061a43747dc415d810a0506052815c810b08042a1824d010a37646e68dd3028200241a18227087905062a18513028214640d08bf8810b099c0428f87061a3e3a042c261035e41141ae895b0556401c0428d2284cf410c186905c849b0804126865d1f760c347cf424d8cba083483f830d214d041e083849909f613cc21a4245896618f43784241830a0b8c133423f9eea316c75e82031c8908061da8200844f1294410420184023da41868f70840308047e7830d1fad08062a1841304020c3471e868f062a0d32100c2011c860cd41ed831518ad08067f0830d1ff506be2a18201001206ba100c54301a2144c2b9851908de129412687d683e319747f340f3862603ca0ecc4050cc905ee2ec82d682e30dd41204155821618fa067c0cf138502e62e680b8828b04340a241439b5e19746de412982523d9a099c29f045d04b632e8ef8825319747ba40e98226162418440e78716126a059c067022617c40f185890a19013603f8e9e804703a426a868b00de0bb4011864501b60a54280804d012a28b204cc0a51141024e03f8f868107043426e405f8226017a03fc083025202cc040807f205601bc04980e7013239e426e84ed1921026619a809906720d14776801f02f5039e8158111021a3bb473c834501330cd404c407f81ce0434094808300fe176c0b8407f81ce043404181290166024c096806f09ba08f434a834d037a01fa096c10d2066275480c40e781ce02cc0948093010602940d9814302aa04b40b8801f01320ce4099817b1d0504ce037813282f7151c31681770a321cba0b8c07f13aa3b720aad0350846097c11d81d9055601fa0a1c3351cce06f4740413385da439c14a412d868a0262073c1290106039c096810d02f504b60868123a11e275483540e7816604a404180e70226017c09140e7816604a4049808301020284096833501ce007c08883a5066a039c088801f204618b428c90d31a7a0d641b48c88825b03f473840e781ce3b9c07ec02305fd039e1a2832d06f204c41b482c101ce03f4091c17b204503f6037829881cf002c00482992046089c0b840b38252020c04080b301ce03f40f889c30d3e14b4839890f192103f604081290166024c0418e7903e2044c347825f07c60802073c083016604a404090870046039c08683a481cf020c05981290102421c0118143012604a404080b31cf20cd48438eed068a047c28180a08167024c04080e701420efc04080930166039c0508129010616644ef8113036609142e18e82816702cc1df81f0816702cc09480930106020407e8581014103f62bb823f05920cd474180fd1ce102ce04981290106020413580a1022601b4135869304fe048c09680ef0165048e4ef8519138614b419a81230266055213fc25f0d2a055608981551dcd09ae1c28287047e0cd411986951c2108fe2bb8503047e0dea122c7b700fd07c6040809301ce02820bdc023074904e614f87a082530834049c0a50252024c349813902f609ac13082450896244c11b8a231222186c30c87630cbe0a7419f877703e217a43444245848a04e40d1808284d70914821417b848a0c6c09c817b0105091609c812901060204349824504d60984222827f11420a0486b84a5059e2454253865f046e244430c829d03e10b3e38282c1059243f482c4281888a31c448a8c7484ff111469389151a5509ae1189055088e245482e42458272) (q (ReplayFast.packedGroup 6 0x111c64840978042036c04b82528637153420d43058c560c12186c57d122d0c2600d8322860b04dc17d801d1f120c6c6d0830d014a007409b82fb06363e541848f7b0e063e846d083050ab615ac67b4309803a04dc18d8da1060a3e2417d833f1f420c2444f8f088613007409b83091f290cfe00e8da1059a08b42bb8f08865704440bb431b803a04dc17d8f95038a3e84052801d062b27547d2430993be032428c892519ed0c1609b801d1f120bec6218f95060a0c246d0430d9ed602041698fa10de204c42b9820f1d410c2600e830d0e063e8418480c4861b00747bd889f1e12277c28c81a11f450c1600e81371f2a0bec00e8c431f460c147d089050613121c7d2427f822209fa182c59507fe18ba17dc137052b007414a42e380e6007415842d1826e0b2e32e8fa8852b3ea4131c65d1f1104de052813704c63ebc17d8f9c84c70034369821b843604de09b8147814a06ca09bc041059600340a3851d026e003428e82d11eda108403782e3114231142238305049611741318fad0c9a046c48182c1052a195a182c51d1f550b8e67c82e30a32144c29684091f550b8e42d8fac85a314741ab813785c604dc21442cb808206cc16582d085ff0bf417f42cb8cba0b2c0a38dab035a11147db42cb83660b2c168c421037d084e109839c859700340378147042e197433b8fb6854b125425d4147801a012c349805f16362c5c7c38f070e063e5c7cc81471ed20d5c02082ca828f12b40a384290d2a04c4237842d0a9e112430982d10af215d41524303822622842a3862d0422103c27f42cb895a119418f82ca8563044c2cb873713fe206c270429585620a5217fc02f057f2a0c15f8ae907fa0e7217ec07707f2101417e880a85c712b425a8da285971f6c21684ad1b4509ae25687a10aee10b4237842908d60b2c2a785310aea13a431082a4801b0104006826b1f3a0b8c7d782fb93aa3ee2171c21f0b92146467f885b1f7109ae006821b9f7a19747c8400d8436003413581b31ef909ae308881905ae366a10dc00d0e7d076e29183d881d7121c67e400d83660032025c76f1f0d0036171800d00963a8c0ed8da31f1612d429080ea83b7085c7c58477188a228467c81ab01421e841518fac8357027c09bc4451f55012e171804b03560c2409b88190a5a1f6c21584451b4906ae2cb81ab12f61f6a0d5c07505fd038624084a508f1012e3088071001a0b8c35280e10bee005c45084dd03563e4c7828cf31c560c542f081cd0512069416081f301ae012c12941ab81c2197445086111e2634043d082a31f75038630880e1187e3e4c78284470bc242c4029842b08523d9c160852d094a00842f5851705de163410d40e180e2184432e8c491e260c0c2238577070a0084214842b0582129429680e103e606ac28b4107888e013e5658516801b013c7c5804f001a368c16684b50aee03ae13580a0801b013c7c5804f001a0284455814f1ed90036027800d11420a9c08f404f809e0c6c0ed8553026e0c5408380ea83b70c6c0bbc54703b61c342ea85ae826f3e4c789889f1b55013e00683b905f6184418285f70032151c1a88583009e05da006c2e3001a053c7b68f8b059231142238577014219747d8809f9596270a006c2e3026e003418d809f0bc20c3408384d705110c6e2cb870c813f027c7c980811ecd027e18180811e02227c6cc400d80e2184400f800d0636027c182431b8c220bec182c305062b3e4c186cf0508e63d9a182c65d06073dd44558f1285ff07e4102c1ed1b3904de1818205004a04dc2e24205840a09fc18282ff0613178432e87331b390c1613f85950a1108160128597040a142400a409f8b2e027c4f043038d7a04de2a381370c590bfe6248447043210aa17dc597025f04bc28a42e39f2e3e1c32e8f9f0c2220646cf82d78a5a1f6a0f1c53f03ed027e04f81e3129a0ec429c818a81d736646d582c901d50b3e22381ac853b008489c427f804a0d442a3837684d7041c273842c84cf19747dd41bf9f1206fc7c58f8d00823e1c7c7824d101e33ca126c06b07e200b42bd81e4835715cc0d5423f8a4a12fa0f3c4a5076106fe7c58f891f1a3e442668d9d096a435c7c341ad896a10a20cbc5190c19050637884b3059a12a439940ab890207d487581a508ce072c05580bc81fb0cac14440d18cba427a05dcf8100fe40ea026c04d1d61029e24580c4810b3fcc62981a11fbd007607e801c808b0a6c860403581f61852017c0770ac20c141ee8549082d00a632e8ee2804f40c432e900a803b021400e802f004e0ed482080290226099a014c02f010a3e2c7e9807f005e02941c640278cba009c00e8085006a00a40178625017500d601780850842127c05281ac805300bc3128ef2804f00740178085004e047c0a0801c804f0074013865d00fe00bc04287b3213d009e32e80a5003a00bc04283a5005205047fc401d8b9e00d405383b5004e00747ec80a520ce375c2108045049a1a32022c1972022142c029401d804e0ed40538035003a37646d780a501a2065c2cb8dbf08e6362200ec027076a029c01a801d1f263d9c7c380570089056e2b9828e808b01141268f04808b0b4c0cb80531eed007601383b5014e00d411f815b008a02940df824d0a860e94289801d0a3230c40d08f3a837f0b4c029867d074a065c00e8c5c808b01140048113037d) (ReplayFast.packedGroup 6 0x1194811819718c20c8c68b821f03e614648694197920a068408cc481032d045e0e6886e814f007428e8053014e045c7318c7b066a0f6c835411780a6029c08b83350232321c1ed908682330cd408c83db13aa02ba08cc9d51915045e73789d51ce5029e28e80a70ab6037e6978d3b13aa34fa053c07b0036017c28e81b703d6029c7318335039a045c834807b01be12748368a030556122c4254117a0d201ec24e906d09162162053c51d036e046408b832f014e275411790d30a3214542b9828f029e3ba208cc1191bcd045e0db80a7022e0cd4117c1bd1ce5045e244805f00f607ac28e89d500f639cc24e81168437321c1b19086833b113c41e405380a600740ce821b1a2e1724810421b803a14748348d3b0752156c6438281210d07ce00e81b7204208b479441b780be1474050419d80a6007405386d52041029e00e851d20d2029c0ce908a814f421c341908880a7014c00e80a7034e4052053c465003a029c0cec6d105d607ec3d383d50675029e00e80a71bb604664ea8dea814f00740d3906f014e41b2029c01d00a6023400e823501c334bc0de822e80a71194192801d0036038402986d105d607ec32185e307aa0db2070c01d011b40544ea902480a700740298ddb20de17bc3784053803a06f46458281015d010e32e8eea802b023400a81c5033a0d5c02190112016403c05f9006808702940218015033a0462021c015033a04dc0e2808d06ed0056052808d0042053c0298015041223ec75f82590086344c450840d18ba391c303900680870234104809704b90056029808d036e038400a81b320c50056046802103e601bc00a840d09ba348c4de884917d10056046821b090e005445081b3109231da00ac043011a0054319802b0461086e04681b3208d07ce68990071142121c4248c5c81c306dc029808d01c2069c82240e181c2023415686bb04e906de029808d0042086c0db840d053906de10d808d00a603840db81f306ae00848058d1306463174354900c84370234029821b06ae401c177c49107010ab60d99010853b0d5c689421b86ae403a0f9c3571c8d06de0a783571d7d03860468f77041204da029c14f011a008402980e1036e23ec12c81f31142103410d8805208a397c3038c7484373b344ea8ed483e707cc69181fd93aa34aa0f9c1a7100a41120dbc0530233023408c88a10366411c23b8c76823304640d98d2c823306cc0d3904681c3014c0468f87019f27547c74053811a014c04b8f8b2082025c0704053819e066c046821b029e0bbc010835f00a6081c1608565054219fc822847718e9033e046821b019e4104070c02108ee31c445082ad1a4d033e046821b019e03840db8f3c81c30bbc038827d0b2e07240f985150a32145c010852d0232411421680e1083d046629682a111f20ce40ac40cf829e3b547488ecd0b2e145428c841f06ce124460e88a11999023602081fd019e02341ab819d0366407408c88a108ee31a2046c1fd033a04dc0e280cf06ae008414e840d1a32405c23b8c6300220234816429d83fa07141ab80cf033a04dc14e8e4d066a0ed44508c630d5240aa1dacd1904760aac816429d829e0d5c0e28ec5033a06cc76440cf83fa071406780a1033a04dc010829d081a0ed4010840d070a07143d282df1a8d0a760fe81c5019e02840ce813700420a7440285770582094c0d982590d1e3a1a1dac38505be20140d98d5285c330243db8c26853b071401087a51cf615dc46e868e819f07f417083bf076a06740a780cf138614b414e88a1216e10ac634844720390ed60a780cf038a0a7480b88a105d3027c63142e183fa0efc0fe819d026e0b844ef8519138614b40ce8021053a22841748805216e3a1c64f831f866a0482174c1c505d21edc732809f18210ba683a809f19250b860fe819d026e053c0ce81c505c238547098e0f095a1b5c70542e1829e067419a82e912b206cc77d429d853a01b42cc801505c206640e383c50d690ba619a81c512b23bba0fec0a50cba0ed40fe88fb04b2025c104802105d240c41ff840d0d1e3952174c3b503fa23ec12c802105d210344028239066a3a22174c701100a355212bc7011a9507f632e83b50796228401083b9029e0fbc1f883d907fe0ba40378043115a095c19c81fd094a07cc18f43ffa03e069c69043f199b23b8c24486331df10fbe1da8d4b0e0240c413a86bb21450ee61da83cb11420084038835709ba0ee46908e550dda40ea1dcc80507710fb62228ef887bf382c70a869718110c7e18f815887b302d425687011aad0f4632e83cf992e11dc83c43cb8cba0f2c1ab8c6b08ee407a1e5c65d076a1794841847719410ee674483e31aa90ed6052876f04ce275409b8097023d0eae1bf8428874b111c4944399815a42121cbc3051f4d0e4e09b8fa0813f111c04f4169a0ea1edc732409782d2025a1c6c65d21190e06319900c86ef06dc82b4199872206641a585c0868f096434741b780422012002c57d04461204002800b0716081c1a381a882d300841798897019a133c2f581b70fb205a21bac38705bd025e04b86bc86df0e1c38b435f900a41921adcc2307b63bb21aacc9307b6426a1a9c0f5001e1bd202cc0f5001e01621a4c29f040d025e03884cf05e6025c22d43438cba41c21a0cc0f1ce2392c4898e7284af0bbc010879b04ae0e4c282433f888a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6a018c03b008a00c40048025096a10843ed84290a5a15342898e1b18663a4c28c831e8063009400381ad096a00c40318727088e3b72031cc1f0cee3092018c7db035a153c25a81f500c614c405e82c1058a0b5411484ef15d215841bc829b21d6069411d82370b460eb419883350062282c39a40458cba0112029cc830cee326a022c045007606d40298141180e37dc0e082ad1c05070634b8de48283014c0da8045007604341d48171016e07040a081cd9bc60e9465b41c1875204346028141839e123c001814082e306cc05bc0b717fd05060b8814080a706d4022803b00a6070408682ad194642940f78398838312d40d6810d016a325c223907880a700ec02281c103d2000c0058069064a0454209852b0a5a04fc157866d039a014c4ea84af084e327a0f4c115039e043420985090a5a15cc0e6869100a7014c64a41cd8ee641da0e0c045037305ac01d41b5808a00ec0da86eb180e043423b8de4836b011401d86eb02d601dc0e783a91aae4214854880f215505ae10c87da81cf41ec3938c80808b197401d804501ce35c460c816b039e123c034825919922054744416b9d1612d43938e8481cf039c1a3848e81cf0cd402280e7180e0f6c6fe40e7808a00ec02ac05501420cd4347825904a609541608339065a0d4407385c704423bfa073d0a503d23bca022c16b01ce00ec0228d6f0da601040d98d68808b0cd411c80450476096400580690536094c12a82db05220d2c0f586c5078e1ac4338867b0a25015619a805481cf039c0b5c48f0cda0dac0a0c6d10ade09ea073c27f01ce00ec076c041036d039e073803b0da60104076823b008a01a418784c881db0c9c194837107be383a073c33500761b4c11d8239008a0964034825304aa0b6c148834b0d8a1ad42b9869106aa130c1ad82ab0d522faa02ac077008b08ec0da8238807700ec14a801d028203b48258dcf008a00ec02a811309ed0156825905320123cdc0738054826b3cdc051820681db00740a0804501da4022051c2a1209d011600e8141008a412c051810d09ed028e00e81411b9e011401d80a300e604d40648c6f02d6195414d8909209905ae00e81411b9e01148259051018a40fc243904e826b01cc8258d25026a073c32a801b053631bc474848b0912411209ad04b20a234942b5903e8147412c0518d2500d2414c79b857d0de211bc82884a505d615440fd83e10531028e82590531e6e15f472c828f00ab053c7674045803a05046e7804500ee0684086825d2099011603b801d008a044c051859700aa0b8c0dc856c808b00740a08e59008a349481f81351d9e05ac0bb4135a09a080c1208c6e808b00740a08e5906563cdc0e68dcf00ee3b3c260828f034a15cc1bc8135052e12040224141803a00ec3ad865d007600740a0838d038239dc01d801d04e9070601d801d0282070411a9029066a0acc06488351a850ace01d801d028208d481484df129e425a156c3af082508d632e838d20e208d484c86a113aa425a11ad071212e121c06241c18cba070400e803b191e08d413ac10d212e27548384235803a00ec73b83a7212505162958144838300740a0803b071905060a0803b003a08d40e0865d1cee05f408685090d7e0e242b9802521d63baa0e0c1410076007411a865d022a070211ac235048302941844235846a19748388c8f1cee424c14083a8846b0cd432e8c8f07b6424a0eec65d1ced070684b90290f6e39da051c06b056201542cb81b90caa028c0e0417d9ea6077473b4089855612440444141807600740be865d0282350c11a80751ea61e9484b423583420f8c73b41418282424c1ba8d3c828319746a18141191d05f632e801d007640a46a1909300ee41c41b18c8f003605f40d08e7705c6134443790968343043415a417d80ee1f720a0c29f1211014e84e8e7d089e09a411a88e11a9100ee01d8053003a3e22029c01d0076014c6e78141209640fc827904d054225a42439051120a31bc368801b0565050601d801d00a603b66e7904f209a0a7481f805704b900ee00e82ad0076037e7d080a5062a3e5201dc2ad003a014c01d8de701be02844ef85191bb6249465780c917fa06846f440df8f4a37aa01dc0a501be0ab400e805302fa03b401d81238b32170c4ef403b8076006c05086d1067a1b9201dc12304fa05044ea8c8b04d20f6c0d0844f0d1e0cbc28c803b08620d020a0cc7b122641b2076c17d01be0ab400e80530282006c0768053003a0ab412041418482019c0a08c8d1196322a120c0a1113e1e84150909482fb037c02982ad003a421c834817d190e006c402908882fb113c13483db034200ec19783350a3205f41f98e6e8283050484a89132121086e1c8824081bf0ab400e80df00a6007415682750436070c0d38c7a843741a4844829d04350ab6052801d055a172467b8f95043e146434242ad803a014c2e4827d07ee07e42ca822d1032001c1dd88f8853b006c402427587ee242469e906b08ae423a075c48901d5014e0528053003a402481f851d09b6412a12ed03f18de090c134803b0072294c0728e591a4a004c14085c483e7415482c905720820b946384197995607344378dd480a702940298197003a3dea0cbc01d1f2a1474053c3151f4102361828e3680a7029c029801d011a4082029c0a700a600740cb800703f1065e80a8e4b066a) (ReplayFast.packedGroup 6 0x6c03c819120b2123c0058259102a349a03cd041208e12bc3bd800b1a45015601d80070062108400d802500ee0ac436981a100aa19dc020830902ee100c0ca8d29107a2054363808880ab411c72b8f35096a10b42968041029e0c2428b8ecd02b6348a018c03b00f20c8403c80070076015401881910036201405285ff205500c600d81910062123c00582590cf2130c11b4031803601041ac8031213a1f6c29685130a32216c6a2405580f2001c01d80550cba006c3668805008240dc184880f1a41015603c865d000e006c01d842100ee0094158800700ee068400d8025007619dc36980551d0901e632e803b000e01e484180d302d241d2069c5950da61424020901b1cd20c241f18d3480f300ec00380e70cba040403c80c901421e940b4901680f3006c069814104b203944f881a1058201e4142819b202e03bc68a4141866a1edc4418d148203197400d8101091e0bac005825904de09b411b881505e2061414d8d39071e0a4a080c101028205a6257846f0ee615cc2968038828341dc0b58e648203006c19a88830202003c03485ca820334c40a38d3681cf1974003803b01ce0404020830901a609644f882c1050a407c08cc5950c2d040632e801b0232050408686bf02020aac21286d5203d05067248e6b1cda227c1168e1a8233197400d833511060404007806b0b95040669b8d151a72227c1168ce081cf01dc0d080e7066a1b4c73640e79106014c3698d3881cb201472440d3846e20541508d148187201480540bd900a01ce1778d1280a70104184403193ae1114850883d1a91009603b81ce80171a842ad400780760094003803100a5001e01d80070016014e012800700a61a946389057017a1a9403986550536242482a40bda016244c82a4053804a001c35281f2804b00940298007007602f4061873b022611da061c5d3017b277c1df8519017a030c1b38d650f6e3782061cbfb2176300a05ec05f17ee027c6e04053800e00ec0058025800e00ec01286a502260f4435289df077e14640b4833f08390096003803b0cba009408986a5079d0096116805f05d2405a005c4af022602d2003c007001600ec61880871e69002e003800b004a2fe46ea89131ba5002e01280070076002c02980bd208a111c8888118817b244c82180ad83224152029cc7118da12bc36b8c74801700ec01280070016030c05e80530159030e210837f075610ac252852d01a5002e0058c79040e0a8463a400b98da108463982430cee10ac00580c2817b0a84489820720c102b613e83a1208a159469582b905ce111c072892102021f02029c06b208a011e33b905c804b001c01d80251b7e011c0188dd0808f00ec0038bf9079a3732018c9b91b9a0e0c20d4025800e00ec0128031201612bc80386e918b900c601884af008e1c9c3749042808f011c056403198e24104018805320b102b66368c770d4202ae4ea8c7480a71a8423b40478fb614b401886f10ae600e60528516806331c41679040804b00ec003802518ba401c807875f2019009601d8007004a01dc210837f035a00c411580bc8063411c33b905e804b01dc636867718e5001e0128007014219a45f985951b2214241d38d5a800f0094018803b000e014c1c287a5180637cc16f80af089609a43938039008e1862029cdc517ee370422389151b9100de32e8e00804b00c401d8053014202b43d280e7028212bc237846b0ae6142437487a105360e1416f8c1517da0cd40558037004a0b820a0c0e70f4a04660438c9281cf1e9483a84af01cd02b60568119095e05040528426828306f46334119810e318a060c65d206102b680b84af0182317a029c03b000e02b421080530232197461d8f6112263d7208cc54d0636046420e405380a619747a540538b2a14247a28e1b074e30ca003c03b015a001c04387a520f60e9c4a482191cd1001e3d28c810282001c02941418f4a00dc19a8c15015e115420940ad807600c40568087007640641d3894904323922060c727203102de32e901e815b317c6338c650cee203c0358be680c7001c00481f880a719dc0574037867a00da022c6390416030201bc503049e08e2018c0370062011400480070076014c0568063016e275460182811bf102de05b8bfe815b002405640b79be61d7c6f840ad815a02da029c037008a0024003803b03f2014a031cde317f6377c379865480a719746f28c071bfa1d7c7004037808a0024003803700a602840db81710c09014e01b8031008a009400080070a1205142b981cb04f206a41bc8299052e0bac14d8c2912123bda01bc1b9006301140128007007600c40a08053006e2fbc2638d64806f0cd40318c051afe378c6fa8849006e07320b8c2eb0aa22ba41ce83fb07fa24c413d8250828300c402280250012001c01d8053014205040b882eb00c60a641bc832706e20c3c7074171982e39f40f78e6a82830024003833500c60504263830f19290506004830f20ed018e873865480a700c4022803b0012001c0fc805300c602f6175855115d20e740e983eb0c85018e0048c1708ee39aa029c009000e07e419a865d04760a6c32a8053098e4212018c045007600c4031800902e1018e01880450012001c01d81f9004a080432e8c071b021aa46fe40318076011401887db0a5a06b401280090a2e144c2b985190de20cfc7328c7d063e)) (q (ReplayFast.packedGroup 6 0x2ac692807f20a6136c08980051e6d02ae0498071006601fc829829f040e04ba038c0a5012600cc03880ad0156033c03f827d01d20a846ea82e721e103a6126811c819f044c2cb85150a2e1464296841f085a12040f340ab815602840568071006601fc07482a10266033c82d82dd1ba1033e00280cf1bb103a64ab82071bb102ae03880ab001e044c0568093006603a41508133a0ae0c3c6ea40e992ae04ca055c1130156024a056c071012600cc05680a501d1047614390e11e7e0e2c83340e982820934450807f08ee196c63b847318f102b605288a1015711dc0558c7080e300cc03880ad02260472056c0e9053e01fc4ab80ad1bb10476019809308e20472074ccab0aca255a038c033012604f403f80710226219c074906080e300cc049813d023a01fc03880e90bfe4182074c34910ce3cea038c07101d2165c28a816f0a32062c34d8478827b02942ff8d28823b029408e8867034e415208ec1fd1a4d033e257813c806700cc04980cf1f1503ee0ef80130d3e103c0a240cf814a033a049c0930306002a02ac0e900da015207cc01f11420194074821104b6150429c818701f20f2202ac055042216440ed8017030e03ec1e44093814a024c7c3808104fa047401581a30d4a11d416f411d9f0e31b412f811d049a055208ecf8718da0c7469140938126056c08e800f208a41040008d2282bf18b42a3820f0a2213fc10889ec82b7047404880a1208a412436d8f86823b411408e8f8682a70cdc0a941558b52411a0a0c0e90b2e05040b7818b0761054e035822d0b2a1b8423d89ff08fe125c0bd869903121adc35786c50cc6442c34041418b2e044c0b781e2826701ec0b38113098e17fc064412f834e044c79b412983a21db2093c06f218904666cb81631b01041603287aa8203044c4ea40038a8e096a000c001000607fc245877b05821d1c4d540fd8cba0074647403f859203f401f40ef80d6125430e40ed80ea165c0e4857f0439039615d820f0a8e03940dd827081cf197481440e5841e18b42a385a113d9038e2cb80cc81bf122402040d387da3baa064c2311ba502f63d3807d107502b61038d88811337ac4508d3e80b3005c1a94055821e04ba029c0810141013600b80588097004c0aa4047826e3e9a00ac015000d01060888484806301a4304400b8016369c0058031003a36846d280071b32020407187511b3d00c6102800b803a001c0058f6b006202047d4865d003a00c4019c465037d00c600e800b01bd009629f850c8017002c0038031004a02043698f64804b00c40058007004a3de40768f87026e3da402082c302a60132018c04b006601040184033808e1194019404782d2085a005c01d001600ee09b839680170074003800b1ed63e547d2803b010202944ea8fa0807700740058fa9003a098c005c0070016010408c80471f1605cc01d40478082046401d82c7008e3e1c16181310099011e0c881731f1d00ee7b48f6d0bda3dba005c007001604a416380330cba3ec435285771e2500ce00e81be8017002c32e8f9f0bda3eda005c00b1f0d006e00e8ea0801717b47c640078076001c005801b008217fc7c6401b800e3e1c005c033000e00ec00d800b1b4601044ea8da68017001c00d800b03d900ce00d80071b3d006e01d8007003601043b780318bfe06c200dc03b000e002c00d802580820c842ff89d51f55006e01d8007001601041878f96801700ec003813700820462003c007003600c402a80ad00a600c402a8dd90076001c6e680251ba2002c0648046801737446c4857d0066245c6eb800b195500960128dbf01121a946c440899bb20e2c4a78dd4804b006c01280770342358c1718d8900820d640cb405580a600c4003803b00aa1cec00d865d1b9620141904055807600c402980550e7619746fb8e01090e27544ee86a11c0501560298031000e015432e8dcb1c020a843808cb901921e846cb405580aa001c00d803b00820d6403b81a10d4a014c018865d1b2e380465c81171ae1015602980310e75014e0188007003600ec02a8dcd0112014c056cdbf100a3752044c055006200ec00380891ba200ec210893d0209022600d822d0b2a1b4c0208dbf10320c241dd885f195501560038089015a1664093819908160152056c00701121b44056866f017a00c401d80a1014a034c4ea8320817b0224018800700361b440568dc1100a3782056c01b1051022601880070076022408980c9045a017c4ef8519015a02f449289d5196902f66e28701196102b611681131bc606cc6ee4089806200ec04480ad014202f40a7869301a603940738dfb14ea29e46fc826b1af5039e3a884831bfd03966e387511b91034e6e287a51be502f601d80ad000e00c4044801b00820d6405e80c3837a0c8205ecdf11962203c6f940ad8076001c01880890da6006c0208309008220642ca80ad0776188c09988f8815b18dc6e340899bc6362c04481471bb9022604486d31b8102263d28de080f3374c1c1863280ab0e5410d4053803600940e78dd100d2011e6e9815f195500c602380310076001c029805502d2415a02ac01b00aa0644061405380f2014c80781c31a5501e600d805500820c2405e4055853a401a023c03100aa411401d804720ae4444222905c808f411403b804680ab00c401d800700aa01e404489d7015902260a3904080f3) (ReplayFast.packedGroup 6 0x152093c0a5024d013e052804e8007029400140c9814a03220a2c0a50325050e052840c827f02940a5413d814a08c209dc0a5034504d605286308267029432c412f814a10e2016c0a5005904ae052821e824b029440c408f814a023a08ec0a50a29044e05281c68223197407b410f8b1a0f5440e40f9814a069a07bc0f901ee3f9a086c0a5049900fe01f807081ff007407f410b82ea01c2084c15100e1041e0b98070820b02c40034103814a0f4a080c02111f103fe03a82b081f7008440240f9803a3fc207bc6011ffd03d61a287a10a0608cc34a405d9efa01747bb40f380fe010a014c07f005102fe03085b0816b02d405f40ef803a3daa002c0051eed029e08980a700a10086010800681db405481186a71a2d03a6038900a8097427c3d9905a807b01c47e840138a56004c0b380fb03be012c2098165028a04ac01e832f053608ec005403d8216019c328803d1345036640082a10615035e7ef80cf803a3fa405285ff1fe5031e0638fe909663fba063c4b5095e3fda020c041026e3daa062c3dd07660e6a05fc0a31c0102d605a80a31bb211946e6839f044502d632e81bd01463792059c8271bf902b605181af1b7d02ae15087a1000902a60a180a3800e0294051809f1b61028e04f80a31b6a27546dc40a3803a027c6d988190a5a36dc2048db0813f01fc0054097812e001a04ec04d1f850216084813e80d7043c2cc89df054e04ec07c4069894a1e0c1324065808200ea031c209000d018603f808100463df202ec6cf0047008c02d807f1ef23dfc3a88f8080b701fc09b800b05da02f42af402380ba0074011807f0075008e03f800b0d2618ac01182ed00b6014424386d110ea192202ec693003a013202dc00b1f4a008c7dc40519f2a01fc838404d9ef601fc81440258cba01c200cc01d1d65002600e80410012006432e80251fda3fc408884b71fba27547f440258cba009432e804d2002400c08884b703663fd2026c2a10cba151c10780510f42013418189c30b2e36f47f3819100c10146150805106061e94026405198b225a45fa40198012010432e80191f863fb47ee8ff10542054c3d08fe902023c6200cc65d003200967e58c4b1f82019434b8fc48033197400c805d05423f8c62b900302a61a5c7fa40198032197401287a1009a044c02880610366016a030cfdf013e3fe2028c113045a165c0838fe6809b02840a98f22804b16cc6054019821a00641508fe308ee315a00cc10d002619743d0801903be051200cc06301423c8c3088d848013003c020804d0012009400c80511b7236b432e8dbd0f4a12dc0b380a080a3014408883e700c101467e18fed0f6e38fa012c009008201340128d5f1b721edc6d640258082013402880410cba01a4089802500c3016c25a80b500c101a60318fcb1f923f0403284b50dae3f12031c0631e4201743d0406582a63f32031c89f059a03dc78f405ba0023fdc4ea8fe4804b01ac00785970166044c116816f004a14fc076818703c20ff415b80ee80a33fbc7e188cb1fd90026020804d00121974028809d1b7a3fe40818ff080a301446d98db10bce435c6db405180a2016c0818ff680b7040c02d8ff480c33fd47fb805b9f8a146c07b4009801203fc02cc10d097e08fc2948063030d01467f78fc3113e3c62004c04100b20024035800f00b6014424a823f00c9016e02c800900b61254032818f00c2159c25f4065892a00240fb806383ca14fa02ed00105423f2a02dc04100b201ac026800f01520a6c32e8063200a36f44b48fcc80b302941914051863202a2026c065002e03d4051804d00b2014414585ab21a208542fe84d909e6194a028c05901ea005c032800f00d202b405f821100a20a0c02e860b0bfa126202cc0f5002e0194007805921a2035c2ef84d90c0613d402d405980b202aa026c0f500ca02140c6804d030202fc2d590d109ea085426c40bf862602aa056c311015703d400b806505ee0fe41f482b701b202ac1414085802e031c04240ab8bfa18ea042c0851141028e00780a50bed0166205831300b1021600780a30cfe0fe41fd83fd0109028e00780a305ee0fe41fd8085856e09cc04281048147005c032800f062203cc2fc8085824a0132034c1d905ee0fe438540418082017e1ab800680af197484b4041803a01047ec8fd71f9e3f447ea8445107a341402b805f189a0f0437b405f914206b46d74041803a017c05180411fee1b4c7f7405f814601040558fdf1fea3fa47f98445017e390419a883d1a1601a402f81ad1b6a02b475a81110c5a0f4c28c8084815b3f7c7f48ff3088a3fd441e8d0b02920f6c62983d7015a123445040bf888a04340d68db500de13743af8c5281571c0c051c5d1008207c42dd80770cba19dc7ff404180823f940de90008083028c05580411fba3fb424380c51b6601bc232805f01423fac4828c5108d612940418e3f015a045c68440ad802e03d445088d107ae18542fa8458808302ac7ee8fed090e0102055c0ab095a1a4c232805f014202b47f190d71ff502b60568751095a3ac459e8b3902f102b605f8fe0815712b44b1820e8147177432e8ff11fce121c3198ffe812712441558628811312fc291845e80e3007400240338112322a002c071006600146e780710146255a002c033000a01c403f905305ea34940a08134800b024c03880332096))) (q (q (ReplayFast.packedGroup 6 0x196011804f008201fc032801d01b50196011804f066a12c4020404f806a003c00e8ecf207e013c08180df1a49013e00e8041004641340278e59207e31bc1218558809f007401a85db1d9d00d60448035009e01040a48023001e08f400e808f00ca09843008e5901f204fc015807680cb023c0448035009e02c402081490046003c11e801d209a397407c80c90056097c223817f00c9023e0448035009e01bc00e8413010614b4047904d121e31ca047c5090ae6104c2968089006a003c866801d0812413a044c035208a00d400e903f009e01bc82180890826020c296894918d902260118041006a410c130804f0a5e395c0a4823d003a348c09d809900ef05fc1bf806588ba092c0a287fe806b0104011807f0cba00d4106907e806b00d432e83210082008c03f801d212d013e020802300fe003c00e804f00b61a54130816901b5016e32e8041004601fc00e8de51bde18046fe404f809e373401a8dd4809f0074018904f003a40fc01ac1bd001d00c60b4800e805b138c109814c804700b47c3802d0046010402d876e805b01040058023005a02640188c3f00b61da2018c023001e010401884871f1e016c13340318046111c027857308da003a016c023001e03ac319802d01f233ca016c04100b606c2011c041001e09f400e8f8900460b2a007c035016a003c00580b3026d005e0088134801f02d403b802d0b1a022430186a5006201040408035001e043425e847d00ca120427e83c3077a202c32082c10dde180479d80af1a520aac8608e5d082614ac231400f816a01dc016858d011216143528031006a003c209854700ee0104276807700821eec3018f3b20be3b4c63982d9002e374a018c0b50cba00c403b804101021eec83f4031806200d402080b500ee1eec040865d1aa202bc41e885b0dda220c049844306660752018c0b5011e104c296852b016a01dc01a80410f760204018862d0cba3be41a2819f1bf902d601a80b5017a0374300804100fe034206ec0b5017a010403f8226817b00d408c9040816b00d409b800b0abe0bb47c5865d017a3ec201ac01d006a412c02080599f4201fc1c64035816a0104040801d006a0b447c44035808201dc040823d006a016417e80ff06e60a6c0208081003a0d7406d40598082003c03b8081010603f41548040806b003c03b801d209e40fc01a808318de0164692819d021101661528058816b1a9405a8561058202cc08740b58536037457482c1016601040058081016a007448880da821f01040058081003a244406d904c8213007482640dd808202041db810d057d02d602080b3001600741ae904c81670104040855f03ae0bb409484cf01ba0edc86882be811b01fc08381692061019e03f810f1bdd012e033807f003a012c84683e71dd6414c3d980da8097012c046806700fe02cc779810302c640c408480a081670f9c03f86011df1012e033807f00960234059810700fe045404790128167041c03f81150f6640dc047c10d001d0236033809900fe37dc1f38d81011a3762033c09900fe019c6ec80b3011d019e23280b30142019c1b280b4821f041c02640b580fe05a404d40b38166042411e801d016a05a404e40b3813201fc0598dd8816b010403f80b501360f940de8ca0816b026404d81690169026e0de909680f300bc00e80790136043c82881178c02417a087c04100fe197484c86012151026e03c8041005e01fc842865d208d01e600e802f001e026c0878117209601e409e80f9027d04f62768040822f043c04d800f0232043c017809b003a01e4087844d095a1ba4241809b027901e600781171ba201e46e74117822e412c08cc60120a9045e02082d300fe051c1229052821f026c00e800f2082051c81f409b803a018c017800f008201fc32e809b211a41e4300909e81b71974849409b8cba01fc0a388272125023e03f8099023202363d98dfc805f007401d400f801e00bc00e808d0082002c040865d212642644668dee811b003c0178035803a41446e7904d00820b4c488800a805f003c020808105f6089403b804109da0104017904f209a14bc09f402f8082020407e865d0132424c84b852f1a85003e020813700ee13b43528063008204dc03b8081001e0cd432e802f0062019440582c1122221fc6a84031854a00b42c68088805f010409b8063066a020411e90e7005d003e3528063008204dc2108077005a043c04680350062022424a800e811b0104040808d0cc2410c82e81170279023633a804080cb01dc0208081057e0dca01ac041010208f417f400f8c1e003c3dd8c72806301dc020823d0062026c4a084a0802f062c00b803480c70104046806300fe3a1432e8e5d00c701040468261048e010404682610472010404683271cc2007472c8e57090619d472d405f837a413a020c041003a018c0324041808200747f6805f01ae007402081bd1fb90106047802b029601047f08f69069a112c0b6805f01ae157c88880a8811f017c06b808f02d202a2047c14b189e017c06b806f0296026400b808f0082157c0eb83b705da3f8c36089bb10ea036a0a5c14b0152017c06b860102a2315404c80f91a19054602f80d7088e24547fd414b80be02960b480d680830074020405f80be01dc37e80f70cba00747e88fcf0c023f52034c0a500d100ce0528032811302940444055814a) (ReplayFast.packedGroup 6 0xd4040800f003a00c432e85fb00ce05f40a083e31a8500d6040801d059500b600c8027000a020401a865d068a00b4511907e805b00640138005010200d432e802d001e0074300866100b640da01ac65d001e002c0068f9f08b612043198fb6805b003c2cb802d00ea066c1a282a9023a00e428c852d02621a5421681570856056413084a509ca157405c84790e32120439c841f08a500b600580cd0019009e00c8027005a00d4232803d001633bc7b8836f008900f601a800f01b2197407b822d0f421c0466e40358cba003c07b80350cde3f2a01ac465008a03dc05482d7024900b60168018804f0064013802d8dfe0442013c019003a342400e8f6b003a003c7e1829f05be1e841c38f19045a3fc200cc02701ae006400e80651fb9009e00280270032042c32e801d005a01fc0008046805b00740009098804f006400dc00f003a01a200cc00f0036006406b814700023f2a00cc01b0032003c02e8061004e19740078c6b011a02646e5402780360164016401b8032006c0028001026e01fc32e8027006a02640858ca2806b0004002807f020e042c70140278cba04dc03f87011a96051c6ab401b81ae0064000814702d23f9462c80a9013203e468840198032000400d8087028e3f9200dc2a9026d006606b8005068a009c0658136800b007400280191dca003c7618ee90d4a006c3d28e948033006400a80351d523aec03f85a4806b005400e8035007a180475b4035807e010c32e81070069010e00e865d0002020422d8ee30902034c20d4019803200fe007801d1d86005405f8eac8033001400e803f1dca013c00c8007038a010a027c03f00360074079403f800a19740098035002a00fc022c0d7038a03da01ac0a31b01004e16684b5008a1cca002c013001e001400a8ead08ca013c03f85b0802700142328035002601fc2f2815c806b001400a800508ca051c0008eba8027003c000800c800b0074009801d000e001466880991db23084773844f122a3ba2009c01901e6006a002c01d01f23b62000c005004e004c00e8001006a3e2416580418016001400e86931386029c1d180ee806b048c0208001006a007402f4035803a00d41c3809a8083000400e903f02460d0a000c001002a030c020806300fe0efc7f187b71c79018e2f2865d210501060388fce80030054020800100ee3da2000c001037a012e3008fb28003002c74f804b0132024467a80011f35012e1a68694808301c47b3403d9db200547584013807a003c0208027007a013c009800f00b20074031806900c6003c0258fc70ea23f22025c00f00c213c40078061066a0da432e804b0c3d018e00781bd201d0166007805900c603e46894063801e018c07c8d0280c7003c03080f90cba348202cc00f00833f048038061016d004e01e804f004e00140078509002615cc02c8041200e245c68940598026003c00e869f08de11b402c84891b8212bc80a4059801e007468b84af195101062848573000a004c013800f0082317c48b8be680830014209852d002600f4013800f003a03b44a482a91f8d00f6007801d000e0bcc00a90090082039a013c00f004e402c016c00f202e00748108015019e01840604027803a009c06b807100b2001401380d700e2197401e802d077e004c12b8fb0807b3e5c03f9078805b01c432e802d00fe39fc0838701066a37dc6a583690132325a016c1ab1f61009e00382f3003a00548258041071900160508005007a009c00e800b00b6001c05280a8804f00f40028007001600b4037800f00fe009c0b480ac807b0014003800f003a00f404e865d201100f600e8005000e0284031803c80f3003c00e803d2011018e003800f003a018c034c65d0139018e1c2800700160074031807900d2035a03cc00f003a197403340639fba43c46ed4005801e007400282f3002a010426f8295002a018c007801d2012253c8274063801e00740738035803a253c02b4005814200d4031800501ae01de0de8f70800b0074050803500c6003c002804f0aee0b040208267037a047a027c00f009d018e007806300de01fc01381bd0b7a403a013c00f004d01be00780d7037a3f22031c06301ae030c034c01d00cb06f47f64063803a016e038807f015600c40ae404f80ba3d9201ac0351f0e3da474f834504920b043b78041825e01f4368831707aa061c29b84f8806b028401680351f9e1e841508fe2806b00740558edf006303d4038402d801e1b747e04029801e03e468e400f801e00a402d804f001e00a46e686011ba500a6018804e804700dc6ea400f8052176c093806f0082008c03f800f08ca01e4316820f02be0bb42938571020601542ce4029805a018c01a80410052008a031c023005a013c01a804100fe1804096402d809e00d4007802d00c63b5c76684831da5018e032802d0bb6018a016c06f0082008c03f855f05da075c14d880b00d2049c01680d50d8216aa034c06500de00d401180411c12020c4b58c1c80cb013c01a80651d9a18047694065801e119403280a100d20bb42af812709c6246c262809500aa28b2034c11500de01e2032c023001e0104027819b00de00d403f8465028e01a403282ed03ae1eec405802d1da501960278117208d013e032804f0082008c03f801d03ba013c02080230552013c01a8041004601fc0078465003a197407e80e51dd5)) (q (ReplayFast.packedGroup 6 0x400a8fe2800300143008005002a000c7fd8001037a343408680d6800b007400a8fed0016003c7e182a100123f440198005001a160478c400b8016002600b800f003e0024008801d1ef633c40008f788013004c0108009002e00e2004c017003e0022010c01d002e003c804801d002e003c009865d0099005e0088017002600662f28070802f004c038865d002601c4002801f0006005c1618d00802f004c03880050022000c00b800105863e7a00bc01300e20014008801f003a3ea404082a706c20282008c013001e005c7c08071000a00747d2801f19fa000c7cd80111e1e01ac1334017801e007c00c8d1d003a409480d80171e5e0084014902c8043038c00140198032004c038807f003e0c1a00cc01300e2001403f801f002a000c00e831d004a420c6509097002201540204013802a004c7eb8015003203dc00f8013000a0a9c0134019802a004c7b8801f1a1e003c7e483751fad004e00f8021003e00540098d070cba00540de80448027006400f87170025006600f8013000a00541c28387003200aa009c015001e00740098fc28057005400e8cdd1e2e000478c4027802a00747f68d0f1fc6004478f4021802a3f3c00a8d05000201e200fc003021a009c00f8020804f000c04c814300420b0c0af4021804e000a00ac14f0042000a009c00f1f923f040008d028013003c003d00f00e6401a001c009003a000c0098015005601ec827904d1f12001c489813e8057004c0018009003a413c81f8d2520a241341518160802b000c00480788027000c004801d001e4022001c013000a0024007801d0cba00ac00a90970006137c4a7803a802b00140a7801d002607140168009000a19741078573002a002400e8fed00fe00ba016c0d700fe0e4a00ac01d002a43340284015803a43347ee4013800a002400e80130d26027c051801500560b340a784b71fd63fb406391288057003c00e814f013900560028009003a053c7f7401380120036002800f003a19740a790291bde041c7f84009802a003c006802d0056002401a8fcf000a05240188013015100d6015800900e200c432e807f20fe247c6f2402d805600240168fe500e204dc32e807f210900b60a78005208d00ae007800d0056002400a800f005a01fc01a90068057003c80c8009801e00740048601006e00f481a80151f8e04dc0de902b00860be46e382d3005631941f3803e805700ac12f844708ba092c4724043807a18040078031201900f600481370bca180403880151fa900de01e86011a9e003c68d8d29000a00c40a480131965002601e8137002a010c01b8fd70012343a01bc00f00fe00dc01a900e806f098403f80710062256c01b4043801e40cc82e8ffb0062041c6fc403d802a000401e8fd7007a00040078071201d00f632e803d000a000400880410a8e083c4e185730b2e245c85140419e3e014c7b0403f800a4032000c4911302124420d8445007e0044000811d0ae643240204001807e1114008800f023a3cb42cb90350c5a0002020c00f2056165c796403f89220a8c04585b9007e20f413b87890ed60fd42488849088211144d582a303fe0c040788969138e189a01fc69d0e2d004600a80410086005c008800500e200fc07b4043802e00140388fd68083005c02080710f420a8c14f804a8083004407b80df096e033a00bc0170022003c00a80f71f9200fe248841f01f2146409580ce802f004400780f9002e3e140408f7c802f004401f8491001e01fc155884918d6430400b8e54807f003c05d4011861a00441c58717002200fc32e8071029e3f5a008c00f0022197480740118cba124401f819b00f6003c8058f77055621248608c5d1c8e14ac2848011031a1614042403f801e001401f8601201900fe00282070c020a8c82e403d829e001201ac031001e1974056901f13ae40f2019c00f003a3f0c3d08fd0806300c4019813700fe000c01a88ab007301fc32e800f203e180481b4003800a053c2a3862d003e003c181913900da08443f1828d0eb2000c1a780490b56031417b8405057900d603f80b1001e17cc16484ab0cba198408d8132806700c4002814f041e15cc32e90c9008900c6002862d0062053c7f280050c5a00c40a786011ff900c609b807f0a321974854837d210900b60078fc080330a9c07b4005803200540024027821a0002010c097000100160108027000a006404b8040804f001401740218cba001400e8fa8800b0064007801d004e001419a8033070a0e1c010802d082203e40be908c805b001c00e81c501420efc07d8e728043009c0198387070a001419a8019000e008400e8031038a02840168039077e3302019c005066a00640038021004e00cc0e282df005a00d401cc01d028608bc7314035803a0382019c02705be001419a80190042001c32e8031803a350c0a18e76805b007469d81431cdd00160028027003a08ec1508056800b00640138005004208e446e8288800b00640138007038a00b40828005003a0e1405083bf13be146411d82a100660484739402d800e071403d829f05be04e40808379014201b41df89c30b3219ec08983c50d65009e007801d202a003c00e8027005a345c07c9020805b007400780190042001c04c814318c2392c19a83db2045009e00c8007001e00740e280e68033003c00e802d00d2001400c8027005a) (q (ReplayFast.packedGroup 2 0x98481b40118002003400c800a800b0024000809f001e00740028dc3004a37ba002c01500f2001400a801a801b0024000809f0046003c002900f001e00040028009013e16f2002c1070003001400080150016000c0078fc10542003406b86a50cde3c5c10380f6801b000400a8009015200740b48fdc800b) (ReplayFast.packedGroup 1 0x11000a000c0078001021a0024003400180120044000800f001a03a40de900680130044000800b0012027c007837b0cba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33201 : (runProg 6 (evenMask 217) (s33201,get4 s33201 0) p33201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h89 h105 h114 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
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
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u122 (R u114 (R u113 Z2550 113) 114) 122)
  have u118 := (R u122 (R u114 (R u113 Z2553 113) 114) 122)
  have u98 := (R u122 (R u114 (R u113 Z2556 113) 114) 122)
  have u82 := (R u122 (R u114 (R u113 Z2557 113) 114) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s33201 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4957,(R Z7623 u118 118),(R u65 Z19 65)⟩,⟨Z741,(R Z5934 u118 118),Z741,Z741⟩,⟨(R u96 Z1647 96),(R Z6742 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),(R Z7166 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z263,Z5183,(R (R Z7759 u98 98) u118 118),Z263⟩,⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z6166,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1924,(R (R Z6843 u98 98) u118 118),Z1924,Z1924⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R Z7278 u116 116) u118 118),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z401,Z5374,Z401,Z401⟩,⟨(R u32 Z1209 32),Z6334,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R Z6958 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3432,(R Z7398 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z568,Z5707,Z568,Z568⟩,⟨Z1480,(R Z6500 u89 89),Z1480,Z1480⟩,⟨(R Z2318 u41 41),Z7067,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3873,(R (R Z7507 u82 82) u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5055,Z7652,(R u65 Z126 65)⟩,⟨Z777,Z5994,Z777,Z777⟩,⟨Z1765,Z6770,Z1765,Z1765⟩,⟨Z2750,(R Z7196 u116 116),Z2750,Z2750⟩⟩,⟨⟨Z292,Z5237,(R Z7808 u118 118),Z292⟩,⟨Z1102,(R Z6213 u118 118),Z1102,Z1102⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6877 u118 118),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u57 Z3117 57),(R Z7311 u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5454,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1245 96),(R Z6368 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u58 58),Z6981,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3531,Z7419,Z3531,Z3531⟩⟩,⟨⟨Z628,Z5746,Z628,Z628⟩,⟨(R Z1517 u89 89),(R (R Z6548 u98 98) u116 116),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2351 48),(R Z7086 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z4753,(R Z7531 u82 82),Z4753,Z4753⟩⟩⟩,⟨⟨⟨Z174,Z5072,(R (R Z7689 u89 89) u98 98),Z174⟩,⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6050,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1819,(R (R Z6796 u82 82) u98 98),Z1819,Z1819⟩,⟨(R (R Z2834 u115 115) u117 117),Z7219,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5272,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1148,Z6262,Z1148,Z1148⟩,⟨Z2009,Z6908,Z2009,Z2009⟩,⟨(R Z3184 u58 58),(R Z7333 u98 98),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z508,Z5487,Z508,Z508⟩,⟨Z1371,Z6416,Z1371,Z1371⟩,⟨(R u105 Z2228 105),Z7005,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3708,(R Z7444 u98 98),Z3708,Z3708⟩⟩,⟨⟨Z666,Z5787,Z666,Z666⟩,⟨(R u96 Z1559 96),(R Z6606 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R Z7108 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z4802,(R Z7568 u98 98),Z4802,Z4802⟩⟩⟩,⟨⟨⟨Z192,Z5133,(R (R Z7722 u89 89) u116 116),Z192⟩,⟨Z993,Z6118,Z993,Z993⟩,⟨(R Z1869 u116 116),Z6820,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u122 (R u114 Z2983 114) 122),(R Z7244 u89 89),(R u122 (R u114 Z2983 114) 122),(R u122 (R u114 Z2983 114) 122)⟩⟩,⟨⟨Z352,Z5313,Z352,Z352⟩,⟨Z1180,Z6304,Z1180,Z1180⟩,⟨Z2028,(R Z6936 u98 98),Z2028,Z2028⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7358 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z543,Z5586,Z543,Z543⟩,⟨(R u32 Z1426 32),Z6460,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z7041,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3760,(R Z7482 u118 118),Z3760,Z3760⟩⟩,⟨⟨Z705,Z5852,Z705,Z705⟩,⟨(R u96 Z1602 96),(R Z6688 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),(R (R Z7132 u98 98) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4900,(R (R Z7591 u98 98) u116 116),Z4900,Z4900⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4992,(R Z7634 u89 89),(R u65 Z25 65)⟩,⟨Z746,Z5962,Z746,Z746⟩,⟨(R u96 Z1651 96),Z6748,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),(R Z7177 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5189,(R Z7771 u118 118),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6178 u82 82),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1931,(R Z6850 u116 116),Z1931,Z1931⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7286 u118 118),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z5389,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1216 32),(R Z6350 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u105 Z2113 105),Z6962,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3439,(R Z7402 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z590,Z5720,Z590,Z590⟩,⟨Z1485,(R (R Z6510 u89 89) u116 116),Z1485,Z1485⟩,⟨(R u105 Z2328 105),(R Z7071 u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3877,(R (R Z7513 u82 82) u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5060,Z7659,(R u65 Z130 65)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z6008 u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6775,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7203 u82 82),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z296,Z5247,(R Z7839 u116 116),Z296⟩,⟨Z1113,Z6230,Z1113,Z1113⟩,⟨Z1987,Z6889,Z1987,Z1987⟩,⟨Z3135,(R Z7316 u82 82),Z3135,Z3135⟩⟩,⟨⟨Z489,Z5463,Z489,Z489⟩,⟨(R u57 Z1261 57),(R (R Z6380 u82 82) u116 116),(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u105 Z2169 105),(R (R Z6986 u89 89) u116 116),(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3591,Z7425,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5750,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1522 32),(R Z6566 u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z7091 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z4760,(R Z7538 u82 82),Z4760,Z4760⟩⟩⟩,⟨⟨⟨Z178,Z5091,(R (R Z7696 u89 89) u98 98),Z178⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6064 u98 98),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1824,(R Z6805 u82 82),Z1824,Z1824⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7228 u98 98),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z333,Z5287,Z333,Z333⟩,⟨Z1161,(R Z6271 u116 116),Z1161,Z1161⟩,⟨Z2015,Z6916,Z2015,Z2015⟩,⟨Z3211,Z7339,Z3211,Z3211⟩⟩,⟨⟨Z512,Z5507,Z512,Z512⟩,⟨Z1394,(R Z6426 u116 116),Z1394,Z1394⟩,⟨(R u123 Z2232 123),Z7012,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3715,(R Z7449 u98 98),Z3715,Z3715⟩⟩,⟨⟨Z670,Z5801,Z670,Z670⟩,⟨(R u32 Z1573 32),Z6613,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),(R Z7113 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z4808,(R Z7573 u118 118),Z4808,Z4808⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5141,(R Z7733 u98 98),(R u65 Z226 65)⟩,⟨Z1005,(R Z6130 u98 98),Z1005,Z1005⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6825,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u122 Z2988 122),(R (R Z7252 u98 98) u118 118),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z357,Z5337,Z357,Z357⟩,⟨Z1186,(R Z6308 u89 89),Z1186,Z1186⟩,⟨(R u48 Z2041 48),(R Z6941 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3331,(R Z7365 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z550,Z5624,Z550,Z550⟩,⟨(R u96 Z1440 96),Z6464,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),Z7045,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3764,(R (R Z7491 u82 82) u98 98),Z3764,Z3764⟩⟩,⟨⟨Z718,Z5866,Z718,Z718⟩,⟨(R u96 Z1606 96),(R Z6720 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2465 48),(R Z7139 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z4911,Z7597,Z4911,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5014,(R Z7639 u89 89),(R u65 Z63 65)⟩,⟨Z761,(R Z5974 u82 82),Z761,Z761⟩,⟨(R u96 Z1655 96),Z6756,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,(R Z7182 u116 116),Z2646,Z2646⟩⟩,⟨⟨Z283,Z5211,(R Z7783 u116 116),Z283⟩,⟨Z1082,Z6188,Z1082,Z1082⟩,⟨Z1943,(R Z6857 u116 116),Z1943,Z1943⟩,⟨(R u123 (R u122 Z3082 122) 123),(R Z7296 u89 89),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z5410,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1229 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6967,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3455,(R Z7407 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z612,Z5728,Z612,Z612⟩,⟨Z1502,(R Z6520 u89 89),Z1502,Z1502⟩,⟨(R u105 Z2334 105),(R Z7076 u116 116),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3881,(R (R Z7518 u82 82) u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z160,Z5064,Z7666,Z160⟩,⟨(R u112 (R u96 Z823 96) 112),Z6030,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,(R Z6782 u89 89),Z1798,Z1798⟩,⟨Z2797,(R Z7207 u82 82),Z2797,Z2797⟩⟩,⟨⟨Z300,Z5260,Z300,Z300⟩,⟨Z1124,Z6242,Z1124,Z1124⟩,⟨Z1991,Z6893,Z1991,Z1991⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7322 u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z497,Z5472,Z497,Z497⟩,⟨Z1309,(R Z6388 u82 82),Z1309,Z1309⟩,⟨Z2207,(R Z6993 u98 98),Z2207,Z2207⟩,⟨Z3617,Z7430,Z3617,Z3617⟩⟩,⟨⟨Z651,Z5759,Z651,Z651⟩,⟨(R u32 Z1534 32),(R Z6578 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),(R Z7097 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z4773,(R Z7545 u82 82),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z183,Z5105,(R Z7701 u89 89),Z183⟩,⟨(R (R Z984 u81 81) u115 115),(R Z6082 u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1843,Z6809,Z1843,Z1843⟩,⟨Z2865,(R Z7233 u118 118),Z2865,Z2865⟩⟩,⟨⟨Z344,Z5298,Z344,Z344⟩,⟨Z1166,(R Z6275 u118 118),Z1166,Z1166⟩,⟨Z2020,Z6923,Z2020,Z2020⟩,⟨(R u123 Z3248 123),(R Z7345 u89 89),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨Z531,Z5537,Z531,Z531⟩,⟨(R u123 Z1406 123),(R Z6432 u118 118),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2248 48),(R Z7026 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3733,(R Z7456 u118 118),Z3733,Z3733⟩⟩,⟨⟨Z678,Z5815,Z678,Z678⟩,⟨(R u32 Z1578 32),Z6628,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7120 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4839,(R Z7579 u89 89),Z4839,Z4839⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5145,(R Z7740 u98 98),(R u65 Z233 65)⟩,⟨(R Z1036 u82 82),Z6138,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1899,(R Z6831 u89 89),Z1899,Z1899⟩,⟨(R u122 (R u114 Z2992 114) 122),(R Z7259 u116 116),(R u122 (R u114 Z2992 114) 122),(R u122 (R u114 Z2992 114) 122)⟩⟩,⟨⟨Z378,Z5362,Z378,Z378⟩,⟨Z1192,Z6316,Z1192,Z1192⟩,⟨(R u48 Z2050 48),(R Z6947 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3339,Z7373,Z3339,Z3339⟩⟩,⟨⟨Z559,Z5662,Z559,Z559⟩,⟨(R u96 Z1450 96),Z6478,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),Z7052,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3835,(R (R Z7496 u82 82) u118 118),Z3835,Z3835⟩⟩,⟨⟨Z723,Z5871,Z723,Z723⟩,⟨(R u32 Z1628 32),Z6732,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),(R Z7146 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4922,Z7604,Z4922,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5025,(R (R Z7646 u98 98) u116 116),(R u65 Z116 65)⟩,⟨Z772,Z5984,Z772,Z772⟩,⟨Z1723,Z6763,Z1723,Z1723⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7188 u82 82),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z287,Z5224,Z7793,Z287⟩,⟨(R (R Z1094 u81 81) u117 117),Z6199,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z6869 u116 116) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z3109,(R Z7302 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z472,Z5416,Z472,Z472⟩,⟨(R u96 Z1238 96),(R (R Z6362 u82 82) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z6974,Z2136,Z2136⟩,⟨Z3463,Z7414,Z3463,Z3463⟩⟩,⟨⟨Z617,Z5738,Z617,Z617⟩,⟨(R Z1513 u89 89),(R Z6536 u98 98),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u105 Z2340 105),(R Z7082 u82 82),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z4734,(R (R (R Z7525 u82 82) u98 98) u116 116),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5068,(R Z7678 u118 118),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6042,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6788 u118 118),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7215,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z320,Z5264,Z320,Z320⟩,⟨(R (R Z1144 u82 82) u118 118),(R Z6250 u89 89),(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨Z2002,Z6900,Z2002,Z2002⟩,⟨Z3158,(R Z7327 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z501,Z5479,Z501,Z501⟩,⟨Z1360,(R Z6409 u98 98),Z1360,Z1360⟩,⟨(R u105 Z2219 105),(R Z7000 u98 98),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3654,(R Z7436 u89 89),Z3654,Z3654⟩⟩,⟨⟨Z658,Z5766,Z658,Z658⟩,⟨(R u96 Z1548 96),Z6586,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z7102 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z4783,(R (R Z7557 u82 82) u118 118),Z4783,Z4783⟩⟩⟩,⟨⟨⟨Z188,Z5118,(R Z7708 u89 89),Z188⟩,⟨Z989,Z6102,Z989,Z989⟩,⟨(R (R Z1865 u98 98) u116 116),Z6814,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2890 u118 118),(R Z7239 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z348,Z5306,Z348,Z348⟩,⟨Z1173,Z6290,Z1173,Z1173⟩,⟨Z2024,Z6931,Z2024,Z2024⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7353 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5548,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1419 32),(R Z6452 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z7037,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3739,Z7464,Z3739,Z3739⟩⟩,⟨⟨Z694,Z5834,Z694,Z694⟩,⟨(R u32 Z1582 32),(R Z6670 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z7127 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4868,(R Z7584 u89 89),Z4868,Z4868⟩⟩⟩,⟨⟨⟨Z244,Z5161,(R Z7747 u98 98),Z244⟩,⟨(R Z1040 u116 116),(R Z6147 u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1919 u97 97),(R Z6838 u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u123 Z3035 123),(R Z7266 u116 116),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z383,Z5369,Z383,Z383⟩,⟨Z1197,(R Z6328 u116 116),Z1197,Z1197⟩,⟨(R u112 Z2065 112),(R Z6951 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3394,(R Z7387 u116 116),Z3394,Z3394⟩⟩,⟨⟨Z563,Z5692,Z563,Z563⟩,⟨Z1466,(R (R Z6494 u89 89) u98 98),Z1466,Z1466⟩,⟨Z2310,Z7060,Z2310,Z2310⟩,⟨Z3860,(R (R Z7502 u82 82) u98 98),Z3860,Z3860⟩⟩,⟨⟨Z737,Z5887,Z737,Z737⟩,⟨(R u96 Z1643 96),(R Z6737 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R (R Z7158 u116 116) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4928,Z7611,Z4928,Z4928⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4969,(R Z7626 u118 118),(R u65 Z20 65)⟩,⟨Z742,Z5954,Z742,Z742⟩,⟨(R u96 Z1648 96),(R Z6743 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z7169,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z267,Z5184,(R (R Z7762 u98 98) u118 118),Z267⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z6168,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1925,(R Z6844 u98 98),Z1925,Z1925⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),(R Z7279 u116 116),(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z403,Z5378,Z403,Z403⟩,⟨(R u32 Z1210 32),Z6336,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z6959,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3433,(R Z7399 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z574,Z5709,Z574,Z574⟩,⟨Z1482,(R Z6501 u89 89),Z1482,Z1482⟩,⟨Z2319,(R Z7068 u82 82),Z2319,Z2319⟩,⟨Z3874,(R Z7508 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5056,(R Z7654 u116 116),(R u65 Z127 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5996,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z6771,Z1770,Z1770⟩,⟨Z2754,(R Z7197 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z293,Z5238,(R Z7811 u118 118),Z293⟩,⟨Z1105,(R Z6214 u118 118),Z1105,Z1105⟩,⟨(R (R Z1976 u98 98) u118 118),Z6880,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u57 Z3118 57),(R Z7312 u82 82),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5455,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1247 96),(R Z6370 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u122 (R u105 Z2165 105) 122),(R (R Z6982 u89 89) u98 98),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3536,Z7422,Z3536,Z3536⟩⟩,⟨⟨Z634,Z5747,Z634,Z634⟩,⟨(R Z1518 u89 89),(R (R Z6550 u98 98) u118 118),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2352 48),(R Z7087 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z4754,(R (R Z7533 u82 82) u116 116),Z4754,Z4754⟩⟩⟩,⟨⟨⟨Z175,Z5077,(R (R (R Z7691 u89 89) u98 98) u116 116),Z175⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6054,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1820,(R Z6797 u82 82),Z1820,Z1820⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7222 u118 118),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z328,Z5277,Z328,Z328⟩,⟨Z1154,Z6264,Z1154,Z1154⟩,⟨Z2010,Z6909,Z2010,Z2010⟩,⟨(R u122 Z3190 122),Z7334,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z509,Z5504,Z509,Z509⟩,⟨Z1372,Z6418,Z1372,Z1372⟩,⟨(R u123 (R u105 Z2229 105) 123),Z7008,(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨Z3710,(R Z7445 u98 98),Z3710,Z3710⟩⟩,⟨⟨Z667,Z5788,Z667,Z667⟩,⟨(R u96 Z1560 96),(R Z6608 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z7109,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z4804,Z7569,Z4804,Z4804⟩⟩⟩,⟨⟨⟨Z193,Z5137,(R (R Z7723 u89 89) u118 118),Z193⟩,⟨Z999,Z6122,Z999,Z999⟩,⟨(R (R Z1870 u98 98) u116 116),Z6821,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u122 Z2984 122),(R Z7248 u98 98),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z353,Z5318,Z353,Z353⟩,⟨Z1181,(R Z6305 u89 89),Z1181,Z1181⟩,⟨Z2029,Z6937,Z2029,Z2029⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7361 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z546,Z5597,Z546,Z546⟩,⟨(R u32 Z1430 32),Z6461,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z7042 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3761,Z7485,Z3761,Z3761⟩⟩,⟨⟨Z706,Z5859,Z706,Z706⟩,⟨(R u96 Z1603 96),Z6698,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R Z7133 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4903,(R (R Z7592 u98 98) u118 118),Z4903,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5001,(R Z7635 u89 89),(R u65 Z28 65)⟩,⟨Z747,Z5963,Z747,Z747⟩,⟨(R u96 Z1652 96),Z6751,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),(R Z7178 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5192,Z7772,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1070,(R Z6180 u82 82),Z1070,Z1070⟩,⟨Z1934,(R Z6851 u118 118),Z1934,Z1934⟩,⟨(R Z3077 u59 59),Z7289,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R u65 Z437 65),Z5393,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1218 32),(R Z6352 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 Z2116 105),Z6963,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3451,(R Z7403 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z591,Z5721,Z591,Z591⟩,⟨Z1486,(R (R Z6512 u89 89) u116 116),Z1486,Z1486⟩,⟨Z2329,(R Z7072 u98 98),Z2329,Z2329⟩,⟨Z3878,(R (R Z7514 u82 82) u89 89),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,Z5061,(R Z7661 u116 116),Z141⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z6010 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6778,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2787,(R (R Z7204 u82 82) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z297,Z5253,(R Z7845 u118 118),Z297⟩,⟨Z1114,Z6234,Z1114,Z1114⟩,⟨Z1988,(R Z6890 u89 89),Z1988,Z1988⟩,⟨Z3141,(R Z7319 u82 82),Z3141,Z3141⟩⟩,⟨⟨Z491,Z5464,Z491,Z491⟩,⟨(R u57 Z1267 57),(R (R Z6382 u82 82) u118 118),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u122 (R u105 Z2172 105) 122),(R (R Z6987 u89 89) u118 118),(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨Z3614,Z7426,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5751,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1523 32),(R Z6568 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),(R Z7094 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z4763,(R (R Z7540 u82 82) u116 116),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z179,Z5093,(R Z7697 u89 89),Z179⟩,⟨Z967,Z6066,Z967,Z967⟩,⟨Z1828,Z6806,Z1828,Z1828⟩,⟨Z2840,Z7229,Z2840,Z2840⟩⟩,⟨⟨Z335,Z5288,Z335,Z335⟩,⟨Z1163,(R Z6272 u116 116),Z1163,Z1163⟩,⟨Z2016,Z6917,Z2016,Z2016⟩,⟨(R Z3233 u59 59),Z7342,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z518,Z5508,Z518,Z518⟩,⟨(R u123 Z1395 123),(R Z6427 u116 116),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u123 Z2235 123),Z7015,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3716,(R Z7452 u98 98),Z3716,Z3716⟩⟩,⟨⟨Z671,Z5809,Z671,Z671⟩,⟨(R u32 Z1574 32),Z6614,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z7117,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z4811,Z7574,Z4811,Z4811⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5142,(R (R Z7735 u98 98) u116 116),(R u65 Z227 65)⟩,⟨Z1014,(R Z6132 u98 98),Z1014,Z1014⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6828,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u122 (R u114 Z2989 114) 122),(R Z7253 u98 98),(R u122 (R u114 Z2989 114) 122),(R u122 (R u114 Z2989 114) 122)⟩⟩,⟨⟨Z372,Z5342,Z372,Z372⟩,⟨Z1187,(R Z6310 u98 98),Z1187,Z1187⟩,⟨(R u48 Z2044 48),Z6942,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3333,Z7369,Z3333,Z3333⟩⟩,⟨⟨Z551,Z5649,Z551,Z551⟩,⟨(R u96 Z1444 96),(R Z6472 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R Z7047 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3829,(R Z7492 u82 82),Z3829,Z3829⟩⟩,⟨⟨Z719,Z5867,Z719,Z719⟩,⟨(R u96 Z1607 96),Z6723,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),(R Z7140 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z4912,(R Z7599 u116 116),Z4912,Z4912⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5015,(R Z7642 u89 89),(R u65 Z66 65)⟩,⟨Z767,Z5978,Z767,Z767⟩,⟨(R u96 Z1656 96),(R Z6758 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R Z7183 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z284,Z5213,(R Z7786 u116 116),Z284⟩,⟨(R (R Z1090 u81 81) u117 117),(R Z6190 u89 89),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1948,(R Z6858 u118 118),Z1948,Z1948⟩,⟨Z3105,(R Z7297 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5411,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1232 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z6971 u89 89),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3456,(R Z7410 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z613,Z5729,Z613,Z613⟩,⟨Z1507,(R Z6530 u89 89),Z1507,Z1507⟩,⟨Z2335,(R Z7077 u118 118),Z2335,Z2335⟩,⟨Z3882,(R (R Z7521 u82 82) u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z161,Z5065,(R (R Z7673 u116 116) u118 118),Z161⟩,⟨Z894,Z6034,Z894,Z894⟩,⟨Z1809,(R Z6783 u98 98),Z1809,Z1809⟩,⟨Z2807,(R (R Z7209 u82 82) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z308,Z5261,Z308,Z308⟩,⟨Z1129,Z6244,Z1129,Z1129⟩,⟨Z1993,(R Z6895 u116 116),Z1993,Z1993⟩,⟨(R Z3154 u121 121),Z7323,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z498,Z5473,Z498,Z498⟩,⟨Z1312,(R Z6398 u82 82),Z1312,Z1312⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z6995 u98 98) u116 116),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3618,Z7433,Z3618,Z3618⟩⟩,⟨⟨Z652,Z5760,Z652,Z652⟩,⟨(R u32 Z1535 32),(R Z6580 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),Z7098,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z4774,(R (R (R Z7552 u82 82) u116 116) u118 118),Z4774,Z4774⟩⟩⟩,⟨⟨⟨Z184,Z5106,(R Z7704 u89 89),Z184⟩,⟨(R (R Z985 u81 81) u115 115),(R Z6084 u118 118),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1844,Z6810,Z1844,Z1844⟩,⟨Z2866,Z7234,Z2866,Z2866⟩⟩,⟨⟨Z345,Z5303,Z345,Z345⟩,⟨Z1167,(R Z6276 u118 118),Z1167,Z1167⟩,⟨Z2021,Z6924,Z2021,Z2021⟩,⟨(R u123 Z3250 123),(R (R Z7347 u89 89) u116 116),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5538,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R Z1407 u89 89),Z6434,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2249 48),(R Z7027 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3735,Z7460,Z3735,Z3735⟩⟩,⟨⟨Z680,Z5816,Z680,Z680⟩,⟨(R u32 Z1579 32),(R (R Z6654 u116 116) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R (R Z7122 u89 89) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4848,(R Z7580 u89 89),Z4848,Z4848⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5146,(R (R Z7742 u98 98) u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z6140,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1901,(R (R Z6833 u89 89) u116 116),Z1901,Z1901⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7260 u118 118),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z379,Z5363,Z379,Z379⟩,⟨Z1193,Z6318,Z1193,Z1193⟩,⟨(R u112 Z2058 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3341,Z7376,Z3341,Z3341⟩⟩,⟨⟨Z560,Z5671,Z560,Z560⟩,⟨(R u96 Z1451 96),Z6480,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z7057 u89 89),Z2295,Z2295⟩,⟨Z3837,(R Z7497 u82 82),Z3837,Z3837⟩⟩,⟨⟨Z724,Z5872,Z724,Z724⟩,⟨(R u32 Z1629 32),Z6733,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),(R Z7147 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4924,(R Z7606 u116 116),Z4924,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5027,(R (R Z7647 u98 98) u118 118),(R u65 Z117 65)⟩,⟨Z773,(R Z5986 u89 89),Z773,Z773⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6767,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7192 u98 98),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z289,Z5226,(R (R Z7803 u116 116) u118 118),Z289⟩,⟨Z1095,Z6202,Z1095,Z1095⟩,⟨(R Z1972 u98 98),(R Z6870 u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z3111 57),Z7306,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z475,Z5417,Z475,Z475⟩,⟨(R u96 Z1241 96),(R (R Z6363 u82 82) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2151,(R Z6976 u116 116),Z2151,Z2151⟩,⟨Z3467,Z7415,Z3467,Z3467⟩⟩,⟨⟨Z618,Z5743,Z618,Z618⟩,⟨(R Z1514 u89 89),(R Z6538 u98 98),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2341,(R Z7083 u82 82),Z2341,Z2341⟩,⟨Z4736,(R (R (R Z7526 u82 82) u98 98) u118 118),Z4736,Z4736⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5069,(R Z7681 u118 118),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6044,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6792,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2821,(R Z7216 u89 89),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5265,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R Z1145 u118 118),(R Z6254 u98 98),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2004,(R Z6903 u82 82),Z2004,Z2004⟩,⟨Z3167,Z7328,Z3167,Z3167⟩⟩,⟨⟨Z503,Z5480,Z503,Z503⟩,⟨Z1362,(R Z6410 u98 98),Z1362,Z1362⟩,⟨(R u123 Z2223 123),Z7001,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3656,(R (R Z7438 u89 89) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z659,Z5778,Z659,Z659⟩,⟨(R u96 Z1549 96),Z6588,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),Z7103,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z4789,(R (R Z7560 u82 82) u118 118),Z4789,Z4789⟩⟩⟩,⟨⟨⟨Z189,Z5122,(R Z7711 u89 89),Z189⟩,⟨Z990,Z6106,Z990,Z990⟩,⟨(R Z1866 u98 98),Z6817,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7240 u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z349,Z5308,Z349,Z349⟩,⟨Z1175,(R Z6294 u82 82),Z1175,Z1175⟩,⟨Z2025,(R Z6932 u82 82),Z2025,Z2025⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7354 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z539,Z5558,Z539,Z539⟩,⟨(R u32 Z1420 32),(R Z6454 u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z7038,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3741,(R (R Z7474 u116 116) u118 118),Z3741,Z3741⟩⟩,⟨⟨Z695,Z5837,Z695,Z695⟩,⟨(R u96 Z1599 96),(R Z6672 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R Z7128 u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4872,(R Z7587 u89 89),Z4872,Z4872⟩⟩⟩,⟨⟨⟨Z247,Z5164,(R (R (R Z7754 u98 98) u116 116) u118 118),Z247⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z6148 u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6839 u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u123 Z3044 123),(R Z7267 u118 118),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z386,Z5370,Z386,Z386⟩,⟨Z1198,(R Z6330 u118 118),Z1198,Z1198⟩,⟨(R u112 Z2067 112),(R (R Z6953 u82 82) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3395,(R Z7388 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z564,Z5697,Z564,Z564⟩,⟨Z1474,(R Z6497 u89 89),Z1474,Z1474⟩,⟨Z2311,(R Z7062 u116 116),Z2311,Z2311⟩,⟨Z3861,(R Z7503 u82 82),Z3861,Z3861⟩⟩,⟨⟨Z738,Z5895,Z738,Z738⟩,⟨(R u96 Z1644 96),(R Z6738 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),(R Z7159 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4932,(R (R Z7618 u116 116) u118 118),Z4932,Z4932⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4980,Z7629,(R u65 Z21 65)⟩,⟨Z743,Z5958,Z743,Z743⟩,⟨(R u96 Z1649 96),Z6744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),Z7175,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5185,(R Z7765 u98 98),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6170,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1929,(R Z6847 u98 98),Z1929,Z1929⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7282 u116 116),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z404,Z5380,Z404,Z404⟩,⟨(R u32 Z1212 32),Z6346,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),(R Z6960 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3434,(R (R Z7400 u82 82) u89 89),Z3434,Z3434⟩⟩,⟨⟨Z581,Z5713,Z581,Z581⟩,⟨Z1483,(R Z6502 u89 89),Z1483,Z1483⟩,⟨(R u105 Z2326 105),Z7069,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3875,(R Z7511 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5058,(R Z7655 u118 118),(R u65 Z128 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5998,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6773 u116 116),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7201,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z294,Z5242,Z7814,Z294⟩,⟨Z1108,(R Z6215 u118 118),Z1108,Z1108⟩,⟨Z1977,Z6885,Z1977,Z1977⟩,⟨Z3121,(R (R Z7314 u82 82) u116 116),Z3121,Z3121⟩⟩,⟨⟨Z486,Z5456,Z486,Z486⟩,⟨Z1255,(R Z6372 u82 82),Z1255,Z1255⟩,⟨(R u105 Z2166 105),(R Z6983 u89 89),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3542,(R Z7423 u89 89),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5748,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1520 32),(R (R Z6552 u98 98) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z4757,(R (R Z7534 u82 82) u118 118),Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z176,Z5078,(R (R (R Z7692 u89 89) u98 98) u118 118),Z176⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6058 u89 89),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1821,(R Z6798 u82 82),Z1821,Z1821⟩,⟨(R (R Z2836 u115 115) u117 117),Z7226,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z331,Z5280,Z331,Z331⟩,⟨Z1158,(R Z6269 u116 116),Z1158,Z1158⟩,⟨Z2013,(R Z6911 u116 116),Z2013,Z2013⟩,⟨(R u122 Z3191 122),Z7335,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z510,Z5505,Z510,Z510⟩,⟨Z1374,Z6420,Z1374,Z1374⟩,⟨(R u105 Z2230 105),(R Z7010 u116 116),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3712,(R (R Z7447 u98 98) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z668,Z5792,Z668,Z668⟩,⟨(R u96 Z1561 96),(R Z6610 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z7110,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4805,Z7570,Z4805,Z4805⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5138,(R (R Z7726 u89 89) u118 118),(R u65 Z221 65)⟩,⟨Z1002,(R Z6126 u89 89),Z1002,Z1002⟩,⟨Z1871,(R Z6823 u116 116),Z1871,Z1871⟩,⟨(R u122 Z2985 122),(R Z7249 u98 98),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z354,Z5330,Z354,Z354⟩,⟨Z1184,(R Z6306 u89 89),Z1184,Z1184⟩,⟨(R u48 Z2035 48),Z6938,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7362,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z547,Z5602,Z547,Z547⟩,⟨(R u32 Z1431 32),Z6462,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R Z7043 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3762,(R Z7489 u82 82),Z3762,Z3762⟩⟩,⟨⟨Z715,Z5864,Z715,Z715⟩,⟨(R u96 Z1604 96),Z6700,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R Z7136 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z4904,(R Z7593 u98 98),Z4904,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5002,(R (R Z7637 u89 89) u116 116),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z748,Z5966,Z748,Z748⟩,⟨(R u96 Z1653 96),(R Z6754 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),Z7179,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z281,Z5198,Z7775,Z281⟩,⟨Z1071,Z6183,Z1071,Z1071⟩,⟨Z1936,Z6852,Z1936,Z1936⟩,⟨(R Z3078 u58 58),(R Z7293 u82 82),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z5394,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1219 32),(R Z6354 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 Z2122 105),(R Z6965 u116 116),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3452,(R (R Z7405 u82 82) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z593,Z5723,Z593,Z593⟩,⟨Z1489,(R (R Z6514 u89 89) u118 118),Z1489,Z1489⟩,⟨(R u105 Z2332 105),Z7073,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3879,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z158,Z5062,(R Z7662 u118 118),Z158⟩,⟨(R u112 (R u96 Z819 96) 112),(R Z6012 u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6779 u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2795,(R (R Z7205 u82 82) u98 98),Z2795,Z2795⟩⟩,⟨⟨Z298,Z5257,Z298,Z298⟩,⟨Z1115,(R Z6237 u82 82),Z1115,Z1115⟩,⟨Z1989,(R Z6891 u98 98),Z1989,Z1989⟩,⟨Z3147,Z7320,Z3147,Z3147⟩⟩,⟨⟨Z492,Z5469,Z492,Z492⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z6384 u82 82) u118 118),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2189,(R Z6988 u89 89),Z2189,Z2189⟩,⟨Z3615,(R Z7428 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z646,Z5752,Z646,Z646⟩,⟨(R u32 Z1531 32),Z6570,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2364 48),Z7095,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z4769,(R (R Z7541 u82 82) u118 118),Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z180,Z5098,(R (R Z7699 u89 89) u116 116),Z180⟩,⟨Z979,Z6070,Z979,Z979⟩,⟨Z1832,(R Z6807 u89 89),Z1832,Z1832⟩,⟨Z2841,Z7230,Z2841,Z2841⟩⟩,⟨⟨Z336,Z5290,Z336,Z336⟩,⟨Z1164,(R Z6273 u118 118),Z1164,Z1164⟩,⟨Z2018,(R Z6921 u89 89),Z2018,Z2018⟩,⟨(R Z3234 u59 59),(R (R Z7343 u89 89) u98 98),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z519,Z5511,Z519,Z519⟩,⟨(R u123 Z1404 123),(R Z6428 u116 116),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2243 48),(R (R Z7022 u116 116) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3719,Z7453,Z3719,Z3719⟩⟩,⟨⟨Z676,Z5810,Z676,Z676⟩,⟨(R u32 Z1575 32),Z6616,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),(R (R Z7118 u89 89) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z4817,Z7577,Z4817,Z4817⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5143,(R (R Z7736 u98 98) u118 118),(R u65 Z231 65)⟩,⟨Z1021,Z6134,Z1021,Z1021⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6829 u89 89) u98 98),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u122 (R u114 Z2990 114) 122),(R Z7256 u98 98),(R u122 (R u114 Z2990 114) 122),(R u122 (R u114 Z2990 114) 122)⟩⟩,⟨⟨Z374,Z5343,Z374,Z374⟩,⟨Z1190,(R Z6312 u98 98),Z1190,Z1190⟩,⟨(R u48 Z2047 48),Z6945,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3335,(R Z7371 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z556,Z5652,Z556,Z556⟩,⟨(R u96 Z1445 96),(R Z6474 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R Z7048 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3830,(R Z7493 u82 82),Z3830,Z3830⟩⟩,⟨⟨Z720,Z5869,Z720,Z720⟩,⟨(R u96 Z1608 96),(R Z6726 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2467 48),Z7141,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4916,(R Z7600 u118 118),Z4916,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u82 82) u98 98),Z5016,(R Z7643 u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z768,Z5980,Z768,Z768⟩,⟨(R u96 Z1657 96),(R Z6759 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,Z7184,Z2648,Z2648⟩⟩,⟨⟨Z285,Z5217,(R Z7787 u118 118),Z285⟩,⟨(R (R Z1091 u81 81) u117 117),(R Z6194 u98 98),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1954,Z6859,Z1954,Z1954⟩,⟨(R u57 Z3106 57),Z7298,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z459,Z5413,Z459,Z459⟩,⟨(R u96 Z1235 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z6972 u98 98),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3458,(R Z7412 u89 89),Z3458,Z3458⟩⟩,⟨⟨Z614,Z5731,Z614,Z614⟩,⟨Z1508,(R Z6532 u89 89),Z1508,Z1508⟩,⟨(R u105 Z2338 105),Z7078,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3885,(R (R Z7522 u82 82) u98 98),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5066,(R Z7674 u116 116),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z6038,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6784,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7210 u82 82) u118 118),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z309,Z5262,Z309,Z309⟩,⟨(R Z1142 u82 82),Z6246,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1996,(R Z6896 u118 118),Z1996,Z1996⟩,⟨(R (R Z3156 u117 117) u121 121),Z7324,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z499,Z5476,Z499,Z499⟩,⟨Z1315,(R Z6400 u82 82),Z1315,Z1315⟩,⟨(R u105 Z2217 105),(R (R Z6996 u98 98) u118 118),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3619,(R (R Z7434 u89 89) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z656,Z5764,Z656,Z656⟩,⟨(R u96 Z1546 96),(R Z6582 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),Z7099,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z4775,(R (R Z7553 u82 82) u116 116),Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z186,Z5107,(R (R Z7706 u89 89) u116 116),Z186⟩,⟨(R (R Z986 u81 81) u115 115),Z6086,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1851,(R Z6812 u116 116),Z1851,Z1851⟩,⟨(R (R Z2887 u116 116) u118 118),Z7237,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z346,Z5304,Z346,Z346⟩,⟨Z1168,Z6278,Z1168,Z1168⟩,⟨Z2022,(R Z6926 u116 116),Z2022,Z2022⟩,⟨Z3261,(R (R Z7348 u89 89) u118 118),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5541,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1414 32),Z6446,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),(R Z7030 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3737,(R Z7462 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z692,Z5832,Z692,Z692⟩,⟨(R u32 Z1580 32),(R (R Z6656 u116 116) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R (R Z7123 u89 89) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4854,(R (R Z7582 u89 89) u116 116),Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5147,(R (R Z7743 u98 98) u118 118),(R u65 Z238 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z6145 u116 116),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1912,(R (R Z6834 u89 89) u118 118),Z1912,Z1912⟩,⟨(R u123 Z3031 123),Z7261,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z380,Z5365,Z380,Z380⟩,⟨Z1195,Z6320,Z1195,Z1195⟩,⟨(R u112 Z2061 112),(R (R Z6949 u82 82) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3392,(R (R Z7383 u116 116) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z561,Z5679,Z561,Z561⟩,⟨(R u96 Z1456 96),Z6490,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2304,(R Z7058 u98 98),Z2304,Z2304⟩,⟨Z3839,(R Z7500 u82 82),Z3839,Z3839⟩⟩,⟨⟨Z735,Z5879,Z735,Z735⟩,⟨(R u32 Z1632 32),Z6735,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2474 112),Z7148,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4926,(R Z7607 u118 118),Z4926,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5028,(R Z7648 u98 98),(R u65 Z118 65)⟩,⟨Z774,(R Z5990 u98 98),Z774,Z774⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6768 u89 89),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2748,Z7193,Z2748,Z2748⟩⟩,⟨⟨Z290,Z5230,(R Z7804 u116 116),Z290⟩,⟨Z1100,(R Z6210 u116 116),Z1100,Z1100⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6873 u116 116),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u57 Z3112 57),(R (R Z7309 u82 82) u89 89),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z478,Z5422,Z478,Z478⟩,⟨(R u96 Z1242 96),(R (R Z6364 u82 82) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2154,(R Z6977 u118 118),Z2154,Z2154⟩,⟨Z3515,(R Z7417 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z621,Z5744,Z621,Z621⟩,⟨(R Z1515 u89 89),(R Z6540 u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2345,(R (R Z7084 u82 82) u89 89),Z2345,Z2345⟩,⟨Z4741,(R (R Z7527 u82 82) u98 98),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z172,Z5070,Z7684,Z172⟩,⟨Z936,(R Z6046 u82 82),Z936,Z936⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6794 u82 82),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2822,(R Z7217 u98 98),Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5266,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1146 u82 82) u118 118),Z6258,(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨Z2006,Z6905,Z2006,Z2006⟩,⟨(R Z3180 u58 58),Z7331,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z506,Z5484,Z506,Z506⟩,⟨Z1363,(R Z6411 u98 98),Z1363,Z1363⟩,⟨(R u105 Z2226 105),(R Z7003 u116 116),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3672,(R (R Z7439 u89 89) u118 118),Z3672,Z3672⟩⟩,⟨⟨Z660,Z5784,Z660,Z660⟩,⟨(R u96 Z1556 96),Z6598,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),Z7106,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z4799,(R Z7563 u82 82),Z4799,Z4799⟩⟩⟩,⟨⟨⟨Z190,Z5127,(R (R (R Z7718 u89 89) u116 116) u118 118),Z190⟩,⟨Z991,Z6110,Z991,Z991⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z6818 u89 89),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7242 u89 89) u116 116),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z350,Z5309,Z350,Z350⟩,⟨Z1177,Z6298,Z1177,Z1177⟩,⟨Z2026,Z6933,Z2026,Z2026⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7356 u98 98) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z541,Z5581,Z541,Z541⟩,⟨(R u32 Z1424 32),(R Z6456 u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),(R Z7039 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3758,(R Z7478 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z697,Z5849,Z697,Z697⟩,⟨(R u96 Z1600 96),(R Z6676 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),(R Z7129 u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4874,(R Z7588 u98 98),Z4874,Z4874⟩⟩⟩,⟨⟨⟨Z261,Z5173,(R (R Z7755 u98 98) u116 116),Z261⟩,⟨Z1042,(R Z6150 u118 118),Z1042,Z1042⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6840 u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7268,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z391,Z5371,Z391,Z391⟩,⟨Z1199,(R Z6331 u118 118),Z1199,Z1199⟩,⟨(R u112 Z2070 112),(R (R Z6954 u82 82) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3397,(R Z7391 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z565,Z5704,Z565,Z565⟩,⟨Z1476,(R Z6498 u89 89),Z1476,Z1476⟩,⟨Z2315,(R Z7063 u118 118),Z2315,Z2315⟩,⟨Z3863,(R Z7504 u82 82),Z3863,Z3863⟩⟩,⟨⟨Z739,Z5907,Z739,Z739⟩,⟨(R u96 Z1645 96),Z6739,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),(R Z7162 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4933,(R Z7619 u116 116),Z4933,Z4933⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4981,(R (R Z7633 u89 89) u98 98),(R u65 Z24 65)⟩,⟨Z744,Z5960,Z744,Z744⟩,⟨(R u96 Z1650 96),Z6747,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),Z7176,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5186,(R Z7770 u116 116),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6174,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1930,Z6848,Z1930,Z1930⟩,⟨Z3052,(R Z7283 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z405,Z5381,Z405,Z405⟩,⟨(R u32 Z1215 32),Z6348,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u105 Z2110 105),(R Z6961 u98 98),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3437,(R (R Z7401 u82 82) u98 98),Z3437,Z3437⟩⟩,⟨⟨Z588,Z5716,Z588,Z588⟩,⟨Z1484,(R Z6503 u89 89),Z1484,Z1484⟩,⟨(R u105 Z2327 105),Z7070,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3876,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5059,Z7656,(R u65 Z129 65)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z6006 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6774 u118 118),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7202 u82 82),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z295,Z5243,(R (R Z7836 u116 116) u118 118),Z295⟩,⟨Z1112,Z6218,Z1112,Z1112⟩,⟨Z1978,Z6886,Z1978,Z1978⟩,⟨(R u57 Z3124 57),(R (R Z7315 u82 82) u118 118),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z488,Z5460,Z488,Z488⟩,⟨(R u57 Z1258 57),(R (R Z6378 u82 82) u116 116),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u122 (R u105 Z2168 105) 122),(R Z6984 u89 89),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨Z3572,(R Z7424 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5749,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1521 32),(R Z6556 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R (R Z7090 u82 82) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z4758,(R Z7535 u82 82),Z4758,Z4758⟩⟩⟩,⟨⟨⟨Z177,Z5083,(R (R Z7693 u89 89) u98 98),Z177⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6062 u98 98),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1822,(R (R Z6800 u82 82) u116 116),Z1822,Z1822⟩,⟨(R Z2838 u115 115),(R Z7227 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z332,Z5284,Z332,Z332⟩,⟨Z1160,(R Z6270 u116 116),Z1160,Z1160⟩,⟨Z2014,(R Z6912 u118 118),Z2014,Z2014⟩,⟨(R Z3208 u118 118),(R Z7338 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z511,Z5506,Z511,Z511⟩,⟨(R Z1385 u59 59),(R Z6425 u116 116),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u123 (R u105 Z2231 105) 123),(R Z7011 u118 118),(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨Z3713,(R (R Z7448 u98 98) u118 118),Z3713,Z3713⟩⟩,⟨⟨Z669,Z5794,Z669,Z669⟩,⟨Z1570,(R Z6612 u118 118),Z1570,Z1570⟩,⟨(R u48 Z2406 48),(R Z7112 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z4806,(R Z7572 u116 116),Z4806,Z4806⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5140,(R Z7729 u89 89),(R u65 Z225 65)⟩,⟨Z1004,(R Z6128 u89 89),Z1004,Z1004⟩,⟨Z1873,(R Z6824 u118 118),Z1873,Z1873⟩,⟨(R u122 (R u114 Z2986 114) 122),(R (R Z7251 u98 98) u116 116),(R u122 (R u114 Z2986 114) 122),(R u122 (R u114 Z2986 114) 122)⟩⟩,⟨⟨Z356,Z5336,Z356,Z356⟩,⟨Z1185,(R Z6307 u89 89),Z1185,Z1185⟩,⟨(R u48 Z2039 48),(R Z6940 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7364 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z548,Z5603,Z548,Z548⟩,⟨(R u32 Z1432 32),Z6463,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z7044,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3763,(R (R Z7490 u82 82) u89 89),Z3763,Z3763⟩⟩,⟨⟨Z717,Z5865,Z717,Z717⟩,⟨(R u96 Z1605 96),Z6719,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),Z7137,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4910,(R Z7596 u98 98),Z4910,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5007,(R (R Z7638 u89 89) u118 118),(R u65 Z62 65)⟩,⟨Z749,Z5970,Z749,Z749⟩,⟨(R u96 Z1654 96),Z6755,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,Z7180,Z2645,Z2645⟩⟩,⟨⟨Z282,Z5203,(R (R Z7782 u116 116) u118 118),Z282⟩,⟨Z1076,Z6186,Z1076,Z1076⟩,⟨Z1941,Z6855,Z1941,Z1941⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7295,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R u65 Z443 65),Z5395,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1221 32),(R Z6356 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z6966 u118 118),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3454,(R (R Z7406 u82 82) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z606,Z5724,Z606,Z606⟩,⟨Z1501,(R (R Z6516 u89 89) u118 118),Z1501,Z1501⟩,⟨(R u105 Z2333 105),Z7074,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3880,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z159,Z5063,Z7663,Z159⟩,⟨(R u112 (R u96 Z822 96) 112),Z6026,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z6780,Z1796,Z1796⟩,⟨Z2796,(R Z7206 u82 82),Z2796,Z2796⟩⟩,⟨⟨Z299,Z5259,Z299,Z299⟩,⟨Z1119,(R Z6238 u82 82),Z1119,Z1119⟩,⟨Z1990,Z6892,Z1990,Z1990⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7321 u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z495,Z5471,Z495,Z495⟩,⟨Z1307,(R Z6386 u82 82),Z1307,Z1307⟩,⟨Z2198,(R Z6992 u98 98),Z2198,Z2198⟩,⟨Z3616,(R Z7429 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z650,Z5757,Z650,Z650⟩,⟨(R u32 Z1532 32),Z6572,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),(R Z7096 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z4771,(R Z7542 u82 82),Z4771,Z4771⟩⟩⟩,⟨⟨⟨Z181,Z5104,(R (R Z7700 u89 89) u118 118),Z181⟩,⟨(R Z983 u81 81),(R Z6078 u116 116),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1834,(R Z6808 u98 98),Z1834,Z1834⟩,⟨Z2864,(R Z7232 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z343,Z5293,Z343,Z343⟩,⟨Z1165,(R Z6274 u118 118),Z1165,Z1165⟩,⟨Z2019,(R Z6922 u98 98),Z2019,Z2019⟩,⟨Z3235,(R Z7344 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z522,Z5534,Z522,Z522⟩,⟨(R u123 Z1405 123),(R Z6430 u118 118),(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2247 48),(R Z7023 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3724,(R Z7455 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z677,Z5813,Z677,Z677⟩,⟨(R u32 Z1576 32),Z6626,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7119 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4828,(R (R Z7578 u89 89) u98 98),Z4828,Z4828⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5144,(R Z7737 u98 98),(R u65 Z232 65)⟩,⟨Z1023,Z6136,Z1023,Z1023⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6830 u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u122 Z2991 122),Z7257,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z377,Z5353,Z377,Z377⟩,⟨Z1191,Z6314,Z1191,Z1191⟩,⟨(R u48 Z2048 48),(R Z6946 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3337,(R Z7372 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z557,Z5658,Z557,Z557⟩,⟨(R u96 Z1446 96),(R Z6476 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),Z7049,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3831,(R (R Z7495 u82 82) u116 116),Z3831,Z3831⟩⟩,⟨⟨Z721,Z5870,Z721,Z721⟩,⟨(R u32 Z1627 32),Z6731,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),Z7144,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4921,Z7601,Z4921,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5019,(R Z7644 u98 98),(R u65 Z115 65)⟩,⟨Z771,Z5982,Z771,Z771⟩,⟨(R u96 Z1658 96),Z6760,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7187,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z286,Z5221,(R Z7790 u118 118),Z286⟩,⟨(R (R Z1093 u81 81) u117 117),Z6197,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1959,Z6862,Z1959,Z1959⟩,⟨Z3108,Z7299,Z3108,Z3108⟩⟩,⟨⟨Z471,Z5414,Z471,Z471⟩,⟨(R u96 Z1236 96),(R (R Z6361 u82 82) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6973,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3460,(R Z7413 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z616,Z5733,Z616,Z616⟩,⟨Z1512,(R Z6534 u98 98),Z1512,Z1512⟩,⟨(R u105 Z2339 105),Z7081,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3886,(R (R Z7523 u82 82) u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5067,(R Z7677 u116 116),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6040,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1813 u97 97),(R Z6787 u116 116),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7211 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z310,Z5263,Z310,Z310⟩,⟨(R (R Z1143 u82 82) u118 118),Z6248,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1997,Z6897,Z1997,Z1997⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7326 u116 116),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z500,Z5477,Z500,Z500⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z6406 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u123 (R u105 Z2218 105) 123),(R Z6997 u98 98),(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨Z3620,(R Z7435 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z657,Z5765,Z657,Z657⟩,⟨(R u96 Z1547 96),(R Z6584 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7101 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z4779,(R (R Z7556 u82 82) u116 116),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z187,Z5116,(R (R Z7707 u89 89) u118 118),Z187⟩,⟨(R (R Z988 u81 81) u115 115),Z6098,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1853,(R Z6813 u118 118),Z1853,Z1853⟩,⟨(R (R Z2888 u116 116) u118 118),(R (R Z7238 u89 89) u98 98),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z347,Z5305,Z347,Z347⟩,⟨Z1170,Z6280,Z1170,Z1170⟩,⟨Z2023,(R Z6927 u118 118),Z2023,Z2023⟩,⟨Z3264,(R Z7349 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5547,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1418 32),(R Z6450 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),Z7033,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3738,(R Z7463 u118 118),Z3738,Z3738⟩⟩,⟨⟨Z693,Z5833,Z693,Z693⟩,⟨(R u32 Z1581 32),(R Z6660 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z7124 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4861,(R (R Z7583 u89 89) u118 118),Z4861,Z4861⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5156,(R Z7744 u98 98),(R u65 Z239 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z6146 u116 116),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6835 u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u123 Z3032 123),Z7264,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z382,Z5368,Z382,Z382⟩,⟨Z1196,(R Z6326 u116 116),Z1196,Z1196⟩,⟨(R u112 Z2064 112),(R Z6950 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3393,(R Z7384 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z562,Z5686,Z562,Z562⟩,⟨(R u96 Z1458 96),Z6492,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,Z7059,Z2305,Z2305⟩,⟨Z3859,(R (R Z7501 u82 82) u89 89),Z3859,Z3859⟩⟩,⟨⟨Z736,Z5883,Z736,Z736⟩,⟨(R u32 Z1642 32),Z6736,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),Z7151,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4927,Z7608,Z4927,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5053,(R Z7651 u98 98),(R u65 Z125 65)⟩,⟨Z775,(R Z5992 u98 98),Z775,Z775⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6769 u98 98),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2749,Z7194,Z2749,Z2749⟩⟩,⟨⟨Z291,Z5236,(R Z7807 u116 116),Z291⟩,⟨Z1101,(R Z6212 u116 116),Z1101,Z1101⟩,⟨(R Z1974 u118 118),(R Z6874 u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3115,(R (R Z7310 u82 82) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5453,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1244 96),(R Z6366 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6978,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3528,(R Z7418 u118 118),Z3528,Z3528⟩⟩,⟨⟨Z622,Z5745,Z622,Z622⟩,⟨Z1516,(R (R Z6546 u98 98) u116 116),Z1516,Z1516⟩,⟨(R u48 Z2349 48),(R (R Z7085 u82 82) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z4751,(R (R Z7530 u82 82) u98 98),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z173,Z5071,(R (R Z7688 u89 89) u98 98),Z173⟩,⟨Z941,(R Z6048 u82 82),Z941,Z941⟩,⟨Z1818,(R (R Z6795 u82 82) u89 89),Z1818,Z1818⟩,⟨Z2833,Z7218,Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5267,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1147 u82 82) u118 118),Z6260,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2007,(R Z6907 u98 98),Z2007,Z2007⟩,⟨(R Z3181 u58 58),(R Z7332 u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z507,Z5486,Z507,Z507⟩,⟨Z1368,Z6414,Z1368,Z1368⟩,⟨(R u123 (R u105 Z2227 105) 123),(R Z7004 u118 118),(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨Z3680,(R Z7440 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z665,Z5785,Z665,Z665⟩,⟨(R u96 Z1557 96),Z6600,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R Z7107 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z4800,(R Z7567 u89 89),Z4800,Z4800⟩⟩⟩,⟨⟨⟨Z191,Z5128,(R (R Z7719 u89 89) u116 116),Z191⟩,⟨Z992,(R Z6114 u82 82),Z992,Z992⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6819 u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59),(R (R Z7243 u89 89) u118 118),(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨Z351,Z5312,Z351,Z351⟩,⟨Z1178,Z6302,Z1178,Z1178⟩,⟨Z2027,(R Z6935 u89 89),Z2027,Z2027⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7357 u98 98) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z542,Z5583,Z542,Z542⟩,⟨(R u32 Z1425 32),Z6458,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z7040,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3759,(R Z7479 u118 118),Z3759,Z3759⟩⟩,⟨⟨Z702,Z5851,Z702,Z702⟩,⟨(R u96 Z1601 96),(R Z6686 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),(R (R Z7131 u98 98) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4875,(R Z7589 u98 98),Z4875,Z4875⟩⟩⟩,⟨⟨⟨Z262,Z5178,(R (R Z7758 u98 98) u116 116),Z262⟩,⟨Z1044,Z6156,Z1044,Z1044⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6842 u98 98) u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7271,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z392,Z5372,Z392,Z392⟩,⟨Z1200,(R Z6332 u118 118),Z1200,Z1200⟩,⟨(R u112 Z2071 112),(R Z6955 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3399,Z7394,Z3399,Z3399⟩⟩,⟨⟨Z567,Z5706,Z567,Z567⟩,⟨Z1477,(R Z6499 u89 89),Z1477,Z1477⟩,⟨(R Z2316 u41 41),Z7064,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3864,(R (R Z7506 u82 82) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z740,(R Z5930 u116 116),Z740,Z740⟩,⟨(R u96 Z1646 96),Z6740,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),(R Z7163 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4942,(R Z7622 u116 116),Z4942,Z4942⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33201 ok33201)
