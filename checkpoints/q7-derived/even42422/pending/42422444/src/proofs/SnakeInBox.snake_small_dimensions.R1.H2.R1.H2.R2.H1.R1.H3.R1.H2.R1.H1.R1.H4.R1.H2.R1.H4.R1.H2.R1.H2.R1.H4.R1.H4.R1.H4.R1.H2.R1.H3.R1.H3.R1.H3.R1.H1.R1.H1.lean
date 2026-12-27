import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34333 : Store4 := (node (node (node (node (node (node (lf 1220749) (lf 3277107) (lf 82472767504396) (lf 1220749)) (node (lf 61026049777679) (lf 7379409283991684235292) (lf 8781397866791225835556) (lf 61026049777679)) (node (lf 13826097355) (lf 9298059833138968330294) (lf 13826097355) (lf 13826097355)) (node (lf 565285) (lf 891802896977936420) (lf 565285) (lf 565285))) (node (node (lf 82209907429036952849055752) (lf 3482023) (lf 7453223274187839537166) (lf 82209907429036952849055752)) (node (lf 101716973740197) (lf 9298086840443081441308) (lf 115459861659686) (lf 101716973740197)) (node (lf 16174948559) (lf 9372081008709192351820) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1157555958064201778) (lf 16443662547) (lf 16443662547))) (node (node (lf 1270064576834273307) (lf 6420223621556246741008) (lf 6567806583544469602324) (lf 1270064576834273307)) (node (lf 67623924883483) (lf 9298086841542593069086) (lf 945864778902454340) (lf 67623924883483)) (node (lf 9076798001593970114710) (lf 725162012774154252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180837560) (lf 1157560360137310318) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 98967590600869) (lf 7895918115857467949080) (lf 909809593067536406) (lf 98967590600869)) (node (lf 12819226783) (lf 9371927868729675431980) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 88520618704916) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 90164517175304) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 8781451896792614846476) (lf 22541666230281)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 8781451909986754379812) (lf 131403384938639)) (node (lf 130306960629901) (lf 9150566945342316298294) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 91270270189606) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537345173) (lf 3277179) (lf 891790796243107854) (lf 10537345173)) (node (lf 30239992635415) (lf 6346436652957855711262) (lf 909820588183814186) (lf 30239992635415)) (node (lf 119861130461395) (lf 9298122900026426048596) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329169461) (lf 141303619682372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237069837) (lf 7822230214356251344912) (lf 1062930883168206868) (lf 51129237069837)) (node (lf 138001260109995) (lf 9372080983420424912926) (lf 15972810820) (lf 138001260109995)) (node (lf 14564368585) (lf 1157554856002420748) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 1107962482066030600) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318121824421) (lf 7895981166252251250712) (lf 9076743922658138800150) (lf 97318121824421)) (node (lf 2105535) (lf 8855274920576303972398) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 765700457405693974) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 891806189405683720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112711552868493) (lf 3162451) (lf 137448349712396) (lf 112711552868493)) (node (lf 7583703057) (lf 9297942725255005323292) (lf 9002902910864219226148) (lf 7583703057)) (node (lf 114912858300615) (lf 9371873833230728282170) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 801734202965245994) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 5838675991) (lf 3539327) (lf 129751902421006) (lf 5838675991)) (node (lf 135802505322663) (lf 9371729702649489375262) (lf 130853293113386) (lf 135802505322663)) (node (lf 134704738771093) (lf 9372081028500401651824) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826975031351) (lf 1157560357452955718) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915351) (lf 8043708236831480463376) (lf 6272586621870053474326) (lf 52228882915351)) (node (lf 4094009373) (lf 7896107275837910876200) (lf 135253218738246) (lf 4094009373)) (node (lf 67626072629275) (lf 1157518572252381198) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792886373586534460) (lf 738671705165299720) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12483674283) (lf 9371783742546483036184) (lf 7453232287984164061210) (lf 12483674283)) (node (lf 1630279) (lf 8043735274921919152174) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1157560354231730198) (lf 14966972575) (lf 14966972575)) (node (lf 3162395) (lf 137447141310472) (lf 3162395) (lf 3162395)))) (node (node (node (lf 113811198828687) (lf 3375457) (lf 7748308128972945932302) (lf 113811198828687)) (node (lf 168229171806259) (lf 7896044218846057807900) (lf 137449960325156) (lf 168229171806259)) (node (lf 8191291231262545068174) (lf 8855392028460266979400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712428351662) (lf 1157559256062263338) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84628054252200188107210772) (lf 6420169578360718196752) (lf 6125012668180596998164) (lf 84628054252200188107210772)) (node (lf 12416639145) (lf 7896044219945569435678) (lf 7748524321546269409330) (lf 12416639145)) (node (lf 135804250415303) (lf 97867339808776) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 1157555960211685458) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1318945) (lf 7379400274593406222360) (lf 7305658333195195957270) (lf 1318945)) (node (lf 4228341807) (lf 9372026945722454507560) (lf 135255768875116) (lf 4228341807)) (node (lf 138003407855819) (lf 1157555955648282638) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711701987074490430) (lf 82467935666184) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 103915460059277) (lf 9298113859841822457880) (lf 1125984577425801242) (lf 103915460059277)) (node (lf 48933166964805) (lf 8855256909476329340980) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 10805788698) (lf 1810641) (lf 1810641)) (node (lf 3424553) (lf 16375513096) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 122889) (lf 3424565) (lf 747674508521160716) (lf 122889)) (node (lf 97318524510351) (lf 7895918118056491204636) (lf 7305676355290286866468) (lf 97318524510351)) (node (lf 59928551710789) (lf 7822347328837284118582) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 17248321572) (lf 16577781959) (lf 16577781959))) (node (node (lf 936836693155233932) (lf 3252619) (lf 9002749776382260445198) (lf 936836693155233932)) (node (lf 99517816152213) (lf 9371900838335818137628) (lf 129753513033766) (lf 99517816152213)) (node (lf 14027432081) (lf 8855401038958056620110) (lf 14027432081) (lf 14027432081)) (node (lf 16577880243) (lf 1157562555134066738) (lf 16577880243) (lf 16577880243))) (node (node (lf 120409073885339) (lf 7822176171160722800656) (lf 8781415872393642328084) (lf 120409073885339)) (node (lf 103916399648923) (lf 8855392005370522796062) (lf 1107994367903711300) (lf 103916399648923)) (node (lf 8120901719) (lf 738678858970333196) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 1126034058066739316) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 127005338443943) (lf 9371657641756916432920) (lf 1071939182068793366) (lf 127005338443943)) (node (lf 516153) (lf 7379508373079091216430) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 10805739540) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 11006148616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 3227973) (lf 945832893065232396) (lf 1155085)) (node (lf 8781505959783715651726) (lf 7895981168451274506268) (lf 891802890871013412) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 9298276005921082507318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1157536166049300518) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295441557) (lf 3391869) (lf 1062927584633323534) (lf 14295441557)) (node (lf 93696104730989123407757334) (lf 7895963155152276619294) (lf 1125993373518823466) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 9372081013107238862932) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 909835987185123398) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 9371765723749927010320) (lf 7748542319452104507412) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 9297942731852075089960) (lf 1071986461069115460) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 1157559254048997388) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501002938) (lf 693632409685573640) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 101166882300070) (lf 7822203197156533583896) (lf 135249997512726) (lf 101166882300070)) (node (lf 2105533) (lf 7600959373956556062766) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 891801246972297238) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 11945787400) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552966797) (lf 3293523) (lf 6272559595874242691086) (lf 112711552966797)) (node (lf 16174686383) (lf 8043591149838238384156) (lf 111061680865316) (lf 16174686383)) (node (lf 114912858267791) (lf 9371909862027747311674) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058031) (lf 891806195512819754) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 6346364587667236257808) (lf 137448483930126) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 8043591150937750011934) (lf 9224434979833511772202) (lf 9076653869361651925142)) (node (lf 1098997070630109332) (lf 137449759055994) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775538391) (lf 13557309514) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 52231030431767) (lf 9371900831738748370960) (lf 6567779563046216957974) (lf 52231030431767)) (node (lf 12685107373) (lf 7822347321140702724136) (lf 9002956974950468698186) (lf 12685107373)) (node (lf 121510733439179) (lf 141296774184974) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 891794094777597960) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33538124898341) (lf 8043681219631762702360) (lf 765696603612069914) (lf 33538124898341)) (node (lf 1468220762757857351) (lf 9371900848231422787630) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761945) (lf 1157515274522755098) (lf 761945) (lf 761945)) (node (lf 3326235) (lf 1126008766681628680) (lf 3326235) (lf 3326235)))) (node (node (node (lf 927837191354318991) (lf 3490145) (lf 9224047654872394416142) (lf 927837191354318991)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 97867675353126) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 9298122893429356281928) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188794928) (lf 1157562554597195818) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 119309428007063) (lf 7822122127965194256400) (lf 6272631656766815633428) (lf 119309428007063)) (node (lf 12416622745) (lf 9297996769550045495326) (lf 9076689894855773044786) (lf 12416622745)) (node (lf 122609976631447) (lf 115459526115336) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372063017957968232630) (lf 17248911468) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270353) (lf 7895909108658213191704) (lf 9076545764274534137878) (lf 270353)) (node (lf 4228309023) (lf 8855220876281263800364) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 1157560353694859278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578824415) (lf 10066509832) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 130304007577741) (lf 9298122867041077215256) (lf 129752707727386) (lf 130304007577741)) (node (lf 118761216090310) (lf 8043618184630142189620) (lf 118761216090310) (lf 118761216090310)) (node (lf 2105561) (lf 1157555956453589018) (lf 2105561) (lf 2105561)) (node (lf 3260715) (lf 1126030756914511880) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 188431) (lf 3506487) (lf 9076545758776975998988) (lf 188431)) (node (lf 131403519221903) (lf 9297870667660967264284) (lf 9002776810074652622884) (lf 131403519221903)) (node (lf 59928551661581) (lf 9298086854736732602422) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1098968479837356068) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3424633) (lf 7453232281387094294542) (lf 1220629)) (node (lf 134702859460773) (lf 8855419025868775440412) (lf 7305712387385840779306) (lf 134702859460773)) (node (lf 8855378520966094717072) (lf 9298140911126400680014) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056519836713138) (lf 111061479538756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 981886983952629915) (lf 7600833256674315042832) (lf 97866467393556) (lf 981886983952629915)) (node (lf 138001394393243) (lf 9298122870339612098590) (lf 1071967769371164740) (lf 138001394393243)) (node (lf 5973385241) (lf 1157522970164740108) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936633724986) (lf 675616911396012040) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1035927981531660455) (lf 7379454317788934766616) (lf 7748524306153106620438) (lf 1035927981531660455)) (node (lf 466993) (lf 7822239238048180518958) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 1157555956050935828) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1107975676205760520) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217805837) (lf 3195211) (lf 1125976880844406796) (lf 42334217805837)) (node (lf 3288719405) (lf 6715398554930970476572) (lf 1062939679261229092) (lf 3288719405)) (node (lf 44535523106831) (lf 8855337977568157040698) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554371571884) (lf 17248337958) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 117110136348821) (lf 3506557) (lf 1125977980356034574) (lf 117110136348821)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 9076689890457726533674) (lf 101717107859607)) (node (lf 46734814781461) (lf 9298239994716249522262) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863540) (lf 13288874054) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 121508719730843) (lf 7822320286348798918672) (lf 9224281845351552991252) (lf 121508719730843)) (node (lf 9224227823600260169882) (lf 7896026211044618059816) (lf 1126030756914511940) (lf 9224227823600260169882)) (node (lf 51133398278171) (lf 725162012908371982) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 78069889089544) (lf 2072701) (lf 2072701))) (node (node (lf 163830319906859) (lf 7379517368183718068248) (lf 6567779565245240213530) (lf 163830319906859)) (node (lf 1450145) (lf 7600977388355065577518) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 1157536164975558678) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 108856349327368) (lf 3178773) (lf 3178773)))) (node (node (node (lf 3154255887) (lf 3424597) (lf 5682272792713718054926) (lf 3154255887)) (node (lf 11879653521) (lf 7896026204447548293148) (lf 9224281854147646013476) (lf 11879653521)) (node (lf 113813078204559) (lf 9371927876426256826426) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 945849391041364010) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118209782210711) (lf 7526956208386795044880) (lf 6272568606372032331796) (lf 118209782210711)) (node (lf 3825655833) (lf 7822239229252087496734) (lf 945853783786160178) (lf 3825655833)) (node (lf 65426781003847) (lf 141297176444936) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 1157555959674814538) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014032031895) (lf 9298275985030361579536) (lf 7748371183765775745046) (lf 105014032031895)) (node (lf 12685058205) (lf 7896161319033439420456) (lf 137452510462026) (lf 12685058205)) (node (lf 121510733373595) (lf 1157536164438687758) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 1071938082556772360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403964941) (lf 9371864807339775852568) (lf 7305712378589747757082) (lf 59926403964941)) (node (lf 127008023109831) (lf 9371909855430677545006) (lf 127008023109831) (lf 127008023109831)) (node (lf 729121) (lf 801729254693158938) (lf 729121) (lf 729121)) (node (lf 3473693) (lf 1071967769371164680) (lf 3473693) (lf 3473693)))) (node (node (node (lf 26939175854093) (lf 3260783) (lf 7453178238191565750286) (lf 26939175854093)) (node (lf 133053390700723) (lf 7896107269240841109532) (lf 1071947978161815590) (lf 133053390700723)) (node (lf 7583965263) (lf 9372062992111659581512) (lf 7583965263) (lf 7583965263)) (node (lf 132507057660081) (lf 1157536166854606898) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972878685320454292) (lf 6862900443329807499280) (lf 747678906567671828) (lf 972878685320454292)) (node (lf 16711622809) (lf 7896107270340352737310) (lf 9076707909254282559538) (lf 16711622809)) (node (lf 135804653068487) (lf 141303216979976) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 17248993398) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 9371648634557661675544) (lf 7748398205363540017174) (lf 1319057)) (node (lf 8523341855) (lf 7527109346167288709164) (lf 8523341855) (lf 8523341855)) (node (lf 9224362949183415074970) (lf 1157509776561881108) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099733975230) (lf 1125982378402168840) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6936768500368374268044) (lf 9372026936926361485336) (lf 6272640672762163413028) (lf 6936768500368374268044)) (node (lf 118761216090310) (lf 9371927873127721943092) (lf 118761216090310) (lf 118761216090310)) (node (lf 9445732885817342951584) (lf 1157562553523453978) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457325) (lf 7305550241306580729868) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 581655) (lf 3375425) (lf 9076563773175485513740) (lf 581655)) (node (lf 105015105904783) (lf 7600815248872875294748) (lf 7305712384087305895972) (lf 105015105904783)) (node (lf 130306960629963) (lf 9150539923744552026166) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 765703206922960934) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801187861) (lf 3539321) (lf 765690006542303246) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 9298239962830412316700) (lf 8781451913285289263146) (lf 9002857885867424759972)) (node (lf 185823505596499) (lf 9298276019115222040654) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867061) (lf 129753177489476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944730714125) (lf 7600842263873569800208) (lf 891794094777991188) (lf 15944730714125)) (node (lf 105015911211163) (lf 9298140884738121613342) (lf 1062964968028782660) (lf 105015911211163)) (node (lf 14564384981) (lf 909815644810723340) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229371) (lf 891789696731021320) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1384489) (lf 9297915701458217795608) (lf 9002920917566147346454) (lf 1384489)) (node (lf 1564861) (lf 9371765740242601426990) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1157509776696098838) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 909818389160312840) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10537279629) (lf 3342667) (lf 111060070252556) (lf 10537279629)) (node (lf 3288702993) (lf 7600842270470639566876) (lf 1125990074983940132) (lf 3288702993)) (node (lf 61028197556239) (lf 7896134307331279798330) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 1098969579348983846) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080579607) (lf 3408255) (lf 8707773007988211138574) (lf 2080579607)) (node (lf 100617327796375) (lf 7822203200455068467230) (lf 9076707904856236048426) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 9372063002007264231514) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 1157555959406379078) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 9298059812248247402512) (lf 134150351650836) (lf 8117414157133615890572)) (node (lf 4094124061) (lf 7822257249148155150376) (lf 115462009143366) (lf 4094124061)) (node (lf 67626341195803) (lf 1157515273717448718) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658419804) (lf 9529573384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 102266259734699) (lf 9297978751853001097240) (lf 90170288537626) (lf 102266259734699)) (node (lf 46734412161093) (lf 9150512897748741242926) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 1071945232067444758) (lf 14967038159) (lf 14967038159)) (node (lf 3424537) (lf 129749620391944) (lf 3424537) (lf 3424537)))) (node (node (node (lf 43433863667727) (lf 3424599) (lf 6567716508253387145230) (lf 43433863667727)) (node (lf 1466419) (lf 7379535384781250838556) (lf 129753378816036) (lf 1466419)) (node (lf 131406606491847) (lf 7822347338732888768584) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788341966) (lf 1157554858015686698) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117659959230615) (lf 9297843639466133225488) (lf 7748308132271480815636) (lf 117659959230615)) (node (lf 3825541145) (lf 9371765731446508404766) (lf 1098976173398458418) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 90170758299656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421719) (lf 1157560357721391178) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7010483411371519295630) (lf 6346382606463792283672) (lf 9002749780780306956310) (lf 7010483411371519295630)) (node (lf 16980091037) (lf 9298122875837170237480) (lf 134154512400466) (lf 16980091037)) (node (lf 122610245066907) (lf 17248141326) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243729007) (lf 738672804676943880) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 130304007577771) (lf 9298086838244058185752) (lf 945840589646626842) (lf 130304007577771)) (node (lf 126458200129735) (lf 9298276001523035996206) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827025) (lf 891801247240732698) (lf 1827025) (lf 1827025)) (node (lf 3440927) (lf 1071972167417741320) (lf 3440927) (lf 3440927)))) (node (node (node (lf 44531361882121) (lf 3375473) (lf 6272631653468280750094) (lf 44531361882121)) (node (lf 64324987412517) (lf 7600977378459460927516) (lf 8707755006783841157158) (lf 64324987412517)) (node (lf 5436416017) (lf 9298086866831360507980) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731607728) (lf 17248436274) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 50031738724379) (lf 7822131135164449013776) (lf 8707610881700160389140) (lf 50031738724379)) (node (lf 67624193450011) (lf 8043699237328807100446) (lf 135251876560946) (lf 67624193450011)) (node (lf 8191327264458147414166) (lf 137449758998536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 1157559260491448428) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517413531813) (lf 7379409281792660979736) (lf 7453286328980669349910) (lf 99517413531813)) (node (lf 17114325179) (lf 7600977387255553949740) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 1157516373631746068) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 1062934181702746120) (lf 1056895) (lf 1056895))) (node (node (lf 1433647) (lf 6420178592157042720796) (lf 7453232293481722200100) (lf 1433647)) (node (lf 181425459003467) (lf 7896044233139708969014) (lf 181425459003467) (lf 181425459003467)) (node (lf 892997) (lf 801730904430362660) (lf 892997) (lf 892997)) (node (lf 3522863) (lf 6124994649384040972300) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1351821) (lf 3309875) (lf 6125012663782550487052) (lf 1351821)) (node (lf 91277957943850287122137102) (lf 7526983236581629083676) (lf 9002758795676143108132) (lf 91277957943850287122137102)) (node (lf 14631403723) (lf 9371846809433940754486) (lf 14631403723) (lf 14631403723)) (node (lf 16577847527) (lf 909817295487451172) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015053) (lf 3506545) (lf 7748371179367729233934) (lf 97316511015053)) (node (lf 134702591025331) (lf 7896161312436369653788) (lf 8781596026274342125606) (lf 134702591025331)) (node (lf 14027448465) (lf 7896161339924160348238) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 1098976176418750514) (lf 16443662515) (lf 16443662515))) (node (node (lf 1270064576834289691) (lf 6862945479326081286160) (lf 7453250299084138692628) (lf 1270064576834289691)) (node (lf 94905178124558541550665770) (lf 9371873817837565493278) (lf 13288128580) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1157507577001721868) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1126030759531855982) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 8043492068447412797464) (lf 945838390623371286) (lf 1368103)) (node (lf 17114325167) (lf 9372026947921477763116) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 891801246838079508) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 891802890870751240) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 9076599801972504543244) (lf 40133852274697)) (node (lf 7010555477762724118670) (lf 9371702679952213475356) (lf 9002812838871671652388) (lf 7010555477762724118670)) (node (lf 1062970472298815690) (lf 9298140897932261146678) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091597) (lf 891803996489564198) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 99516339658901) (lf 3309947) (lf 909805195021025294) (lf 99516339658901)) (node (lf 65424633258023) (lf 6715371534432717832222) (lf 11409063978) (lf 65424633258023)) (node (lf 133055269994707) (lf 9371909876321398472788) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664576213) (lf 141303753916484) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51131384569883) (lf 7822239221555506102288) (lf 1125981278890917908) (lf 51131384569883)) (node (lf 138001260109979) (lf 8043555127638289121320) (lf 16375513156) (lf 138001260109979)) (node (lf 16711885013) (lf 1071945231396356108) (lf 16711885013) (lf 16711885013)) (node (lf 138005018534075) (lf 1125976880843948040) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 101716168335525) (lf 6715398552731947221016) (lf 129752439291926) (lf 101716168335525)) (node (lf 1548473) (lf 9150422825756193669166) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 801729254424723478) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 11408850952) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11611119757) (lf 3195219) (lf 9003083041655174840332) (lf 11611119757)) (node (lf 11879702701) (lf 9371729701549977747484) (lf 9076689887159191650340) (lf 11879702701)) (node (lf 131405666967755) (lf 8043735281518988918842) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648386740299874350) (lf 1157522972178006058) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47832447000599) (lf 5756068777307456864272) (lf 130851414065166) (lf 47832447000599)) (node (lf 135801968320663) (lf 6862999530218191224862) (lf 134151828045866) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 9372081032898448162936) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 1126008769299300422) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 34636696870927) (lf 7896161305839299887120) (lf 84672461881366) (lf 34636696870927)) (node (lf 8389107757) (lf 8855337967672552390696) (lf 137452242026566) (lf 8389107757)) (node (lf 104575551798932480008470554) (lf 801729253887852558) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245805) (lf 765693303332175880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1417261) (lf 7600959361861928157208) (lf 7748380193164053757978) (lf 1417261)) (node (lf 47834058006599) (lf 8855392014166615818286) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1125988427595989014) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 945864778902454280) (lf 3244315) (lf 3244315)))) (node (node (node (lf 95668115996815) (lf 3408225) (lf 82472901722126) (lf 95668115996815)) (node (lf 102816619602099) (lf 8043618171436002656284) (lf 9003074047650059616292) (lf 102816619602099)) (node (lf 8781587041621250719886) (lf 9298113886230101524552) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 1107978977626996778) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 6862891436130552741904) (lf 6567734525950431543316) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 8043618172535514284062) (lf 108863597101106) (lf 12416639129)) (node (lf 119311441649815) (lf 10805084168) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805189939383) (lf 1157559258746617938) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270367) (lf 7526974227183351070744) (lf 7453232285785140805654) (lf 270367)) (node (lf 4228341791) (lf 9372062974519473537064) (lf 137454792163436) (lf 4228341791)) (node (lf 120410684874907) (lf 1098966829294845966) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578889967) (lf 891795194289242120) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 130304812884139) (lf 9371900836136794882072) (lf 108861986488346) (lf 130304812884139)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 17248239642) (lf 2105565) (lf 2105565)) (node (lf 3457321) (lf 16509747208) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 188425) (lf 3359031) (lf 91268860657676) (lf 188425)) (node (lf 131403519221931) (lf 8043492070646436053020) (lf 7453250307880231714852) (lf 131403519221931)) (node (lf 42336231399437) (lf 7896134305132256542774) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 1062939682818326564) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638256168252850316) (lf 3309943) (lf 9076536752677232869390) (lf 7674638256168252850316)) (node (lf 134702322573477) (lf 8855401011470265925660) (lf 134151559610406) (lf 134702322573477)) (node (lf 16174948553) (lf 9150548944137946316878) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 108856349327393) (lf 16846315731) (lf 16846315731))) (node (node (lf 120409073901723) (lf 7895963147455695224848) (lf 9002776801278559600660) (lf 120409073901723)) (node (lf 138001394393267) (lf 9298113863140357341214) (lf 1126008766681628740) (lf 138001394393267)) (node (lf 5973401625) (lf 747686058225090572) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 1157562559697469558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127005875314855) (lf 6420223625954293252120) (lf 1098960780235669526) (lf 127005875314855)) (node (lf 516145) (lf 7822230230848925761582) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 17248190484) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 1062939679260966920) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740957921293) (lf 3211591) (lf 9395798028) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 8043555121041219354652) (lf 909817289648930852) (lf 8781505959783715618958)) (node (lf 1062970472097464460) (lf 9372062982216054931510) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 138554573168844) (lf 945847192018108454) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 117110136316053) (lf 3416479) (lf 1071934784022282254) (lf 117110136316053)) (node (lf 101717107957927) (lf 8043537107742221467678) (lf 7453376411968333201450) (lf 101717107957927)) (node (lf 48933972369429) (lf 9150566962934502342742) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641074869) (lf 1157536168196784198) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86322065875085) (lf 8043618164838932889616) (lf 111060607123476) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 9371729708147047514152) (lf 1099008059235991620) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 1125988426924900364) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 738668406630367240) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 101166882300068) (lf 7895990173451506008088) (lf 137449020801046) (lf 101166882300068)) (node (lf 1515697) (lf 7822320302841473335342) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 891795198249058326) (lf 8523604047) (lf 8523604047)) (node (lf 3457297) (lf 1071954575231434760) (lf 3457297) (lf 3457297)))) (node (node (node (lf 918828892453732493) (lf 3342675) (lf 7305577264003856629774) (lf 918828892453732493)) (node (lf 11879686313) (lf 6863008536317934354460) (lf 8781559996377811468324) (lf 11879686313)) (node (lf 131405666967695) (lf 8855419042361449857082) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 1157533967294447658) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838921751) (lf 6420151563962208682000) (lf 9224434964440348983310) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 6863008537417445982238) (lf 9224480015829785559082) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 88520081375240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 17248632906) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 86441664369572614550798358) (lf 9298122862643030704144) (lf 738672806824542230) (lf 86441664369572614550798358)) (node (lf 12685107357) (lf 8855364989270316662824) (lf 129755928952906) (lf 12685107357)) (node (lf 138003542139091) (lf 891801246435426318) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 909808493555515400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 24741897609229) (lf 8855337958876459368472) (lf 7305676349792728727578) (lf 24741897609229)) (node (lf 118211393167559) (lf 8043744282121173909550) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 747686059164614682) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 945866977925742600) (lf 3375389) (lf 3375389)))) (node (node (node (lf 113261375897743) (lf 3514795) (lf 6051225688587089690638) (lf 113261375897743)) (node (lf 102266796671155) (lf 9371783744745506291740) (lf 891803990382641190) (lf 102266796671155)) (node (lf 1712209) (lf 9371909869724328706120) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 97867339956274) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 828750302635278484) (lf 8043483056850111528976) (lf 7305649324896429572116) (lf 828750302635278484)) (node (lf 16711622837) (lf 9371783745845017919518) (lf 9224263847445717893170) (lf 16711622837)) (node (lf 135804116164807) (lf 270344) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 17248927854) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319071) (lf 8043483061248158040088) (lf 6567806584643981230102) (lf 1319071)) (node (lf 8523341879) (lf 9297942734051098345516) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 1125988427059118094) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578824383) (lf 1071939182068416520) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 130304812884133) (lf 9371909843336049639448) (lf 134150754304026) (lf 130304812884133)) (node (lf 118761216090310) (lf 9371846808334429126708) (lf 118761216090310) (lf 118761216090310)) (node (lf 1777825) (lf 1098966830100152346) (lf 1777825) (lf 1777825)) (node (lf 3309867) (lf 1126035154961088520) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 319503) (lf 3522871) (lf 9224119711366920847372) (lf 319503)) (node (lf 105015105904807) (lf 9371657643955939688476) (lf 9076563786369625047076) (lf 105015105904807)) (node (lf 100344827939109294114947084) (lf 9371873831031705026614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 1157559255659610148) (lf 8389533805) (lf 8389533805))) (node (node (lf 29139004497941) (lf 3449251) (lf 7748380186566983991310) (lf 29139004497941)) (node (lf 134702859460757) (lf 9150566931048665137180) (lf 7453286339975785627690) (lf 134702859460757)) (node (lf 1728595) (lf 9371927887421373104206) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 141300800766020) (lf 2007157) (lf 2007157))) (node (node (lf 119859250954395) (lf 9371720687753653223440) (lf 8781451901190661357588) (lf 119859250954395)) (node (lf 105015911276715) (lf 9371909846634584522782) (lf 1107996566926999620) (lf 105015911276715)) (node (lf 8120901705) (lf 88520081833996) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140467) (lf 738667307118723080) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 126455515512999) (lf 7822176175558769311768) (lf 108861718052886) (lf 126455515512999)) (node (lf 1056825) (lf 7896026214343152943150) (lf 1056825) (lf 1056825)) (node (lf 14832803997) (lf 1098966829697499156) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 1125990074983677960) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1207006483456327693) (lf 3244363) (lf 7453376395475658784780) (lf 1207006483456327693)) (node (lf 3288719401) (lf 6862972507520915324956) (lf 1071946878650187812) (lf 3288719401)) (node (lf 52232104534087) (lf 9371846811632964010042) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135039063399170220) (lf 1062940782329954342) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295670933) (lf 3539325) (lf 108861181181966) (lf 14295670933)) (node (lf 135802102669479) (lf 8043555122140730982430) (lf 9224263843047671382058) (lf 135802102669479)) (node (lf 64327135158293) (lf 9372026971011221946454) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004367540) (lf 17248600134) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8117288054694580748428) (lf 7896107262643771342864) (lf 115458653700116) (lf 8117288054694580748428)) (node (lf 1548349) (lf 9297978760649094119464) (lf 1126034055449444420) (lf 1548349)) (node (lf 67626206978075) (lf 725164211931660302) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084845) (lf 891790796242665480) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 163831125213227) (lf 7600878297068635340824) (lf 738675005847797786) (lf 163831125213227)) (node (lf 2105521) (lf 8043699246124900122670) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 1157540563022135318) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 111055641018376) (lf 3293461) (lf 3293461)))) (node (node (node (lf 25840603766799) (lf 3490133) (lf 6051207674188580175886) (lf 25840603766799)) (node (lf 16174686377) (lf 8043600157037493141532) (lf 115459727441956) (lf 16174686377)) (node (lf 131406606491851) (lf 9298239979323086733370) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773452463) (lf 1157540564364312618) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100066162573463) (lf 7600743184681767469072) (lf 6567716511551922028564) (lf 100066162573463)) (node (lf 8120639543) (lf 7896026205547059920926) (lf 11945934898) (lf 8120639543)) (node (lf 47834326425623) (lf 88520752545800) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775440087) (lf 1098989370558283850) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 105014032031887) (lf 9372062961325334003728) (lf 90170020102166) (lf 105014032031887)) (node (lf 16980091061) (lf 9298113868637915480104) (lf 9003083075740035301450) (lf 16980091061)) (node (lf 138003542139035) (lf 945844441963970574) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513899808129212) (lf 1107966880112607240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90673421238059478307651596) (lf 7822347312344609701912) (lf 8707664928194223816730) (lf 90673421238059478307651596)) (node (lf 1035945575865450695) (lf 9371927869829187059758) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 1157522971104264218) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 1107996566926999560) (lf 3490077) (lf 3490077)))) (node (node (node (lf 26939175854089) (lf 3285391) (lf 84671925010446) (lf 26939175854089)) (node (lf 1482805) (lf 8855337961075482624028) (lf 1098969576328691750) (lf 1482805)) (node (lf 5436465169) (lf 9372081006510169096264) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731837136) (lf 945853789087875122) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1269787) (lf 7379409277394614468624) (lf 7305658332095684329492) (lf 1269787)) (node (lf 1531963) (lf 8855337962174994251806) (lf 9224281861844227407922) (lf 1531963)) (node (lf 122609976533143) (lf 134151224066056) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070710259286072) (lf 16778535034) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1351717) (lf 6198817661073102192664) (lf 93468555034646) (lf 1351717)) (node (lf 12819325111) (lf 8043618180232095678508) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 738678859507204116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099197104318) (lf 738675003700232200) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8707709976289488486564) (lf 9372062965723380514840) (lf 6567788577942053109796) (lf 8707709976289488486564)) (node (lf 14497218761) (lf 9372026952319524274228) (lf 14497218761) (lf 14497218761)) (node (lf 1990887) (lf 747687708901818404) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 7453124193896525578252) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 581671) (lf 3408193) (lf 801717704049704972) (lf 581671)) (node (lf 131403384971407) (lf 7822176177757792567324) (lf 7453286336677250744356) (lf 131403384971407)) (node (lf 121509793849485) (lf 9298113876334496874550) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 1157518573862993958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243039678521868309) (lf 3187075) (lf 93468018163726) (lf 1243039678521868309)) (node (lf 9002857885867424759956) (lf 9372026939125384740892) (lf 9076599818465178959914) (lf 9002857885867424759956)) (node (lf 120410953392339) (lf 9372062995410194464846) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131061) (lf 141303082745924) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025429) (lf 7822203192758487072784) (lf 909808493555908628) (lf 33537051025429)) (node (lf 138001528610987) (lf 9371927861033094037534) (lf 1071972167417741380) (lf 138001528610987)) (node (lf 14564384969) (lf 10805673996) (lf 14564384969) (lf 14564384969)) (node (lf 139105067032763) (lf 9395339272) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 22542605918217) (lf 9371702677753190219800) (lf 9076707893861119770646) (lf 22542605918217)) (node (lf 1564857) (lf 7379535394676855488558) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 738678859641421846) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 11140382728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11611021453) (lf 3391821) (lf 9076707888363561631756) (lf 11611021453)) (node (lf 7583703085) (lf 7822203199355556839452) (lf 7748524313849688014884) (lf 7583703085)) (node (lf 61028197523471) (lf 8043708259921224646714) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1157560355305472038) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 3441023) (lf 115458251046926) (lf 30238650343447)) (node (lf 135801968418983) (lf 8043564129339985739806) (lf 9224281857446180896810) (lf 135801968418983)) (node (lf 134704738771155) (lf 9372081016405773746266) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 1098987171535028294) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302559) (lf 7600977371862391160848) (lf 137448886583316) (lf 1302559)) (node (lf 8389107771) (lf 8043618178033072422952) (lf 129755660517446) (lf 8389107771)) (node (lf 67626072694859) (lf 747686058359308302) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 1062927584632881160) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 102266259734699) (lf 9371765728147973521432) (lf 9076536759274302636058) (lf 102266259734699)) (node (lf 5167980613) (lf 9298086850338686091310) (lf 5167980613) (lf 5167980613)) (node (lf 17114587351) (lf 1157555956185153558) (lf 17114587351) (lf 17114587351)) (node (lf 3473689) (lf 130849266237448) (lf 3473689) (lf 3473689)))) (node (node (node (lf 96217938927759) (lf 3359067) (lf 675618013994729486) (lf 96217938927759)) (node (lf 1378133375436881971) (lf 7527109337371195686940) (lf 130852890460196) (lf 1378133375436881971)) (node (lf 122609439662223) (lf 8855365006862502707272) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788341934) (lf 1071950180607967274) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117659959279767) (lf 9371630615761105649680) (lf 8781325800401094754324) (lf 117659959279767)) (node (lf 8120639529) (lf 7527109338470707314718) (lf 1107983372787417138) (lf 8120639529)) (node (lf 119311441748167) (lf 91270269943816) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 1157562556744679498) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140627843104918) (lf 6420169582758764707864) (lf 9076536757075279380502) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 9371909852132142661672) (lf 137453047332946) (lf 9298010295745849426076)) (node (lf 138003676356811) (lf 1062938032275816462) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243728959) (lf 747680004065902600) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 103915460059301) (lf 9371873814539030609944) (lf 10335322138) (lf 103915460059301)) (node (lf 126458200178887) (lf 9372062977818008420398) (lf 126458200178887) (lf 126458200178887)) (node (lf 2105567) (lf 909815645750247450) (lf 2105567) (lf 2105567)) (node (lf 3490079) (lf 1108000964973576200) (lf 3490079) (lf 3490079)))) (node (node (node (lf 44533509398537) (lf 3408241) (lf 6567779558648170446862) (lf 44533509398537)) (node (lf 64324987412501) (lf 8043699236229295472668) (lf 7748542329347709157414) (lf 64324987412501)) (node (lf 7583965201) (lf 9371927886321861476428) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011597390000) (lf 1062947379399721010) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 50031738740763) (lf 8043492064049366286352) (lf 8781397857995132813332) (lf 50031738740763)) (node (lf 32439015923739) (lf 7822347315643144585246) (lf 137450899849266) (lf 32439015923739)) (node (lf 9076798002144061571222) (lf 725157614727577612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284664) (lf 1126029660020228204) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11611218085) (lf 7526983234382605828120) (lf 97866601611286) (lf 11611218085)) (node (lf 12819292335) (lf 8043699245025388494892) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 765700457271476244) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 747687700647411720) (lf 1056893) (lf 1056893))) (node (node (lf 25841409253391) (lf 6641539521041959993372) (lf 7748380198661611896868) (lf 25841409253391)) (node (lf 181425459019851) (lf 8043618185729653817398) (lf 181425459019851) (lf 181425459019851)) (node (lf 892965) (lf 1157522971775352868) (lf 892965) (lf 892965)) (node (lf 3162419) (lf 6272568601973985820684) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1351829) (lf 3326259) (lf 8781388846397831544844) (lf 1351829)) (node (lf 91277957943849737030778894) (lf 7600770212876601507868) (lf 6567806592340562624548) (lf 91277957943849737030778894)) (node (lf 14631420107) (lf 8043699250522946633782) (lf 14631420107) (lf 14631420107)) (node (lf 16040911047) (lf 1157536165915082788) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 3539313) (lf 90169483231246) (lf 114908697059469)) (node (lf 103915996995749) (lf 8043735265026314502172) (lf 9002956955159259398182) (lf 103915996995749)) (node (lf 14027432137) (lf 8855392031758801862734) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 1157559256599134258) (lf 16846348531) (lf 16846348531))) (node (node (lf 102815008792731) (lf 7379454313390888255504) (lf 7748398204264028389396) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 7896161313535881281566) (lf 1071965570347876420) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 725164211797442572) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 1157562559160598638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30239724216359) (lf 8855148807692109463576) (lf 10066886678) (lf 30239724216359)) (node (lf 17114325151) (lf 9298276000423524368428) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 909815645347594260) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 909817289648668680) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 891789696731480076) (lf 40134926016521)) (node (lf 8781505959783715651750) (lf 6862963500321660567580) (lf 9076599815166644076580) (lf 8781505959783715651750)) (node (lf 990906280989769868) (lf 9298239977124063477814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104396091565) (lf 1157533967026012198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525703317) (lf 3342715) (lf 945833992576860174) (lf 117108525703317)) (node (lf 65424633258007) (lf 7379454321087469649950) (lf 1071950177185071146) (lf 65424633258007)) (node (lf 133055538430163) (lf 9298239993616737894484) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664576181) (lf 137449758998596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736280084) (lf 7896026197850478526480) (lf 7748524305053594992660) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 7379481348182792060968) (lf 16509747268) (lf 138001260044443)) (node (lf 14564368537) (lf 1157555955514064908) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663513306) (lf 666610811518697480) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 828759099802173604) (lf 7379481339386699038744) (lf 130851950936086) (lf 828759099802173604)) (node (lf 1548465) (lf 9297996778346138517550) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 1157522970835828758) (lf 6376054863) (lf 6376054863)) (node (lf 3375377) (lf 97861098684424) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13758603405) (lf 3227987) (lf 9076870017950147264524) (lf 13758603405)) (node (lf 11879702697) (lf 6862999529118679597084) (lf 9224263839749136498724) (lf 11879702697)) (node (lf 114912858300559) (lf 8043744288718243676218) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735783) (lf 93469293445162) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691241495) (lf 5829855753602429288464) (lf 134149948997646) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 7379508364282998194206) (lf 135251339690026) (lf 7010591510958326464662)) (node (lf 990910679573217428) (lf 88520216551438) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1684415537855774774) (lf 1157562556476244038) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 52228882915343) (lf 8855391997673941401616) (lf 6125057705276382412822) (lf 52228882915343)) (node (lf 8389107741) (lf 9298059825442386935848) (lf 9076870049835984470086) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 1157522970298957838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 801722100888010760) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 26941055131685) (lf 7822320290746845429784) (lf 91269800181786) (lf 26941055131685)) (node (lf 5302198343) (lf 9150539919346505515054) (lf 5302198343) (lf 5302198343)) (node (lf 778329) (lf 1157562553255018518) (lf 778329) (lf 778329)) (node (lf 3277083) (lf 13288128520) (lf 3277083) (lf 3277083)))) (node (node (node (lf 113260302041231) (lf 3440993) (lf 8707538820807587446798) (lf 113260302041231)) (node (lf 133602945179827) (lf 8855274910680699322396) (lf 7748398214159633039398) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 9371900862525073948744) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 1157560355573907498) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84628054252200188107194376) (lf 7379400270195359711248) (lf 7305604288900155785236) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 8855274911780210950174) (lf 8781541989675883348018) (lf 16711622839)) (node (lf 135804250415255) (lf 108862456250376) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372063017957968363734) (lf 1157560358258262098) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270365) (lf 7600761203478323494936) (lf 7748380190965030502422) (lf 270365)) (node (lf 8523341883) (lf 9372080988917983051816) (lf 134156391448686) (lf 8523341883)) (node (lf 138003407855771) (lf 1157559254183215118) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889951) (lf 909809593067159560) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 130303739125901) (lf 8043744270026546003992) (lf 9224263834251578359834) (lf 130303739125901)) (node (lf 12101460473106039095304) (lf 9371765743541136310324) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810593) (lf 1157554856941944858) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 16778215432) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 319497) (lf 3408183) (lf 8707610877302113878028) (lf 319497)) (node (lf 97318524477583) (lf 8855148809891132719132) (lf 93469494558756) (lf 97318524477583)) (node (lf 59928551710733) (lf 8855364996966898057270) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 1157554857613033508) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845490254913678) (lf 3375481) (lf 9224110705267177717774) (lf 936845490254913678)) (node (lf 134702322573461) (lf 9298122869240100470812) (lf 137450094542886) (lf 134702322573461)) (node (lf 14027399313) (lf 9298122896727891165262) (lf 14027399313) (lf 14027399313)) (node (lf 16846315699) (lf 108862456250436) (lf 16846315699) (lf 16846315699))) (node (node (lf 102265185861787) (lf 9297915697060171284496) (lf 7305712375291212873748) (lf 102265185861787)) (node (lf 103916399583387) (lf 8043744273325080887326) (lf 945866977925742660) (lf 103916399583387)) (node (lf 5973385289) (lf 765700456734605324) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936701104186) (lf 639588113840177160) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 127005875364007) (lf 6715371531134182948888) (lf 1107967979624628246) (lf 127005875364007)) (node (lf 1056831) (lf 9371756733043346669614) (lf 1056831) (lf 1056831)) (node (lf 14832853149) (lf 1062938032678469652) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 1071946878649925640) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143965709) (lf 3490121) (lf 1071933684510654476) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 9297933718055750565916) (lf 945846087204765732) (lf 8781505959233624260750)) (node (lf 1062970472298815628) (lf 9372080996614564446262) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 138554573168812) (lf 1157540564095877158) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 12147990677) (lf 3441021) (lf 1098956382189158414) (lf 12147990677)) (node (lf 101717107957911) (lf 9297915704756752678942) (lf 108863060230186) (lf 101717107957911)) (node (lf 51132995624981) (lf 9298140915524447191126) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664330421) (lf 945864784204152902) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 103914386186389) (lf 9371783738148436525072) (lf 8781559987581718446100) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 7379508369780556333096) (lf 1108015258624950340) (lf 9224227824150619963546)) (node (lf 9150562459341049888920) (lf 1157562552583929868) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1135045111048782010) (lf 747675606019325960) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1400875) (lf 8855220865286147522584) (lf 9224480004834669281302) (lf 1400875)) (node (lf 1515681) (lf 8855337970971087274030) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 1157533965952270358) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 1107983372787269640) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1171471) (lf 3375445) (lf 7453151216593801478158) (lf 1171471)) (node (lf 11879686289) (lf 7527091322972686172188) (lf 9002920925262728740900) (lf 11879686289)) (node (lf 122609439695047) (lf 9150566947541339553850) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 909820594022334506) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171548823) (lf 6715299469142098378768) (lf 6051207677487115059220) (lf 118208171548823)) (node (lf 3825655861) (lf 7379517371482252951582) (lf 891810587452407858) (lf 3825655861)) (node (lf 1098999269854716052) (lf 141296639508488) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140204444672231) (lf 1157554860163170378) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 86441664369572614550765582) (lf 9298239956233342550032) (lf 7305649325995941199894) (lf 86441664369572614550765582)) (node (lf 16980091067) (lf 9298086847040151207976) (lf 134153975529546) (lf 16980091067)) (node (lf 121510733439131) (lf 1157533965415399438) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104127525053) (lf 9932275720) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 59926403964965) (lf 9298059816646293913624) (lf 8707628899397204787226) (lf 59926403964965)) (node (lf 127007486189767) (lf 9150548926545760272430) (lf 127007486189767) (lf 127007486189767)) (node (lf 729169) (lf 765700457674129434) (lf 729169) (lf 729169)) (node (lf 3391773) (lf 13556596744) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1187857) (lf 3539297) (lf 693632412504244238) (lf 1187857)) (node (lf 133053122248883) (lf 7600959364060951412764) (lf 945847186716393510) (lf 133053122248883)) (node (lf 5436465229) (lf 9298239987019668127816) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107185) (lf 891810593559330866) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576596) (lf 9371648630159615164432) (lf 90169885884436) (lf 7969822190145161576596)) (node (lf 12416524441) (lf 7600959365160463040542) (lf 111062620389426) (lf 12416524441)) (node (lf 118211661586583) (lf 1318920) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957162926262) (lf 16375881844) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319069) (lf 8855139800492854706200) (lf 765694404588814358) (lf 1319069)) (node (lf 4228243487) (lf 7822230229749414133804) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 1157562552718147598) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106334) (lf 1098960780235292680) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 130303739076749) (lf 9371927857734559154200) (lf 137449289236506) (lf 130303739076749)) (node (lf 13960290502) (lf 7822338320538517733428) (lf 13960290502) (lf 13960290502)) (node (lf 2105553) (lf 1157559254988521498) (lf 2105553) (lf 2105553)) (node (lf 3326251) (lf 6051171644292049518604) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 581647) (lf 3359035) (lf 7305676342096147333132) (lf 581647)) (node (lf 96218744414351) (lf 6346436651858344083484) (lf 9224137738959569895460) (lf 96218744414351)) (node (lf 130306155323595) (lf 7896161326730020814902) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194637) (lf 1125990077601628196) (lf 7584194637) (lf 7584194637))) (node (node (lf 46731190542357) (lf 3473785) (lf 91268994875406) (lf 46731190542357)) (node (lf 134702322458773) (lf 9298140883638609985564) (lf 97867943788586) (lf 134702322458773)) (node (lf 185823237144659) (lf 9298239990318203011150) (lf 185823237144659) (lf 185823237144659)) (node (lf 8389599349) (lf 1318980) (lf 8389599349) (lf 8389599349))) (node (node (lf 119859250970779) (lf 7379481334988652527632) (lf 9076599806370551054356) (lf 119859250970779)) (node (lf 105015911276699) (lf 8855419026968287068190) (lf 1126010965704917060) (lf 105015911276699)) (node (lf 5973286937) (lf 891801246301208588) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140411) (lf 765688905285599240) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 126456052383911) (lf 7895963151853741735960) (lf 8781541974282720559126) (lf 126456052383911)) (node (lf 1056817) (lf 9150404811357684154414) (lf 1056817) (lf 1056817)) (node (lf 16980353229) (lf 1157559254585868308) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 765703198936973320) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1207006484530069517) (lf 3260747) (lf 108861046964236) (lf 1207006484530069517)) (node (lf 3288719377) (lf 7379481341585722294300) (lf 1098968476817063972) (lf 3288719377)) (node (lf 61028197556295) (lf 8043699252721969889338) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1071947981584711718) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519273109) (lf 3359103) (lf 8707754993589701623822) (lf 954862087519273109)) (node (lf 105015642841255) (lf 7379481342685233922078) (lf 111062083518506) (lf 105015642841255)) (node (lf 64327135043605) (lf 9372081014206750490710) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 1062958374515998790) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8117414157133615939732) (lf 8043681215233716191248) (lf 8781596016378737475604) (lf 8117414157133615939732)) (node (lf 4094124085) (lf 9371765736944066543656) (lf 1126035154961088580) (lf 4094124085)) (node (lf 52232909905947) (lf 1157509776159227918) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084797) (lf 909805195020582920) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 163831125229611) (lf 7822239225953552613400) (lf 7453223280784909303834) (lf 163831125229611)) (node (lf 2105505) (lf 7822347324439237607470) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 10805755926) (lf 17114587355) (lf 17114587355)) (node (lf 3375385) (lf 115454224400392) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43432789811215) (lf 3539285) (lf 6124994650483552600078) (lf 43432789811215)) (node (lf 16174686353) (lf 9297978754052024352796) (lf 9002956954059747770404) (lf 16174686353)) (node (lf 122609439694991) (lf 9372026955618059157562) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407143362735) (lf 11409825834) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 117658348617879) (lf 7822104113566684741648) (lf 7305586274501646270484) (lf 117658348617879)) (node (lf 3825639449) (lf 8043600158137004769310) (lf 1062947375842623538) (lf 3825639449)) (node (lf 65426781003799) (lf 88521021014024) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440055) (lf 1157559258209747018) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 122606218076303) (lf 9372080975723843518480) (lf 8707601875600417259542) (lf 122606218076303)) (node (lf 12684992669) (lf 9371900844932887904296) (lf 9076897073632771997770) (lf 12684992669)) (node (lf 122610245066955) (lf 1157540562485264398) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872510601273245884) (lf 1125981278890524680) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 90673421238059478307602444) (lf 7896134288639582126104) (lf 891797393312874522) (lf 90673421238059478307602444)) (node (lf 117661570236615) (lf 9298239972726016966702) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 88521021358106) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 1126010965704917000) (lf 3359007) (lf 3359007)))) (node (node (node (lf 44531361898505) (lf 3309935) (lf 8781343811501069385742) (lf 44531361898505)) (node (lf 31339638579237) (lf 9298059818845317169180) (lf 7748524314949199642662) (lf 31339638579237)) (node (lf 5436448785) (lf 8043708269816829296716) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011731837104) (lf 1157540564901183538) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 32437673631771) (lf 7526983229984559317008) (lf 7748380189865518874644) (lf 32437673631771)) (node (lf 33539064487963) (lf 9298059819944828796958) (lf 129754318340146) (lf 33539064487963)) (node (lf 135804116066455) (lf 141303619682312) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125068344) (lf 17249026170) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 3557138469) (lf 6420178589958019465240) (lf 9002776802378071228438) (lf 3557138469)) (node (lf 12819325103) (lf 9297996777246626889772) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 1157515274120101908) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 84666958954504) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8707709976289488486540) (lf 9372080980121890029592) (lf 747687702660694052) (lf 8707709976289488486540)) (node (lf 1663051) (lf 9372062981116543303732) (lf 1663051) (lf 1663051)) (node (lf 1982694) (lf 1157516374705487908) (lf 1982694) (lf 1982694)) (node (lf 3457327) (lf 78074720927756) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1677860873) (lf 3440961) (lf 7305712370893166362636) (lf 1677860873)) (node (lf 105015105872015) (lf 7895963154052764991516) (lf 7748434241857140441124) (lf 105015105872015)) (node (lf 130305886871693) (lf 9371900852629469298742) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 801732003941990438) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039680132481045) (lf 3219847) (lf 97866064740366) (lf 1243039680132481045)) (node (lf 9002857885867424645268) (lf 9372062967922403770396) (lf 9224173771055123808298) (lf 9002857885867424645268)) (node (lf 133605361377491) (lf 9372081009808703979598) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305913909) (lf 141303216980036) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 8043564121643404345360) (lf 945837291111743508) (lf 51129237069845)) (node (lf 138001528610971) (lf 9298239963929923944478) (lf 1126015363751493700) (lf 138001528610971)) (node (lf 16711885015) (lf 17248124940) (lf 16711885015) (lf 16711885015)) (node (lf 140204578857179) (lf 1062926485121237000) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10920724719606218145800) (lf 6862963498122637312024) (lf 115458787917846) (lf 10920724719606218145800)) (node (lf 1564849) (lf 7600896323561772761134) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 747686058896179222) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 801734195516096520) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13758505101) (lf 3359055) (lf 129751768203276) (lf 13758505101)) (node (lf 3288670225) (lf 7895990175650529263644) (lf 108862657576996) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 8855364999165921312826) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 1125991177113255974) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47830836387863) (lf 3473791) (lf 8707809036785230168078) (lf 47830836387863)) (node (lf 135801968418967) (lf 8855220868584682405918) (lf 115460130095146) (lf 135801968418967)) (node (lf 134705007206611) (lf 9298276037806919712880) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511223) (lf 1157559257941311558) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17044242358287) (lf 9371864802941729341456) (lf 6051225692985136201750) (lf 17044242358287)) (node (lf 4094074909) (lf 7600959370658021179432) (lf 130855172161606) (lf 4094074909)) (node (lf 50033349713947) (lf 1157516373229092878) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 1098956382188716040) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11678351531) (lf 7379535382582227583000) (lf 9224110711864247484442) (lf 11678351531)) (node (lf 5704884293) (lf 9371873826633658515502) (lf 5704884293) (lf 5704884293)) (node (lf 14967038111) (lf 1157559254720086038) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 134148203773960) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113810124972175) (lf 3490139) (lf 7305586271203111387150) (lf 113810124972175)) (node (lf 168228903354419) (lf 7600896313666168111132) (lf 134151425392676) (lf 168228903354419)) (node (lf 131405532684431) (lf 9371873840927309676616) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317645164718) (lf 1157555957527330858) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13745439023113) (lf 5829873768000938803216) (lf 9076473705580984451092) (lf 13745439023113)) (node (lf 8120639513) (lf 7600896314765679738910) (lf 1125997771565334578) (lf 8120639513)) (node (lf 135804250415315) (lf 141298384551944) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310323415) (lf 14094180434) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8191210140627843104910) (lf 6715317487938654404632) (lf 9224110709665224228886) (lf 8191210140627843104910)) (node (lf 1564735) (lf 9371927866530652176424) (lf 130857722298476) (lf 1564735)) (node (lf 122610245001371) (lf 1157554856136638478) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634616894) (lf 765694402843820040) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119232770189) (lf 7896161310237346398232) (lf 1062934181703090202) (lf 95119232770189)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 1157536165243994138) (lf 1826977) (lf 1826977)) (node (lf 3522847) (lf 15838576648) (lf 3522847) (lf 3522847)))) (node (node (node (lf 82209907429036952849072140) (lf 3441009) (lf 738668408778031118) (lf 82209907429036952849072140)) (node (lf 93091568025198314593337364) (lf 7896134290838605381660) (lf 111061815083046) (lf 93091568025198314593337364)) (node (lf 14027448525) (lf 9372026965513663807564) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 1157554858552557618) (lf 16577896691) (lf 16577896691))) (node (node (lf 1270046982769180699) (lf 9297870661063897497616) (lf 9002758786880050085908) (lf 1270046982769180699)) (node (lf 67623924949035) (lf 7896134291938117009438) (lf 9224434984231558283314) (lf 67623924949035)) (node (lf 9076770979996205891734) (lf 725160913262510092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854497302812229816) (lf 1157562559026380908) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12148088997) (lf 7600770210677578252312) (lf 9224173760060007530518) (lf 12148088997)) (node (lf 12819292319) (lf 7896161321232462676012) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1157518572655034388) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 765702099425329160) (lf 1056889) (lf 1056889))) (node (node (lf 61026049810471) (lf 6715326497336932417564) (lf 91270471270436) (lf 61026049810471)) (node (lf 120410416455883) (lf 9297996782744185028662) (lf 120410416455883) (lf 120410416455883)) (node (lf 958533) (lf 90170758561828) (lf 958533) (lf 958533)) (node (lf 3195187) (lf 6567716507153875517452) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 11007066252) (lf 3391797) (lf 9076536751577721241612) (lf 11007066252)) (node (lf 97318524510375) (lf 7822131141761518780444) (lf 765702101170208804) (lf 97318524510375)) (node (lf 1679437) (lf 9371864823832450269238) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 11007172644) (lf 16040911015) (lf 16040911015))) (node (node (lf 792721505079378060) (lf 3211639) (lf 8781388847497343172622) (lf 792721505079378060)) (node (lf 134702859460787) (lf 8855392004271011168284) (lf 9224317884044176670758) (lf 134702859460787)) (node (lf 16174948557) (lf 8043744299713359953998) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 1157560356110778418) (lf 16577880275) (lf 16577880275))) (node (node (lf 120407194837147) (lf 7600815242275805528080) (lf 93468420816916) (lf 120407194837147)) (node (lf 103916399648939) (lf 8043735266125826129950) (lf 1098987168514752580) (lf 103916399648939)) (node (lf 5973401673) (lf 1157509776025010188) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979451) (lf 1157560360539963508) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100617059377319) (lf 9297870665461944008728) (lf 1062931982679834646) (lf 100617059377319)) (node (lf 516157) (lf 9372080991117006307372) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 1157540562887917588) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 945846087204503560) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 909804095509397516) (lf 40134926082057)) (node (lf 8781442908838841073806) (lf 7527046286976412385308) (lf 9224173767756588924964) (lf 8781442908838841073806)) (node (lf 1062963875027697804) (lf 9372026953419035902006) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057627309) (lf 909818394999078950) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957909) (lf 3375485) (lf 9530015758) (lf 12147957909)) (node (lf 65424633159703) (lf 7822176178857304195102) (lf 1107978974740906026) (lf 65424633159703)) (node (lf 133055538446547) (lf 9372026969911710318676) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104933028053) (lf 141304022384708) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 9297978747454954586128) (lf 108861583835156) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 7822203205952626606120) (lf 16778215492) (lf 7010609527555859234970)) (node (lf 16711885001) (lf 1098966829160628236) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513274) (lf 675618010907656200) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 828759099802173604) (lf 7600842268271616311320) (lf 134150485868566) (lf 828759099802173604)) (node (lf 1548449) (lf 9371783754641110941742) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 88520752922646) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 909824986230177800) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13758734477) (lf 3277139) (lf 6051198666989325418510) (lf 13758734477)) (node (lf 11879702673) (lf 7822230220953321111580) (lf 7748542328248197529636) (lf 11879702673)) (node (lf 131405666967751) (lf 9298122885732774887482) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192058063) (lf 141298653233194) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5838725143) (lf 6198790635077291409424) (lf 135249460641806) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 7822230222052832739358) (lf 137450362978346) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 88520619204628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672243) (lf 1157540566511796298) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52231030431771) (lf 9298113855443775946768) (lf 6272631657866327261206) (lf 52231030431771)) (node (lf 12685107381) (lf 9371846801737359360040) (lf 9224444002425929318470) (lf 12685107381)) (node (lf 104576584816600607743361050) (lf 88520216051726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105067180253) (lf 81368424022024) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 26941055131661) (lf 7896107267041817853976) (lf 9224119719063502241818) (lf 26941055131661)) (node (lf 5839118407) (lf 9298113871936450363438) (lf 5839118407) (lf 5839118407)) (node (lf 778321) (lf 738678859909857306) (lf 778321) (lf 778321)) (node (lf 3293467) (lf 1098987168514752520) (lf 3293467) (lf 3293467)))) (node (node (node (lf 113261375783055) (lf 3473761) (lf 8781325797102559870990) (lf 113261375783055)) (node (lf 133603213615283) (lf 9150422815860589019164) (lf 93469628776486) (lf 133603213615283)) (node (lf 8781650092566125265038) (lf 8855401035659521736776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 1125993376136511530) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 119307280507029) (lf 7600761199080276983824) (lf 6125057704176870785044) (lf 119307280507029)) (node (lf 12416622761) (lf 9150422816960100646942) (lf 9002902918560800620594) (lf 12416622761)) (node (lf 122609976631495) (lf 111061479538696) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957968363702) (lf 1157562557281550418) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270361) (lf 7822122132363240767512) (lf 91269531746326) (lf 270361)) (node (lf 4228309039) (lf 7527055302971760164908) (lf 137455329034356) (lf 4228309039)) (node (lf 138003407790235) (lf 1107974028549603342) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889919) (lf 945838390622994440) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 130304007577765) (lf 8855401009271242670104) (lf 111061009776666) (lf 130304007577765)) (node (lf 12101460473106039078920) (lf 7822257255745224917044) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777873) (lf 1071945232335880218) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 1108016358136594440) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 581641) (lf 3424567) (lf 8781397853597086302220) (lf 581641)) (node (lf 131403519221927) (lf 9150296715071022415900) (lf 8781415881189735350308) (lf 131403519221927)) (node (lf 44535388872717) (lf 9150512902146787754038) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720617126) (lf 1157555957124677668) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 936845490254913676) (lf 3408249) (lf 7305658328797149446158) (lf 936845490254913676)) (node (lf 134702591025317) (lf 9371909845535072895004) (lf 801734196724121642) (lf 134702591025317)) (node (lf 16174948497) (lf 9371909873022863589454) (lf 16174948497) (lf 16174948497)) (node (lf 16309182643) (lf 108860308766788) (lf 16309182643) (lf 16309182643))) (node (node (lf 119857371906203) (lf 6420241635954756255760) (lf 7453286327881157722132) (lf 119857371906203)) (node (lf 138001394393259) (lf 8855401012569777553438) (lf 13556596804) (lf 138001394393259)) (node (lf 8120901717) (lf 801729253753634828) (lf 8120901717) (lf 8120901717)) (node (lf 1702428837122097210) (lf 666609712007053320) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 100067236446375) (lf 6862945483724127797272) (lf 1125982378402545686) (lf 100067236446375)) (node (lf 1056829) (lf 7600878309163263246382) (lf 1056829) (lf 1056829)) (node (lf 14832804045) (lf 1157554856539291668) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1098968476816801800) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217707533) (lf 3162443) (lf 1107962482066489356) (lf 42334217707533)) (node (lf 1450033) (lf 9371720694350722990108) (lf 11006410788) (lf 1450033)) (node (lf 1695823) (lf 8043681238323460374586) (lf 1695823) (lf 1695823)) (node (lf 131957301805228) (lf 11140382753) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 14295474325) (lf 3473789) (lf 1107963581578117134) (lf 14295474325)) (node (lf 135802102669491) (lf 6862963501421172195358) (lf 8781541985277836836906) (lf 135802102669491)) (node (lf 64327135158341) (lf 9371927891819419615318) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 1157540566243360838) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121506572230797) (lf 7600959357463881646096) (lf 9076707892761608142868) (lf 121506572230797)) (node (lf 9224218816401005428890) (lf 7822239234749645635624) (lf 1126029657402867780) (lf 9224218816401005428890)) (node (lf 1794139) (lf 725160913396727822) (lf 1794139) (lf 1794139)) (node (lf 1144052310303523002) (lf 801718802353078280) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 32438747504683) (lf 7379508360984463310872) (lf 6125057707475405668378) (lf 32438747504683)) (node (lf 2105529) (lf 9371846805035894243374) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 909815645481811990) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 1125997771565187080) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2080514063) (lf 3391829) (lf 81373390077966) (lf 2080514063)) (node (lf 16174686381) (lf 7822239228152575868956) (lf 9076707901557701165092) (lf 16174686381)) (node (lf 131405532717255) (lf 9298140900131284402234) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 1157536166317735978) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118209782161559) (lf 7379382255796850196496) (lf 6124994653782087483412) (lf 118209782161559)) (node (lf 3825655849) (lf 7600878300367170224158) (lf 909824986230325298) (lf 3825655849)) (node (lf 1761367) (lf 88520215609352) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 1071967772794011722) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421577519247) (lf 9372026932528314974224) (lf 7453223278585886048278) (lf 87421577519247)) (node (lf 12685058221) (lf 9371873823335123632168) (lf 135253487173706) (lf 12685058221)) (node (lf 138003542139083) (lf 909815644944941070) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131196) (lf 1062930883167813640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33538124898317) (lf 8043699234030272217112) (lf 801725400631099418) (lf 33538124898317)) (node (lf 127008023060679) (lf 9298122879135705120814) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056857) (lf 1157518573057687578) (lf 1056857) (lf 1056857)) (node (lf 3440925) (lf 1062960569982205960) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9346855575561) (lf 3211631) (lf 7305604285601620901902) (lf 9346855575561)) (node (lf 133053390684339) (lf 7822320292945868685340) (lf 11140628518) (lf 133053390684339)) (node (lf 5436465225) (lf 9372026963314640552008) (lf 5436465225) (lf 5436465225)) (node (lf 132507191877809) (lf 909824992068845618) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972878685320454294) (lf 6346391609265000529936) (lf 9076536755975767752724) (lf 972878685320454294)) (node (lf 16711622825) (lf 7822320294045380313118) (lf 8781560004074392862770) (lf 16711622825)) (node (lf 135804116164759) (lf 2105352) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 17248977012) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319065) (lf 9297861658262689251352) (lf 7305676347593705472022) (lf 1319065)) (node (lf 8523341871) (lf 9371765739143089799212) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 725164212334313492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106302) (lf 1107967979624251400) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 130304812884109) (lf 9298239960631389061144) (lf 9224434971037418749978) (lf 130304812884109)) (node (lf 14497161414) (lf 9298122882434240004148) (lf 14497161414) (lf 14497161414)) (node (lf 1712289) (lf 1125988427864424474) (lf 1712289) (lf 1712289)) (node (lf 3391789) (lf 6272532573176966791180) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 319511) (lf 3350935) (lf 93467883945996) (lf 319511)) (node (lf 131403384971431) (lf 7379454319987958022172) (lf 801730898189238308) (lf 131403384971431)) (node (lf 114912724082829) (lf 8855392018564662329398) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 1157562554194542628) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801155093) (lf 3506553) (lf 8781397854696597929998) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 9371927859933582409756) (lf 8707664936990316838954) (lf 6936804533563976614036)) (node (lf 185823505580115) (lf 9372026966613175435342) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867093) (lf 2105412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 7527055287578597376016) (lf 9224173758960495902740) (lf 1286173)) (node (lf 138001528610995) (lf 9150566932148176764958) (lf 14093533252) (lf 138001528610995)) (node (lf 8120901657) (lf 891789700690919436) (lf 8120901657) (lf 8120901657)) (node (lf 139105067229403) (lf 76970377445384) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 126456052433063) (lf 8855193843688383250456) (lf 111060741341206) (lf 126456052433063)) (node (lf 96718788214909369626001440) (lf 9297978763947629002798) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1125988427461771284) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 91264028819464) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1207006484530167821) (lf 3293515) (lf 8781541968785162420236) (lf 1207006484530167821)) (node (lf 7583703087) (lf 7527055294175667142684) (lf 1107975676206022692) (lf 7583703087)) (node (lf 43435743043599) (lf 9298077849736501100602) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 1157555957258895398) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 3383707) (lf 111060204470286) (lf 1237015)) (node (lf 105015642841239) (lf 7600842271570151194654) (lf 8781559999676346351658) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 9372026973210245202010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982617780) (lf 1071965573770756166) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8117414157133615939724) (lf 8855337954478412857360) (lf 129752305074196) (lf 8117414157133615939724)) (node (lf 4094124077) (lf 7379535391378320605224) (lf 111063962566726) (lf 4094124077)) (node (lf 52232909840411) (lf 738678859104550926) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727731888189) (lf 945833992576417800) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 102816082665643) (lf 7896026202248525037592) (lf 7748371185964799000602) (lf 102816082665643)) (node (lf 9445588753034933305504) (lf 8043708253324154880046) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 17248206870) (lf 14967070879) (lf 14967070879)) (node (lf 3408153) (lf 557064) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43433863553039) (lf 3359063) (lf 6272568603073497448462) (lf 43433863553039)) (node (lf 8855234388183685070992) (lf 9371765730346996776988) (lf 9224317882944665042980) (lf 8855234388183685070992)) (node (lf 131405532717199) (lf 9372080998813587701818) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 17248370730) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 963870386419859607) (lf 7895891089861657165840) (lf 7453160227091591118868) (lf 963870386419859607)) (node (lf 8120639541) (lf 9297978755151535980574) (lf 1071954575231582258) (lf 8120639541)) (node (lf 65426780905495) (lf 141297579147272) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 1107996569813041226) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 105014031999119) (lf 5829873772398985314328) (lf 8781388851895389683734) (lf 105014031999119)) (node (lf 16980091053) (lf 8855401018067335692328) (lf 129756465823826) (lf 16980091053)) (node (lf 138003676356819) (lf 10805690382) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 693636807732150280) (lf 2089087) (lf 2089087))) (node (node (lf 97318390292645) (lf 8855364980474223640600) (lf 909811792090791962) (lf 97318390292645)) (node (lf 126457663258823) (lf 9372026949020989390894) (lf 126457663258823) (lf 126457663258823)) (node (lf 1827033) (lf 141297579491354) (lf 1827033) (lf 1827033)) (node (lf 3408159) (lf 14093533192) (lf 3408159) (lf 3408159)))) (node (node (node (lf 26939175837705) (lf 3342703) (lf 6125057700878335901710) (lf 26939175837705)) (node (lf 29140480991253) (lf 9371846795140289593372) (lf 108862791794726) (lf 29140480991253)) (node (lf 7583965257) (lf 8855365009061525962828) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107209818288) (lf 11946696754) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50029859676187) (lf 7600770206279531741200) (lf 91269397528596) (lf 50029859676187)) (node (lf 67624059232283) (lf 7600977379558972555294) (lf 134152364916786) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 141303753916424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 1157555961956515948) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315079681447624741) (lf 6862900447727854010392) (lf 801723201607843862) (lf 1315079681447624741)) (node (lf 12819325087) (lf 9371783753541599313964) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 747686058761961492) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 10334978056) (lf 2105473) (lf 2105473))) (node (node (lf 8707709976289488437388) (lf 6346391615862070296604) (lf 7305658340891777351716) (lf 8707709976289488437388)) (node (lf 181424653697099) (lf 9372080995515052818484) (lf 181424653697099) (lf 181424653697099)) (node (lf 958573) (lf 765702107411333156) (lf 958573) (lf 958573)) (node (lf 3506479) (lf 8781289767206029213708) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 2751602697) (lf 3473729) (lf 97865930522636) (lf 2751602697)) (node (lf 131404458746023) (lf 8043537106642709839900) (lf 97867541135396) (lf 131404458746023)) (node (lf 130306155323533) (lf 9371909859828724056118) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1157522971909570598) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243039680132513813) (lf 3244411) (lf 8707664921597154050062) (lf 1243039680132513813)) (node (lf 1499191) (lf 9372080982320913285148) (lf 891806189405896746) (lf 1499191)) (node (lf 1089990970954121427) (lf 8855401042256591503444) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8389566517) (lf 134151224066116) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025421) (lf 8855220860888101011472) (lf 9932668948) (lf 33537051025421)) (node (lf 102816351084699) (lf 9372026940224896368670) (lf 15838576708) (lf 102816351084699)) (node (lf 14564384921) (lf 1062938032141598732) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857147) (lf 1071933684510195720) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 10920724719606218129416) (lf 7527046284777389129752) (lf 8781596017478249103382) (lf 10920724719606218129416)) (node (lf 1564833) (lf 8043618181331607306286) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 1157516373765963798) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 93463052107784) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112710479126669) (lf 3457359) (lf 134149814779916) (lf 112710479126669)) (node (lf 7583703081) (lf 8855220867485170778140) (lf 8781541981979301953572) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 9298086856935755857978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740367253550) (lf 1157562554328760358) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 3691192343) (lf 3506559) (lf 9076743918260092289038) (lf 3691192343)) (node (lf 105015642742935) (lf 9297942726354516951070) (lf 129753781469226) (lf 105015642742935)) (node (lf 134704470319253) (lf 9372063014101892137072) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440148023) (lf 1107994370789785670) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870935) (lf 7822347307946563190800) (lf 6125012669280108625942) (lf 34636696870935)) (node (lf 8389107765) (lf 7822320299542938452008) (lf 134153707094086) (lf 8389107765)) (node (lf 67626072694811) (lf 765700456868823054) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672121417788) (lf 675621309442588680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12483657899) (lf 8043618169236979400728) (lf 7305658335394219212826) (lf 12483657899)) (node (lf 1459212463857270853) (lf 7896161322331974303790) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 1107974029086474262) (lf 17114587343) (lf 17114587343)) (node (lf 3522841) (lf 135247849619464) (lf 3522841) (lf 3522841)))) (node (node (node (lf 113811198713999) (lf 3318163) (lf 7453160223793056235534) (lf 113811198713999)) (node (lf 168229171789875) (lf 7822257242551085383708) (lf 135250937036836) (lf 168229171789875)) (node (lf 8781650092566125297862) (lf 7896161336625625464904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788145326) (lf 1098971778372239402) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 31337759301641) (lf 6198808649475800924176) (lf 6051225691885624573972) (lf 31337759301641)) (node (lf 12416639157) (lf 7822257243650597011486) (lf 7453376416366379712562) (lf 12416639157)) (node (lf 119311441748119) (lf 93469293232136) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323383) (lf 17248698450) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8191210140627843072142) (lf 6862891440528599253016) (lf 747680006079299606) (lf 8191210140627843072142)) (node (lf 4228341815) (lf 9298239969427482083368) (lf 134156257230956) (lf 4228341815)) (node (lf 138003676356763) (lf 1071945231530573838) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186097745982) (lf 801723200399654920) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 130303739125925) (lf 8855392002071987912728) (lf 1071941381092048922) (lf 130303739125925)) (node (lf 44535120453701) (lf 7527091336166825705524) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 1157540563290570778) (lf 1810649) (lf 1810649)) (node (lf 3178789) (lf 15972810760) (lf 3178789) (lf 3178789)))) (node (node (node (lf 82209907429036952849072136) (lf 3457393) (lf 7305649321597894688782) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 8855364982673246896156) (lf 9224281855247157641254) (lf 93091568025198314593222676)) (node (lf 14027448521) (lf 9298276018015710412876) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 1071954578654478386) (lf 16846332147) (lf 16846332147))) (node (node (lf 1270064574955225115) (lf 6346436645261274316816) (lf 9076545763175022510100) (lf 1270064574955225115)) (node (lf 67623924949019) (lf 8043708244528061857822) (lf 909835981346619460) (lf 67623924949019)) (node (lf 9076798002144061472918) (lf 1157506477490077708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315055288) (lf 1157559260625666158) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12148121765) (lf 7822131139562495524888) (lf 891795194289618966) (lf 12148121765)) (node (lf 17114325175) (lf 9298122878036193493036) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 1157522970701611028) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 801730896981164040) (lf 1056881) (lf 1056881))) (node (node (lf 61026049810447) (lf 6862900449926877265948) (lf 8707610890496253411364) (lf 61026049810447)) (node (lf 119860593524939) (lf 7896107283534492270646) (lf 119860593524939) (lf 119860593524939)) (node (lf 958501) (lf 141298250580004) (lf 958501) (lf 958501)) (node (lf 3227955) (lf 675616914483101708) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p34333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7e0fe82011a811e462f683b50766010404546e58f221fb212dc25b00361b943028eb28dcb006c372825b0f061e04346872706420bcc392852f03061e1c1d983a10cb2196c21781f90446115c22e8eab1c961e3e1fd878ba71206d2372c25b03061e1c3c287830f020ea41d0878b0d0a180c39287270f3e196c37286e70a5e0bcc19384cf053e086c3c78b69002635523c5c25b0f0e1e043c586590c0a20ca3c5c3a104b61e1c3c1878107521e2c3958725064e17cc33f865b036e086c31680131aca17dc6ae478b84b61e2c227883380363aca3c5c52f085e39e412d87830f02178c2ed856b0d161c9c17985f50c0a006c7608eab17c21ffc3c5883307f51e3e0098d448d372224419425b8f061e0412d872b0e4a19fc342868b0d1a39e42f185e909860ea41d0832703060ebc16382f31dbe30647778bdf0f0a1e045f082a310061e3c42485f70d363a6a60cc7c118323a8463fc6011c2530662ff85fd1bfd2f8615182608d3712bc24a8c190d76307212dc25b0d3617d43468e7891371a342fa425b8f0617cc44d85e304b61e142f48be10d5e1ac414684c497c33bbc2fe8e9691371a6c73c47c18f0e1e0c5f047b18f821e3644d87b08d37096c29787830f021e342f9872705e61a6c60b8ede985304640804c0d8c7a18e46064c178be61e143c18c17092e12a43578eee982f17cc3c2878310921e3c401826104be0a8c13986b11e0e18249ba469b8d363baa5f1c4d116d12f6634c869712a3097c52684968fcf217c424469b9dbe14bc34d87ff10061e2c3c787e71092125c2578950970b00bc69049518bee17fc60b469b84b20ea41d0832705e6178c2ed856b03061e1c3c287830f020ecc12f82790d3e1a6c65e8cc30c7218dc5ec8c99036e08ac02f83fd0c5a2e144a88c7f005e187469080031c19211e439884697c3077c316478d84b617d433f86851dbe3bbc5f0818304b20e841d782c70a5e2f8c3c687e90bee17f42ff8e9d182f3ba43c387830c5a070c6ff81df1c8e07f40d84be38f0a1e0c400884704ba2f8c24b4be185463c1c5efc5fd1d452da624c8261149b212442f880284b71a2c12d85f4905f3c0421a8ec08f3f1e143c083af07421b9437384ef0589096e3c187810d161c9c2b08b6906421e1c12d879f1cfa18b40ef8dfb26e217fc742479f9ba614bc3cf800326e217dc742479f9ce21e143c18d11081a0fe441787890f6217dc74286af0d624dac2548273013e35fa12dc68b0ac21e0c3c0872716d20c8412d852f1b2236f434585610f061e043938b690642096c0c1852f1b22381400183af07421e7c16380050c22178c2f6842907520ed409b85f71bda3b546948d95081a0464526479f97be1a2c2b087830f021c9c5b4832104b614bc3cf8d910bda060c7028003076a1e1c3c285db07660e84304845f17c21ba424d84ef02b6023c032822b182e3bbc5f1c69d0d4230a25f0c6e32706128a5efc68b0ac21e0c3c0872716d20c8412d852f1b2218442f185ed03063814001842907520ebc1d0938b000a0a6c6de8bdf058e1b8c2514bdf8f0e1e0c5ef8be10c322f8a6dec29f05460a849be868b0f0a1e0437484ef0bee36f260bcc09172218ec60b538b84b614bc5b48d911c0a4e0e2f485e3000a133212dcb690a5e36441798e0500061e143c185e9076a0ebc35786b126d612a424d827301e24e0c12d87fb001a1e246668cd119ae1ec404fc119013d4e0e3c28781053e0a8c15086e901b237029bfc013003635329bcc2a11b8138169b885f70bf6384a6c8c7870f063644766862d03be38149b885ff1da91f7e44d87de9b230bcc3c387831b22101c3159379000634842058e9aa6f338349b885ff1df14dc63c28783075e0ea4358936b052d36463c387850f060fe441988350f161e343ff87c51b2218ac9b88ef90d6209cc12f53718f0a1e0c12f869b0d3e31fa6c8c7870f0617b42f18d9126f217b42f18001085136462f685e308461e1c3c28783075e0ea431681df03ca0a5c3588d911b9217fc6f64d91820236446ca8d7504f309e412f4d91823234a4692c27b04bd1e7e5b482f30a5e1e1c3c18de926e2101c9bf8d9127063bdc31681c303ca349408c8101006e1f0444d879ea6ff1e1c3c185ed0bc64dac77f85f71dee4de631681e508494dc63c387830c564e0c77b536b8f0a1e0c25f86ae993721cc4004b6985e614bc3c3878307520e841938b691cba3b4464d862b1dee4dac0d987eb0f1e20dc1fc84091d394dae0e881cd1a4a000c7074c9b9da21e1c3c1840707f220dc3c787eb0366070c3168ef726f24e149bf4b6987520e8419382f30a5e1e1c3c18b690c560bcc72b852f080e4dac3f5878f106e0fe47654bdb8d822f6a5b5c6bf19352da65b4938526e24dac5b587eb0f1e20dc1fc8ee9081217dc75053858f0a1e0c14586b096d32da49c28e589d274e1c1fd4b6996d64dac3f5878f106e07f41d483b303e6060c1d0822507f23ba43c387831d262da29c4c7eb270f217c41b53858bf2391a9c1c5f91d394e0617d8260a6ff17dc77f4e938f0e1e0c30e862117a92dae76685f91d252da65b5861916d14df62fb8f06a6f710d43205371a6e239829bcd36b03660734707482b913a20aa9bbc8890fcd4dd600d8ebca6e713b425353718bee39629b7c017003636b29b6c7870f02085c32d536b83fa06d29b4c3cb07d1) (ReplayFast.packedGroup 6 0xed41d9802327fd05263c08787184e4f3c60184770f0a30ac3c18c2d024e2dbc30d8777047619a443f879710ce207c43e87950f7221ec3c987ef0f9a2cd42e58ef90d322f941a180a513760b740b383b90a260ebc1d481d502e60a7404880b101c2052452b41278f021e1c61385cb0f0630b409394008f4f024426641278f021e1461580a513760b740b393cf1806144c3c38c2708ee049c44880290092010452b892904824fb43d387a90f561e4c3ca87970f9a1ee440f88670292038a448c5cb100f17b42f1842c824f1e0405289bb279e300c01193f9125102961dc87810f0a30ac9e78c030a26172c3c18c2d0eee0ecc1d48891180e3a6c04880ab014a2f9452b833f05ae1bd4093888f03ee1e4c0b988069d372cd41dc85e90bc61332603cb3507721e043c28c2b0f0630b42f485e30d322f9405584cc91231e043c38c270b961e0c4488c2c824f00a43c08787184e1e1461593cf1806144c3c18c2d0eee307c0938619125201046034b358d261e043c38c270f0a30ac9e78c030a26172c3c18c2d0bda178c774861b0c322dbc603842d00520104024892914ae049c16d82d7166a4fdc5f2489196de186c77443b98f0230742f185ed0b961e043c18c2d0f0e309c9e78c030772301c2168ee90c36011c5b743b98c320ee474d41278f061e0461683450b0a1e1c613847b048205a43c28c2b0eee0ed437a888f11221e4c3ca87cd0f522194093807d0ba603cc0a2804d27822b620a4c0b70f061e0461687770bb60ed41d08585068a174c0938397029203cc0ad8ad8a7db00a4020892902d24fb2a00cc070c323ba29f6c47b0101172e30887810f0a30ac3c38c270f0630b43bb85e90bc618b431585cb27da17242e6850f0a2e30744dd84c3098a1a4c0528a57068a1d04454879327f221ec49482410cd14fb62e587830f021e146158c2d0bd2178c9f686930d2e130c60e53f18a823b1a9f6d3ed012218443c0878518561e1c6138783185a1ddc2f683b507664fc452b81650b0a0d1460f8741072222a445887930f3221ec3e98669025211ec01493ff811e24a29f8d3ed0f0e1e0c315862d0c221e043c28c2b184e1ddc9f886f511221e5443e93f912524ff6120847b0cd14fce19f8740a7e30b7416b89bb01462f929f6c5cb0f0e1e0c315862d0f02178c1da83a927da4fc452b804902714fc630887810f0a30ac3c18c2d0eee17a41da83af183e0b7407889baa7db1e043c28c2b0f0630b42f485e30d261a5c2638c1c983f0d142c286f50e82223c34ac8ab1151172e3c387830c5618b430887810f0a30ac6138c2d0eee178c1da83a927e62cd416d823f27e2024434a8c1f0dea223c44887930f2a22a443e86690b9611ec3a08929068a01049f64c1fa7e202443c08785185617b42f483b5075e14242898517183e300c4dd80ed09da0fa234ac7830f021e14615869518594fee05580f0a7f317b41da83b327f54fc63bb87830f0230b43c28c2b09264fcc59a82db27f24fc29fdc041011d4fe634b850f0afe1bd425b884f111d4fc63c187810f0a30ac6168c1d1b1612fc9f853f38f0e1e0c316878527e61a0435893f782f24fd670486011d2d4fce3c0878518561e0c61693f18d2a3bba9f7c89311591efe3cd87bea7db04e452b53eb82f2069a9f4cdb709ae3aca9f3c23f0cd1396607c87091be1383672c8d21039638329f2c7870f0618b29f1c31f04d54f8600281f6a7971a2c9e553df8d1a0c8c13853dd9d8a10d478253858d064e129edc2fd16d14f669e38ee8a7af0c8c08653d58c0a0f6a9e9c14f021d4f469bb8844a79f17b42f483f2a79b178c1da83a9094a043c01c80af02714f2e3c187810e4a159412d53c98a76125a9e3c7870f0618aa9e2c7810b7e17c2166c367059a0e5a516c24b27152896512833b066e28b2512ca25068629a29e1c48507d54ea69d48128a7830e842ed815ca74b174c9d284b8a77f174c3ae88b510c1201e403827ea77b09140c381a8a77705b41a58373076d4ee602b805512e94ede33f85f4a76b090c0fa53958f0e4e526bac685059119ee3c3867a9ae735d46b983b6a76725f402989a6a763206c1cb53a3819226ca576c4a109461a2c2b74ab595da015c02a8ab495db2bb40298ba88ddb4e8c1cb46e98dd217cc37653af8d1209ba9d6c2fd04c121b63cd886ca7571e5444853a98ba61f344558862a74f05b42cb8049026d4e96431884f9156213a434c79910d2174a9d1c819116b22dc45a53a187fa15aa92bd2570a7a49429cfc8ab100d4e7629386fea737125c0819399908a1f0e44487c2a72f0bfc9475395891619ea9c9c317056a4e463468270a71f092c1a7817903e1385e70a8e17076d4e360b780ef0bd20eda9c5c179035520264498808a6fb1a142fa537582f20d3c14c536b8c1a17d270dc34f04960eda075c16f01d535e6290848507e535de6bb8d79076d386670c8e1b076d3c1e1b983269dab1f14751c8730fd135f66bd8d7d076d39f61fb9389036503be0b780ee82b305ac1bb81589ce30fe4723c69b1089384e3e38e0590be228a6ffc6050be937ee1a28d7e9b7b180c2fa4815916e20526c8c32103811d863bc87609aff1dec2c283970252206c45587cc9abb1dfc3338d41872e21fc440881e9a2322ac43d4cbd908a227e444889e99331a242fa4857916e215a60cc879116e20f25efd38907f1)) (q (ReplayFast.packedGroup 6 0xed40ad8b1f0bd202f405d8cb3014a126c27d86e3019d103e3c986b9111e1bc203dc7830f021e1c66083450b0a05946388785197e1ddc2f683b507661a5c287873d115222b445887930f2a1e6443188510fa6174c25c8953081e08ec1fe8c9708e63a1a03bc7810f0e0e842ed8071016e0ed40ad8b1f01ea31540a0813f17ea334465380770f021e143c38cbf0a1e01c405b878319820d142c2816518e21ddc2f683b507660ebc1d483a10122023c9c687d7129e27c43c982dd0f6e206c43180e5072e01ec2e94cd18f021e1c1d085db016e0ed40ad8b1f0f0a1e0c2f485e319a202a405989f1017a32cc24d856d09f6130c34286b099a31e043c383a10bb602dc1da815b163e1e143c185e90bc60ebc1d480ed13e202f4659849b0ada13ec263868506420a5c3584bf580e202dc3c387810bd2178c1da83af000a03b44f880bd196601dc65380cd8936131203bc7810f0a1e1c65f83b5075e01c405b85e901da27c416e85ed076631c4047894f0f0633041a281650eee1f5c066879319fe334440d8077072d24a61d483b303e21e1c3c1823b0c66188470647a7a71a2fd2067c6db0be901c63c187810f0e33041a285850f0a32fc3bb83af075201c43c988a9019e1e9c30889290e822fcc3498697053a02cc65347a78f4e31c440347a7819e31c43c3878107660ea411d93c703ee2e0c310850980623482067c0710f261f343c187810f0e33042c2816518e21e1465f85ed076a0ecc047894f0fae329c06786930d322fcc284895300562e0c0bc93cf18de22440558d028a131e1c3c087d7194e17a42f187a6819f1e1c3c080710f2617b445487cd0f0633041a285850eee17a43a086110a120fcc3c08787076a0ebc2f4809101e227c40498bf30bda0ecc638808f129e31bc44880cf02f200ac5c145098f021e1c2f683b3076a31c4047894f0f0633042c281650bc61422681c7810f0e17b41d983b518e2023c4a785e9075e03c4668802313e11f5e3c087870bda0ecc1da8c71011e253c45487cd0f0633041a2858502ca1e1465f87770bc61a5c3a08611019a14264a9802d05af10b411d40cd8f0e1e042f483b5075e024404a80cc819f1e043c385ed07660ed4638808f129e1e0c66083450b0a05942f483af025233340488023019b03c44f840718f021e1c0b28c710f0a32fc2f685e9076a0ecc3db807113e2145c16e80e3011e253c039c02307e631ba038c7810f0e01c45f980a70bd20ed41d780f080e3206c3eb87b70f061e043c38cc1068a05946388785197e1ddc2f683b507660b5ca0189f1280a1714284850f1966329c68180cd019e2c7c0528369072e0534026808b129e01c40394d038bd20ed41d780a901d901c63c387810bd20ebc1c58071029a2c7c06680ee80e71e043c38785197e50142848cb30b8a1edca0189f105ae206c3eb878319820d140b28c710eee340c06680cf163e02941b48397029a01cc66654058f021e143c38cbf05ae1e0c66086990eee223c37a540385ae059428b809301c150063c287810c160aec34486e68fc722043f141d582ce07529ffc4eb05914fce1a28b6e9d7b224c3dc4c7180060ecc1d781ab17d631c2750c81d072d31c69e7889098d7059c072808118cb1ee444987a89857329c0588bf297eb17b42f483b3075e06a41f8889090a71e6442948b78f061e043c38cc10f0a32fc34b8699194e02ac5f948138f36204a405c8b710152fae2f483b5075e00040784b6f8eee17b42f187cd1152254c3a080290f7b184421647ab90d61ef23c4c5e90bda0fac3c487ab0f0a1e044138c7118ca3bbc34c80b317d52d1e7598ecb086a3baa53bc0cf01dd254e1a2812892531a649f947898f0a1e042f685e907d6209c3c48c70904f24a474b47898f560ecc1d78c2b0f0217a42f683eb18ca12fc63e84070d261ddc5a38eb31d2e3b7c16d83bf104e1e2442084950a12134460f8ef114ee19f45b747ab8f0a1e0c3c085ed0bd2176c25487ab0d2e0fac77786af0cfa1a0427b8eb31d2e33bc7788edf07c6134463547ab8f56254a5f2c7d510c127ce3dc889310c9254e3c0878513e617b42f483b507660fac6388001011e2f944a947ab8f0a1e0475086a1014e2fd23cbc7970f553a8625480a70f0a1e0c3c085ed0bd21adc7508ebd07d633d41f18c708fab22dc3ea53efa7de21420eac0e503aa04a29f6c6c50ffa4f6e44e8886a6f31254526825c966b0a940524929925233ba310c7870f061e043108b3519813be63c287830d060a343584e9b8a764f6a743c08f129d31f611d93c718fa320605387850f0602a435b4c7d87660ebc43f8c2b800a06aa43fc5ed0bd20fcc3c1878111223ba430c8c7313ea21fc5b24c07852a00040f84c038f061e042f685e907e631cc5f2c02319dd2dbe3c287830d6202c43574b358c3a2e1a310c7870f021882494c3e31d6522463c3878113e22d84637887f804e33ba3f7ce8726f238ea310c6190c422e0a3d7c22b0381172e3cd87ae8a271e143c185e90bc61ac435b868109890ee615180a484774f1c3c0878718fa1e0c64086131dd107563e688ab0f6d05263cb887e824f0ecc1d781a8814b1e1c3c287830f021ddc2f485e3185a309c61593cf180611dc28983b9166a02944dd816705ba049c5b7823b0c3619a443e87950f7205243d380e4829305240148781014a26ec9e78c030bda) (ReplayFast.packedGroup 6 0xe8407c8a9f145e1c247348d2d0396385a394c3a9076607c43c187811a0e373c6f88dc903962e1c5c0870916ed10f63c187810cfe1ca2039c5e307520ed409b87810bda0ecc45b889118a201cc04593c1125a2bac07b8d071a6a01bc66b40738f02224462885e307520ed409b88b70bd2176c1d783a1087a37c448980731bba14ec6ef88a901da056c6cc89c115d602ec05e80a527fe312221ec04d0f021e0c62b83450b0a314434983c100e21ddc2ed83b5074203dc575815b1152253c773873d0a7a14d44538edb0f3a114441e8c4108e210f24a7c5410a7e3b1c489c451080922a634093729123224445482ff0602390a45bc7830f022a7c54b8a6b0e122244454ce6905f63a223eec7830f021caa3cdc79b0fb922466e78df105fa374a3d2c7870f0608ec31986210f49216e6f28d210232363a3ebcd410cd11f3e07c80f516351ef63c087bd14851f3618081b28f7b1e0c3c08bdd17a639645d347b781f237c23d3c301174d1e963c083b3075234840fa87998f3223b401889128f3300b40178a2e80f738c477882a31cf101ce2f685e3084a31f2038c07b18e201c40398d2880e331c43c0878700e22a6c1d485e3076a04e43c4c7850f0602b405786b680e701cc3c087870bda0ecc1da8c71011e253c03d85e3075201c454d81370bd233d40378d650f1227c40118c6f084a0fac2288405020e01923c4cc710f021e1c0388a9b0a8f0ea42f183b50a87028409c407b875231c42f183b50f021e1c0388a9b02721e0c6608785197e1a5c34c8c2a80e71e043c385ed07660ed4638808f129e01cc9e385e318e20ea41da87810f0e01c454d813907664f82039c23b18e21e1c3c18781170618cc3108b8480e331c43c187810f0e33043c28cbf0bda0ed41d983af07520e8403880b7011e4e344a789f100e608ec0168ccd01ba008467f8b6118fa34a434c8bf300f60d9e31986211a4101ee1d983a902f24f1c0fb40738bda31c403985e3084901de6ee840d1a0d01ce3c3878100ee01cc65383b307420ea41d78071016e4e3403d8cb70ac617a42f193cf112206ac08bc005098901ce3c087850f0e32fc1d983a107520ebc03880b7271a27c416e85170bda0ed4638808f129e05942f480950fae1e4c3db807301c9033e2f485db09f613e430483d680f701c405b87810f0e17a42ed83b507660ebc1d483a100f6167c2d1859d192e2c7c659815f08a213fc06794010f4d033e3c3878100f616746598071016e17a42ed859f192e0e841da85a3163e057c22884f909261e0c660858500ee03cc1fa85c7009a01744a7806117ae08d4067879d10b6151c38184ff0d0e14bc25281170226178c1d48329037a1f340ef937106ce1332067c071016e1e0c3c0878719820d142c2816507660ebc1d483a10f4a1f2c03f812501ba4e344f8407b8a5e01dc08b81130a5e01dc0798071016e31c43c387810f0617a42f183b507660ebc1d4807b0f120c7c2a180ed019e27c404a8ca70f9a13349c281f10c59150e297807700f61e2418f80f307ea1e0c3c0878719820d142c2816518e217b42f183b30752024409287cb0fa61e743cc885b1162150c24987bd03ea2e0c002842d12511f3663885ed0bc610b420147bd8f061e043c38cc1068a16143c28cbf0eee17a42f186110e821a4c34b84c3194d1e2603b80f300e202dc08b8c710f0e1e043c18cc10bb60ed41d983a907420ca420284030f7a033c087815f00c211440de800503ee0d9e308878885a70b4c1b38396819f01c405b8c710f0e1e042f483b5075e03b467f80cf13e11ef603880b718e21e1c3c085ed0bd2178c1da83af0752024407689f101262fcc14b87c10859143e1d783a1058a182c164407b8a5e01dc07983f500e202dc3c187810f0e33041a2858502ca17a42ed83b5075e0e8438183230a8a1c9442d86850d161e7416484fb0f96029465981250186024407689f080ef0fd403880b718e21e1c3c187810bb60ed41d783a102b62c7c03b8cb701ee168c683807b13e202ec05280cf01262fcc2878df10e561c941318d748a1f1e0c3c0878719820ea41d087030e123154207c2630655033e3c087850f0e32fc16e85170f0633041a2858502ca31c43bb85ed076a0ecc09287cd0f261edc43180e50ba601e4743407b8f021e1c1d085db00e202dc1da815b163e168c07b878319820d142c281650bd20ebc1d480ed012222dc0928ded0f961e7442d85450e061c2462a8ef9065501de03880b70f061e043c38cc1068a16140b28c710eee17b42f485e3076a0ebc03b807b13e203b404888b7024a37b43e98c7d0f3222c43de874080f701dc3c087870742176c03880b7076a056c58f878319821e1465f85e90bc602f405d8cb3014a01ec0678ca7093615b427d86db0e4d033e16e8517068a16140b287850f061ddc1d783a109521a5c04a8ded024a35c435b828d0f9a103c164407b80e21e043c383a10bb602dc1da815b163e02ec05e8785197e145c03b852f0f0633041a2858502ca0bcc0678ca70d2e02546f681251ae21adc14687cf1ba61e545b48851096d01de3c087870742176c03880b7076a056c58f83a9028203d462a850f194e22a44f8809500f61c0c03b832c915301c405b85e9075e03ba287c7810f0e01c405b83b50bd20ebc06789f101da1e043c380cf015227c2067c7810f0e0e842ed8071016e))) (q (q (ReplayFast.packedGroup 6 0x15bc0d78ef504763b2c03b842884771e0c11d8c370e0a30d203bc78700ee1504625861d1dd106be2f185db0ade06bc77a83011bba37946eb840916ee08ea3ccc05d07520ecc284c00303e510a673e81b30fd6217c41b83fb0a8201de6f284091bad01760fc87870f02197c2178a2f0f060174315862d080e070c5c18e7d175101762f183a9076a04dc2ed856f07420cb43c387830bda0ecc0fa842900ba01dc0d787990a121c143db8c53186e187476645098f0e298c6258c350c3a14223dbc78316de1c1461b47999a5a074477e40778bda178c21485db0ade1e0c03b8b7316ea2dc45b787051db501de2f685e308520ea41da81370bb615bc3cc8077170a0c0476d479996ee2dec3db8a2680bb17b42f1842907520ed409b85db0ade0e8419687810f3208ec4a7805d0f9e01da55ec78105b62f4c3848ba6923f18dc48f805515792cae3c18f0516562e025e6c5ed0bb6181c306845e9753181c3028b959c52006c7554b87881a074451f4b6f87ea01dc2a08b6e970b0fd403b830116dd2e0e6f183011de92e065cf870517492dde5b8870b16f501de03b8de496df34b42068efc947f2f7c0d947bd87ea178c2ed856f07f20fdc5b187bd00e318f431d80708f7b1e1c3de8637174228fc38587b696c737a42a08f04965737a41808f04922f245c49d805911e9247658d88fb00b2247258dc05500ae2aea54ecd2d0f0e1e0c2f685e30c5a10a477e840d04761e1c3c18c770c6e2de430d8c78945f17b42ed8a2f0c0a118254dcba918ba18e462d4a97956a24ba517c7870f020ecc1d0865f0cb2181c11149f382ca025416c80e48d471a8c2fa4955815e0d5443e492d8efe4f9a43ac64107ee4e1c43a49298b6a1dd21f7cb9517b62f321f6c3ed0bce0fba46dc4850b1217c2333c77f0ccd224611b866490ff1ab42c8875090fb05b409c487b836e4ed242dc0ad027120f61db828103e11cfe1a2873e8c43174c5f2814c859b0b3431087d38ef615fc35087408f5b1a0425f84a48f4b174c4f980e086cf147c07642db8f021e0c1da83670f0a330c2f483af05b627d407880a717ee02a4654869d1ddd0b6e3c087830bda0ecc1da82db011e300c4aa42db8006000416d479d9dd607f471847998bda178c1d983a903ea10a43d24793842a070216dc3670f061e041da85e90bc60ebc1d4829d01e21e4c2668bf713ea365404b8ca8833f0b6c0cf479386ce1e0c3c08785198617a42f183af07520a742668bf70d3a32a23c4c56309ed1dde43587ac8a27090423d807c86cf1e043c1851317ee0d9c1da85ed0bd20ecc1d780f107e627d46398cef004e2d94394c17d0355144e13983670a250f3e6c58e9709623b7a1b3c3670f061e042f685e907e2209c6394367800201ca169c58512a61e743a0407380e60b4c3948c7c85a701cc3c085ed0bc60ed41d983a902721ca411d82d3011e1e6216bc4ed01a90b4e3c3878306ce08ea039c3b3075201cc067c1f1000a0b5a039c07301e61a4c2f685e3076a0ecc1d482d3012231f4002878903ee023c2128611019e02dc64083cf00e21e143c187810eee059c3e987b919861e4c4aa47d380e21e143c08777153a23b43c9c2dd0f264ff23dcc585068a1d04092879d91621e5643587d28f27059c3c287830f0221ec43e87930f2a1ee407085c90a2e330c9f98a9c879f01c43c187810eee236c4b889f502d211ec1208585068a19a46888b6e819f17a42ed879d080a158c40380cf09f60f3c40dc67d0be9201e2f685e9116d1e762ed83b5074211441fe815f021d0b5e0bf851285a701cc16981df05ae08ec2f483b5075e05ec078887e85af077c40342d38752178c1da8139075e0b5c30685f50d060b4a16bc3b3075e0e8416b8683063e17d408682710382182430282cb029e08aa16bc3af07520b4e14b851280e71a4c3c287830f02178c1da83b3075e0ea41d0813700e620f4196832b270a1a0c2fa860d0d623be40d38263014a0b5c0db81f70c220b4c718879d030a290a169c0710f0a1e0c3c0877716c6288c5b28b2b02ca16141a2823705a61d04310c69510350b5e2f685e327ca3ba431082d6907b19fc12d85f5087b183471840738bc60ea41da81370f061e040398929087a06fc42d883d138237c444881df125a2a7c54b870914d527063e78a9714d603ec509483d8bda178c1da883c925b24a421e885b0f0217b42f183b50852244c9e08de30f9f1f3c57580f718a1216e2f183a9076a04dc03887870f061e0411d8c7d080618ac4a7885b0c3224b403b494f80e21e0c3c08a9f152e29ac38486191df924b665d80f918ad10f603985e30bb615bc2b68681038210f41fe87850f0617b42f486af093622de1f983d4912337243008dd68f3b34746f181191b1510f61d983a10802114422785f50c1a08aa039c5e307520ed409b87850f0617b42ed83b300e61e74494856d11221a0421e86b102fe1ca445b49298f061e0433f8726916f023c3d2479d87520ecc9c281f10d06178c1da81370f0e1e0c3c0826f051a1ca411d86331252188442d8a2e8e5317b42f193e5085910f61d483b303e201c43c18781116d01ce1d480710f061e041d9843d00e64e140f887290f3a22de62b8b770c364f94706479d87520ecc9c281f10bc60ed409b87810bda1e7454b8b810f9e24a441ed3c1122610923cec3a9076607c43c18781075e) (ReplayFast.packedGroup 6 0x1ef403b886f07660e8411283af07520b1c193810b00d60f443ce83ef1de101de3c085f30f061c9c392852f0f7a2dec03b832304b638940078cdc80ef0ecc1d082250f0e17b42ed83af07520b1c193856708be2a743f780a5181a01dc5c7882f1db12dee17983af074238dc780825b27960c8c77082c71d020a8c5b484cf09aa2e8c6dd47bd8f7a21be3c085f30f061c9c191885b84b638c23dec6050f0217cc3c187250a5e1c9c17983a907420c9c2b287bc8fdf2dec6cf87ef054a387a3dece791d663bc403d854397c63b7a02ece570a861ef4306805d057208ea3d3cee509a6370211dceb3027300646db405d8f7a182c30687a70a8608ec02e85f304e209b4179886f157a04e43c48ba31dea3bac42d852f1d663bc46db8edf0eb2135c5b1485b876a178c1d4840508060184087804510b52d8e3888cbd093104e61da85e90bc6176c1d484f709fe158c0a780d3021e029c5f58138957b17cc13683b3075e1ca6394818e90df1ef4305860d0f4e08ec02e87810bda17a42ed83b3074235b46b082291ad2119c6a68759080a158c6aa84f709a20fbc0388c8e8f7b150c3d3823b00ba0ecc1d08225035e356430484510f7a10123dbc56327991e262f98563094d150e3d3823b00ba0ed42f683b3075e0e842a1860d0c120894163878917260ee61d083af058e358469e8d691a8a1d641dc47898c1218342f485db1ada21bc785845107de101454e856309f5150e1d483a106521e9c11d805d0f020ebc55e860b1dea1e240c682c90a8635846b48d4517521d6417e8ba68a8717a42ed87b709ee150a3c4c05d04761e9c1d483a106522af477a860b0bd2176c5b18bdb17b20ecc1d082290f1235a25edc05d04761e9c1d483a106522af477a8b630c1617a42ed8ba917b31edc27b8ba3166b2cd47784ba98bda176c2338d4505fa2ea25b1c60b0bd2176c6b08b630f6e13dc5d1c14f01b5150e1da85e30752150a55ec05d04761e9c1d483a106520ecc1128ef50f0a1e0c3c08e791c621e7417e8ba7174a2e8c3828b9f0ac63b7c5ec8c168f1317a42ed875907de1e2455e4bd3829e04523dbc5630f6d150e0a7810d00c6035401c854296c73c042f485db09fe2d8a5d4c0710f0e1e0461e863918812e561da85ed07662e4e228840100ce00f404747a78f4e2e163068b848fdb1fb4388881711492e16759800f19dd1e9e3d38609035d1e9e1d983a1047608941d4832d1dea1e047758de30f3a3bc43ac87a697072fac0474b8185fa2f8a5bdc7ef05460a9c6d24b75a6fe34f202ece5700ba3b2a595ced91d561e042f485db153a36c427f84d717a101de2f685e90bb60ebc1d0845f153a13fc16583ee80bb017411d85ed0bb60ecc1d080770c161824112845f1ab22a745ba8ef517022dec304860b16563ae25c0c7830f022ef45dd87070e0a1e3a5bdc43526de38925bac60b0f392cae00d8e3690df3c140fe8e3e80ef017411d85f31ab201dc3068bcd16563bc45ba818d16f609c417981b50fca22744378ef51dd62d1c321c7590c852dee1d483a106522e0459a93dd16f63a225c0c14f00ca178c1d4810d01a600e4050887c96f73b142f485db09fe37145bbc4d7054a302a5bacbcd0c1a1e0477a8eeb0eb22d1c5de43ef8f0a1e041f74b2b8c1a1e042f485db03f22a7427f8b2b1de23bac038875927d2323a5b7c4d71b6d2d8e75c8dbb1d02135c17e82a517f12cd67758db71cf21d6459a4b2b8bb617a427f87870f023c147858ec527ba371426b8c8f0c7232221f7c3ef16561af435d8b9296571e043c283ef014a1afc5e84a9d829e01aa03bc23b00ee3bd2517c0171b8101de3c387830bda178c7788eeb0eb21f3c12c80770c5618b4513c0470849253e44e886e8f9f0ebc1d082c700f602923dec06b021618723dbc5f30bd2176c2538115029e13fa3ccccad0e0e32ba30ec5f3076a178c1d783a9074209bc13882cb029e0194086803910b518663c180a517f61c145fe44298e161c2416d44238be60ebc1d08271022a053c165423b8c0e18140d7c8331c6101de7748e790bee3bbc2fd93851c1101762f185db07660ea41d0832d0ade01740d78e691c9e373c2a080771cba108c3068609044a08ec73244239cba393c3c187810bda176c725845f086a10a46498707192106be77a81af0bc6176c2b783a907420cb41d984230c1a18241128abd16561d6477844239dea06bc2f185db0ade0ea41d0832d0bda117c2118b47085108ee3ac8abc835f181c3028b950bc6176c2b781af07520e8419687870f06108c0da87eb10be20dc6f1854107f2312c62784070c324f620d7c6050c0e06ba02ec05d1cad01de1d983af07520e8430386051c32006c725405d83f20ea41d0832d0f0e1e0c02e823b00ee18ac3168407274e070c3de883710be1fac5c181b28a13011c0f8423b8bc6176c2b78edb1bba3b4418081fd00e238a45e6842880ef01742f185db0ade0ea41d0832d0bda08ec03b84230a1207f40388429087a117a284c7870f063bdc5b18b731896186c62744298f061e0461d8c410e0a30fa211c3011bc501de11d805d03f20ea41d0832d1ada3c140fe8e3f0c1a2f349ee8a9d00ce00f403b423b87520ecc28481f480bb1e1c3c1805d047618ac023862c847707e43c387810cbe10bc2f185ed07520e841968799084601da0d7cec5003638fa03bc5e30bb6)) (q (ReplayFast.packedGroup 6 0x13dc3818729008e17b45b581c1037e0854233861d0f4e0ae40ca93f704d518763818d59087618725b5c729008e17b42f185db063e09a42b6840508ce2d7610a81968a8f17a42ed84f70e061ca402383b50bda178c22f856916ba1e9c15c819701b6036410a93c1063e151c0894b5d8bc6176c38185690f022f6c3cc8435063e3b646018759195d2cd63948eea95a73a041518f008d3b1e243cc46978d3a1a5c5f74abd8a5e0bcc5b44a2f8a7e125a492c0470be91ebe34785f48e53011c9b687810f0e196c10d8b7500261ca2211c7830f021a3421146bb8a7e1262093cad300aa2492052c7850f02049c5b580a4824f1aec3608c0e808f011c3d7860d024d22862b1840490df1584392485b90e62282403c0a901a91fbe1008e308f9f3c0474082a51b751ede5c98c8e80ef01dc78047af808e004c71846198c3238ea3c4ceb317b23bc2394c0151c49150e1d483a104b60cb202ec54300ba3ae235fc31f04e118763c187810bc6176c6478c8d17b61c1c2b6831f1871186671284d11c59150e21c843b1d5513e60bf826e88470c843934127802a3aca03bceb909a23b8202ec4371da1011e6ac87810be61e0c0238725024e1834303805d076a17b41d98215037a01dc2b08bcd17be019c0ee808e80ef049c3058ef1024e18343c085f30f06011c39382f300ba0c84392852f08460a7c03b442380ba049c10a81bd07660ebc0c783cd82f606aa03bceb30a8639e2023c1270c161834303805d0be617b42ed83af07520e840238d59042a06f40e0832b00ee0f34164814f153a018c3db845e879b182c30686070bd2176c0c784f902f613fc3c48bde80ef011c1d483a100ba049c6ac821503820cac305860d0bd2176c1d784f700ee0ee6164823b829e0354437806280ef049c0238d5900ba08540de860d03820ea41d0832b0c1617a42ed84f70c0e063c5d1817b166a2ea2023cd5900ee049c305860d0c0e01742f987850f060ed42f685e90bb60ecc1d483a1042a06f40e0831f0e52117c02383fd278e08ec15c826309fe056c35884a300c64e0c01d81f6847717cc1d7826d145a063a023c5ed024e181c2ed860d00ba08540e0831f0e52117c0de85e30806011c2168be300b901de093805d0be6178c2ed80770ada0c7c0e0818d04e101de093860b0c1a17a42ed84f70c0e1e042f6823b1ada35346b084671ad2355403b875909a232ba11dc12700ba085455e82b90c1a08ea093c05d0be61e0c3c0885b035e182430285f30bc6176c1d783a1024e0b1c1dc84230c32129c1e683d5087a11445d1856e887b0e841d782c708790f361e688068c3318241d083af058e1814276843d966a3bd2211c60907420ebc16385e30bb6108c22884050ada187421e8e3b145e053c35f443d8c321d6477a44238c120e841d782c70c0a108c21e8f011c761fbc5d1814f07a21afe032886f01a510f630e85e30bb615a430483a1075e0b1c3028ef50eb210f230ec6090f9d10f671b8e811dc23b441518bea88470ea41d0832b0bc6176c2b48ef50c120e841d782c7180601ec5f94127835e182402e85ed0bd2178c2ed83af0742049c35f861d0ade10f42118d6d08a22e5420087af059613b445b47af8be61e1c3c183b50bda178c2ed83a104e209b40db862d16ba056c032803d085910f60d786091de1108e5fe81270bc6176c02e81af0c3a15bc35f87591ab218241d783a108a2108c16584ed100d108e2f9826d014a10f45ae84228c3b18141d983a1063e18743d74b5d8be60ed42f483af09da03649fd84a28c3b18242f983af07420c7c0e082710c3a0b2c1e8806101aa151c08646bf8c1218142f185db07660e842b68569063e070411584510c39049e0938ef5035e17cc25384ed17fa18241d783a105963bc43ac80a51c62108e1538db6824f06bc093840508a23562093cef500ba06bc30286090846049c778442387660e8418f81c1084608aa093cbfd00ba300c76f87590f02049c5ae8e310d7e2fc413181bf02fe38240cd8cee97e31e0416d85f30f0a1e0c3588bf10d3e3bba35fc7590be609c405282f30d7e2d8a601cc0327e2377a601c53f0a7637725fec1af0c33181477543b9877235b2214c61908522fca3f7c3a1075e0b1c3f78ef5014a1d645174bf985fe2fde3ac8bf58a7e314235fc7850f021d6435f8cb897e71e0c05286190e0e308a5f5c0a50f0a1e0c29d8c2318421c1c35d8b6890b71c9c192885a97cb10bc0354be38f824fd25efc7870f0617b42f185db07660ea422f8067007607dc212862a95371e1c3c08a9a97b71e0c3c08c8d191e1c1464347998f061e043cc842918921c146234bd989a23b7a5d4c3b3075e0ea41d08e170c023a9a5c2c7590e212e0e2a083fa8f331e0c3c0879918892dee4a7884290df2fac1da85ed0766023a2a3cbeb0a8d20be71b8e81054236ea3d3c7a716f63b023d3c82f0f4d13e61da85ed0766053c0698b8300c501de297853b080a354202ece5700ba01dc27c860b10dd143e0e581b289f30ecc1d080770c16180c11286090f0217cc3c1805d0e4e1c943c285ed0bd2176c1d483270ace159422f8d59153a143c27c86e880ef2e1403b4b9398161af46454b7b9d5e13546d6482f89a2135c6d947bd8572036a394c5f3076a176c1d983af074201ac0ad82b90e5209b21f7c6bd16d101de3c085f30f06017439287271ab2) (q (ReplayFast.packedGroup 6 0xfdc43a88390c2e310637281b0987f00347c44c3d801e3d6a61cc435079130de151842298571f6c1cb4c23885e2a72610c52f07f5307e3f3886e982f0bcc0864c0f8bf617e49174c0d803648f2605c68d1bfd300e401825c97fb053c0314bf3861609ba5f8c2e105912fae1888bea97df17e42fb932297d70c741db4bdf8b320d6443e4bdb8c0e083c5ecc1a103252f361be815e97530a344404b9589a213548a64b93853e065a5bac3fb16df133c21783da96d714f41eb83d9085e133c59ac3fb1c8e21ba595c53d1ce221ba4f9c2371d412556110819292a70d5c3aa492d896609ec9bc49298a7a21bc17d884516d24ddc14f81b503f2065a48fc68d057209c2455c0091ed1227615c93de91270bec34b48918c0a4eda444c869117d221e14588818d1a0c8c137487fa51217e4937487b8a7a0bec1fd887384c2201441c486f8a7a1262436c66510d705242e9483d869e20f2433c1652751219631e891e85a7059416948638ef6307a430c1651afd1ee60b287b890bf4ee49d9485d82ca37ea42cc51113e521463bf88908e7f1dec39f484982ca254a412c2e71c351bd63be86f48de71df4379412582ca0492094c16502511d763bc875c8ebf1de43af46f18efa1bc239dc77b0e7502060b4808080fb05a403e46698efe19a2072c16701c903860b380e081c7059c071473d8ef61cf23a0c77b0e811ce63bd87388ccb1dfc33247f9904a1fe2416c86b10b9205e435882c8fb721ac3ed4805902e20123e4c8170f911f1e42f87c68f67217c3d947a390be1e8a41fc881107d1fd644087f48fe322043f8483b9126216241bc89310a1203e449880e906722ac41d47c590e61f123d0c8890f41174e43385d2904721942e9482190c6174a40fc8610ba50e5e4108396903b207c1cb46598f0e011c3c086588297058c0a5407f82d201fa0a6c163029911de23b892c8087010c4aa48198f0224a2400c78310fd1ff63c2939c86cf05bc1b347e1869221ea3e9c33f0fa5144e0b485128f9f1dfc9fe47b78a424f0a3d3c2e726e9023e0b8808e811305c4044408782e2021a046c171011904d60b68134811705c4045413382da04ca09bc16d026d057e0b5815e82b705ac0ad46798f0e19e233bc7870ced19d63c386748ce71e1c33940f182de03c2076c16f01d91d563c187548e031e1438047758f021dd237fc7850dfd1bf63c286fc8df71e1437d415d82d605723b9c7810ee51dc63c087708edf1e043b7476d8f021db23a9c7830ea51d463c187508e9f1e0c3a7478986aa4e9a0cec19d072e2074394c8930fc11a5e13083ef0365151e1cb85d310da208a234c819072d118e1cb88251045108e13081b507df3a8c40043cd829e01921dcc60508ba0f6a1dac4d1047714ec1fd8e47093108b623485d908c5089e113839d045906be34085f480bb01747594139842a01aa02ec7a700ba011c0d78b5d058604e203bc405021601aa02ec7830f0201dc1dc805d0d1621ba02ec3b9076a01dc02e883307520e8471f83cd0656070410a823a87731e9c03b8423080a17a42ed84f7076a01744198047077206bc1f787230be90ee61dc8e3e884717a42ed84f7076a1ca402387830bda0ebc23381af042a2d740c981c1037a0a7c17983b9124a19fc9ba8e791de21e2476f8eef04c21ff4401889d10be221c42486c30d2e12521dcc21503820ea41d083b906550ed602e84231de908ee00a8d6c80ef20cc02e80770f4e17b439485db08be0ed41d9821500ce08ec0de40778bda1ca42ed845f008e17a41d783a11c6e38ec7148e3f086a108c163807709ee029634585f480ef02943c287810f6d017639487810bda176c1d483a10e0601dc59a805d035e151c1e6832b038208542338e791de2378c6ac875905fe10ec620454780ee011c3d7405d8bb601742f6872908be20cc71883ef0f4d017602e88330bda1ca42ed845f1c621c0c1d483a10656151c3d3c0151ab118761fd80b38e22381441b405d906601dc59a85ed0e52176c22f8e310e0617a434780b304e20ae427f83ef00ba18745b78ef08f3307940df405d80ba10d46a8461d8f061e046468c390e0e323a1e6c729008e17b42ed83b3075e22842338215037a0f340c94547808e0ebc1d08b5d0c320b221f7c3b50bda0ecc10a8067037208ee01d808e81671a3c02383b50bd2178c2ed83af07420c7c2b784a5094e13fc15c8b5d04da057405980f101a501de3c4854700ee06bc11d85e90bb613dc39485ed07de070410a84670c3a1e04647843b1ab10fbe2f485db09ee1c0c39485ed07520e84179832b0772119c202852f07de18763ac861c87df1e04647843b16c635521dcc047075e0e8410a83b916b908ee03b85470bd2176c27b870310661ca42f685e308be15a411d878907dd187600a8d688c33085454e43ef8bda1ca42ed845f0e060ea41d08bdb0f32017403884350656354476c82150eb22caa11dc5e30bb61c0c2b485e909ee1864714843517b501de2a385e90bb613dc38188330e5238dc7708e811e0201dc1f7823b0382085400a8d6084771ca474085ed0bb60ebc1d483a105e60cac30e829f05922da4297840508ce085411d461d85e61ca474080470bda176c5ae8467080a14bc0858b6901b61f3a1f7cee10e061e143c085e30bb615a476887990a760bcc65583ef195d151e02385f5166a06bc2a385e90bb6) (ReplayFast.packedGroup 6 0x1e064fb8ab301f22aba350c325037d011e0238ee90bf23a5a34ec301036919a619d85468cb310e45d8461f89ea0b1a2f6cc4f01ea2a522f4c2fd084502a605480d88bc71504180878e8bb70ae406945458a7a125a21ed3ab10450ece3ac8b6285b7158c2014071807a023a02ec78b07ed011e023805d00e210bc16d405d80e201742178659168d01c65f18e5700ba3b2c03881f90f0e1e0c316862b0386101c1d4c61f07ed0e86347827080bb3a5c2fe805c819f1fb40da407390b61fa202ec43d1dde1e1c3c183b307524f94315841d00e60174067407387421e0c3c3862b083a249433e86810e06011c2f485db00e60f6c27d85e30cd21d642a245e38bda178c2ed83b3080a15b40a7808f00c9151632c85448cd3249433e866887431e0c3c3862b083a249433e83a100ba113c22880730a8a1d64334cd69001233da2a2cd61001233c21d0c07107660e842a2844f08a208a22a2c7830f0e18ac1fe870307520e844928683065219f434085e90bb613dc34e443d9dde3bd402393b6885307940de407180e224921e7c69510410ebe086803900c5099e1f983d880e301c474b425b864a070203dc3fd0ad101c603d87870f0618b431580710c221e042f485e307520e8451383f5083a099c12d83af0f820f3c381868b098610a41fe84510e561e4419380f3000a21f421e8bc9178628ec5e0891b0af619a42d0882d0a8910f621e8ee30962365221ec4af096a361a214c3cf0d160ebc3e0825b04ce289c03d882f08521c8c20244298bc617a426186a10fba159c21e8429173910f621e84af1ca639d417d8dde8d431e1c3c08bc9178618dc5da443d9cc23a1417d8dec879f0ebc3c187870c5a05ec1e744298f0e1e044288ba6879f099c1d483a1075e1f0419487830f0e18ac513807b00e236ec02385ed0bd2064c214869107e6011c1e74429808e064c9e783d907ae1b6c27a83fd1c623bd473c8db7054210a21e7c3d909da10f21d7c07b075d096e51387830f0e18ac20e825b0c5a0ecc1d483cf02f607c21e7c07b0f061e1c31681df075f17f463f425b808e064c0388a27105e096c1d78451079e18046fa43af808e0b6e2f685e907e60f5a12dc82f0f0e1e0c316862b00e21f0412d845127f2019a133ca2700f620bc03880470d121a343478ad308a20ebc0e0826904ce065c16d87ef1ab10f3e10086011a710b6e2f185e909861e143c182db1dde0f3c2578bc5178e1a645c543cf9dca1d6477342db8f020b6c5c68bc90d423bba1d7c071144e2b4c22887830f0e18ac2f185e900f61a3c261868d0d121074417862d008e1e041d983a903e200140bd819304b63bd477883cf0eb22f2212dc3b3075e0ea41d0879f04b63862569c5e900e2011c1eb85ed07e52a6e18f81c0944f1e1c3c1862d0c5617b42f18a2690a318dc5d0407b8f061e1c33e86830cfe18b40e1804710a20a7c0cb807a90a339e43008ef51c12150c3e08e56905f1e1c3c1862d038636ec0238e9d105e214474086010bfa383c77f87c1276e39742a18f0490a336ec4288e9c905f36ec74e8071008e0a7c0cb882f10a31a0c2fe8efe905f38dc14f87850f022b4c41784f50dd11cde0208424846f08dc42888791106221445a846310d21cdc3af48278a76317212dc1ff03fa34f2038c5e90bda0fa46dd85db04b6117c54d882700e12a6e6dd8eea8f3b1074200425b84b636ec2f485ed07d2209c77580718f0e1e0454d8071175a18dc5d7425b875201743c387830c5a0ecc315841d03e205ec12d454385fa1a5a12dc5ed1b76017402385e907d2064c12d8e570f3a209c592425b8bb617b46dd846700ba011c0c985e90bda0fa46dd87870f06209c316862b27f2018c677814f1c62096c2a18e571bc63bd43ce8301173533be02e8047032617a42f683e91b82382441383b3075e0ea41d080ef000a395c6778d031b161e7406e89a49b8333bc0cd8e309b77011c3c387810cb519a6120847b110619a26d9c6570ee936c617286fe872305a42e988230f2e3af403f839101c936b61a581369b4b161c2b74d9f80c2363a144c68d051136661138229048a06526c7c38102b935fe17680f09a93351c6a485f09aeb003400b8f609ae31a2c2b284a49adb01ac6b2c0651aab091c0474d51801a3f0a6a6c00d1f69351600680171ec52e4e0fc8b929a5317e46948d41a60634d60078fb69a5317e45f78d2924de34b633f936a9a5317e4690c00d1f6d34761f985d909f5344616f82c89a0f0bec61b4d039b6e36d41db461583f210bc30a4cff8cfe310267ac0d319bb147c0784cd78e7a334634a93b085130a241374ccd8aca31ba661c2a504c132fe12581f49977056c0354cb9869e090c1db4cb38c0a0f5a60cc43f1832199a657c67f0d5a1cb2656c4f701a9103625790fc88131034204900897e71a341428bf29957034c28f84f6992f4eac37a4c938bf24c5a648c3e31eed322e24083d68ddb1bb43af4c898d360fe2620c28b04d9190616380d28c3f310441c461785f6108a30ac6170c2a187c32081b10dca21da62bc00f18ad321e0fc81b499030dec1144c7d8e5a1c9c1bf881898f30b9437e4c77836631ce1f7825e98e3152c2ab85f098df1a2c2534c5d9ce2126262bc00920fd31561fd8c539c8e125a624c39d07560b22623c00920b504be087816d025e17c259ac53d166921d672383fa8c2f))))) (q (q (q (ReplayFast.packedGroup 6 0xf6423f83daa7770d5c12181f0a773100c23e8404a76b105416d53b38cfe1d0c39653a98ea20d349d3c28504dd4e763238481890219e29cac31f037d4e362e18770a70b0a2c34186b4a707086410483b6a6ff09bc16f8270916f175c2ec88b699df11f43458ad30d1631bc67784a4a6f312c424b53758a7632f624b8cbd0e1d4dce1128062a6e313541d949939212008c4c9461f875a05ac1cf816f01a6187c06a536f82d605bc14f82a101ae34c2741ce830bfa39aa9b6c16b02de0b0c06950fd89a60a845b450e383be06f2785c17102d60192705c17102d6366e22880649ae718042fc8e0a9a9337641f18cd49a6f18047484cd987c6007a500c6011c410b5e0b5816f05ad24d672483e319bd1f2e0b8816b00c50496092814b0faa1f2a066c5eb0bba17bc2f28d490962354a00fc17102d605b40b78d1b0006000400f88e5119e23cc500809512623364066810f126a03dc4d7c9af1ba933660b8816b11e605bc46780d5126602f46cd86011b4d2cb675e8ea09403346c00080031b020e9c1d683b1073e280200fcd1b0002000c1d683a707620e7c00f8d81140318046b949c9868a1cf200fcd1b140205bc0b5897902da25840008003165a007c08689bd01ea26ba00fc00300022cb40b7816b12f205b44b0801f021e272407b89af8c02371a4c8c26301a5007e596816f02d625e40b6896119b226bc04c89c5019a271c69b8991018e007c6694d37875a0ec40d549af875a0e9c0b789af052e098c69b86011b3534de0b789b102d603144bc4b898bd61774305860d09fd2cb66718b2d171233640058da699b305bc0b68961075a05ac1d380d501a603344e280991e1626ba5c4c16f02d625e40b68961021a26f407a8dd4965b05bc0b5897902da258408789c901ee3752500ca01003a338a500cd1b000600043008a00958b1a0c1364a01875a05c40b5816d076205bc66c80dd0042366c0698ac51402285c0d2818700c634dc51a4ac582de05ac66c80dd1b36034c01083ad02e20ec404990e3165a2b140d2818700c62e2469bc0531a6d438e0b7816b01a60eb40b683a707620a5c2ed8263034a043459b8aa501ea371a066c5eb0bca0332804c3ad076200140d24f0b84c60a5a782c2e303293c0617382df03293bfe1db830905913bf610a821d064d3be60a78bd31def043477ac58d10f936be823813d21bd0a9e71382a71b5d3bc6136834704e13bbe120847b0ccd319616e851701c61406632807e89fb14042eb84fc9047014c1b6814c8afb11d42be88229dd70b849de4ee985ba1bc2773c68f1dd209c40acc15906ee05742748ee69dd31a3c1be8ddd02ba3b9e2db84a69dcb148428c83d89dc717542f084649dc307ac0f383b68dc30dfc2dd86e10ee920061a988009dbf11442004c8b9c5a322c33c4edba72a322c33d4ed98c1a34f41ed851b07e53b461248d591c5a34f24aac60712a93b36305937c9d97115c2004ec7857e065a762c5b308cd3b061c285c302b93ae62c587529d67120c0474eaf82fa064a755c1a305d20602753c7530d693a8e0df81c103b6075c74ec213076d3a5e2408d59037a075c0ef867a9d13077c31741dd83ba077c2164e878baa10b2742c5b50e421dc2740c38306f207026e4c37b1b9139e61c18db29ceb1cac734c72f0cfe1d52732c5bf1cc30dfc3b84e5d880210141eb83db1be316c46f84e598912023a72bc1df0c61394e2de8d8e98ab14ec62a4e4f879e1cf2725c1bf037a0dd412283b69c87165c43e4e3f8b2621f271dc51909fd38de3e488389c63100431684150cf138b624586789c53181c11081969c4b076c0df442b8a761262213c42b0bc2109a70fc51d0e01386e2df87729b6716fc6d94e0f85da034a706c60d032d378e10a86071bc61e4a704c4d1166938162b08c6e9bf707041a481bc9bf3085c0de4df58c0e19826f8c51b11b51b2e6d886cb0be937b62c484249bd307943cc804b0696042400081349bcb18340e08de3832606f41b982e11bad377e0e08dd7037937761be80d10b7a057a6ebc24b06920eda6e9c5410e21373e0c78dc986e607022edc16b02de176a6e2c16b02da0c7c0864dc182e205ac6ddc21500c52e763048b9c9b6f0ca40864d958c0237e26c5c17102d605bc4ea88d700aa26026c3c68f094535a6316862f06a616543a84d619ab2120433c845f045a09542e080629ab3120432782490cf134f630683d69a7318c467bc62d19e3121c33c4cef8a32335e2dc85f099731a341374c7f86ee16dc085815a98e31a341364c5d811e091c0de4beb8a3a1bfa2e8c5c90b9e1744383836519ad2f8e277868709452f161778700978716ec1bf86e10ee12f061ab86290ea52ec629582f101e12ebe12a808e974f146c29480d8974b14ac0764ba1a76e1d525cec4f507b52e6e35285f4971b15842014b8b8d0a36f25a3c1bd06ea06fa569c5890b1e1292559c2b30329011e0238cb8825f011c0974a27808e31c24aec04717d5236e02388da907b011c41e4825808e2092492c047277517c602385f0876f011c1db433185fa0c04871432f865e0e6419843c989a20f22339c6790ce60924428c1d9037920be2f68b18905b03dc53447ef974a2e9c3828b9e8fdb16bc1b893be8fbb0dc43af47c1800607d23cfc5af06e2151a3c8ca09017625a23c3c9fd017a25723c2c29f099e24b23c1c565021d) (ReplayFast.packedGroup 6 0xb6411e8021072e1cd43bb8a668b8f05c40b588fb02c217bc1d886770c96186c57f8069157611cc58d8361198a38ca1c4c51505b205c40b580f511f608f4010833902c217bc1d8877906ca1cd42318397023223043bb80810b8e11ec3af8b150c6a19da0f9c16b05ea03d40b888fb0a2a037c0b0816d074e179452981f307120b4416e82d515aa2c5c564819d162a11ec30989c10d321ae436b8b0d0b4e1d7445f88690c6e1b4635487548d3317ac1d686fe8c2717ac1d686d10dfd07ce17a80f502d6037c0b681f306c20d7c1b28abb15aa27040c3861b162a1a6458c864d0c2617741d6839f0ee20b1c384c68d0e59184e3b186131df519362ee839f0c991a662ee83a70bca0e7c3a987550e121dd436f93b68c9b1dd43b986850e59186e2f783b10c9a19da0f9c2f501ea05c40b588fb03e60be61208a1e83e70bd407a8a5302d60ce406f85eb02c2118c45982f9159207cc58b8bc50d261aa431b84698e7a2c620f9c2f501ea05ac0b08a530672067458a8469102a118c4598899074e17940f9875506071a4c37a42f982c20bd407a8a5306723a8475e851501260be407241f385ea0ce407a80df02d605b41d383b10c6e2c6439f873d0d32186c3498ac90f021e9c0bc825903e606b41814a6782320202529c16b0efe287e0ce8b1485f30bd40b580f50a2a05c400e88fa85eb14541d6817102d605840b683a70bca0ec40b78a0b11d60d8c17c8a950eaa1a4c17a86a90d4e292405a8a85066a0b5404b8511198e1cd450f819d15220904750880904fe05cc0d54735804208f459680e485eb17941d3816d05f22a543a987550cfe1a4c0b58a0b06c605c447585150bde0ec454982dd0a2e19ec548824108f61cd419b833505ea28ac52485f514a6287c01086f51cee2254145879703ee00a40404a53875a0e9c1d8817903e6069c0c481c08e6b05b40b888eb0482145c16e877d0d261cce0b086c68e13194c9db46f39cd21d4a378c67f0e5d1b1e23188990de90be60b5816d14160d8c28a833b05f22a4c39882dd0a2e1b1c395877b02da05c447585dd02c217bc1d8839f0cf62a44120847b08c622643798d5d0d7218d43ba46c781be3bca17cc73101be0be41c6c72b1de50be639885eb0bba0eb41cf82f90ee21bf433f872c85f31cc40b5816d1416145406f816f0d8e1b443678a5301ae02ec3968dc281bf17741cf870301be1dc43b9860305f21b1c2fa42f981be17941d387030ea605ac0b682f9071a03ec07c870914210e3638185dd073e1dc435c877302e205b44bb838d0de21ccc07b88e308f611cc532864b14b91bc62e5851705ba17941d387030ea620b43bd85390a6605c40b0816d0bde0ec443488970cf61bc439a8547110a03dc471824114c922160b8816b11e20904572438d8bca0e9c3818753105a172c2ee839f0ee618d43b886b9110a0e324bbc16b02da2b9c07b8a66905b05ac0b6882c910b05c40b6873301ee0db44718a3308f61934532473382e205ac478847b08e62b943258adc8b9705ac0b6816f12be03dc4bb438d87160e241c685390a6605ac0b0816d0bde0ec428b8869112e220c33d86f10e66199457280f714c90be638185dd073e037c3b986350ee21ae42f283a70ea605c40b581610bde0ec40b7867b18560be4571892b189e26fc6268c4b0ef60d1416e8517048211ec44285cb0f7e118c0a1813f1307144c08c80e085f305c40b5816105ee0be428a80f5162e2c6447d8983162930ae0b8816102da05bc5318a95152623ac4b58a9105ee0be44c1c77b05ba145c120847b08c6221644c88850de21ccc3324889952603d458b463781ea161458c451582d605b40b7898301ea25aa21ec77d05ba145c21e86f281bf17941d387030ea605c40b5816d0bde0ec44e087070e0a24ac06f851504821fba28ac16d14c617941d387030ea6313c2c2834502d62b8c2d783710ef205842f783b10a2a118c46087610d7218dc3f7c67b189518de0b0816f137e05c449585eb075a11ec2a385170dfe313228ac16b15c616bc1b8816f137e05c449587790bd60eb40b082d105ba0b545fd8c4d17d20674625847b0dfe4f1c35c86d718861d846228505111106762f783b10cf5037e2f283a70e061d4c0b5816d13821c1c3828a63189e16141a28ae30b5e0dc40b789bf02e224ac3bc85dd02c217bc1d886350cee312c31c824108f618dc3f78c3b1856067422f8465009a14542e9881f0a8e1e5c3ea807f01be053228ac50b0a2a31141e58c2e985705bc4df8171125605ac571816107620e7c1128229009a30ac5fd81871676008416c8e3380fe1e5c40e419d8bca0e9c38187530e0e1c142f783b10c6a19dc6258171125609043ac816b15c605b45318c4f068a0dc40b789bf0ef205841cf8e330456060c0ce8b3b030e2fec05d82d108d2202c154419d8482008416c819c9c6718d42f783b10cee312c70582150c263ad400d8e32985702ec1688c2b02991c1e0b5816d0e161c1c417470582d605b4382882d905a2ba2683c1fd1a0d4f6616f82ca81670bfc2a08b830eb202ca9eac3830ca608ac30587749b5f36bc86653cf861209ba133d3bd04cd38be3e180fe81570ba4055852501e133ae675819b1c5d4f3610a8192a797163409b40d181a216f40ad40498092390a9e3c2eb0d561c029e1c24d011d4f069ea8df119654efe1618e28a77b)) (q (ReplayFast.packedGroup 6 0x30c6da41f781be0e9c2f28e751de5051e0a2816d023e04fc07d817102d603e446e819d141a11ec120877f02de255c06f85eb075a0e9c2f281470eaa28442bc833b03ee27041b282f50a16145c5048a0f0dfa1b242fa42f582d605bc0b689570bd6058440f8547116a0b4416e875d13fa283c35c8c7883ef17941d387550c99067e0b6816b02de255c2858517141207dc5074147828a05b408f813f01f605c40b580f911ba0674506847b04821dfc0b7895701be05843498147142215e419d873d116221a4288850b0a2e281c5048a0f0d5607dc4fd89c105aa17420a3c5e5074e4edc3a94145823e04fc07d816d02d603e42ee839f0b3a168450489c105f205b408f813f01f203ec0b5859f140a16844e083a70bca19440a2833b066a28444fd8b9b0ea9051609f811f01f603e40b5816d0b4227042cf8a050cae27e41b0863502de255c2ce8a0903ee283c16e817111ba0674506847b048205846ae413f82e205ac2f783b1027e23c40cf819d023e172c0a289770a2e05840b5816d027e27fc2bd814705ea27042d088691106225c16e817111e22b9437a85f70f9d0bd608f85cb028a25dc0b5816d027e27fc2bd85dd02c20e7c17a833f0eea1ae421e433f8bde0ec433d816b027e18d40a3811f0b9605144bb851702da27fc2bd816105ea21a44418ae5110a199a17ac11f02d604fc2ee839f0b3a14dc2cf8ae115ba0cfc328838906be0bd43b8435f8ec60d7a1c4c44f1d910d7e2f585dd074e179427b868b0e5a050c252433f8bba0e7c17cc7750dba0bd636c85f4828b051c0b5813f023e05b417a82f9028a16742d08ae103ee27020a3c16b027e17bc1d8877f028d0be60b5813f02da27fc08f85cb0bd60eb4288850b15be2b840fb89c1033a221417c86ff0e024f1c36b86a715862b2c416833f01260b541b5886085f305ac0b888f102da27fc2f785e5005200b42168ada85eb05ac0b888f10bde0ec40cfc47b028d051608f816b02da04fc4ff857b02c221a441088b1109e05120a3c67b15c9051608f816b02da04fc4ff857b0b96037c2f583ad028a1a4c380414582d605b44ff83a70bca05bc4e48ae90eaa1a9c3548adf016a025425c85f91b1904fe1d385e5027e1bcc09f80df071905061d385e51ce904fe0b6811f01ee17bc1d8813f0cf6299209fc16d023e03dc2e580df0bd60eb40b5816f027e05040a289770c2607dc52580d70176370c3b186fe828b05c40b680f711c628cc029847b0efe168c2e581610a2e051440f87d50172208a0a2c17102d6051432880691aad050608f80f702da04fc519817111c6168c2e585dd074e17941cf8775028e1ae44bb8517033e15e453487550d26051477486dd0dbe22345308a4b0faa0324411413f827e047c2d180f70b9617740b683a70bca0ec41cf81410eea1ae40a389770a2e067c2bc8a690eaa1a4c0a28ee90dba4f5436f888d14c2013452587d5019205320cfc11f0b9605c40b680f711c611ec2d181610879051e1cf816d01ee172c1d6816b074e0ec40b7861303ee292c06b80bb1a0505060b8816d01ee238c23d877f0b46172c0b086350ca6195c52e8055028a05044bb861303ee292c53080bb0a1618820a0c517028105160b683a70bca15e42ba8a6914be050e3518754828305c40b688e308f609043bf816110d2220c333413f82e205b408f80f711c6172c0b5838b06e2050c09f836d06d227045198a4b0c36184c532897708f60074632411f833e17bc1d8811f0fdd04862d787dc823f05bc0cf89bf05ea313428b82dd05f205b45318171125605ac57183ad02c20ec4120847b0242047419e83410236047c5f48b7318d600849c58b3a824305bc4df8171125605ac5718143027e0db41b48c65173e2fec0108eeb167504760a0847b0482151c1cb811d02421ddc3d58513027a03820a0c241028e05140a083970eee1eac4c142f585f2067c0b789bf02da05c4495816b15c6037c2f5838905ea0b6416882d516762fec5f4819d0c26312c4e0847b0b5e2f140b789bf02da298c0b58ae302c21a4c35586a9188617b42c085111c9d0be60cf816b15c6037c0b683a70bde17941d8877f0ef21dec6648c4b138217b433b864517410bd60cf846907120bd40b789bf02da298c0b8892b02d62b8c06f85eb075a05841cb93b10f561a541af8b3b0042216462182f90e010d7e0cf846907120bd40b8892b01be06741af847b189511a60b58ae302da0dc41b489c10c262fea1c4c16d033e298c0b58ae3074e179419e834517d21b442f6435f82de26fc0b68a6302d62b8c2f58161072e4ec43d58695178a0be462185810a2202542a3814101c10be634986a70bda161439e42f582e224ac120819d1895067e06f817102d605840b6851505ea03d419c88fb033e17142e785c90a22142c28b8b07161a2c5c0f981f713820d7c1c482f908c50e262f5816b05b20b545558ac90d562f121afc5eb075a05ac46088b30eba1ae437e86930d4e11a20fbc5eb075a1b3c37f41f382d605b41af836515aa184c4e0419f82d60bd407a817111f60ce428a80df075a05840b683a703e62aac010823d05b20e244e085c7162a1dfc23d873506be2b543098b1703ee31ac040809101261ea456493ab0e521bd40cf869302e60a720fbc2d9047a00840b5816d074e0ec4014802b02321e0407281f70f7605cc3f1819e8e6b) (q (ReplayFast.packedGroup 6 0x145c4e085af023a0d0419e812302360d145b98be9189e1ab43148c43186a0ef42be883709710476049816b03a62b8c0b6811f01be14dc9d980f913820dc403c851302de26fc16e851702e224ac3be869302c204745b982390d8d047604981d302c2047c0b58ae302e224ac07d816f137e01e4289877d05ba05b406f8537276603e44e083710a2e047462585af0d26184431286270a8e30d42c2874108ea0f3a0e9c0fb00f2024c289877d01be14dc9d98693023e18440b8816b02c205b42f783b10a2a03d419c82dd11f603e44e0836503e617440e985470e0e18dc4e488a7116619e445a84630c6a08d43af8abb0b56356457f41d3823e024c0b080df0c2201e428980fb0672145416e817102d603d447d816d0a6e4ecc07c89c106ca07cc2e8877d0c46189457c8781009600b411c8d2b103a0c043f881d283e71df4120847b0fad03ee03c80930a261df406f853727661a4c08f817102d605840b6816f14c623ac4b58a0b0a2e0b7407c89c10b5e03ec19b833b066a28ac54a8a490c521ab453d8a85192e15f207dc1f302d605b40498a0b023e037c29b93b301f227042d78a6306c601e4289816f12d60b7428b817111d61df4349861102c209f411c824101f628ac2e885470c4e1cec53d869508ea160c410427d8efa1cca0f9c16b02da047c06f85372766024c07c89c114c6282c1b180790a2605bc4b582dd0a2e1df4349816105ee1c1c36380fb82da05c44758a63023e037c11c8241145618942e840f98bba0e7c07d409381be14dc9d9811f0bba05ac0b6839f012603e438589c101f71dcc1c4877081f3037c29b93b31de5024e03c80df0a6e1a4c08f861102e205b42e589770a2e0b7404988e301f203ec52d86f5111e225434a81490f9e2994311882d0af21ce207dc16b02da27fc2d1817111c6172c16e85170efa058423a857701f503e60b5816d012627fc2d1817111c6047c2e5807912ee0b7428b877d0a6e1a4c0b0853301f2296c23a80fb90d2225c37a40f9823e14cc0b5816d012627fc2d1817111c6172c03c89770a2e1df429b869301be18440b080f9111e225c34a886908f629943118627105a28943a040f9823e172c03c897705ba145c18185368127047c2e5807912ee0b7428b877d01be18440b8816b02c203dc2bd88f1012620b407c85410a7203ec56d862315ca11ec43587ce81f711d401688211066104a07cc16b02e223c406f853727661a4c08f861102da1bd444a81490f9e2b94311862500962b6c3c0802f1a55024e08f85cb00f225dc16e851701be14dc349861110c501e606f853727661a4c08f8611075a05ac0b683a707620e7c0b781f301f2172c07d80f70af616744e08079105a1c141a28739115a202441b809315be144404a8d97097202d430082951c2d024e349816b0d562b0c04982d504fe1804752407982d605b408f80df276603e407d80f70b3a27042d0877902e223c42bd85cb0d2605840b786a70d5202d456f8ac30a22025416a807881f7047c07c85cb01be4ecc349861102e205ac0b0816d02de238c4ff859d0b4627043bc80fb0d4e1aa405a8a5f148a15d428882d5012e01e66cb85410a7e361425b814510aa213c67e87bf104201e407240fb82d605b44ff83710b4617ac1d6882d0e0a15e42cf873881f3037c9d98693023e18442f583ad02d605b407c80fb0b3a270438585a106ca09f4508833b0e76167e45388b50eba1ae437f427d82d605bc0b689570d4e1aa405a8a0713f6025c6cb41f38bd60eb437f811f0b3e173c2e8877f0a2a037c29b93b30d2605c40b5816102da17b407a833911f607cc120859d1382184c38382ff0d4e1aa45838ac9012a0b5413e461382d605b408f80df276603d42ce89c103e60ce435c85150d2618440b086130a8e18dc3a088a7116622d4231875d05a2169c56a86d71619184e0b5816d02de1a9c35480b5160e02546cb45ed8a6e047c2cf85cf0ba21dfc06f93b302e205b447582411de605ac0b6811f01be4ecc2ce89c114160d8c28a869302c20bdc38382ff0d4e1aa45428a4905aa025c13ed3b1273e09f22e7c5cf0a6d17460b5816d152203d458a45cf8b9e1a622cfc5370d3219f42cf85f48b9f17bc1d885c78cfa36f433c459f82de26fc0b58ae30da61b5462280d7017a36d22cec5dd073e1dc4366881a8a27047c2898c4c8a8f047c0b5816d105d14de77685fd1d2906ee0ef81ba8a2705ac0b6888888d305ac0b780d4887b182c2fa43978e5a1cac3428db2871b077c0df438b82e205ac57f894100a62eda1c4c60310350d7e2ff8dc6867f0ec41cf82230c0e08a217cc2410cc9067e9ce85f4833b090423d886c828f1d643624145883a100a0a1cdd50bd617bc6a4814187d6007a09fc43903fe0ea206fc0df023f05ac0b681111bc1037e2f583ad02e205ac0b0816d074e17940b780df023e04fc07d80f912ae23740ce8a0d0efe11ec0a281470c6a050c4e0814106ca1d4c3af8a11117222d42bc833b0d2a207c39e85170d261c045074143828e18d40a2816d023e04fc07d817102d603e446e819d141a11ec3bf8161074e17940cf82f91dde220c43485790aea28440a18a0685f305b40b8816b11ba181430386530ca227e40348a0500ae0bd66a581f7803634ea0a3c16b02da047c09f80fb01f205bc4ab85dd073e051c0fb87750dba1b7c06b8a0913fa) (ReplayFast.packedGroup 6 0x39de0ef8e758e8618b256ec67f15b939c6300923c9cd310d47044e4f8e62070c3184c5d8cfe317271bc1df0d4138ce2fc933a9c370b0410e81969c2f13441d947d180064062094c7d10251383e2fe933e94cb326c42d825f14ca1c3a6fac67d08792cee64d8b3a8ff30bfc61447418e82080c3fc88b28c47188c12d4df18e8618aa6f2c6012371378e300921e83c7078c18681be9b9f17f430092229b7b14f41fd4db58bf24afa6d9c5f923d136362dd876c9b0b11741dc822107ae146c22383f29aff17cc3a193b30e4e34e41ce88189abb1d640674d4983f21a72677c48d07e5335e0de82091a712026404871099930d343164add8e862b72663c5fd26b133161798be0992f0e143ba4add8d6a1ac43268adc99130a9426a861298f31d2c35b4c6b83fe1a72632d39918512aae3a18aab276531763a186b498a717e49b0488b8a76051c4458498989b102c8064c458bf24d2a621c5f923452dbe0598b6f076531062b58078987717f49614c358bfa4972617c1df1bf130ae2fe924c97f717f49a64bc18bfa3f825dbc5f92511130e2fc8fdc853317ac2f284c305312ebe09e8102974b17e49ab4ba1900a2cea5cdc60124a52e4e29e8c530d312dd62fe85f926bd2dce17f92c8967709840628102965b11042268ae70be12c6e2fe9138963318f43884b178a760bf43c74b15896a4d22586c7310c612c1e2fc913695ff1b9451545ed873e17941d3832b0bd92ba62fe91a695cf10642a8840295cb14f493f4ae184f6174256fc7310c592b7629184c495b74ddc0e1885495ab17842ec84850ada0ffa39ec4d50e7a330a3cdc2170af51d863b0814d0f362302565c54107f10bde35982f70d612b260f081b89587121476c4abb9e02011a555c725152b0de43ba4a938b2a10b22cec45d04421672548c2150af529ee35a86af14d30bac5f54a658e622992533c2fb05fe4852532c2730d69298e27a83b892530e0c32b8e1a90f70bec29e8929099e0f6c217887b17261e3a530c42f144929760048f5894b70a7c7064421883e108224fc5f1144e12f424f4a538e7e3c0414b4a4b88b611242f844f189e2116c1ed4a498ace0512519c3f91c6e040a471c8e304c1287e13d8a1e945714f4425883916ea21ba512c53d07f6391c9bc4a1f813a02fc12e4a0f8ace100a14cc16f074e05b41d682990169188e73c85670c451fd60058f2a8fa31fd43e84a0d85e6108a430c45d04422554430806691171f9c44547a7880a1e9c2014a0b80163ce22e7ce0b0b9d27fe2288e0b1cb9272620289c9080127ee17f92b293930ff469e8df10a6d173e76f84511a7a173c29b49c18966125a1f7c2fb10aa0fbc13c498385fa06d24bbc3c710dd151629e8e71095e15124b5c1d1036525062e0815a9257165c09948fb8f1a1fea478c355037d23ae25884af22711efe3df88b291c7040c3e38802912f003c00c8f60912b003c00c8f6c911f00648a248898ace1012417c00f105d221625d849e90db07e40e9486ba552478417d92dc90c7065c170819290c30944419485585f606ca427c2b3032d212610a81d29067064c0cb82e1035520be00c8f5e905b12c47a04829818a2da2411c2a527d9207616181949013201445247f1864206fa3f7c5d50bc2117a3f6c00f00323d9a3f1c38102b51f7664488288faf085c0cb47cf8a321312210c4210be11eee2d98da48f73133c29b4417882e17c422084008f4f113420b420f841e06423cfc51909991e0620085b30ad91df62f084668e7f0d3c1a381be8b97058c2e5473d949a125239ac37b008d1cce2f384fe8e0f0424383441b86e60eda20bc41708351ca60cb8bf103251c2e1b983751c191c1e1a581348e0b1c6c1a687508e030bec08046f3880a4ee466b46dd8562383c0ca46d98baa175c26646d18bc2179c26646cfa0e241d421a906e8d93416482b82fb20a11ab625186ad094d1b1e1c0815e888f111c335859c811b091c04646ad8b0e1332355c3830ee51aa6086856e8d4f085c6fd41ef83de07a41db46a38a7a0bec4a846998a7a0fe233bc44f080a4f042004667857209b2329c2bb04d919362c3858f080518de1518b688c53137c25146278ac22e3467784048c4b0c7c13744cb89ea0f62264c4cb0bbe1322311c3250e5d186e1308711053e1d5c377461385fe14fc5b4441b883617c22f6c56d00f1174617f853f12a1173e6f884048b971de43cf419d82d206722d1c3731dfd16860b187ec8b3f1a3c9d4459d8c0a1972169c34505a5160e1098dce8afb4f0c62e457b9bca38322bcc77b0f710be623d82f88aef1a3c25345759bc638a22b9c2171be915c62c2873e8a8f161442440f986f203e2068c37d01a101261aa80488a73148c9e345378c1a0f6a299c3852719145630683d88a27123c5d7447585e22e92209c3791d090d962ca8bc086c714a46bf433d8d1e09ba021c59300850cde3418c40866b077c0c081bd1dd609b2181c195032e068c0d08e9c85ef0d5c16ac5910ea509fe148818084fb0c1c9c142358ae617542b841f38c0e083c0cb41d38c160b0c0cb41618d120af413641238d061aca08fc58b0ea10476121822282370d3438c875081f7061407182a910161ed207cc7210b6a1dca06fc60907d1024e2c2874080f3047c06f817102d605840b6816f0a6e1a4c9d980790126144c3be80fb03a62b8c4df892b01f2)))) (q (q (ReplayFast.packedGroup 6 0x18d4026846507620e7c11282d70c3e1af437e891d07162adc19180131c4e38ac29d8e3c956f004c7138e2b0a7a372a48ec5dd0bca15ac19185688dfb17742f28079197215a235ec17f28090a9e1cf85dd0c6a1dd443285ef009a11941d88225280a17ac1d6816b02de0b2c15389a7156e2ef45c780bb1b7e367435e875905462ee46e18da319fe1bf2432c3ad074e0ec41cf891c854f0eb41cf82cb02e205ac21c88651dae0a9c5cc491d83fe080470c438b82e205ac48e838aa84310d421c8d4aa80b505c1d883a703e25014a108ce2a84717fc74f5421a842003c746542182e205ac1d8839f26d617d47108605002608940318d46a83f17740b5816d0bca043c08683250ad131061938c40a83b0b0c27b541b802a39b2a0cc17102d636ec2ee85ef0bea4dac3038466a82f18047034d7383ca35ca680c0111a01505601388d4a82700240098cda952f05c40b58a96a82304342b6540f88ae0892a01c0790bd617740b583a70bde0e7ca01540d99f2002c6e1540b99da0f8c7584a97956a2a5ca04c91500b223ca54bc17102d62a5aa03c5dd02e205ac2f7806300ca088422f5405a80a17740b5816d074e17941cf812f0e461a2c19486a88e4717740b5816d0bca15ac2b48723021904be2f585dd02d60e9c2f7839f00f204bc19354058bd617740b583a70bde17941cf868d0d1e15a403c9403825e0cb2a00d4011abe34ec0fe84350751500621b813f075207ec71a53ff8e4617ac2ee816b02da0e9c1cf816f26d6176c193878326da32b29fec68904d94a0e0d1828125054fee2dc84faa7f317cc0c5826ca7ef4fc40cb8381076d4d2614581228eab1a3c1bb93488a3315dc9d585190b7213fa3a7c74f0eaa152c2c893aaa7eb13fc3564e1f8d1e4fcc32985390516387c6c353f38dfe2fac29184a2a7e306541228196a7db1d3c75c8d910ea54a0e9418194826f16641ac87510006220409b53698a364da284bc251011d42468489097086a423a8d8c30105fa46c29f4c5190b2217c29f3c3530ea14f9606c815a9a23098c68847158e2a1dc29f0c47d084a109c2ca862c86170c2c65c443f878610fa9eec2470cbd4f662438424a7ab122421253c7849a07c22cbc373059500fe01f8596858b0b14164860b03254ebe9d78793109e0c7c16453af858a0b2c18f8a9b275e011c0df4e2f9c5e21129e0c4d5092902c613193ab0162044a9d8c35110f938fe1a88e3e9b2312f48d1451f85c6147a20dc2df083531ce17d8c7310a92f6630587f1841a2f6239ac2df0fe21cd46c852878e864ecc39385b50b0e15aa0bac2fb0fd6200c42a817504bd2b862598ae090e3190c3ac8870a4f7087c76352578d0609ba8ebcee10fc129de2f981948a3f147c53b51bda37a475c29e853f2629475e98e8541261946f68f091d90a76475a8dbd257237a46dc29d91b4a4af495c2a0853f248d471e18982130381470e3cf93aaa3830ad40c74ae595ca4a1c8e1854124f52b96572853f0a764702572cae5238d4eae34784a48de7193437947b198521ec404f53a98b120ff42b7539f85160602438c71110b621c29a5d34b04694e2e15586dd27164a0a9ccc6890576182c377538d8bbe15a2942c3a127b20cf2878c831129e190a478c8f102191036206926d24e612cc878440da50a103487a5285896a12c4942538b855a0ba4069535989fa13ec28d83d6a69715b42c484008cf719ec32f534986fa09c24a0c0631282019a99dc68f04d94b262478678a50717cc13648c18d121a343b74813902623022cbc597026d49fe15c818e8147028c09a525d83ae081c0de51a38d02129289cc67f0d6a1abc29382eb0dfd027606e809ca18f138c85ac0f101a541d62f98403094a129c2c786f38a321bca838c40b07f141be245862a8df31be429580d901aa0df41635051a7724f142024f6785be0b9435842f18a560bc437f4ef383f607fc94146238c46222276dc60910353b2622888889c374ee42cb842c815b3ae435a4045808a02b4721449f8d16127a56ac47f15a921863028860833b1dfc0ce45a18ef21682169c77b05a537063058e1a8faf181c3eb46538d0e194a265c609099515d66e08574846f1dec11b47a7883a37a40a24417882e15743d344178f4e154420b40cb8032032a6c2c2170c0e064a5f8cb5d279a1e4c427837317e132262fc90b4895f3a5c32d40cb9ece3bbc2578eff019634b454880110b3b17f486244af9dfe18342578ef310f64b1c2fe8d2d258506e6306859d12aa36141298eda81973bfc25780cb05e606e43068ef3002243220dcc60d042a4f340dc824b02f620ca257cc8920a23b2477f92b5269e0bec39e84af1a5a4d32644cc8920a33bfc306881b17f53b267648efe952337045484ec99d92004454890b699134d3c6449350a033175c2b5500d86920c9a414c7430e49032e29e882902061f0c3ff884504c2032c4374829818e20a27b3ceff1ece3bbc00885cf0c1a17f486390c509aa0a9430993b721913d9e77f8eef00223d9a7b6ce11000a364a7b3c5cf0c1617f440d90c49e933d240028f829ddf002c7e2484f8c1608546e0884f1ddd3bfe00b8efb80163e6a449c2a111253bce29e82ff14561f245d04eefa79a085470d8dde9dd3077c0df862f0c5a106408d4ea188a20f6a61cc43518720eec1fb4e9d8e8618c2742c60122a539e631586450e49) (ReplayFast.packedGroup 6 0x23a4432853d1da6382c0018d631a4e01bc679486582da05ac503817111d217742f28a850ad6382c0278d628f8312c474f40f584b20e9c1d6829b0bca17ac26380f5096212cc74f40f582d605b45238ac701ee03d44a8420182d605bc7568201053e034a100c20102e205ac3e08d531c1636ec03181271ca207e450647c1801233a2391d3b707e10a6600282988bdb0fc421ec16b02da0e9c1cf8db687e317742f6420184b2187a09fc16b02da181416b8723054e302c62041278bba05ac0b685e5173201e208dc16b02de04fa066c17102d6033408d8127006223bc02c890e824f05c40b5816d11c2016446e411b82d605b40178055005a27da066c0cd005a0802066c17102da244401888e680a3033408d8127087a0142093c6870d0a24b208dc051019a182ca0282bb024d0336028817102d605b4066811b054e1aa40318065021a043c2ed81f9085e0bcc29783f10f1e36840058cde87e305ac0b680cd02360a9c087852f021a0bcc028817100c607e4a038da31c9a3b5c9a88d5d1d9d0cfe19f8bff017a2b3219fc0c301762bc208dc33f0d16046c028433f80a20334a0283ad073e0fc4a03833f0c1a0b2409343f180a22adc346811ba6d60334a038050819b01440e185eb0bba0e9c2f785e5076203342ed87c10c1a219427d8537085e1194449807905e6226c5dc81f5182e1bf470686830236193c315840707e239f447bcd3f0012337a449c5dd0bca302c2b4486580a21f0430687af01991f0602880cd0bb61f04669800f1b511f06a0280cd000a01442ed87c10bd6177427f85ef08c200646728d4b1d7e360c75680dd09aa362a3e0c0cd00a217742f784610d1e176c2f585ef07620e7c1f586fd0452047454b843a8dfb181c2fa443b9a6210de0058cce819b01442ee816b0bde05bc35480cd067e0b5c345846101a617d40c6843687e3353c0048ce6867f0144354816b02da310408693ff021d0336a028051075a0e7c16480cd05431834093c17b0329033635481c3019a07e419f80a5024e00640078cd2824f17ac2ee84ff073e0eb4164817102d639b46a58ebf1c923aa46d48ead054a135409382a0819b17ac2ee85ef08c20e7c1d682c900a2065c1f88607019a10ec08e8a96887717ac2ee84ff0bde11841cf83ad0592353c6988d431ace357ca108b76819b17742f78461073e0eb41648e6d1a963afc7248da91d6e033415281ff171d10de2f585ef07e2047454b8d5685431a5c0d882f30fd601e49c38c20827f0af4069411da8163a52066c0cd1d52508475b40cd886e10ec7674051819a17ac2ee817102d605bc09f80510542018c7858655023a034c06a82bd0f5e13da08ec13f02e205ac02880631e16195421781f9023a03341d6816d074e0ec41cf86a9014a3104086810f05e614bc3c78e1905eb006c72442a1819a0a8471180191b390a8606682a1002e36a2150c051023a04fc0b8816b02da0e9c1cf806300ca07e432a842f054201e4087832711360a9a150c5dd0bca0a8415380a50ad50a86297816b02da0434179878f1b420a843d786fc85430bcc297891d1ca243f4720405180a2047671380cd00363aa2028d405019a0e7c08e85dd0bde118472a82f500a210dc0fdc0131c4501460e181fb054201441d442a18402000c449420182d605b451c8053140907ee0e1817102d605b448c88f711ce07ec10080031a16102c710420182d605b473e82f301ea04346e5413f819a50142ee83ad02e20e9c2f783b1073e117c1128f0b0f8207b409f8e4d1cb6386469f8d0d2842080448c806f19bd04fea0287c103da17742f780cd08be3c2c1d8839f044a070c0b8816d054204fc4328eb71c6a357c691843703f632e2432c13f07620e7c112817102da50844328d3b19f607f465cca39005a2462432c3b1073e08940b8816d10ca28e448c8893805a342c00d8d148f830ec4a0283a70f8104fea008d4b027e3ada150ce270026353a066c17102d60ec41cf80cd1b464dca066c89305420a9c0668c0b1a5e357a449c2a1054e31043458dff0542310416b80cd0386396c71a8e7f1bce224c6dc42a78bba0e9c2f2839f054d0a8606682a11b7e33fc30285f50d1e32e26dfc2a1019a50141cf804d023a004c7138e350c0a0e7c00283a707620eb46bb85dd0bea226c64c868f0d061dc471e8e2b1c721984259842f18a9305e2ee85e50c0a226c2fa856904d201e2150c0cd0542305c697c0131c69305e37e860519710a8637e82a0925b17741d385e5073e0ca42b480788543033467f94050386368c69f8d4f1b46354c6a18d3b02d605b40028d2f1b7e0a849b78c170d2d0a8626783cb125a0a8c1508d67099634c26dfc60507b6133c49682a30542359c5ce8d30925b3a6c4968d6b1122358a6d1c17102d611740324cff82e205ac1d8839f044a018c6af4c418bba0e9c2f2839f188132e60b5816d0e47043c39185f4977317742f2856928051bf60b5816d074e0e7c3c18db6854f0cb42b78078819b070c1539405000a0ec41cf8635044a05c40b5816f00c634fc69d8d2f03fa06c43f587e7002e34c416b8d5301aa133c0668494854f0a9c3048c990df92e66086856a956f0e7c2ee816b02da0e9c2f2856900f2043c19646fd8d520a9c35ec60926f90a9e2f7863507621af433c82a68d5317740b5816d074e17941cf83290d5201e235ec5dd0bde)) (q (ReplayFast.packedGroup 6 0x2c6704269854e0e9c1cf8329044609a40088d431c1600647364269854e088c134849d802234fc705846980323922134c2230d0209a400b8dcb26d6104600c8dd884d30a6403c852f044609a47528411093a11a4586870e882300a41d383b1038607c43e680050fd636043e38c2884d30a9c14c822300f214bc20885db038606bc13486558f9a187e3f587e90f8e2cea2edc29900f214bc11186310e62176c13481ae8bb71c3c24ec8a3114a1f1c5d0441180520e9c1d881f50822088c0088d5b1c16006475a4411882207445b84469844605ac0b78e9903a21a5c55780bb13390bd600c8d1484d3088c134860d05af0064761429985f60bf46f742698446005c71e4223803e0eb41d383b1073e340a100c4eb273107ee34286ea83ef05fc14b41a5889e08aa0a0c01f1a8e00446d3413f802e388207bc17102d603dc6dd800b003e00346ce412f8d1a0c841384127803e002c6d440f7803e334c0b8816b1b76005c66d404f805217ac2f78140803f007c0278eb0803f03dc6ab801f0bb6504a07bc16b02de007c06980d505ae3c2c1e88e0b024e09a42fa40f58c02508a027c00f003e176c00d8cda803f013c670801f001e39b200fc04f08d2007c027817102d603d46a18dbb0c3e03da07ac04f003e03d46e8849d283d03d607a85dd0bca03cc24e856a81eb013c737801f02e205ac0b781dd1ba203d470e8dbb01aa350c267812f05ae39cc29e886f108a1a6c09f8e7f042e0e2c2178dbc827f10e46de412f82d6013c07a8e1d02e2007c6dd941b1a8503de00f85dd02e205ac2f78f0b00c6086c22f40f5809e060c30f801b1cd9007e02780f501ee007c0978d0e803f007c07b85eb0bde0a6200fc01f02d605b407a810f0bb603dc0fb805102e205bc16b80d5099e080409f8d0b1c56012c20381a4827f05c40b6813f0096101c0d2800d19d1069659589ae827f003466540f781ea01e41d3839f03ba0c9c2ed8ced03ee195411183b1073e07ec11281f7075a06940b5801f027e07dc02880f502da043c7858da3003610bc70081cb033603da111c3b1073e07ec112813f075a0e9c70c8da305e907ee0b581fb027d03de03c82f302e205ac0b68b231542285447f802d01ee39f46ed413f9aae007c37183b1073e176c11185e50bde00a421280510bba0334230813f08c907de07a807902d605b41d3839f03ee176c35441f782d605b407a810f003e01441d683b103ee1c8e0d4818083ef0e9c07a8079073e0c9c0b5816f1321047659289010046262a08dcb29169a0164556401f81ea01e4371816b02de034c134826301aa046c1d8839f03ee176c11185eb0bba05b41d3810f065a100c2028723089e13dc9d5801f000a1eb480487b7023a33b43c28e390bfe37ca3c2c17102d61e1400d8905164a2a940298d4a8f0b066c703401f8bd60eb42f785e5099a1bfc9b4811d003e00a421687430d611c8e07a807902d61b8c202816f01a609a406a81f70bba17bc23383d10be91b8e07a807902d605b41d3839f0d53043c19341f781ea01e40b8816b02da0e9c1d8839f00c6019422b82250bb6043c77e40f582e205ac1d8839f01ea176c0fb86a900c6503c03246a981ea176c3548013001a333a354d4131a7519565008df2819b05c40b5816d019a245c3208b67005628da320c05300ae2bda0fbc0f50bba05ac0b685e503ee15ac9eb856885330fac08e801e83ef03d42ed81f70d1e0ec41cf87cb044a3c2c32a85f483f705c403141f781ea07ec07a82d71a96176c0fb41fb8bb60b5c00a81fa81eb013c07a8641053239aa320c5630ace17b224ec04f05ae506a14cc04f1c8214bc73780f50532343c2f285ef084a01440b5816d021a1aa4179871b170e18c473d429980063652037c5eb0bde0f0403740f5809e03d40278299188211a67058d430012338214cc04f05ae03d6736800f19c101be1f58cd8809f01bc02782d71d6101be027829902e205ac0b7846901ea034c24e806f00c60fc60c685f486bf01440254299809e0e7c1d3825900f20774195832718de13bc0378259075a05c40b5839f02de36ec32042019a6e380a0eec16b02da043a07ac04f04b20eb40b5839f02de11a406984ef058d01be0078015199d013e76e81dd040203d4027825902d605bc03780d305860a641d683a707620e7c00d8d7683bb3bb407ac04f07821c8c0ee936d009e03d400d8e2a81eb05ac0b780d301aa133c14f80f48403013c1e0872283bb013c1e0872302d605bc12c83f101a6035437193b6809f05ac0b780d306be013c100825902d605bc14f872301aa133c37181dc8e4717ac2ee816b02de32b21afc04f040209640b5816f0c3e034c06a84cf053e0d7a263cd8104ee37f207ac16b02da03d21afc60d04b207760b5816d0e4603d60868abd021d013e12c82991b1208040b583a702de013c07a827704f6384400180d301aa0a7c2678cf30f821254425880504c20bcc77c80091ac503d6100816b02da05bc06980d5053e133c12e88030fce1264297810e80df05ac0b780d30f0a0352027c259074e0eb414d85e50bd6131c100817102d601bc6ec8deb04f612cc4908ac7009e0d7c0b8892102da291c2f785e500063414015802d16da07745f6404f9882382c0278d3280df080407a827704f6384475d806f0232000c693406f84f609dc70885e50bd6131c0b8816d0f82) (q (ReplayFast.packedGroup 6 0x306060840b074d03160b5816d0f06507a060c22300de03dc02880790172017602e82f480f305b40b7896302e205bc4cf802b11a101760b8816b02da0174501802b11e901760b8816b02da00c401788dc803f03cc02785dd0bca01bc1d3805d05e601e42b580f70446002c66f82f30d16088c005801905f6007c9b58ce4803f1a2c1118017003e0e7c1f88e1d0bb64a1202ec17102da01bc07b80510096088c005816b00c60194217805d0816332a02ec1f90446002c02e8cde80df088c0088436809f05c40b6804f024e01bc09f80c107de088c0b8816b04f103060b8816d06be3432037c0cd1bc204fc06682a700de049c09e817102d636ec2ee85e50ade06940d680c50bba17942b7822302de005c7158ae5165603044e740c582e205ac6dd8223003e0eb41cf868f094e005c1f880c51c7a13ac2a082cb180906b60378127027e0334153813d02e205ac6dd84c704450696111840b098d04f6111813d081612d209ec5dd0bca15bc111813d035a05bc1348d4f1ad606942a089ce834b088c6a78d5301822caa09ec223096a17742f2856f0d1e129c111816b02de04f40d282691a66150457c80b9139d06966b580151bfe3b0a09ec5dd0bca15bc111816b0bde0e7c3b98465034a35ac7818def087204f457b41a5803e0ec41cf81a504562e242fa41a5834a34cc6af854118f631d431e8bb2834b05c40b5838b122e150432086591bcd033609f8127009e01bc2ee85ef07620e7c6e28e6700a2393420581a505ae1dcc0ee8d3f0452119406641dd9b8a396c72685dd02e205ac2f783b1073e0774785852f085e117c1fc883100c6253c0fc82250c86080473142d7827e0b5c6d1940707e10b5e027806f1b8a23da0d2cdc5156d04fe027806f027e371472a413f809e0694705813f044605c40b58dbb08d104fe09f81a4835b004469941a5844601bc2ee85e5080615b4008843b044600440a080171a750506347936a824f013c0938e44827f382c1f84127844605c40b581411b7604fa027c127035a013c0b8816b05ae0a9c7488269034a351a17ac17102d605b455889f7005a23ba093c04f00de049c16b826905ea0e9e673800b04450bd60d682a700a2102c22783f7074e20e417a86e5190d113e0b8816b085e113c0ee80690a5e07e43c59070889f10dc11143a782e205b449d8b79005629e217ac1ad00a205c40b5842f1cfa074403185dd074e17bc2f2846108ca356c30284cd0be90b5e111801100de013c16b82f5080206d43f2894f0bda113c24e45ed9ad610bc2ee85ef08ce357c3218d670bd71a242edc6090be90bd620082f50446113c008849c899b18c43418750893b0b5c111843b8032352a17ac2d7003e0bd40ff843a85eb09a46af42d79c1603d2093c04f044609a40938cfb05ea06b40b8816b1c160a9c68c81a583ba0194031852f085e07e43c74127835a088c0b8816d0096014407a8e0b086d03d61118019024e3392027c06f05e6133419e816b02da0434027828d000a069407a8df71c2a0c046e341a580de17742f2807902d605b4086856f0802070416b81a507e3088c00b80191c450b5e266868f2831013e179816b02da01bc266810d009e375475283011c8a0fc409f8222809f17742f282f300f205ac0b6806f099a04342b7868f05ae10040df81c107e2069427c804f000d06961d8839f1c1606921f8c1c107421a3c1f842d785e605ac0b6810d0bba179403c856f04460b5c00c80111bb2382c69942d785e605ac0b6810d0bba179403c856f0446127418080111ad6382c16b449d893a088a027d40b009d133603c85dd02d605b42f29410898f005c71344b58022353a037c06f0446005c111817102d6002c0088cdb1b76333a21ec5fd1a4d09e600b827887df012c14cc0031ae509e66858dbb002233ea062c22302d605bc05f80c512f509a60088222828700446a340978446382c134406f8bd60eb40b683a70bca0ec41cf832900de176c13c829b099a10f40a183ef012e399c6e68d7d1cbe0bfc25a409782da05bc14c85fd1bd6364c08c8a5f12be025c52244b5823212d452f43ef82da3a7c7228dd51b0209ec14c81191489050e21e85db00de05c40b681431d3e344c7228dd50096000c0e183ef1bf9050e21e82a700de17ac2f28279099a0e9c1d6829b0bb60e7c194861f0bda382c0a184c71a4d050e00f817102da012c02781c3028624d414c86552819187e0b8816d1ade33f46cb8d7b00960bf40e186548bdb0e9c111839f0652007c0b8816d0bda012c0e1800b281a337c66a82fd0ca917b600f8d0119f5131e69584c71a1909e61d3839f065205ac0b6810d0bb601bc1d3839f065217b40008d271a56343468282fd00f2187c0da81f90d52200c13c80051a1117b62ed806f0bda3a7c7228dd50dc600146fe46e383960fba2f6c091074e0e7c19485fd1bd63c2472f82fb0caa072c7b645db80de3a0a263c2fd096a09ec5f3406f80de17b2134c0191d1901be1d3839f065205ac0b6810d074e0e7c1948223054e09a42ed84c71c8a337c0378e490022382c69f44c784460a64263800b19a9131e0b8816d0dc6344c0258003038631cc00084c68dc7088c3718cf900de3b0c0088e0b1ad51b8e0b8816d0caa070c0258d1a8d5314bc111817102d61f1c5d7806319f5187e11180790a5e187a32ac22300f214bc32a45db8446) (ReplayFast.packedGroup 6 0x1e6c0334b77848a0dec0c3822483c30e8c0f0893496e318340c949bb8002000c14b4953837e1cac2ca89528fc701943f180668337066c87b4989937603244c4407b8bae177c03d4b6d88f220825b3c0bd01862b4259dc16302ce25fa474c16902ca23a259bc3110e4d1da63b287690dfe0eac33c4b3186da1d824c7c253034d25269178f8907c648f2376c7790dd9248e5d193e492072354a0a893091ab009401089c48177252447c88d512460dbc05d87608af70604002857a80472cdc4c780231205038604a80e0965b1c6c75c4b2b86e21d72022c3510089166695f85fb0b312ca634782b9163209b2592c5230a7236c413640f987421bac374860301f12c8e2d985b700d520a633f8828935f1a1c4d74b1995ee0e82586c55512592be619b8db126912bde9f881971e021cd2572c49b021202d2563c4ed012e361a55ec2ff0a820fec55dc8350f8a2cea20fc1ed083e3a7255bc2bb27bd2ac62f986b288ff11fc24680648d0b1a1406f85f4955f11142004aa987b24fec1eb46c78b8201843634aa5a7a62f4c1a5887c954703645d886ea9543163c0934a9782ca058c29e8e2f10dd017e241805e950b134424a4a79851a2b12525c5fd1f1d291610e8ec6946f10743184a2786e60df40864a159e6e3c9c79780cb1e51064630581a305660642506c4890c5d139606984e501e1280e16581a101ed28061ce82b5035127de1648399053527ce69490a8939f0aac94149c98276133c06d49af8c1213ac4cfc4a7133b128c1ed93bd0b66161c772812681c30b4406180e087df0d1c1f749918b6611f409348fb83ae3a0407b409d84ba23ec04e498d841a063a47fc60311fd25ce137897304e1137634384a50946152426e812693171704450408d822a043c1a58e4280bf017c046497b8906049a4b9c2df038206fc6e4804684cb098c1328c7c92c718340ca495f8c5e18c43a5890e92bb13a4093495980c61a24035493b9922478a3e0c10f0f82044a021cd710aca1a841928043022524d60df81bd06320c3410380f6925b15dc20d93aa923b09ac09e81be92330ae4706491784de4dfc02349118d1a4f7c1fc86248f770e143dd46c18b4e1b02487c25305c203da207c34706e6103a480c2530b8e2f1247fc7630cb523de167818505511e960b38581012a1e923b0c5af00b218f43b048f588e23062478c3690b5a0532477c5e70a3a145423348db86560cbc1ba81bc91a318ac9dd862e8f5317cc30186b50d5e0a3c37f45018a36049a1cac37303590e4e1a680f687230e441c9839501cb140407245d38f521e5c75e85d30726038a464c681097e128a049c3450125224e2d5846f10d10f3e0b28585079e15c2432c2531c5920f612a93dc90634c2c17e929e87d70fac22d88b6904b16dc0ae482382c611cc02a87cb8b5a188207ac5e70bbe00f407a842d0a2618b23e0c37702bd1eee2e1815a8f6f163c24281268f37122407a46c18d821d723c5c78b0f362654064898c8f3702ec05e8b308f172aa44b980c3154510fe2d2843e8f0b1dfc4f941258b520324092471586f21c523c1d0931de6499239ac34706ea03da379d25d01ee0c6413c46a9886a07f43c746898906425a33bc8231985196638881b50eae07e433046558a760bf462a8497108a4ddc44f8b19036917962f292228c83053c0694627a43e066c934461fa232449486a910d019643922f8d16122d213448b245ef8c024caa2f6c601242517962fe92168bbb180494745db8fd61f1c08045a3873a07c22ccc5f9240d020601280808af70e941d5829a8a4b0ba407544cd8aca4f7c058888081530b0c27780a917c5131e2d988b681ab183429b93bd0b66049a04bc0d501b6149404b44b5829e035224fc10f06960ca224ec5b70b7a15da234c2c309ea07ea227c30d11e107ee30485370a2a065c13385d70a4e07ec37486570d5510f621c90f107f5033e3ac830103fa033a1acc301019d04d62cc8359026910ee25187bb094d007e00f93ae886f007c55d4421803e4fa220dc01f0de5105e00f90508823007c83a43f9803e1cd21f8c01f23ad0fbe00f841a876f007c9fb43b1803e105a1d6c01f08410e9e00f879a873f007c596438b803e27221afc01f093d0c0e00f8a4a85eb007c31342d7803e19da0f7c01f03dd0a9e00f830284fb007c13e4299803e168a13cc01f1d4509a600f8ee08447007c9c14201803e377a0eec01f1c9506b600f8dd6834b007c72e4171803e15ea023c01f008d05be00f8a2682db007c4ae416b803e236a0a1c01f107904fe00f93c4827b007c4124127803e17c207bc01f076d03d602093c2819b05546b640c5829e2e8c060c0d5012f0b8c07840798c163262037c79114a1017621a8b8280a314ec1fc401f803e03d4705806e805f1a0c9b5401f8bca17bc00f8425005e000ca0b404f80021092017c2230016338a00fc223003e050c00f8097003e088c0b8816d02de09a46a380f700a2012c0278d13017201e4017802d00622322017c17102da05bc03c8959005e230a027c01f02e205b4025805d1a25007e1118011009e007c5078223018234cc70584108183088c027801f171a03046a98e0b00323ab2060c01f009e088c06580f51c16350c346801726d634ea00fc17102da007c06080c51a0a012c14c8050818b013c06280c1009e05c40b68051009617e468f8e9d0879)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a03ec67f0e861abc28e85270a56140c9db8e9d009e20a42c48c5d0e4e0d1c01f862d090e0bac13986110d261c0c4dd8045084a028c2b383fd016e0c9c6598c7f0c6a19b4303864900d60fbc07b84b706ba01bc040807d052a069c3c58b3b17ce048425c80ed0af224ec63440ed816e124c06580110c4e2852040c091052e05f40408b3a81471bdc28e85271d3a162429782f309261d0c3168487084a159c1fe8327196619b4303864901ee1be41bb806b22f6097c40187e7093217c4009801b20b902065f381d480fb124c00c861e809f3a743a1862d090e19fc3578c5d009e16242da81270dee104c2fa404f9d3a1d0c316848705d619fc9d9834706f203dc336804f0ca62aaa01fc67f007e17d2027c5d70ed100fe3a1867f0d5e00fc39687270d9a104a01fc67f0e861abc3168e9d090e31741a380a3051a00fc29582f10d9a2e2c41485890102049a01fc03f099e19fc05184a318ba0d1c3a186af0c5a3a7424382eb0c221c0c027839d06f20c741bb85c7273a20a437f85890bae15ac20e93cb06e6133c06b85472339013e62e828d068e19fc3a186af0c5a3a7417580f70cda013c03e8828809f121c0278326814731741a382f30cfe1d0c357862d007e133c74e848705d6184438180a30b121c8438380ed1b0e098c1918321062e03dc3368253049209541498ae501ae13ac03480f5233a133c3c585470192030c37f89751bea061207ac4cf15ca361c297867f0e861abc62e82eb0c221c0c07a87870a8e049c37f859b0ab637d430482390b8a26244da88cd136626e43bc84730a0a0f3a2e2c09516cd151e2818527096d13ae2c485b327410a4e295847501b616dc09340f59b0e2b9403480d720c243648cf917103fe268c5c88095146103b674e8c5d0cfe1d0c357862d01460d1c01f84cf05d60a5c076852b0dee0a4c33686470c0e181407b83ef02da0ddc06b80f4896f12dc06480c312fa25e44ab82d1130d12de3c383410b5202f44c489b1136626e43bc834388de0f3a1a0cacf159a2b5c168c5a508de1dec1e740f58bae133c07a87e309460b441a085f1003646421a0c4d71aa249d2168d0bf00224682149c589090e000c2128567064d03b674e858918ba0d1c3a1862d090e049c3d480818abe0c9a01fce9d0e8618b4243867f0d5e31741758611007e028c2978589010226440b781270abe16d42db85b10ab61c9c1a38707276e1bfc35c8df51716171c48086090daa08bc1248255064e01a417987030642036c07680df04720a4c04a8a8f147a29f45288a0906de1e443b04293935626dc4ca8185830a1e0a11cd0f5220a44d489286a92251020674e87430c5a121c33f8c5d01020e941a386790e4e19142fa408198ba19fc3a186af0c5a00fc05185f50cfe1d0c35786f70a3a149c29585031d3a1624316848718ba0bac30886930e06104c3938707010203dc9ce83ef0e6a19e41bb8635052632846518b7d177e317c4ee8a831906305458283450462161411c429397ce2f140ea8a8d151e29c44b48a29147a29f45288a09068608c411cc46f05a2172a0eac165012a271c4f589e913aa1de439c88931161020611782530492095406f8be7010231a45bf89e916b2252c54682d9004e00ac1a0809503a902063bd8739115a22bc45988370f2e12dc04089691452287451e816706860b64231836f151d020604a89c71342235c4ca802b08f2020206fcca111d2328c5be8b51177e2774541877b06860b641b78cd10ae1028e175867f10524ecc1bc834701ee19b42fa807d8d9a1bfc2eb8aaa807f1d0c33f86af18ba0bac2758503007e20a432986fe807f13ac2e485c50a06317414980911d3a1d0c31684870cfe1abc17586110d261c0c2c481270b6a16dc2d8803f19422c146518739114e22d437f86b9165500fe24385030b12049c2ad85b10b6e157c4c885cd0b920bac33f86930e061434288898f0e7222bc45887970f2a1094014854701be028c01f89a11302275446b8055047201f206fca710bea037c3fe498f85d631a434287fc89d73174146829309d6263a376c2cf0dd9263e62e8295051a0a4c0488e9d0e8618b4243867f0d5e0bac30886930e062c642c481270a56147437b84a30bea104c393804f0ad60c9c20e86350c0e19b432493cb131e03dc1ae837716762f145f3c5810afe2a325e2c121096d2cee5df8b3b19422c146518b5113ba2df411983430b5e0b643764121909a214c45a88b10e722c440908cb4864f19e41ce8673064d013e2c48567009d104e3a1862d082619146bf4b1998ba0a4c3a1862d0cfe1abc175882927660de407b866d0eea194e36685f489d73a743a1862d090e19fc35785d709d61da441444eb8bae175474e87430c5a121c33f86af18ba0bac2af85b50ab61c9c21286ff0b8e0e741248429064d0f4e0138fb6857b182427583d281f30af427780f88a73194c15d860b163103e699d868f0aee361c29c80f88adf16c427f85df0add245e18f8a9b122e06fa160c2b9029e4e2c06982c1014e0c5407b898d041a094403140a7814e09aa160c12d06120432159c2c1056603da5dcc283050e03da5d9c5651ae222041918cae95cb16dc9f247ad851a495c46484bf0f5a02d40008ae50b1a36b25d7c80919852e8634384a6973314fc6328a2e971f1f3418085da971b18048af4b89863603da5bcc21b037a) (ReplayFast.packedGroup 6 0x5943c2411b917222ec34a880f11ee28ec2b88bc681f730745688b9116623022020c34f05d603dc1ae8693016e11d4048829503e200a402080fb149e0b4c60d40fb81920b3c47c8a0716162c24120885c817702ec5a88b2f154e032407d40bb81761d7445c88bf0d2a1f6c1c78b5916662ab408d8b4d019223c205dcb5b16ca2d3c5b08a230a0a1dec03ec471079d00fe62e867f0e861abc015834f05d618ac37b8055009e03dc3b388290e4e0c742d8859b0bb237d49f587890b1226441bb873507de0d7435c86110d261c0c01f80bb01f601f43ae8b5b13362d945a78b610a16059c0c2407d917222ec34a8ebd071e2d64040899900fa2cca07dcb55154e2c9c5988b4881771ae438181a702ce03ec01380210d0a1e6c499892f127224dc0cd80ba81f70b640ea823301c61ed445a875d15b203ec56042338a16144458241d585b207541198b2b11763af4071850b0a22320a119c2d9191e2ef4609850b01f5075616c81d5046601640a687d91d7a203c07188f70a16144460a423394862f745e48bd70ef6144423887a483ab2cac59888bb1d7a038c2858511177d069e0d3895712b625945988970834f08cc0d389a913c62cc44bf41a782ca16040d3823703aa14144f58b31135508ce0b289d913b6269c4d989d7068a18e411986ec846f11c44f88b311359075607085a113e9069e0d38980807f317433f87430d5e00ac1a782eb0c561bdc02a804f01ee1d9c41485570e4e0c742d883270c12176439a88ff0b1237d435c8737007d069e4c3898512fa066e2388108830b11c4070403f805631741a7867f0e861abc17580f70e4e0ddc1f788290b12264439a8185024205fc0d3878b007e0cfc013814a830b317433f87430d5e0bac393873500560d3c07b8377063a1e24414852f07de0c6c2038c0701bf01a406b82f3038603b4029904d147e412202ac4150832049c2ad87651051014e03481d501be04840c28053012a066c02a41d580d201bc11b81d50d9e424408c8ff71fe63fc43548fee846f08dc4ea93a312f908de2e280951905014e0908185012a28144738053147101564fc805511c1075609080950309066e090818500b2015c04a88dc829700647e241259e9a066c876404f8cfe1d0c357804f0ca61c9a084c50501c1013e33f85f5024a013c015824b0486079c0f4867f0e861abc37b86b90c5631741a782eb0c221a4c38186cd0c121b543698829007e07542a98109132203cc1918425052e11ac048814b194231a465a8be70a1a16820a5c1630af228745388a7d14a22a0c5458a3d151e0b3c28685ad06d218ec11b4125809e00ac0f4867f0e861abc37b862b0c221c0c9db86cd0c121b4c414803f03aa154c0858109132210945878afd14122c4c5788b11160a11ac3bf85ab0a1a0f3a027c67f0e861abc31584cf03aa194c62e802b069e19fc3a186af05d6079c1918297012235c4079824d0496090c11786f70d7218ac30886930e0620a402785530abe0424093899102d611ac09286d50be904962098505024a0f0c0a5834106d61b0445c88bd0d2a20fc1c78af5157e2c0447e80570c7a10fa1e1c50502c616a406480e1180230445cb8c25124e30b41e1863d00a623d2092c505024a0d040b185a901c230445cb8b3118590d061a089fc824b04940a5836b0d82169c28288b911761a5441d84d9071e2bd41e18b00871f15fc39c414b964215e450941258a0a058c2d4836901c2052c04087d50b0204941c7881e8827104c2d4847301920da40a587d90fb6203c45f86c116aa23dc5e44473949e15e460d4413940e15e458540e18ef615fc07041d5805607640f4839d0cfe1d0c357900d1b0e32640ea86cd10510fa62ef85e708490c9e175867f01ee0fbc1bc88290dde1bfc2ef901885271cb439385b50ad6177c2f085890dfe18ac3b18239849e19e201fc03f090a41ba0eac5890ad6176421240ed869e07b40f78317052d038641086950e71030e0b4850716d901f628280e0808f0e0c02340758e8619fc127816d01ee1c9c3b587670cf2179c37f404f8e8619fc39388290b1216dc085856a807f149c1f4402b9d3a013c41485890a5e31743a1867f0e4e0bcc01f862d090e1abc17586110d261c0c9db807d0dfe264409386b91bea2e2c2e389010c121b54369859b0abe16dc2ad822f0492095403480ed051a4e1419087070526036c01580c301be04840c28167095612b404a80810ef61ce445388ad116222d475e886900ea237459588ec80eb01d423980e305b228620c2c0bb030a2bec0298bb4830b015402b8ab8817724fc05d891a8243217c46988c500b2232a06fd05f20ce415482e86a920ad030e06f84ab095a01bc04a812113d627a44ea88d70ef2030a090c9890ef2048406485a1119a11cc4d94121918a261c4be80c388e60f3a037c06f0f0e03240618956805701a438180f501be00ac03784d30022412a015c4870e060484282850d0a22263c4d088d700560b4a06fc0df16ce25fc06489b482431e2c1f48425096e00a47a682d3033636bc58840f5a1b6434486790d50d52435a076ce9d009e20a42c4807d0e8618b424381270cfe1abc62e82eb0dfe157c5c58727068e0c9a051c57f09724fbc39c408195022a7c5088a4114aa0dac3b0407d8cfe1d0c2eb8e9d009e20a42c48727007e124c62e807d051a4e14191856b083a)) (q (ReplayFast.packedGroup 6 0x1abc1758021049e03dc020804787060dd43934041805631741a7867f0e861abc1758021049e03dc023876b0e4e0c5c03a86610c061bfc2ef882914d20c6c2eb8040808f00ac0108c5d069e19fc3a186af05d6093c07b80750bea19e42f085d90bce1bfc3b386d30e4e20a418b831b008307dc1a78295094607c43ce856a807f16ec54a40278e5a16d4393402588fa264409f88288047099463e8373058d00863a1862b18ba00ac1a7867f0d5e0bac30886930e0600fc37f82f114d244e42f385d70a060104023804f0092014c20e8e0511121e2402a8021004a03ec03e86351556325c3ba872100d20e74740837f03e2035c3c58295004e008c08e86c903fe43447fd81192281009e7ab8f1102323cfa012c13d1d024e3a010c789004200940b3802700de016404580810b4a11bc07080571299020653f80811929015e0b385a501c22a645ea8581012a015c1c8408b951632c4040c8590f7e15c202cc945150e329464f8c8508f21dec02c406f804e0b6423b8fd71eee3ea47db888301961eac0714025810211e4012896713be27844ee89d30efe01662d283ce804b11e40b4802513de279c05b89d6804b009423c823d08ee220c3bb881700fe00541f240218f12008404089c5139a271c4e589c302d2030a02ac24d011603dc1c2806a8043059c3c4805900aa00842fa8607192d01660b3878900aa00841c287bb1d820b1c4914021804231844988c5f18b2318c5d58aef0efe161402c40218b020254010893718ce31b462d8bad15e61dec02cc36d017a208a010c77f0042245449788f308e20db402c893302ce169405e8620804308fc16c8021156a11ec072405591ca29cc5368a7114ea030c5374049809e317433f87430d5e0bac0158041008e00fc37f85030bae44e453482f10c560d3c30886930e060a349c285f5009201541bc826306460c84076813d0eea4f949e386350c0e01f4092806f014625844728a7314da29c453a8a6f02ce030e23d80b78b4a0422037c0d7016e009c061806f1ed1030e01380bb9e3604647bb40b780d2020409080251e7101563a1862b0056317414680490cfe17d49c286af007e29a412c804f05d6010402386ff0a06175c2f385df22720bc41a786110d261c0c39680f5083a07042b381f1271e4f1c1ce822f103218d4303860500aa01f409280b7129202ec08c8f1b004e009404040bb99d602ec040896512d2259c23c85a5021225ba05dc60107a502de051896111ca29cc5368a7114ea29bc51a8a5902ce0b643bf847b0b4a15fc1b08668814702dc3bd8093014602ec46740b7939a025463140a3915a22bc75e814905f2272c630802110b101f607d807d120a2d145a08b43167a161405b407d80fa030c23c877b01260f3c457814905f22d5c2d28b4a80fb242c48382d11219015602a807d01be241449d80a280fb049408d80950102379403e411b92063dd43008f7280ab03ec02a811b0e760e3c19d8a5e823725bc08d8a7480ab229c45788150292015417c847711c901564b68055023724ec1e940fb9432285c46f8a1b143a28842d2846f02d2038207acd870ad64f7c1bf81ef0849037e0618579068a024c45388af102a052406f82f9012a265a06fcb39164e0d8418240c396a62d645a68b5f0b0202da051c8df118e24244868095014502ee04a8943127e251c49885a5068501566188bad00aa29ca03ec07d11aa00944e689c71396270c2bf80b78b4a0672040c8d71186234c46782d111b101f603e89e713de25b44ef89d713961dec2bf85710b4a1a54061407d88f6199443c8883102a205c1f389bd134a258402ac36106720c12027c0410e8600fc62e867f0d5e29a417586ff0c5600ac027872d07fa014c6c385f50526194463e93de80a73174015834f0cfe1d0c35782eb13760fa2027c0410cfe1d0c3578c5d05d600fc37f85d706f21dd432885f4808319fc62e87430d5e0bac015862b007e29a437f85df0bae1c9c41480530082013c1ce81e703b240341468006809f19fc62e87430d5e0bac015862b007e29a437f85df0bae1c9c414805300820d3c07b831b009d014e41487430cfe1c9c62e802b0d5e0bac2b3816d03d20fa2027c17f03e1010620e84a30ad500fe3a1862b080e3174015834f0cfe1abc17586b91bea1bdc02a804f01ee1d9c393882905e60c7418d83ef0e6a0ddc297858913221e2447f803f0ad605ac1d6812717c60af40f885f509120a54369847500a6037c00880f4807f317433f87430d5e0bac0158df50c561bdc02a804f27d60d3c07b87670e4e0c743c488290b1226441bb873507de0c6c1ae86b90c221a4c381859b0b6200fc05d8041023601f404080b701f50206282808102ca16040c2819b16422f7466080590efe11c43e5419b8ef21d7445d88bf10761f6c43484d9086211c40a68b1c830b304464e8bbb0eba204c47b407d8a0a0e3c45388b50faa202c42b875d030a01f40b180c9029a038426c88f708622ef203ec77b14262c7c03e8b02830b1dec6098a5700fa309a08dc34f05d603dc1ae8693023602dc0c2838f114e22d43ea875d191e2c4c5e88059029906165e78b11196a2cc4646411b869e03ee23a82950a1101061a782eb01ee0d7434980fb00822c146508c9f182a2a0c0b1877b012608fc167834519a103ee07d82cf02361d745448bc91952329c1a288f7101e) (ReplayFast.packedGroup 6 0x1e9630091848f3700347d440af815e4f4a2c9d3d30b262a9223ac14f08e91e5e2af8155021d163e2c784c48e4b17fc821403f8e4a00fc39647959a523ee23c8c00d002e3d923bac00d1e6d168677b8114806b102c01a40478bfe1682013c7430cfe0c9412d80270e4e011c3ba4709a76600fc41440478cfe1d0c023430b8aca2ecc44093df0646133438482df053a1d24185478b886a36f23c4c4cf16691e1e2fc90648f0b025c25147838bfe442a3bfc5ff23151dee2ff934c8eef17fc8cc476d8c024c4a3b5c5ff26a51da614f89c88ecb17fc30093228ec3180498741858cfe06123aec5ff26551d3e00d93388e8b005c8a3473b88ae2de4765405380a648ba39cd07f05ae421a39bc00d1f051c8635a8c3e8e0f004c8424705977219b473a46f98c02429a377c6010bf64b52376c6010bf64cb2375c60125a51b9e2ff92c28da7180495146cf8c0217ec98f46c980264262360c6010bfe42b235ac00d00a91aae00680131e711aa657491848d27004c8534685801a3cca334c00d1f6119963a1829c87a3180498b435f8be61584332840527720f44226835e8ccb136c44246538c024c0a326cc892141192630085ff260d191e3a18cd6897f12fc0104627949a4f22055c0ab05de06aa2f8c5f11ee5187e16781aa8c074f345f88b5d042a0ac415f82008a07074c1618b9d0a0617046cf45f1801241aa2edcf770016450a215c5c908550c863a5832c825f0c8409745d3873a06aa1dac435076916ee34185f48b6b13b42dd43f99bca476a190c68d06420fe413743d98b6a0f622e6c0d31ca603622e5c9cf04d24e7a055c60b0dce02ac35581968b9310bc3dc43719772495a13ec27d06260dc22e3c60b0d0e17d22e2c68f05160cdc19e81d506e6039438d874b066a0cb22e1cbf301ed16ee340899d115116d62bf83d68b5f1b646d2412585161a0c19b81d5024a0ae40a4834d04dd16b62a58d908b57100c9dc8a928b4f11f455045a589361f3a2d0c60125b114062d885008b373c747dc840b1f9d127e24f81148b170d1c194457f89b60c0a2bcc1cb0a8515c6300920c8ad7013c03144718b7e1db2230c5b908e211822a9c601259d151e30381ae8a5714ac2a38b732399151e17e82fb23dd14ae94b92fd0602474a288c8290b7e02da286ce472791142e1ba82248a1308e4318450786ae3ae4201450389ea036a115c3a50455137634384dd0aaa129216ac34d05a913ce17f825e85f3111417c44438802100c22181d88183030406d42eb8be613ac37f83a305d63a9a275c5f3156213ac357407184a2122403844f18eb22eba255c4ab252227ec8e544ab89e212ac18092ea89e3474417e91e489d70d4c3a944d982322e3a25bc4a709421a0436c44ad83fa3572255c2ff05f64aca247c1d9024e2b4c1ff41ad8d1e06b44b9447b824e193426e40578fc6015c1eb41ad86760c1c18981ad03b911e68e380f688ef1f8c0478d55073a32ea23acd65153911ce76f8589122511c6271812682df1a2c093816f09d2129a235c30108d5029e0a780d317a6043413580a706a23bd206ac60d0946035425344118ac61042237c5fd251511ae29f8b62886314fc218443f8c024572218c3010d762d8c422875726ee352433044138bf2432a1f8c5f9217907460e8885483b315540ec43eb99264c621f3c419082a049a1f2c86b07ca0c0417e91ce87cb4e5c8e443d38bf217dc2fd9234879f06840d180f687870d3435a428d851a495a1d6c67f0e8a1ac21cac5fb26ad0e4e17382ed01690e4629483f2871f00347d24385a43646d492380cb229d0e0e27985b307b50de623e842486e30c1c42880f686d310bc0fc8a9c86171d3c1a9830a808b0c8c4408a0f0ace0114089436184020c4c3c9435d978639941ed40b1a7560e8419e8113016238fa1a2c5fd207d05962b3811481ff058c0b280fe826704cc2c68d90834f069c1364343868e098c783434186ea0e4a19fc48d011d0cee17082e726750a561ce829481c7038c1364339887207fc3c743278e9218b218dc30b18e20c5e15580f6860b4ee42018419024d0be622a812685b317e48aa42d3859e03aa14ac25112810a4e14a801705250a5614a9055001a3c9a14ac01300220a52168ca0b20c50b3e1768f04857b14f429f92f2852b00247ad42938022002c7964241873606aa11fc00b22fd08f643a89c0846f2bfc3e6423394b64eb2117c21301ed089e15982a683ef101409c8c7f0f2507a646d81be83b3152409341d58d621ad42918db0834f2bdc138419fa18e036a070c19b01c1067616180da81ab161c77280d4833717641f5416782ce174a0c2d287004105ae306887a82d3149c477414985c2280a09fc2df13ed04f60ed88fa819b1764066412587362802090c9cf1c3d04761ba83f080df0dc403740e385ce28b203dc07b01c5046e1b98d10821316cc9d440fb860e389207ac2e1072903b622e8cb281cb0d3459640e38b122642070c5210f6d037e2c5870481af181c93d40c38b86325a05ec60909e102de33f8aaa81571bac2dd86e68147081c428408b9da22dc2040c227048e2d1c115407d85f6176c0da407581561ac2037c5af029901662478a0c80af146c246812680ab18047db40538bf24962027c25525910126300932080833b54081402b8bfe4d52010c67f00560084127819f0cfe1d0c62e802b069e))) (q (q (ReplayFast.packedGroup 6 0x15c2bb856324f9015e02b857e806b17b42da84e7003a1a3c41d84a10b6a00742f6800309ce1b84347883b10321ebc14583370f760cf49e7829f06e60bcc0a482cb273e0eac17281c3044a4d2425d8303019a019c479806d099e499c0d987e50fd64f6c3d180352026051c8074489891210022bfc00b1f31139e00e85ed09ce15fc19084a08aff18340d788b089cf16d400e85ed1046128426dc5b5003a208c2e2857f0aed123e22888a080af139c26d801d0d1e16d42288057091e158c36893aa86431a3c14588c3066e0cf40ea8373064123ce6c385770b6a0a2c25d833d0606049c63f847f07a92386347828b066a230a2bfc01d0b6a1b84097828b066e22442d6833d06e603442bf82cb00d60eac11248ad91c24602455c9cf056a22b241dc60d139e069c3f88299056a22aa370cc0b0dc1208e5f989cf272603dc30687f0903f0a0c13645ed8bda205633b87d19f12002c74246779f021986005914a8bdb180440c4295841a0a545b843a988160ea2275c60d042a2d744318dc90591007600e85ed09d5191e4028cc5071917b600b801c86bb1d94917405786ba015a00ec5b5003a2a448b385b5003a2a4477d4595894217e4300928923fa077c32344719b1a11c41ed43d98eae198200ec3d909d60072293c68b199a15946b8879f0e8e00fa275c00d1ed100761ec801d22cd1286237926e87ff16d4228856108090f6600e8efe86bb1eec2da84110ac60b6c1ec8d792345015e1ae805686bf1d646e9435d8b6a1144489847308020d7c2aa87e30912076426d84bb07aa149c23b879d09d5015e34085b508a23a8427380570a9212f41ff859514f5037699085fd26c900762da81b9003a469400e85b50372207a00ec8f301ba23e41ae9185094246a48a18003000a465c2da86350c1a46ac3ac85fd20023da48d3840b0d021eec4cf857f07b2136c6c683671db233bc24289d1003a24f2250c0dd1d0a461206ec4a111f2205433b8003000a4be447992ed0bda16d431a860d0bfa3ea497d9111203e4bdc3ac80dd08161a043dd899f0afe0f646c683671db212144e846778dd6128647c87d11046183441d875905fa19dc5d784cf0a5e1284133481586ba23d2278cdb323b50d7647988f906ba45cc278917a887f10fc8c744f1a3520bec2da9197235620542a0842f1aba14dc69e81f909e123f6621918491e718344ff85b48fa3002c7d1435d86ba208a278c06709b633ba1aec35d11f213c40058fa889e30bec0058fe509e23f321aec35d11f223cc96592a725724a6c17f85410fa22aec83848f391f24a5496382ff0eb22ebc2a092b486bb0d74992860124bd0d761ae8de30bdb002c7d2435d8bda23e4079832f0c1a0a9417d842303f23834431835d05920df4479860100163e142788f9291e723cc99345ed91fa17b495348fd91fa177490248fd91f223f430688ff0d02267c267860114ce23c490a48ff8bfa180490848fd81e60f94954928f09e24a8247dcdb5254523e6345936a91ef30ec95148f580163dda479c75911e2031c57548f18eb219da115c1bd037e0dd411588da91df18bc31581eb023d03be16780ee91db33342b28708846707e411945c3939e170a474c1250b95119630684650a6d239e5fd930e91cb465c0058fcc91c3002c7d948df988a4c3a46ec8010c552366008914491af158c49644a19dca128246ac6012629234e96b86012441233e9f88963048236621b3c2cf06cd23361368ef1053a0e6c19645af8aee16bc6c348cb80163efa463c5fd1e791dfe17f854111c516d63bf85b5118b003479c48c38d1e0cdc145833d06e60b2c1d193ed1ecd1ebe30287ae917f17e486048bd97de430245dcbef263d22e643592d29167303c36792588eff004c2da475d8eca204a2f2d1530c021dfa023c0470bc91b06360908487a70f4c459875d246122ce2fe860124c50c6e0058fc084cb0aac15a831b01ee0d4c13248b1903217f4457cfe10016469a456d25d01ee0a14183833c8b872f6c2e148aba74e03da370c68f0aca333419193df0dc21cba449c00521ed221600888aa91072fbc9af85fd263d21d697a85f925a5186e2a08b8305fe20d464d885b0c3516d643a881d0c1a0b442da887ba18a21e62fe90a68bef17dc860487580123edc40e80090022183443985b51ed121ce0048bc090bf217c91c486b8bfa4bda40ed0950a4300247cd45078006402a1b2c3650a0d0a5612282948337175c0cd431ba7260c6a070c52101c105a62eb8168898f16c426345a58b0e1692310c60b1039008e16f802282c7058c31047bf8f7e47f2434c2ff10e62e0a278c54109e1217e2ff93328d7f1afc48b837b15351b9e373920c90bb1b4c9064859a14e00448c24857869a075242ad05b00163cc2428c00b1f2120fe8d5883b80163f9241bd1a91047002c7f14821a34a207e0058fde9033461440bc00b1f6d20565c185e3106a07e464d8232902730d49174465a77a11942eb8266901f47f4405c60124dd1fd600891528fb300443fa47cf8bf247fa3e5cc471ec11efe30085ff24e51eee2a68d908dd71bac90f47b99f5218043dbc00b22ed197632e8f2f00223d7a32ec009001641621c8c60909ea132c25a93bd072100ee302845d01da086c32e8067037a122c01d93c28b27180499240af8aca35c405785928f6b11fc23a47ab801a3f5a3d4c47526b1) (ReplayFast.packedGroup 6 0x492445d8451000e142c1a584510f3a0b6400b87ce8a0349242e788ba88ff053c050847f0aa2140245dc68724791cde39b91f683cb0e6c0f24319829e0c6225bc12b0ac60512214c1e31142158c16d93b51c86043c4c58466863304e46dd84830af9092e2ac845e803f1e4c18c8215037a0eac125801f031d0ab68ae8011211904ae2b188a105b64ee423385d5131616e4087842d025612da0f2c3ab055a2082040c14503ca107421480811bd120ee201840527723a1c2334241842a37ec0de879304823724158832b01ee053c1268dba848308546fd81bd0f26213c41d818f0656092c12046f18de2254a06ac43501a922a62ef85d70ad1187e9f8861f0b991df62d9877d0ad9223e5d880d89077186422a87ae8f3f14fc17f8e168eff16c42b485df09ed1c2691692390efe48dc28f91b289af135c478452791da149a314c681097618a21a5c83b229500fe3458c6f094a1c2401f85910f3d02860a78bd327a600e41a58329000e0dcc05080d28d9f1d642a086ce907f4eac71d85769013135c404441b8836129a01cc14f17a64f4c1a5803906520dd4031483b802e47d241bc4d1106d1da63b48102906f1254421884510561a6c61c4823986a20865dc8ac4903f283c2b3808c90130bf447847dd8f3a22ca3d8c2f305191ebe0a78cab17451eb62588a84814f053c03583cd048e089418a837b014d1e8e4ac81928a17053c03583cd0072020c285810c8f1333745d1477fa45a134491b4687801e3e22054c0a90d0d1b862778ba08d0f182c34382c309de2a8a367c3010c391ab616082b9029e2e8c9c58cf48c8f0bf43ac861c815719f40e982c30c420834055461b85f61ec217cc2f9080917b608c807c8b930bf44b540f1829e03c406085c908aa13da2e4c14f018a0334a0e80d28b6b23341384595829e1a0c1368ba301a60a0c66e457f801e00647ac454b8036223a294c3011731147e3ac846a88870f9c22142af855e207a276c7ad1192147c53c44eb981a47f2273c2f907ce1002247c601091e49ba26dc6d70dee099a247c60100aa122c004800b230a429c1c88502891718046908026890b0bfc5b7445b84b24f3410a8b5d09d60a7c4ac813b029e1dfc1fc43af97a6053c1c183ae88930bf4059443d82da03dc096810c816714ec3ac83b30b921872013c60124de180421e83a7087a2a4401a802707fe4c8405983f8887b203c300843d00aa00d4951816b07f2183481581cb07fe002c0048543230a429c14f814f27e2258c36e81aa887b203c30084092546000401a83ff214e4c9488f82fd0a7606e413b932104be1d644044409801201521ffc7651a5a4c9a1eec30d10fa043a1dfc00921050ebe2b4858d02190e564ac8b70871f053c4ac435d872a494a190c4b121dd0c0e21c8c5485971fac40182338466260a013c3a70d9e1d9499090a7264a009c0b8932703f2051e29d843c81c300741e683db00ca05549ac40dd89620bfc5cc40d58f12186a059d325214e10e40594097819605ac8a34035806a00745cd4035a62e007600e84ed0b6a00d42288ea11dbe0f542f980e1094500d601a809711cd01b62fe8601249900d601a801d09da0fd403685771b0e03542638da481ab0074276806d1b0e03542da406d87ea037404b814100d9037606e838f00d9037603681830596476c4d7932500da0fd404b835d006a16d400e84ed077222ec06e81470c8e0e3445282f306be0522165c5b5003a26bc276814f096a2e8c17182c7073a0dec1b9806b00c60ebc224808e829300347e041479a0e4a8a06ac14f100e2b1a036c3f5012e12841fa806c812f00d400e84ed0b6a1a0445488c90946131c6d2814f012d01b600e84ed0b6a183429b851504ce116c2ef8ee50a5212d45764057801a3eca01ac01d0b6a00d4276868b09460ffc1dc805701aa01b400180050d5a1b441f486731d122dd2036c0d500da1ad461a805681ab01b402b801d0b6a13b434584a318de152c25d816f06060f5424584851be217e40068fdc80db015c00e85b5006a13b434580d50772165202bc01d09da1a2c06a8d2124dd00d601a806d00ae05062fe800d1fc101b6690801d09da1a2c06a80350941015e00e84ed0d16035425040358b6a0074276868b094631bc2a583ff097605bc18183d5091612146f888df003a13b4637854b0d16128c25d816f0b6a0c0c1ea8035135e33342e2848b090a37c443a801d09da33342da8035000631bc2a5868b094612ec0b7830307aa23241dc848b090a37c404b813b07ba12a429780d5135e015c03681410bf247a417d8a33081640f20a0c5b5003a13b4637868b0946152c25d830307aa05bc24584851be223ea036c8fb00da476c17d8b87205501b699691dd1a0e4ca202bd26f00ae1f741df40578812313201ac5b5003a13b4637868b0a96128c25d830302de0f54242848b1be222ca00ec9af106e17b402b801d006a060c097881911c201b202bc141003a17b42da80570f76000c19b803503060a2c19e837305960b949a484bb0606033447984cf0dc21ebc34793cf02924e7c0e182f3053e005c8b981b30fca4f6c362883f0eb2208202bc5ed006a060c02b8141903201b657480170069015e00e84db064100d600e85ed006a015c09788e10941015e0a0801c806b16d400e85ed0d1e139c002883b006a01b402b916280db123c2da4057803a)) (q (ReplayFast.packedGroup 6 0xd743434145801e3dba078c29906e100e6038803901e24cf2038c60700e103c63438039009101c622b822100e23b2a01cc0530072182c18b4039807203c402981450763180411fc23f1f610516029860108aa051429783b10032460a1d8c0190762463222ac6010bf6166437786ed230e2024997403981e2014c01c852f0aba1ebc14f865308aa014a242c18d0ad618ba22ac6eb0c020f4499392a317024c92078c0530ca6014c078835d8c02225a18bc81b0ec903c6029814f062e157429781690f5e0a7c15882bf01e20ab422283fd074a023c0318d5911a20d7446885fb0b324d8c97a8b8126c103c60b484750bce03c2224c00f1f6510a698a92a10bd24b3a1d8c00f105e3dc47ae82fd1c2d01c6033807103250d8e134862e8673018c344808f1892063a18bc08d08050b3e08a8925021d0ab619485a0848f176422a8d6c81fb1dfc2b485d70189033e2ea85df09ee0302053c7c701f901b600e84ea80a7014c00e88ba80a7494c31a8053014e04bc31a806d0e0e18d4067824700da22ec1fc863500a612143068b6b0fb2230c3068919057206541b185cc814f30fc8fe86351176014c053868d26d50a560048f90819f01b412380a71176014c92480cf055a0b3c14a853f02e20e2c0fc842f00f21f64866915b2296190c5bd9378859f437c8d791b3227a05c41c584b103f210bc03c91bb27822dec32140cfa3fa18341c5844d019d0a5646c9076819f05c415c85cd1b1e0b3c0cf406d848e029c45d82d900da4924067800d0762001a036c24700a622ec05382d907f201b418b91fd0c1a085414a93cd16ba2dac43182b501ee2504183848d1592425a18bd1fd042a2462036d1f90c1a01b2123c053014e091c2dd8812848f17cc35f406da45616ec0364225844a18340b891c7272a069410384370d8e4f8c2278316844b0c7c15c891912c6084c48e40a7a4a61cdc05388f2819f00347c940a7814e1cdc90688bb00a617ac8fe9261044a46e4067925e844b14bc48991b6814f22ec39b8053014e08948f88745242a14ec87483f50bd6484c9039379108a227c5c282f3048d089639b850b1176014c2f5926122a622ec39b80a7044a14ec1fa81fd048e0bcc6ae8428848f053c5e9810d098e0ce2112c053089247d462a85fd085e480c1e68a9d0b2a091c15b8224814f1cdc053850b802e47f2053d15311761cdc029924908a2142c053414783fe051a373c60d00f2484c3738683034e0a7c15c888b09aa451a3d3c30126e11e663068537019a4d6239bc05311764dac34188128dd316ec2f246658c1a0ae446789188be301e42e792512416493c1fc91b706021d641ac937103f224648a745ed86a619922d3d14d00163e0a293c2151535139629f80aa896f3b3429342538a7a17b2045c60d0116094c6454485a0ee00247bd4429801a3e42181cd2d0dcd014e02983031f11014e45d842900a510e67c08d2d149510a66968812877f0184046438598ae3e0a0b4c60b029e0b0c0ce86dd09c9032e00e84b7085204aa029c68700a601f600e923c80bf3b942d3405382d223240b488bb00a6017c8db8035069623cc1fc860d00fa00247c2848508722af4271407d8c1a0fe484084850fb201f4845405f82d2017c1df8f86810341f484580cb00fb140c829405f80a622ec0b4805f069601f447982ff0a7e05c41c581f9085e21c404083851e81020657087d901020024271cf910a063d62040d0891bea422a03ec05302d217c202fc1691176014c1a585f10a7e0bfc03e8385010200243ec907d20a64de4281884500be422a040c009010101f67be8f4100fa3caa1c2c009208d05a645d805324c205a490e8f7f05b2486c1c29205001a2a448f94385a36200348f980b300164894281914882d3498445d805302d20b641fc8035000e0e14924830307610e1617f860d16ba0a7c13088051456492216cc4511226131c9a54169917600d4930805302d222ec04b873705b1025e1fc91b7046a0cbc04c8097070a48aa04bc16b012e481a0b4c1691175138669e8ad51db102ae6148e13170902661fc82ff0c1a140c2388c510eb2493c0b5921280fb14fc63581ff0fd61fa403e87e71936125c04c84f280bf227c5c240539176014c0558035000e498402f83b18a763d047c093790bf217f44228f8b1f1e227c3cc8edb05e62e147c8405f80a622ec055805f060700348fe405f806a017c54881e11e823e0479584b106050786004908480bf3e4c548805e8103003483b405f80124232029c8bb249202ac02f8169000e0ec42ef808100a505a622887dd000d017e30681710716294c02f8007071605c44948207152218341d881e10bbe05a477287a70ea61adc270869126d5138615984e10dd10f7630682cf09c60ac406c42d985b23e12190c3dd02290b6600691f881570c8405582d911c200d49308737a41a1954224800d105a3e02224d0e7096247d2190d21f01560b64906803524c2112432a832108d22052190c321246d191e005914686d33e4c005915c867316342b440ab85b21a1c875921924121cdc343923b248a195425992411f0602ac005914c81571a1c92282fd247614ec19c907f0156490c32383691ab90b6616c87ce91e7421400991fc91c33dfc00691f2919b42040048f8491933dfc004907a9187297482947cfa10a00247c4434ba11a00247c942d98a02) (q (ReplayFast.packedGroup 6 0x2d749e68863056a080206ac215057249fc5ae93f905ce0d8204ac039017e035404a87ed2671025601c88bb012a15d402440d58072090406a40958072025405fc215038237ec195839b073a06ac2c140958072213c04a80bf00720fd406a879305e603f49a08019235103f629d83b526e2464a05fc039012a0fd406a84eb2685025601c884f0072025405f80d500a61e4c179876d266e4bb426b919681ab08542ba8619029e018c241845f0bae16e406240bf80a600e412080b986ba194a04ac053012a10fc30080192615025601c824111a9024e2a083010eb21b3c6ae842f0c7607e469e8cb710ca2dc201cc039006a00e443083c7012a173c05c83f90126441c03c860d017e14f4219830114561f2437281030d3a04ec0fc891901aa02cc86d84d517ca2cd206ad0dd00163d4a05fd12f225a44c43ac853f06b21e9c0fc891921ad024e01c80950b9e02e41e386d303060fe403c88610c1a013405f853d017a0c0411b8a2b039a07143e486e50206040434e81f906da24642ff80d504061fcc34a80930e1e32f445184b10fce4624063886e81ab183451586e50d3a07e409d830101660354063846b0c7a2cd206ac06b14c2463205fc07911aa14fc05f919701aa1e9c0058fd081ab002c7e940bf860214fc03c860d12320ae452281f9041a208434e87e90bfe216c9aa8b8526a502e604a8039078e218405e80d5001602e43008fba817301e405c85930a761ab4306807908e213543ac80fd111608ec1b380bf085e27b4263935881ab1ab43d240bd8c020ffa05cc5cf0ec102561e3803907b205a41fc82350662140c04a8457089205ac21840959b8202f4281815b0c1a0b4c19783f910c203541e582bd1b8202f43b986b90c1a154c2318301145631444df8ae30f921b9405c81010d3a2cc404a8c5488c73ebc005917c81ab066c300832f07f218340b580d4866305a419783d9046a00e41fc83c710c218342388463093244048899115221e445c19880b28933122c881912f225a44c417d8bf688c70cbc1fc886108c6177415e860d08e212645b58a2b0dca4bec180869d18a207e45b888651896180431c92d689334bbc97892f30eb20c0462844638c1a2184238832f07f2180424580d5256e4ae45fc92ba81ab4c5417d853f01a9115e7a2800b21a511267a1800b21a110ce300912288633d2c00590d687973e74005916a8337060c24792b482d3066c0b483c70f7200e41ec819b02d20f1c0c1848f11c9066e0cd911100720f640cd83c7091644aa0cdc03907b20f1c218844925f60f2c29b819b085e10cc22b846318aa12c423fc7b71f49118e97884d522f1115e050938d01890f2e30683cb0a3633bc07044498a2a34f4267842f25f610ce11d8552886300e41ec83c70c02122c98743d98b9e00e21e3c0390667218414bc05324b509de35d8613108a0a7c9bb8d491c1905162288d3d0c1a11fc750403980720c5a07ec75909aa222c05f829f0ad5035602682770bf605d4570845717d21f1c3f387ff1e020a5c1a981010206126444f8c4f0126031c38888a70faa01ba01cc2dd01fa00e40a283f900f20ccc34385990c164b1c95a83c72212440406a867d0f050f1e1b7880308ae17721b7d3870fce25dc5c14333828a01e401c83331c524efc1e34333807203f40a2868707f20ccc1b7870700f2147c2f181f903a620ba1b7c0792256154c13b85d109621122199c8d500f21c1c0078fae828b051416ec00f1fad08c621a86ce828b03f401c814507f20b741108e29256a4b14303823085bb4ad49628e09086a4b02118c29f0d11051601c80fd046a1a1c218858507f238a415c8955056a181c11082d30b2a13f411882dd0666134c0a24333966a11ac21783d885bb3fac00591ac846314f414f863509a2382454b886f179627942178433108621149ed93770d8a1b0c2ff87570ef20dbc28b82dd0cbe1bd4487888d11320ccc45a84630ebe08c43e645958c0e16522c2c03901fa161434346bf860214f421a805d003208ec41a84cf0f8a040c8d4813b0f79161635f83f9009a060c2c2800f1fc5161629e84d11c1221bc21a88450f864ddc44f85ff0bf61bb4180846b0d3a1f3438781010eb607240e285850e811bb60078fe88d7f479c3b686bf0a7e0c0470b800f1fa110c6376843107f11a262688e0910de10bc42193db07b21b12218c6070d121c1c39b84d11c12003c21784311f5d1c1e0ba86efa70e1f9c4bb8dbc8ddb1bb41fc87070dde1cde0078fac8e0f1c1c0ba93870f16003c7f3470789a2307c0ba46ef9c12147e21a851e8ddb479c344c6890dda003c7e946ed89a205d43f386bb0d7f003c7ea4689801e3e9a2ccd3bf003217fc1c491748ad70b4c0cb81a713d6087446043c7853e00642b584eb078e45ea2cac0190b761dda07ec68701fa05a41ae40fd8d0e0d74356814f0072033c07e80a0878f14ec9d68e9b10060f1c749456b8032003c7b244eb801e00647b84039862e1a1c1e886870da613ac01c868700f2180499391db0dd614fc00c82fd02ea1f1c3f381030d7604ec267819d0f49147e0078faa8a17003c7de44d983961362275c31709d60f4434344eb80e21a1c024868709d6164a279d02f266a072c3e644eb8d0e1b4c268868700721804993851f23b5115e13b84f288ab14fc1808d5c807300e418bc653117500e601c86ad0533) (ReplayFast.packedGroup 6 0x14fc70b876a804f01bc06a8079003e00e400080710132009c8ed81770a7e0c0404a9305204a4c24039c50f00e62e1204ac095205a385c81740958a1e1fa4007885b1f762e147df4027804e481a037c01f0072025403780bf01922a441fc860d000203fc2ee8553046e072c80f40ff87f2066c17f853f000209dc0b58175099e1f1c081813b204e066445640c9803e01bc04a80bf15220fe497d81830192123c95d40c982d6235205fc45109c101be00f80bf0132007c01c8095029a08d4048804d03060cbc000806f0c6a08843038e2907f20a7c06480ff25224a4c00c916b03a61a2494d40ff8a7e0bfc130861311c62e7c401836d040a1f1c3f387f7020228bc42985810a0a17fc25c40c9829a0fe429f8e29053e088431a832f01220c045cf80c9259e4b340b1901a81930c0429f804d030605d447186970af21f1c3f3836d039207140808a2f04061604094406f8072007c04a814d00020cbc04c80c907f24a3c11a80ff25424ab435c82ff0a7e01340c1836f0032200c451825f04c21c44387827506d60aa4408880d0bf61f6c34a806f0fa64e6a07fc2ff0a7e03fc0ce92af25620ecc3ac9371099e3144082916e833b4a941da92a681ff4aac95b879f257103261fc80c901fe4b3c9668163204210d400c85e310da3ff207fc3010a7e03fc0ce92e925ca40741af80730a1d06760b19021076a408a0b1c3010a1e0dbc3f540ffa5be4bc470b92ee81930c0429f809102ea1f1c9c387e70206040407f86bb145e04ec2c084cf02c60674064870717062b2c23681cd2049032629f83010206460426980c90af240ca0b1c1750fce1aec5178505060214fc3e381010b02040c2d4813b01fe4e1c048804d03561c1c5c18acb08da07349848d17206e219c9b8838702c5073628284cf0b5204ec2bc86e3053e03249d280db1b5506ae97f84cf09a613448cd903b0333036c14f8578829b024405f800100e205340bbd29f02d3003c7cf414d81320f940b4814d02ee1fac0ba850f203505de29f87c70fce040c35d813b018e133c0ce917f001e3d820a6c53f009a05dc0ba87c70fce040c08086bb145e17fc06385810a0a16a425c884d0faa0534037836d06b105de29f88d3259a385c96d41699eea003c8ea4099a616003c7e04095803e00e408380010c1a173c11a91b7012a485c91c922b0cee212422d409590c20cbc04a9205242a483c7be80990c8d025643083f9023646c40a28503245605ac04a4145823618342388c51025a05ac9128093244104b692787592495046e913816b24a1041e3439228820b14cc3b782bf01b5009e00f807124521c24919401f803e2e6c98b801f803e01e401c82c10002009c3cc842f0b9e041430081050582041c1b4410f89aa038a083c07905822184083885100f20b04430810709aa08ec0058f84820f453c8ab915b0a761d642fe861d0f624562082c861058201e4082810700f24c3c11d84d51195041e8c0918d231214ec3ac861d0f621792082c2c101df0c6c8c740e38816209a05ad18123120ed48c64027804e00e400f8601058208fc160835c804f00e400f82c10d0e169a00fc01f006a009c00f80b4804f007c01340b58c020286980800f1f6901261e880278d0e48ea00fc01f1522009c024847f0c0202568a4800b1efd012600f8049004e025430087d1012b19dc0c1848f115901262e7801e804f00e400f88610c1a0004234814f01420e540a2852f070607e41d7856905e6178423a842f004e012404a878f253221c494d4095a5de21c49784049a53a1e3c979402790c2060c01386010092025458b920f10e2484a04ad24b10e2493a024d2150f1e4942013c049004e4c44989887126290126919923710e248e200fc6eb016a213c05a803900020c6410a8575012a06ac0a98793003e37ec179810501ee046c2548049268a1cf48ca40498aea012205ac095007204b40b480010c1600e408780e3039a088471489550f460a7c0cc8107016a09cc12e87fb0fbe03bc2d3860102ee40940e5929e81df00642bf8601087e45b42bc8ffe816b01c42b485df0b0e03bc05a41cd80924cf2071c14f01c505a601c8001025a02540878169039a4abc91f9347206e4d142bc82a5053e1ebc8ca41cd82d20254024c0490d0d05a6110860701fb03f40a787a2825b028409683b10b4d04b6050835d014215fa04ac039012a000418c884f012a1e4c179812d02d2194a08dc393031e046c17180b48357085409c8dbb09060ce20b4c6010b261e9499384d111e104b63439245248645345ca88f0821f16cc06640fd832e1ca41be87a281cf0bbc172818e812b025405c88ba812b053c07180950c6a039c050877f1746063454e8b230fde15a2073c039117602540a78a450dba03f410680f7025a043408782f301cd03f6419806301061e8a073c52f029e1dfc5d1829f04c2200c3ff938726ee00043d181f901ce06d407e929f20e2405207ec43507f5039e3008428812b053c04a80e38c16074c31086dd041a06aa04ac8bb007202842978551029e000412386350f5e0a7c15882bf012a03dc1068a9d00c61e8c1fe93c7090a22ca04ac14f0002091c096810d05e60d1c1a68b69099e12d440380e705e217fc2fd84e70d6e17ba01cc03901aa2a4404a40d5842a149c06a80fd0be61e4c0de8dfb0626250412680f70556038c0c740fd842a))))) (q (q (q (ReplayFast.packedGroup 6 0x132c27a8f75174e0312157cfb505ae298c07683b91f7e46f4267863685531cbc0618110847319fc2fa8743004209d474e8df102fe1ac429184c50bc2161c11c864510510a5e0068fa9052e003400d8fc51f460aa435e82d71fbe3f8c68380131eee3b2479c42a9855217e400e80050bfa3f847e68fdd002600843a1804f276e3ce413a86310c563ddc00b81e70a263da49ce83cc855300747eb42a58bfa3f1a14bc00d1f5200347d1801b001a3f1414b82d7054a3c8c78f801705fa004c0fe8f111e1a11445ce8c371e410a960028f4d003a3f5c2fc80171ed23f947ee80dd00263ddc1368f38852f006c0068fc51e3600740028fd71fca3f347a6829588160a3625882778a1a0142076c14f01da11743da427587d2163a136c45104c3100420a8474848f00148994241880219ec243865e845b19d411684908477077c44142379ad219e467885e127ce395a112ce0f2605088600e8e0e8427004c3ba4207802600344634205974a0faa101ccc7262d07ce009800d1e7501262ea85d700910786009800d1e69072e00981ca839b09b42cb826e8397006c34241c9803a0b620e2c01d155106ae00e883e834b007c940419d803a146205cc0190171025e3438096829b05cc24541358cfa0aba096c01f23f5009e0138034803f007c01a40bd8b6215a2051c3bd279101f62298404806b04d4842814d017a00d409a801500fa48ec916812d014501f609a801500f904b630285fd0259051e8a8801d229902f601a8079017a124c0518135006a00449178e850572035c0f98822825b16ec92a40a3814602f609a9084814704d43438385026a069409a80bd026a0a5409a8035033a04b405181ab0cca00448a7915d028e451a0d5c89d0fe9028e029831f01460a341e9412d806a0674112812d0c1a004437441a580123e1a0cec60d006a067415c89190c3e258a0cec1350fe9066e2ec842c8333007499b41358c0204d20bac66b0c9e3b6205ac0b5231d04d685380150269058e2db815e829b01e401a4135826a194a051c60d063e078c54d81bf0146084c21b80f705564f8a09ac0350c1a16ec3b2412d8cca00d601a90850c0200d485340c78a8e031a083c00f1e7102fe33f856711121bf47668510812b003c79340818a8230a201ac015020e48f4083921f0102041c04a812d006a000405f8134825b020416b810700020a5a040c107012a020416b8035017f0e9c09680090299020604a8107010202fa0a6d07901924202096cf851efa03260a282ca817f04b484280091efa07fc06485e881030254083808107ea00d40a680091fda02fc83e414d87ea3c4c7c080bf817e038a040c107010223340f08f810bf23e2c7958171040e084c30681a503c60e7c07b83dd00223d62040c095020e2334306801d02e206940fc842f029a0024841873920d614fc17f88710101053600e8f871e563e347b9853f05fe004443884e2828b14ec9c387e708560fea04ac095020e0d2a09ac053025b02f484341298ac6043a082c7c51936041207ac2171b0a1f5c6fc80f50381046e0048fb0821f1a0420d91a281930a7c064410788121be2082c84701ff0bfc29f86bb0ed2098207ecee308c1031e76688ec812b025491e8653012b025469686c0812b025406340d58ace283c70d8112819318344678e0c818f002421c40bf899e119205ec0091f1902e6008800b1e6502963298096804f009c05c80a5003d02e603e801e804f009c34340a5803a194a04cc00f1fc9025e029923e808f053c086402b8c0e029200fc02b006a007c015860d1136007c015860d26fa026400f802b012e34b424580468133007c015860d012e34b44ff877a812f007c766801f00562a4469680bd11fe007c0158d2d017a373c00f802b0c1a27fc69680bd185605ac1fc8099000203f410e820d017217f404b40bd803e3b34015801f1a5a02fc05e8046817f007c0158a91060502f6015801f0a0218340b583f9013200047c080fd043a083433080b9829e1b7421e4099866600aa04bcf8f0016456204ac7030179024e324923c80e70754037c71b0b55015601092e6809f14f401084a91726125c203884515b63a72025c749166d01262ad82f8807304d4027804a805722ec32988bb004f003c02a401f803e00d4024801f804e18040378a9100de2184039801f236e0fe411a860d00720004013809500f211c4930802b0132183451587c90602025c0fc89190206024c803915b018e038a049c09322ae043c802402b803e009c037886100e600ac04a40978d3a0d643728a2b025902561fc91b7046a0cbc04a80970172140c3e8409787f202549078097240902e61fc91b10289025608d921480e7173c037c0270c0222ea013c01f007201bc03c80d5004e000430688610b9e0fe404a91bd017201cc51586e50da60c0427980b30a1e40b2039d2a126264c44813830100e502e63069315255240c451581cb0dca06cc3d8885e812b007c03780270b9e08d406a83f900f218344308471012a48dc9039239012648ca04cc6e7241d025603780270b9e218406a801f005717c4925402780de007c01c8027020e0fe40158e29057202e2015c079012a194c06a8079013200040154099833a4a82015c079005629e415c8019016902569859315266239a499a402b80f200ac0b180950d7e411204ac16304621c92015c3010056) (ReplayFast.packedGroup 6 0x3140e58183002604d4002812903e607f435541e1825207cc0ef81e104c2053c5738e9706420ff474441cb83960314105805703be04d40c18013025200140f981bd037e0dd40f0820903c603dc147818105da0b84320821283fb077c0df89131dbe078408584150afa366a0f9c1df037e06f473b8add04920a3c39a412983be06fc17a812911b60e940f941dd80421d0c2b081fd097a105c41441d783ae077210dc17f05ed086681e85f9205507f633e86f709761aba0f0c1bd03d208240f940c5800a03140fe41058bf2447a062c135000a0c6c062821b0456088c00181df020a091400681e11faa00ec1c682191fa1091600980c525d908ae062831b026a3b6c9a74223818a237a10dc00300ad08663ac81bd05e607e45f0880510ee229431f870d0cc62b7a062c0030416004c18d801d026a001406281df1db606fc11c82f30f3600347eb8fe31fca3edc258862717c1082e0068fdd0bf23eda103ce33260507ce1d182ca820b077c010810503be39dc2d693d91d39077619288890ace096c2d5883b04320e5a065c2ed030101f60ef81bf037a0bd403e80cb03e607a474b8cc88197081c065407d85ea077c03e844303ba177c45081e30ea23a5c31642078ac60b6c1df88a083e710140ef81bd037e08ac06f82091c6107760ef81bd03d2082c1d1873f0e45075e50788890ace0c9412d86570de101f62aa807c8353383c9834057818a004e00282e70026015c09a828b15ba000c11c416181ee19b41b14135801a01ce5e08fb680df01bc35840578026015c44181350d7a01ca09ac01311064edc0c181350c1e220c1458161042504d6009805711060e24039c28b0d1a0cdc92b800300e503b6145925680af004c09788fb110603b409a8057001a17e47e740578516004c19b925705e6000c44380050306075c0e1939f05c23bac0d48251001a015c033842f03ba34a47a741dd8bf228947bc41d783661fac9c385f9001a3de42cd8698826b0774076c013001a1e5202bcd2903e5004e076868300260a2c3128183066a495c18983070282058409a80f703ae4e7c122825100ad05061459257066e1a0c0a041dd85ce2e920a0c1d505aa1d4c2ef8af881db004c0c1888303be4e5407681bd037e03ec0a081690302077417682e10b9a0a4a0b4c28105de35a20a0c0fb03be06f439d820904460a0419a8ee90ce633c455740ed81da081c34980ed8026220c0ef939500060b9c002838d037a0bcc13e821b0502060417093fd028246f48ed902b001a3d1c7e08fbb01c702ac7df405792820a4a009c24705161a0c071805705ce001413685f502d2006c95e833705a6495c17986830306075439883310c1e441c25892c7002632f4076909a86630b5c95642d38c120b4a0b4c00301c60b9c02b8f9f02d24a7c364845108e6244c263800b0ada09848b6416981c605a2136c0e311f5091e47b80e38006001407181fd801a3d32071c0e3001a3f92071c0e300ae0c6c123828b24ae0bcc0fe8013001a005c2588f1b173217e47b48f391eee09b47ee41fd8d2617ac0fe431b80360a960068fc4848f091c0068bc11f81091e0718057048e0a94009800d063600345e081fd88a2003416b8d751f763efc0fe84551eea0c7e23a848907990c6e4638692854b17ac123c333003600341524213803635120a4cb1b223d038e07182e726b5038e18f828b00ae038c16b82e724ae0bcc1e0800d04263f6418d81fd1aba03b6297891281c70b9c3a7405780ae4ad402b8005220e038c0768057258e12c4001853b2792211434d9071001a3c52076c05705ce4af2071c057001a3e7a02bc0e300ae00140068f4a80af000c07680e300ae0a2c0a484b1066e495c1798331273e40e400681e10f223f545cc8246866303b40718057066e0a2c92b8373001a1e440f285f904d23f3a123c33923cd0526173800d1f95038e076828b000a05cc0a48331048e495c00182f30026006c0068f491e1e3c947aa85eb0816038c29d8f5300a2133c41a83b910b62e147a843399dd60e3a123c2e7048d0cc6002800d1e8d0526076828b0d060524198833724ae0bcc19c800d0bd63f9425893750e62075219cc0030036003478c82951f910cc617387aa829303b4198833302920a2c92b82f30d0614ec00685eb1f7e37fc2568fba8667006c334433185ce3532076c00301da4d342fe930f01db0c7c0028d21163617f40768295207d0c7e173820286373f0c2f58fda86330c8c2b280b086070884180c01d26050846225821085f30a149e742ef84921cd2173c01b05b3003416c42e3964a1ac216cc01d1f890b4e0068fa0859706a413f42c790ae0cb2108c211107a01a2160c2bd003a15bc2d742bda7561b640d542af803a4fd2151d1c30aed0a5e18a827084a712c45c9410584ea3a72076c5fd26cd031600682971f4a003414b8f9f001a0a5c08280c5001a0a5c7da800500363ec40768fb305ae1af47dd8fbf03fa005c0098d071ec23cc41518f7481db00147a38f1700363ec40768fbb03fa005c0098f611e620a8c1298f748547060c0a783911f7e0a8c21182f31df20e641d182c7033d03b60028f4711223ef413d84b30026005c3518f311ec203b47ba40c5852e00347cf80c5020b007400d8fb0818b001400d8fb11f6a3f040098f3105fa005c7b082af1f7607f421181b5053e0a8c3f48fbf020a)) (q (ReplayFast.packedGroup 6 0x113408981750f820f740d0816c81fb0dbc23e801d003e18341f48ded07e6071413380d727a603f2022c01d000a007a016c01d003e001400e801f0c1a17d4001802d06da18c4317874917be1c6438b8111011601140b0402d8286007400f8003005a206400e860d0d7a34b40a181170bce3b64132842f053e2c6c09f825d10064e1c1fb840b068904fe13d88ae805b283c696912b005a09ec9a6402d941e44ac507930f003a007c0f5860d1a5a008c00184c9141e1af41b08143022e40e42ef85e710fa4f0c132813f148e2fb4016892084cb0074150801e8287007400f81eb0c1a0c6c4b181a3064d00a693b82890052089405f8142805300a405f822483db00140a1c027018e07b411c4029828600a498182650513001401342658056007c12b8e0e805700ac25b425780423a74002827482870ba481a404587320df41db4023804613341918289003e2ea410587be80470c6444093df05be2444022868d0646095c19885ed0e4e0dfc011804b069e050c127829d1be209d4010404b8c6218b42438dec80474f7c191868d11020b7c12b85ed0e4e0dfc18c801f0096008c34682e10be9012e44093df05be07bc12b868d04ca1d8c382804b05390996191888127be0b7c18c8257003e1a3413280f706a60e5464c426585be0e9414e8743072a206a12bc003110e004c1cb8319110e13245f9888127be0b7c3468323074e0b2c190939304ca4dac63e86fb04d20f3c27e874717be14941f682a90a5a17d42af8127031a19c402c82568597221c16543a7910e004c44e84a0872f2adc250433191024f7c16f868d06464ecc39687470e920a74198800310f90cc6191811286331a341918bb30aca0cc4396430b8616000c18c439580461b7c39343938c62100c398852f1979084e109837a87230bf40da8a650fd10e1e00d837b803230f21b4d0b509fd042e87d8b8521fd01de03b84050412042c72c806484bf097c966411d823a4c0208ac55902aa045202ec05d27121f320b1c11302c60432168c5f924f108be34391f6823b25449664107820e42cc00c803520c60c3c43d4107806a017c08388bc822f099c68e81c4820f01e430689cf0d060a2c05993490d623b942c8811681672fac3fe8514811b07ac134887d144e063c1c0811d0b41017e1b590bb045e432401a80050006413c7fa803510f205641c1909d045e0234168805f10a9023619a803480bf426417e805f06d20dec01a90ab0116041c002822f070a21e40ac8383000611a423890af0eb202cc85b808d071618bc197906d00f62fd2168c107006a0e1402f80dd0962430c839838d070e0b421c6c1df06da24d21c3c05f06d2022c01a8005045e21e40ac800321360dec32a90b7011b4dac1c5862f0c5a01ec04686a50e9605441e78180870b1834859438380f2049619b8125056a172a1bdc03503ce05ec5b88c8112c505d60ba8962864f0edc0cf421783460f3c134832682eb00d45b8837b0452079c2bd405f86d200d4001803505ae4dac00e822f0c0e05d45b88e0d088e3b6422c817b042e0fa402f86cb04ce1b6c27d82b901ae1a441488c78842f18c401a821701ae0b4210bc74b10f505d610b838302ea18ba1c1c2d706de193c9f0436f958634f21b6c1a31e02060210bc21f042e07e401a822f0c0e070c0f5826901ae0f3c00289cf032a0ca414f836d0b422f346ee86c7116d0db600e8855142a426c0d887e90016326c32e93ad20d108be1b48d2d10f5048e25888368187231484a887b006a030c45583368187030c11781218d0200d41b383370516048415a92570d62048c196874b05a90dae00e8369820e42ca1b3c681066e0a2c9e782bb056a23a40a0430f85720cda0acc59d2159030e117802b0d16007404a80a910f60c3c47680210e8612fc01f85a50f0a030c0ac8726861f0074083864c812b02e404a905c845f1aac84a41bb804e49740ef81bb06ba068c0df818107de258c05c41bba4ba0c3c92e81bb1c4a08ba1b1c4a9004210321b0c4b116290d7610a81bc85d3000c01340cb81a6036c66e82e90195035e5ed80d701ee0ac41ae435f9dd6256218dc2b106350d7630380d7079e06521acc2fb18510bb600782ec86970bbc1268bfc8657240c4c98b3e85df2a747598bfc850310b41404241827a0bbc12040fba4ba03ec4e78478827b009c10b8df90d4e0ce40e08e81027a273c1954339804e085c30384af0ae50cd692e8c2f03be06f40df83250682068c0c0828f046d0c960ef8cf71cad090619286071bf2085c1208e81027a06443b8416983024e7c0b44333a4ba0cca120c4af04810a4e38f871d0e260a4a029c05324010cce13c830f861e2e22198c68b06621b4425243318d16129463786d908410c962ba803486434e4c2e1431b857e09a2189c01f23e10c1e0098e70860b17cc73c42ef88a6157420242ed8012423a170c2e10026181400d831685c3181c17082e7801e3e6a170c6050c0e49da16dc003101d0b4e002880e8597004c2504241837a197c127824085270704202872b1d020e5a0b2c889064a096c36381648503100c762840084fb1e04201426d8c0249aa123c60124e109160b9822b804e203a111c4dd097611ea105c6b5002630fa0fecef104e2036c5d181570659078e27385490609072e00d9228826b150426c40c58026303202bc82f25c5004e00180570416) (q (ReplayFast.packedGroup 6 0x3222094c0f3223e2c1c079c00501cd021e213808707da08b2073c02700770b9c937860103ae00ec06381a4807749dc0b9803b018e4a02071c26d0051031e00e806f85ce49da012c06f018e21fc03780c7004a203a03ec68109761acc28e84a2804b01bc0638003000a009407180e7025201f2073c1df037e06f40d6816881c701bc0639280804b01bc06382f524da009423740c7804e031c19a80fd0046038a063c0c70672090414986fc818f009c17480fb040a039c1b586030822031a073c027009a04ac07140c7804e49740fb406f839203cc249801f24ba0ba403783350482039c0c480c706ba05ec0ed858301ed039e249801f00de0cd40b8815901ce03ec0d190a70c060d7410a818f02fe17cc1b281d5110505660738493003e01bc19a8df5109e22f2073c17101e602fa037c493003e03ec199806f0c064edc0f4816501c6056407e85f680df124c00f833303463b34174925d0be6188c07180fd00de22f41cd821503e6063a037c493003e17cc31180e301fa05c48538333051e08543c980e700dd05c61048493003e05c40c483a3073603cc1748005030a0cd4120883b0aa23bd414085e7098a06441138163036e0db40ab8212844f05c4249801f000a0ba40798185066a0824120883b0aa20a042f384c50312068c31082b1042606520c8c493003e05c407982e9030a0cd412082091076154414085e7000a0624249801f0322068c24984c50326084e17588828413124c00f8171031203ec026860306ba085407380fd02fe17cc12d82f7110505c6249801f24ba0ba40b881f786ba08540bd81db0b06063c07b81f3856207dc4a081e1888a023a0b8c493003e038c07e88be81e7124c00f85cf02e203cc071805f117e429a0b8c493003e07840b885cf01c641b20b8c003000a05c41c5860d03120e8c0f6836d0d8e06dc2d041e18b9e124c00f81e103da0624071907283db18340f4c3a305620a9a0f0c493003e000c00281710716173c30686c70bf207840c4844f0b4206dc1b641e181c6017c8f441c985ce07240b981d7807649da0e4c245007608ba0c2c02303ad05e63ce826082570074095412f80460612085c279004d003600682ec820f030c0834077800a13b400f403ba4de20740f491fd0006001401d927d037a06fc22889131dbe082403b84c71cb207243f184a1025e07845db403b8006402c002803b003a102c0df82f302164a3435081ed02f243841b18b9283db102c12991c4821714ec02888350942211c42d8edb26f2042a0f4c80f03be2eda0e2c35f0195066e00f91f683131bcc186827882f317e487c4175803a4b8a02ac4a900a905b600e927682bf00741034157a4ba182c113413d827a3dda0a6c21d02ae256209fd1d117264b7a09ecfa31f5205ac7e64105a37a13c481588df07d628ac3e4810522421fe49974105820a30a417f9326825b0a441d640b98b8216f429b409581720252088c347078503f60ef835d00bd038e02680e301fa0bd419980050222077c0f990e303760db4755818d0b9a2ba2088c0fd022234b44414111910603f417a8333000a0e6c7668003009a4edc170883b0a9e156c41282810bce13dc06080b9809a005405c80091ec503f60268003027a0cd407e81a304f2044400e883b01ca152414085e7025a37d40d786810dfe06243588179037904b619a8882822303f40d18279066a04f4001804d018e18341c581710882113438587e1030e057400280cb0222177c08b8df511050446216827c81fb0cd409e804d000603ec92e80fd03b60d94088858301ee04b4063860d26d6258c15982b105ca1a4408b8ee50d6d04b600e811f802a046e0048fc4822303ec0bf80fd83d21cfc0c040e9956a502449740e381c6007405f40e3800603ec05f860d05ae001407183331a5a08ec1b640e380123f047d28f751f6a3c5c7dd8f4705fe00447b085030a7e038a063c83b0efa10049a58589033502fe00a811a805b1b54358402b9002047c9d54029825a00748fb4025800a07ca011c0250e42008a012c013004700941e080290045009605f8025054a49da012c0c7017e008c0168889141e105420c8a490ace00ac0108829276e009426086510b7e006440f8467029e459a011c0bf004649a2063c0130d6a1a1a05fc0c7017e00aa063c027000600ac06381ed04ad035e0af85d510f902be2fe889480571d7400984a11d9a1d740098023117200a425080fd015e0f0401580d7002a21ea06bc00317a6053c2b38047000a16845ef81eb009502369d8808d030100ae0018e3702da0c7418880050562068c06b802b031e08a45d18641029e03a406784f710fa1e5a07ec02301fa22e2057c1e7015d03f63ae80130052033600c86a8815f06842bd402d85b60b4c4078029005a08e4250402d8782005484a80af042500a601486bd0059011600e80e1019a0f5c1ed848d0f5100b6014802d01fa00a40168045022249f40a6800523f90446014802d0c0a04fc2504045805200b440780290c0a011400e8111047204fe44485670a210446014802d09410116014802d0002292493e8045029a0444302800300a50446014802d01fb4edc25040458d7a00a2016c02d003a007c001836f08fa01141d281eb0e920c443168cf10c960b5c6f6872a808b007400f86bd000601141b7860d071a34b40118e4301fa159c4ff82d7073e) (ReplayFast.packedGroup 6 0x2a401689cf05f20d9c13483cf01ee012c0c0927f0056092431640a9862a010a025c02d00360d9c34782f9000a273c29c8269079e0604015804b0579004600880998332022646b801a802300440cc404180361a3c37e401180361a3c00e804101321f3c77389cf000a171c00882b902161ef426f83688023006c083801101110266020801b003a14e4038892d024e03140448099012e02440058f488133006c4968127018a179c2a4855500e214e401681250b3e11dc1fe850911dd022600d801d0926051c8bf812515d101060b980070036007403b86488037010400d801d0112023600992768113006c00e9303003600747384041804e021c00e801b255a010400d81748083006c016801d2686007400d808d23c6007400d8089266e007400d80fb005a023404384ab0a8201042f98099015204ec5198103080e1f143e387e9114606cc727870e8153150400280fb0152007406580d3038605fc17881b318ee1fa442d870f0e621a7c35881a88133150414f818d10d2238c08d842f027601ac02f40418a82000c020829f0c2e238c08d81f902761e8c02f4041800a06540cb817b03f2032c34e813b0081023600d801d0132001407d8003005a021c0a780c701b20c6c15882bf0302127c2c5854d011a011a06cc14f000a063c065821d03d60ab2063c00502f60712044c01b003a022404cc11b00bd022607d801b06020224110801b9a6a006c043800f1f4501d600a805e8037006c013800500360264007801500be2f0400d807501f602a4013800f1fc6151c7ef87591e9a000c17e802d010e031c0be828f0522055c0c78029057e0d0c05d81330ede29aa063c01b00ea03ec0548027001e3f8c00e83ed05fa00b404385471fbe1d640638181038607ac18d81b3031e1f940fc821d129e1dbc1948643078a30ca063c681000602a40d1814d27e60f3c3a586b0811318a40444099805a026200dc01b002604e406384a08037006c40740c58c5201ca044c127021d01d60078fa8807f1764399402d80461a2c00e80c50bea057403a8005005a3b3437e8125139e4e4c001803f07da09a42b0855701b6037c48f93910252038c0c6845f08ee041c04480e917820f8c707402d80ea1a2c06285f5002603642508743051600b419b40db8006012a06cc0c500ea004c345815880eb057403a801d012b2f040078e0e80eb1a2c06285f50046021c3a1807503ba000c07d86e1009607ac06c87271e0e40341bb809481b31d0c3b386cd04d20a3c358407581f6008425d87430b5a12fc34580c50bea00740b785d9083e036c063803f0936012c307831b01b20bc403a415d803a35020acc4a100421d0c14582e2818b00740138159018a072c8fa41598d6a08aa062c60102b2007406241598c02009c8fe40db804212ec3a193b7097e15841f38305007d02e605c80da80e70c0c0078072827304e400e860f003606bc2504139803603ec05482e681f703ec00c813882af083410e80f6827303ec00e8eee8257007432441278aaa078a07dc0fb001e3da207dc01d232500a63dd86810c522a745fe802912f5031e2a38013018d01f6043801d02ed00a62748559094d005e00b868109da03e40f28029061e0cdc001828b056e0cf403e80fb0216075457c8591069a1c5409380f70cde04ac18582d504d205849cf83791dd6197a095c28b067a1a0419b81d5069a004c00e8087065a17143a184a701a20844061801505a1042e24e84e90f0903ee009830f1f2e003c07d41058416203a07dc01d041649aa014c20b0455005e2a3801701e6004c2a3816c802f124c14c80fb028e005c2a3802881f7180414c801d22fe005c2a3926a81eb021c36940f380260dea073c01d0ade0672071c49d02b5036e00e849301c502e600d854b00322e32043c08705b20092056c20b0049025627780da810f006c0124043856a09c201dc2b1057e03da012c12b01721a04073803b004a0ccc07d925d021637d49f9821b037a0d0439a86b0804b03ec05c801d007603d4073800301e6497401283a3020a05fc0958681035e01f40218215031a021c04a80ad02de049c17b84e9111d02b63408d910b5a12f40564095803a0252021c0b901ce04140bf812b00fa1a0401d801d01f60e8c0ab81a3031e070415882e51ece0bdc0728043094e13fc06885b902720252095c0fb110504a62ec85e7055d041601d80e701f603f60d18181051e220a07dc0b9007603d407380f324ba077c19281bd037e0d041a681a302ae060414780df007e041205cc0fb007603d4073925d017203f40ef8325009a06f40df834103460db47558181031a0a3c08281bb00461734354410581ce077c01d925d046d03ee01d80fb01cd02e605c80e7007604a40828333034604ac10a8a91031e0ac4007823e8257039c01d833301ce00ec0078009001642840f687ca820b04a405c81050012429a082c1290172003c005918500760854073925d0172000c079802505de21d4981860d020904a67db80b9898604a405c820500763b3407a8025096217e4629888311be4d749db88370c1a38ca05cc03b01722a440078e32817300ec073925d004a003c004800b070a04ac3c381ed01720a7c15f815901ee09cc0ed8181030e080205cc0e7007607b407982a7033e0e640ed80b9126a05720acc3f1082617e485c909f028a300a095c009001e)))) (q (q (ReplayFast.packedGroup 6 0x3a3c418930b0a76014451f88351072071c0e78c9b108e216c37293ad0096125c38782cd130501560029343052a449a029c001006a4b7c97082070046474409f854500a9012e01292cd1062097a024c025255900d601292ad006a0894046803f25c5010e000933880830ad418a826a807f0a2c92b8683066e000c03c838303aa03942d5403d8706081a01ac01302e600d47e2800d8012003402f864c806b00d47e2800b24ee0004002800304b200940388207044a37d401e9339206a449c8c984b1007e4d0c17e80dd23c6053c0bc80cf018e2a9406c807b06360e4a01fc001224e012456e8023016e09cc8f1852f0c3500f60008df500e2096488c917f260a4c2401e804915ba008c01080b704e64754254852f05f6047201ec001204a4c0412c8025261620c401c84e523aa0bbc1ce800117fa2a740a7834b0a26127c03d862e807300049859301004a07e410e84551aba4754297814f093d00d6000819a804b4c0c1838024805b00047eb402b841600ac0a58f6880573e6c000801f1f523edc1878bc0805300040c18025214a426485180c913e642c2008c21f0021007600092d723be4c440b5931a80370bcc01180d4802f000400f833705161a0c1c1888705764f3c0a04015802615c2008ce29006a181c1e7820f01ed0006008800102bd004669a8001000f003c26140018002006c00b80150a7201cc09280068003000400d8073005a021c00b80150a7204943478089008200e402182b503dd00060008017002a006c29c8073024a00fc4724001802e005400d853900e604940168087024200fc2a3801100021a3c1fa801d0082012c02182b501c607bc035806503f208340ab803d06e21d2c17981b50c661f94331894f26f6003c00c8f6a803b005c00a801b0a7201cc092802d010e048401f85470d1e0164054801c802f01cc276801a802b0414015801b00d201cc000868f066e0a2c001939f067a014c085801506e6021c039801b002e2ddc347802d0052256419680d1022236942bb4053870e0002015c01b00e60004347802b066e13e41b9826903ca03ca015c20b017201cc00d8069002e00441058053038649f4016928d00021a3c0f2802b03de0adc14b83f900ba091a015c073003601a400b80f90022082c0e1802d251a0004043807d048600ac0148015802a030a015c05324fa0fe4015813500ba43ea034c01b00d201b4061407d80fa07c41a4837080fb0e642d1406d802a0002034c01b125a01a42f3812680d3006c0348085005a0044105806d011201f49468001125a14bc041408580fa021c016801b0d1e02240208073051607345868222810700647fc90cf09b244fa03ec073003618a40ec85771b222572034c0030209012e00d868f005a039c21d404187360e8c196937e8057403c80882312005004603e85fd0022021c0158f95001e0002015c001005603d4343403f806a006c356803e8057006c29c8087024a4b0a008c08700262172000c20b00560264015816d0022006c025800100d2010c15582b503de066401cc041083a28dc01c862e80d3000401f801b0a721a3c016808701a616d415e82ab056a15240f78a37003600b49f380df067900fe01a801b0d1e00b404382b9007e16d2025c003002100ae008800307ea05b40088041003614e434780350056012c05486ad00b2007618480b1003a08340ab82ab1041007600e806300d60214125819c80b3006c34786ad0152010429c801d067a4dfc08a837103de020c106806708be3584065404b805605b400880350002006c01f8043056a012c1b88083041a2502025c01b02da00ac02182b50a7200b43478087081e0b1a021c03500361a3c016808726763bc41d0828302ae0cb42e9818e807f006c29c868f005a021c00e86670572042c0fe862903ca0a1c1d083690eaa0cb2015c16d003a004402080010256025a008c01b02da00441fa803f0056010c025807700b1012e00883f5007e006c99d833d005a021c15a832d069a1a3c333853903aa034a021c01b0d1e199c29c8005024a034a015c01b003a00ac1438285012500ae0b6801107ea006c29c801d0056049403b8017014900ae01f801b0a7200b4043802b00964e3c0218035278e07c4106839d049e49fc071862b00d204240ce4043810e4e3c00d868f139e09a402183752381012e016801b005600fc00883f5018a012a069c01b005a0b02062c01b000a1a3c3188ad301b60a8a025c04b0c0e0312025c035005a006c015868f1652069c780804b056a055c48780f701c618cc128806915a60de2062c02d003600ac3478d391ad218c43388ad30849012e01a81931e02055a01fc01107ea006c347802d010e02a40258035007e0eac1d1833b055620840f88955267600ac69c403f80361a3c00883f5009600fc9e7828700b30074049403f80361a3c02580350d5a02a429c801d01ee055c01f833d016201ac031819d049a15644ac803512aa016422f40b1893a31fc0d5403f8036012c01a80c50d5a14e413180b1022a15340698955007e019c126825527aa18ba01fc01b005a00746b0845f007e11f446e8d8681a700b400d804b006a031429c8263022a398434786ad0152021c00e818b271e243c12880670196196c22f40cb803600b400e803f08fa361c4008632818b1ab429c83a1131a09444ac806718fe0672025c01b0d1e) (ReplayFast.packedGroup 6 0xd5c1cc801b000e0034306888301da0b2433e84db0d6100a600e834906aa04340a780290732006c017806102f60b12017c01d06920d54086814f00360e6401482c906ae001c00685370db61b5c35888828053000400d8005003a0d241aa810d029e03ac1d2839904b201e4078826f099217cc0bd81930d8e016c070820307da23ac195802a803b02b40018cbf0036055c5b880070019006e00181a3003600bc16f818105620a7c4e7801d03f22dc401a802900ad00d61d5839b1282023c2ec8483197500a600681c3004600542a184ea803b0004056802f056200144e781a3003a006c16f818103860a7c1d1839b005200343068b7113fe045c2ef85e710fa3b642178061006a008c6db4035802a06c43f48c9b0bb600c497683a9203d00c69c08014805f068c00e8005031e258c0fc800d012a0a3c0c081c30053000400a800f1e9a3f5c7f181b109624f445424025801e2f0200ec60b1565006e05683ab074607d407e4017803e0014000801707d6447c00f8013002e20647db8049002a3edc012801b02d600840178d29004a3edc00d83f5003a0024014401d802a009400d816b23ba000c234860d0fe2053c02282ef0dba067c2178187059e0074297823d265500be00a84690c1a006c1fa91e1265e000c004802903721fc402293310c2a0bba012c875004a013c0178882804b0c3c441401b91be006c01f8882803721d444188df00024c5c001801b0fd61fa43e387e7193634d40068fb71a5a009499380ff0012476c01890a6804b205c47e401b802a4c7c81585c903a225ac993801b23b500760ab814f04fe0d541a4810c802f007c00980171f6e01247db860d003a0e0c01e88e6803b02b43068025000a000c00e8023001600248c0805f028629140a78051018e162c0c0401d802a00740128003204e001488d92cf23ce0bec004800b00be46040dc850326224c4c27293151a5a239a00ec001261a3ed400e80258c1a00f200ec0010141005e00f80130002005c1fa8005000600740128239006a01049b5868d25a50106006800f005500d600a91db05f605ac00686ef0292200c692850a804b000498b401d8002005c00e8383262e4c9c8ed8015000600943f5869d03f200d40d0817d27f2065c15c82b5019a00345b58859067e250201ac07907ea2dc40c9927f001a0b8400c80b4804b1bbc0a2800c803b02b400b8005000600941f2803500a6350400080ad002a0cbc1f283f5046a46f40dc81450192022c00e87eb1146473c625869d0c721c4201ac001002a4b448ec911d1f6a40a404087c30f8a003c3ff87e904660032012c001002a4c7496e91e11f8205ac02440178006009400b870b06e60ddc1ba818f12b202fc02f4017815a008c00b80250006162c0258328804b001400b802300060fd401a802500be0104028c14f00a1012e0f581810096014e012805e80a302b4000849f021a22a42c680bd0181012e020814f018d010600a8897001a03bc02080c908fd01060008fb50016460a01ac3990b42054c0a88858802f000c1fa804b00820fd4001804b139e00141348181079e0c2401a801702c62f7c098863127b218b200bc00107ea000c02589cf04d206041e7830904d63bac01a81a10046005c4ac815500a218b409b874d0ad2044a028c51300ce12040dc804f912e0032025c017139e0014011817f02fa0a1402580f717b6013c15c826300a21fc4106860d1ad209546b0806680a3168406b8162809f063c1248d6880970ad453b80a8804b02fc01280091f810096000801500123ed40648fa48043032400a4013803e0084009926e8043007c00985f900424a24009927d0026001487b80250816141a012c00125020a34129928d00464712010c01f0042004c4498001002a000c009804b2502402c2588529238a3e6c004909500620092025c00d00260b9a010c01f002601bc00f801309424a342fc804b009e02440108051212a3b7c22889131af216941ea405180261482027c0131125012e00992888093003c006401f8002082c00f91fc80871fac9c387e70146014200ac0ad254600540028570802b4a8c00a800100864a8c36983130006499c8838fa3202e12c42fc92bf1876012495a8239081609dc9634049801e00342e780092135010e00092bc807b27fc01cc00900bd00d615c828504d500c6228831e804b002c8b3400d862e00340019034801b000499c808d001a00c401285fd267e01dc893400d801a4b8a012c031001a00d4205828d004a014c9754025804a023201ac035266d00c6009926b001a4b8c012c03d0449003601a802525fe010c012803104b20032018c01324d500960218013004a1284018928d0026009401a927d00860a5400290f28063004c01a927d040e0124011804f237d00960218259006a4cdc006d2e3040e01240068023044a013c8f1400d844a4b8c02480250096102c418930b0a7600349e48c550caa2114217930526ee227c1708658801b102c985802525c620c47e28049095200c42f48391053e17cc33e800d001638a40cb930922fe00e4982403188164c2c01292e310623f1402481f900aa150c9d68031001a002c401917f0f8e4e1c08083fb1846475202ac40b053e07e4985802525c620c47e28003000a4464005800d22fe063c1c78e2903a6475498280ab2611012e97182070c22012401280551d16)) (q (ReplayFast.packedGroup 5 0xc0d1896300ea0032001c00b000a01d4006800f0002383416b8389043e0044059826900060a443a58c7904ea18c2007c0ad1c1a183402f8d990702067c442400b90e6017a003c013003e005c0078001000e1834002800b1fae3d34258801900f211a47d48f6903f6133c24a884110961e344028a1f10363f8200cc001000e002c7eb80051e9a000c78d801b1c1a055c10e8e290116258c30680b300523f944ff82951f99002e00a801b000e38340ab821d03f238a404589630c1a000c012802b0166002c2fe8029207e27fc82083372072407c02189828017001c00d802b016600947068157043a38a404589630c1a000c0028029001644ec58d833713fe4444010912a801712c44ff801908160a345c9800a8053085c0968882801747b4014800b235500660008bfb11be0a441348018805711a4306881b00690096000860d004a206c66340258002331c00080071c52006c05980031c1a055c045860d000a0a44005919d174a050c4ff80198e9631e413a8632801f000400682dd002e007c00980050006001c012801b1c520054006804d001e00ac7f184c31e363d347ef84d10962048c24a80191f9a210c42288411ed220ac3d087c30f1a00bc21783c907be0f841dd802901763ddc018809b006e00cc298853502ce071c03f4031802a02ec3808f76805f00540bc84051eee14bc1ac40298f121902012c60b001a206c0124007800a0a7c003827300520a44017803117b20aca018c00d001e0004006802b04ba200c3f38fe31fae1eb47a6402f8036001c014829102ae18347574029800e006c01482b505720a140ab83cf16e20334006402990d60014003801b05360d1c1a88003053e09cc1a28029000223ac663402984ba200c2fe8bc116361ecc04e809f15d2011c8f5401d8c2e0052003c007003a062c0c0401d80521fc401d802f057e0ae4003829f0006001401e827f003a04ec01f85f910ea13c410c8031226d00fe056874b276e0cbc1ad892b12bd00c60188014807b005401780290572001c14f8003000a17f44358b1b003a47ac81f813b0063046401882fb014e200a017c029000e000c0a7801c8053001c001801b00520df40c081a1030e00bc01e807901e222c201ec02906fa001c0c0801b0592062c40d88b0806b002c354402f82b625042ec90968053001c001801d8302061c4ac4007853e006c003826906360ad41be8373002a000400181e7003609a410e802903860074006882f015e00640078543025e3dc2014c06b03c2018a00ec01b04d208740bd8b70800f070c00e83570052001c15c82c3110602b400a829f03aa19fc2fc88750a561a5a003c01d0692) (q (ReplayFast.packedGroup 2 0xe40164005800a002602f88be800b001415c8884800b001414f800b0046003400782d7002a00247ef8fe503fe17a2007c00d000a002c01180091f9a00847f2400b801600360048fa88017002c16b8015053e00247bb8fdf03fe0072005c0ad001204f2001c007002e007c0098003117e001600484c28007) (ReplayFast.packedGroup 1 0x105800310160002001c02702e600060098017000e000408f80088003004c00b8007000600040028205000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34333 : (runProg 6 (evenMask 217) (s34333,get4 s34333 0) p34333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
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
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h68 h98 h116 h117
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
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
  have good : Claims4 f s34333 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3559,(R (R Z6926 u52 52) u116 116),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1167,Z5063,Z7497,Z1167⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5670,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6366,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z379,Z3830,Z7087,Z379⟩,⟨Z1335,Z5170,(R (R Z7612 u52 52) u116 116),Z1335⟩,⟨(R u112 Z2064 112),Z5816,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),Z6520,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4785,Z7227,(R (R Z643 u5 5) u9 9)⟩,⟨Z1486,Z5290,(R Z7734 u98 98),Z1486⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R Z3104 u116 116),Z6696,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4931,(R Z7354 u98 98),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1606 96),Z5502,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),(R Z6194 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6796 u68 68) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3618,Z6988,Z158⟩,⟨Z1193,Z5086,Z7518,Z1193⟩,⟨Z1970,Z5699,Z1970,Z1970⟩,⟨Z2754,(R Z6410 u98 98),Z2754,Z2754⟩⟩,⟨⟨(R u66 Z496 66),Z3870,(R Z7128 u98 98),(R u66 Z496 66)⟩,⟨Z1374,Z5193,(R Z7644 u98 98),Z1374⟩,⟨(R (R Z2131 u73 73) u97 97),Z5841,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2965,(R Z6560 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z680,Z4831,(R Z7252 u98 98),Z680⟩,⟨Z1510,Z5312,(R (R (R Z7755 u52 52) u98 98) u116 116),Z1510⟩,⟨(R u112 Z2279 112),Z6084,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,(R Z6729 u68 68),Z3147,Z3147⟩⟩,⟨⟨Z1016,Z4960,Z7381,Z1016⟩,⟨(R u96 Z1647 96),Z5538,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6246,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R Z6820 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z289,Z3697,(R (R Z7026 u52 52) u116 116),Z289⟩,⟨(R u32 Z1221 32),Z5113,Z7536,(R u32 Z1221 32)⟩,⟨Z2004,Z5731,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),Z6450,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u3 Z521 3),Z3886,(R (R Z7158 u52 52) u116 116),(R u3 Z521 3)⟩,⟨Z1404,Z5234,(R (R Z7674 u52 52) u116 116),Z1404⟩,⟨Z2178,Z5871,Z2178,Z2178⟩,⟨Z3018,Z6596,Z3018,Z3018⟩⟩,⟨⟨Z737,Z4878,Z7295,Z737⟩,⟨(R u32 Z1533 32),Z5376,(R (R Z7785 u52 52) u116 116),(R u32 Z1533 32)⟩,⟨Z2315,Z6124,Z2315,Z2315⟩,⟨Z3184,(R Z6750 u68 68),Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5011,Z7415,(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6288,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3441,(R (R Z6847 u68 68) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z346,Z3758,Z7061,Z346⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5142,(R (R Z7556 u52 52) u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z5770,Z2025,Z2025⟩,⟨(R Z2839 u117 117),Z6484,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z588,Z4754,Z7189,Z588⟩,⟨(R u96 Z1444 96),Z5262,Z7698,(R u96 Z1444 96)⟩,⟨Z2223,(R Z5986 u68 68),Z2223,Z2223⟩,⟨Z3044,Z6640,Z3044,Z3044⟩⟩,⟨⟨Z777,Z4911,Z7323,Z777⟩,⟨(R u32 Z1574 32),Z5414,(R (R Z7835 u52 52) u116 116),(R u32 Z1574 32)⟩,⟨Z2338,Z6156,Z2338,Z2338⟩,⟨Z3236,(R (R Z6769 u68 68) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z1129,Z5040,(R Z7452 u98 98),Z1129⟩,⟨Z1820,Z5594,Z1820,Z1820⟩,⟨(R u112 Z2478 112),(R (R Z6326 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3510,(R (R (R Z6871 u52 52) u68 68) u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3566,(R Z6961 u98 98),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1177,Z5067,Z7503,Z1177⟩,⟨Z1930,Z5680,Z1930,Z1930⟩,⟨(R u113 Z2615 113),(R (R Z6380 u52 52) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3854,Z7092,(R Z401 u68 68)⟩,⟨Z1341,Z5177,(R (R Z7618 u52 52) u116 116),Z1341⟩,⟨(R u112 Z2071 112),Z5824,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2934 113),Z6532,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z654,Z4792,Z7234,Z654⟩,⟨Z1498,Z5294,(R Z7739 u98 98),Z1498⟩,⟨(R u48 Z2248 48),Z6046,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,Z6706,Z3115,Z3115⟩⟩,⟨⟨Z969,Z4936,(R Z7358 u98 98),Z969⟩,⟨(R u32 Z1628 32),Z5511,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),(R (R Z6210 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3318,(R (R (R Z6800 u52 52) u68 68) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z247,Z3635,(R Z6994 u98 98),Z247⟩,⟨Z1198,Z5096,(R Z7522 u98 98),Z1198⟩,⟨Z1974,Z5705,Z1974,Z1974⟩,⟨Z2780,Z6420,Z2780,Z2780⟩⟩,⟨⟨(R u66 Z500 66),Z3874,(R Z7132 u98 98),(R u66 Z500 66)⟩,⟨Z1385,Z5202,(R Z7651 u98 98),Z1385⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨Z2985,Z6570,Z2985,Z2985⟩⟩,⟨⟨Z697,Z4848,Z7265,Z697⟩,⟨Z1514,Z5338,(R Z7759 u98 98),Z1514⟩,⟨(R u112 Z2286 112),Z6092,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3154,(R Z6733 u68 68),Z3154,Z3154⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z4972,(R (R Z7386 u52 52) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u96 Z1651 96),Z5543,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6258,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,(R (R (R Z6833 u52 52) u68 68) u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z293,Z3704,Z7041,Z293⟩,⟨(R u96 Z1236 96),Z5122,(R (R Z7540 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨Z2010,Z5742,Z2010,Z2010⟩,⟨Z2820,Z6458,Z2820,Z2820⟩⟩,⟨⟨Z531,Z4736,(R (R Z7162 u52 52) u116 116),Z531⟩,⟨Z1409,Z5242,Z7681,Z1409⟩,⟨(R Z2186 u98 98),Z5951,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3028,(R (R Z6606 u52 52) u116 116),Z3028,Z3028⟩⟩,⟨⟨Z743,Z4888,Z7309,Z743⟩,⟨(R u96 Z1547 96),Z5390,Z7800,(R u96 Z1547 96)⟩,⟨Z2326,(R Z6132 u98 98),Z2326,Z2326⟩,⟨Z3193,(R Z6755 u68 68),Z3193,Z3193⟩⟩,⟨⟨Z1100,Z5016,(R Z7424 u98 98),Z1100⟩,⟨(R (R Z1786 u33 33) u51 51),Z5571,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6296,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3449,(R Z6855 u68 68),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3762,Z7067,(R Z350 u69 69)⟩,⟨Z1293,Z5146,(R (R Z7582 u52 52) u116 116),Z1293⟩,⟨Z2029,Z5777,Z2029,Z2029⟩,⟨(R Z2866 u52 52),Z6492,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z601,Z4761,Z7203,Z601⟩,⟨(R u96 Z1451 96),Z5266,Z7703,(R u96 Z1451 96)⟩,⟨Z2228,(R Z6002 u68 68),Z2228,Z2228⟩,⟨Z3048,(R (R Z6656 u52 52) u116 116),Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4915,Z7330,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1578 32),Z5427,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨Z3251,(R (R (R Z6773 u52 52) u68 68) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z1137,Z5045,(R (R Z7474 u52 52) u116 116),Z1137⟩,⟨(R (R Z1865 u98 98) u116 116),Z5603,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2482 112),Z6336,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3522,(R Z6880 u68 68),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3578,Z6969,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1184,Z5071,Z7509,Z1184⟩,⟨Z1943,Z5685,Z1943,Z1943⟩,⟨Z2734,Z6390,Z2734,Z2734⟩⟩,⟨⟨Z459,Z3860,Z7099,Z459⟩,⟨Z1351,Z5183,Z7634,Z1351⟩,⟨Z2079,Z5830,Z2079,Z2079⟩,⟨Z2942,(R Z6538 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R Z668 u69 69),Z4805,(R (R Z7242 u52 52) u116 116),(R Z668 u69 69)⟩,⟨Z1502,Z5301,(R Z7744 u98 98),Z1502⟩,⟨(R u48 Z2255 48),Z6060,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6715 u68 68),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z984 u81 81),Z4942,Z7363,(R Z984 u81 81)⟩,⟨(R u32 Z1636 32),Z5525,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z6220,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,(R Z6804 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z267,Z3663,(R Z7000 u98 98),Z267⟩,⟨(R u32 Z1203 32),Z5103,(R Z7526 u98 98),(R u32 Z1203 32)⟩,⟨Z1984,Z5713,Z1984,Z1984⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6428 u52 52) u116 116),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z504,Z3878,(R Z7136 u98 98),Z504⟩,⟨Z1394,Z5213,Z7658,Z1394⟩,⟨Z2145,Z5858,Z2145,Z2145⟩,⟨(R Z2994 u114 114),(R (R Z6578 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z707,Z4861,Z7271,Z707⟩,⟨Z1518,Z5357,(R Z7765 u98 98),Z1518⟩,⟨Z2302,Z6106,Z2302,Z2302⟩,⟨Z3158,(R (R Z6738 u68 68) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4992,Z7400,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1655 96),Z5551,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6264,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,(R (R Z6839 u68 68) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3710,Z7053,(R u3 Z306 3)⟩,⟨(R u96 Z1244 96),Z5132,Z7545,(R u96 Z1244 96)⟩,⟨Z2016,Z5746,Z2016,Z2016⟩,⟨Z2830,Z6466,Z2830,Z2830⟩⟩,⟨⟨Z557,Z4742,Z7176,Z557⟩,⟨(R u32 Z1419 32),Z5251,(R Z7690 u98 98),(R u32 Z1419 32)⟩,⟨Z2203,(R Z5964 u68 68),Z2203,Z2203⟩,⟨Z3032,Z6616,Z3032,Z3032⟩⟩,⟨⟨Z762,Z4901,Z7313,Z762⟩,⟨(R u96 Z1557 96),Z5397,(R (R Z7807 u52 52) u116 116),(R u96 Z1557 96)⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨Z3207,(R Z6760 u68 68),Z3207,Z3207⟩⟩,⟨⟨Z1105,Z5028,Z7435,Z1105⟩,⟨Z1808,Z5576,Z1808,Z1808⟩,⟨(R u48 Z2467 48),Z6306,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3455,(R Z6859 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z356,Z3822,Z7074,Z356⟩,⟨(R (R Z1306 u73 73) u81 81),Z5151,(R Z7593 u98 98),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),Z5787,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2882,Z6504,Z2882,Z2882⟩⟩,⟨⟨(R Z617 u68 68),Z4773,(R Z7217 u98 98),(R Z617 u68 68)⟩,⟨(R u96 Z1458 96),Z5271,Z7710,(R u96 Z1458 96)⟩,⟨Z2232,(R Z6016 u68 68),Z2232,Z2232⟩,⟨Z3075,(R (R Z6668 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4920,Z7336,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1582 32),Z5455,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2346,Z6176,Z2346,Z2346⟩,⟨Z3260,(R Z6778 u68 68),Z3260,Z3260⟩⟩,⟨⟨Z1142,Z5053,Z7489,Z1142⟩,⟨(R (R Z1869 u68 68) u116 116),Z5646,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u112 Z2487 112),Z6348,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3531,Z6892,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3614,Z6980,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1188,Z5080,Z7513,Z1188⟩,⟨Z1958,Z5690,Z1958,Z1958⟩,⟨Z2748,Z6402,Z2748,Z2748⟩⟩,⟨⟨Z478,Z3864,(R Z7108 u98 98),Z478⟩,⟨Z1355,Z5188,Z7639,Z1355⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5835,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2959,(R Z6550 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z676,Z4818,(R Z7248 u98 98),Z676⟩,⟨Z1506,Z5305,(R Z7749 u98 98),Z1506⟩,⟨(R u112 Z2269 112),Z6070,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3138,(R Z6722 u68 68),Z3138,Z3138⟩⟩,⟨⟨Z989,Z4950,Z7374,Z989⟩,⟨(R u96 Z1643 96),Z5531,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6236,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,(R Z6810 u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3670,(R (R Z7010 u52 52) u116 116),(R u66 Z284 66)⟩,⟨(R u32 Z1215 32),Z5107,(R Z7530 u98 98),(R u32 Z1215 32)⟩,⟨Z1993,Z5726,Z1993,Z1993⟩,⟨Z2796,Z6438,Z2796,Z2796⟩⟩,⟨⟨(R u3 Z517 3),Z3882,Z7147,(R u3 Z517 3)⟩,⟨Z1400,Z5228,Z7665,Z1400⟩,⟨Z2162,Z5867,Z2162,Z2162⟩,⟨Z2999,Z6588,Z2999,Z2999⟩⟩,⟨⟨Z723,Z4866,(R (R Z7280 u52 52) u116 116),Z723⟩,⟨(R u32 Z1522 32),Z5366,(R (R Z7776 u52 52) u116 116),(R u32 Z1522 32)⟩,⟨Z2311,Z6116,Z2311,Z2311⟩,⟨Z3179,(R (R (R Z6742 u52 52) u68 68) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5000,(R (R Z7405 u52 52) u116 116),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1723,Z5563,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z6278,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3434,(R (R Z6843 u68 68) u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z320,Z3719,Z7057,Z320⟩,⟨Z1254,Z5138,(R (R Z7552 u52 52) u116 116),Z1254⟩,⟨Z2020,Z5761,Z2020,Z2020⟩,⟨(R Z2834 u117 117),Z6476,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4749,Z7181,(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5257,(R Z7694 u98 98),(R u32 Z1430 32)⟩,⟨Z2214,(R Z5974 u68 68),Z2214,Z2214⟩,⟨Z3037,Z6624,Z3037,Z3037⟩⟩,⟨⟨Z771,Z4906,Z7317,Z771⟩,⟨(R u96 Z1561 96),Z5406,(R (R Z7820 u52 52) u116 116),(R u96 Z1561 96)⟩,⟨Z2334,(R (R Z6148 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3222,(R Z6765 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z1125,Z5034,(R Z7446 u98 98),Z1125⟩,⟨(R (R Z1815 u67 67) u97 97),Z5584,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z6314,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3463,(R Z6865 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z366,Z3826,Z7083,Z366⟩,⟨Z1316,Z5157,Z7600,Z1316⟩,⟨(R u48 Z2048 48),Z5794,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2891 u116 116),(R (R Z6512 u52 52) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z628,Z4777,Z7222,Z628⟩,⟨Z1482,Z5280,(R (R Z7721 u52 52) u116 116),Z1482⟩,⟨Z2237,(R Z6026 u68 68),Z2237,Z2237⟩,⟨Z3094,Z6680,Z3094,Z3094⟩⟩,⟨⟨Z920,Z4927,Z7345,Z920⟩,⟨(R u96 Z1602 96),Z5473,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z6184,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6788 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1148,Z5059,Z7493,Z1148⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5657,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6358,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3543,Z6919,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3560,Z6933,(R u66 (R u65 Z67 65) 66)⟩,⟨Z1173,Z5064,Z7498,Z1173⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5671,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2612 113),Z6370,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z382,Z3831,Z7088,Z382⟩,⟨Z1337,Z5172,Z7614,Z1337⟩,⟨(R u112 Z2065 112),Z5817,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2928 113),Z6522,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4788,Z7230,(R (R Z644 u5 5) u9 9)⟩,⟨Z1488,Z5291,(R (R (R Z7735 u52 52) u98 98) u116 116),Z1488⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨Z3105,Z6698,Z3105,Z3105⟩⟩,⟨⟨Z936,Z4932,(R Z7355 u98 98),Z936⟩,⟨(R u96 Z1607 96),Z5505,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),Z6198,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6797 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3619,Z6990,Z159⟩,⟨Z1195,Z5087,Z7519,Z1195⟩,⟨(R Z1971 u98 98),Z5700,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2774,Z6414,Z2774,Z2774⟩⟩,⟨⟨Z497,Z3871,(R Z7129 u98 98),Z497⟩,⟨Z1375,Z5196,(R (R (R Z7646 u52 52) u98 98) u116 116),Z1375⟩,⟨(R (R Z2133 u73 73) u97 97),Z5842,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2978,(R Z6564 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z681,Z4842,(R Z7256 u98 98),Z681⟩,⟨Z1511,Z5322,(R (R (R Z7756 u52 52) u98 98) u116 116),Z1511⟩,⟨(R u112 Z2280 112),Z6086,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3150,(R Z6730 u68 68),Z3150,Z3150⟩⟩,⟨⟨Z1017,Z4967,(R (R Z7383 u52 52) u116 116),Z1017⟩,⟨(R u96 Z1648 96),Z5539,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6250,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,(R (R (R Z6823 u52 52) u68 68) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3699,Z7031,(R u66 Z290 66)⟩,⟨(R u96 Z1229 96),Z5114,Z7537,(R u96 Z1229 96)⟩,⟨Z2006,Z5733,Z2006,Z2006⟩,⟨(R (R Z2813 u51 51) u53 53),Z6452,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z522,Z4733,(R (R Z7159 u52 52) u116 116),Z522⟩,⟨Z1406,Z5236,(R (R Z7675 u52 52) u116 116),Z1406⟩,⟨(R Z2183 u98 98),Z5872,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6598,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4883,(R (R Z7301 u52 52) u116 116),Z738⟩,⟨(R u32 Z1534 32),Z5378,(R (R Z7786 u52 52) u116 116),(R u32 Z1534 32)⟩,⟨Z2317,Z6126,Z2317,Z2317⟩,⟨Z3189,(R Z6752 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z1095,Z5013,Z7416,Z1095⟩,⟨Z1770,Z5568,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6290,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3445,(R Z6849 u68 68),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3759,(R (R Z7062 u52 52) u116 116),(R (R Z347 u67 67) u69 69)⟩,⟨Z1281,Z5143,Z7558,Z1281⟩,⟨Z2026,Z5772,Z2026,Z2026⟩,⟨Z2840,Z6486,Z2840,Z2840⟩⟩,⟨⟨Z590,Z4757,Z7191,Z590⟩,⟨(R u96 Z1445 96),Z5263,(R (R Z7699 u52 52) u116 116),(R u96 Z1445 96)⟩,⟨Z2224,(R (R Z5990 u68 68) u98 98),Z2224,Z2224⟩,⟨Z3045,Z6644,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4912,Z7324,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1575 32),Z5416,(R (R Z7836 u52 52) u116 116),(R u32 Z1575 32)⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨Z3248,(R Z6770 u68 68),Z3248,Z3248⟩⟩,⟨⟨Z1130,Z5041,(R (R Z7455 u52 52) u116 116),Z1130⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨(R u112 Z2479 112),(R (R Z6328 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3512,(R (R (R Z6872 u52 52) u68 68) u116 116),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3572,(R (R Z6965 u52 52) u116 116),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1178,Z5068,Z7504,Z1178⟩,⟨Z1931,Z5681,Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z6382,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z403,Z3856,Z7093,Z403⟩,⟨Z1342,Z5179,(R (R Z7620 u52 52) u116 116),Z1342⟩,⟨(R u112 Z2073 112),Z5825,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z6533 u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z660,Z4793,Z7235,Z660⟩,⟨Z1499,Z5296,(R Z7740 u98 98),Z1499⟩,⟨(R u48 Z2249 48),Z6050,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,Z6712,Z3121,Z3121⟩⟩,⟨⟨Z971,Z4938,(R Z7359 u98 98),Z971⟩,⟨(R u32 Z1629 32),Z5514,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),(R (R Z6212 u52 52) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z6801 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z261,Z3644,(R (R (R Z6995 u52 52) u98 98) u116 116),Z261⟩,⟨Z1199,Z5097,(R Z7523 u98 98),Z1199⟩,⟨(R Z1975 u98 98),Z5706,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2781 u114 114) u117 117),Z6422,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z501,Z3875,(R Z7133 u98 98),Z501⟩,⟨Z1388,Z5203,Z7652,Z1388⟩,⟨Z2140,Z5854,Z2140,Z2140⟩,⟨Z2988,Z6572,Z2988,Z2988⟩⟩,⟨⟨Z702,Z4854,(R (R Z7266 u52 52) u116 116),Z702⟩,⟨Z1515,Z5339,(R Z7760 u98 98),Z1515⟩,⟨(R u112 Z2287 112),Z6098,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3155 u117 117),(R Z6734 u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z4973,(R (R Z7387 u52 52) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u96 Z1652 96),Z5544,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6259,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3395,(R Z6835 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3706,Z7044,(R Z297 u69 69)⟩,⟨(R u96 Z1238 96),Z5127,Z7542,(R u96 Z1238 96)⟩,⟨Z2013,Z5743,Z2013,Z2013⟩,⟨Z2821,Z6460,Z2821,Z2821⟩⟩,⟨⟨(R u3 Z532 3),Z4737,Z7166,(R u3 Z532 3)⟩,⟨Z1411,Z5247,Z7687,Z1411⟩,⟨(R Z2187 u98 98),(R Z5954 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3029,(R (R Z6608 u52 52) u116 116),Z3029,Z3029⟩⟩,⟨⟨Z747,Z4892,(R Z7310 u98 98),Z747⟩,⟨(R u96 Z1548 96),Z5393,(R (R Z7803 u52 52) u116 116),(R u96 Z1548 96)⟩,⟨Z2327,Z6134,Z2327,Z2327⟩,⟨Z3202,(R Z6756 u68 68),Z3202,Z3202⟩⟩,⟨⟨Z1101,Z5017,Z7425,Z1101⟩,⟨Z1796,Z5572,Z1796,Z1796⟩,⟨(R u48 Z2462 48),Z6298,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,(R Z6856 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3763,Z7068,(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5147,(R Z7588 u98 98),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2030,Z5778,Z2030,Z2030⟩,⟨Z2869,(R Z6494 u98 98),Z2869,Z2869⟩⟩,⟨⟨(R Z612 u68 68),Z4763,Z7206,(R Z612 u68 68)⟩,⟨(R u96 Z1452 96),Z5267,Z7704,(R u96 Z1452 96)⟩,⟨Z2229,(R (R (R Z6005 u52 52) u68 68) u116 116),Z2229,Z2229⟩,⟨Z3049,(R (R Z6660 u52 52) u116 116),Z3049,Z3049⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4916,Z7332,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1579 32),Z5429,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,Z6166,Z2343,Z2343⟩,⟨Z3252,(R Z6775 u68 68),Z3252,Z3252⟩⟩,⟨⟨Z1139,Z5046,(R (R Z7476 u52 52) u116 116),Z1139⟩,⟨(R (R Z1866 u68 68) u98 98),Z5616,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u112 Z2483 112),Z6338,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3524,(R Z6883 u68 68),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3579,Z6970,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1185,Z5072,Z7510,Z1185⟩,⟨Z1948,Z5686,Z1948,Z1948⟩,⟨(R u50 Z2745 50),Z6392,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z471,Z3861,Z7100,Z471⟩,⟨Z1352,Z5184,Z7635,Z1352⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨Z2946,(R Z6540 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4812,Z7244,(R (R Z669 u69 69) u73 73)⟩,⟨Z1503,Z5302,(R Z7746 u98 98),Z1503⟩,⟨(R u48 Z2259 48),(R Z6062 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3132,(R Z6717 u68 68),Z3132,Z3132⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4945,(R (R Z7364 u52 52) u116 116),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1638 32),Z5526,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2387 112),Z6222,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R Z6805 u68 68),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3665,Z7001,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5104,(R Z7527 u98 98),(R u32 Z1206 32)⟩,⟨Z1988,Z5716,Z1988,Z1988⟩,⟨(R Z2786 u114 114),Z6430,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u66 Z505 66),Z3879,(R (R Z7139 u52 52) u116 116),(R u66 Z505 66)⟩,⟨Z1395,Z5217,Z7659,Z1395⟩,⟨Z2146,Z5859,Z2146,Z2146⟩,⟨(R Z2996 u114 114),(R (R Z6580 u52 52) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z719,Z4862,(R (R Z7272 u52 52) u116 116),Z719⟩,⟨Z1519,Z5361,(R Z7767 u98 98),Z1519⟩,⟨Z2305,Z6110,Z2305,Z2305⟩,⟨Z3163,(R Z6739 u68 68),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4994,(R Z7401 u98 98),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1656 96),Z5554,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6268,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3418,(R (R Z6840 u68 68) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z308,Z3713,Z7054,Z308⟩,⟨(R u96 Z1245 96),Z5133,(R (R Z7546 u52 52) u116 116),(R u96 Z1245 96)⟩,⟨Z2017,Z5748,Z2017,Z2017⟩,⟨Z2831,Z6468,Z2831,Z2831⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4743,Z7177,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1420 32),Z5252,(R (R (R Z7691 u52 52) u98 98) u116 116),(R u32 Z1420 32)⟩,⟨Z2204,(R Z5966 u68 68),Z2204,Z2204⟩,⟨Z3033,Z6618,Z3033,Z3033⟩⟩,⟨⟨Z764,Z4902,(R (R Z7314 u52 52) u116 116),Z764⟩,⟨(R u96 Z1558 96),Z5401,Z7812,(R u96 Z1558 96)⟩,⟨Z2331,Z6142,Z2331,Z2331⟩,⟨Z3208,(R Z6762 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z1119,Z5029,Z7439,Z1119⟩,⟨(R Z1812 u97 97),Z5580,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),Z6308,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,(R Z6861 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z359,Z3823,(R (R Z7076 u52 52) u116 116),Z359⟩,⟨Z1307,Z5153,(R Z7594 u98 98),Z1307⟩,⟨(R u48 Z2039 48),Z5788,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2887 u116 116),Z6506,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z618,Z4774,Z7218,Z618⟩,⟨Z1466,Z5273,Z7711,Z1466⟩,⟨Z2233,(R Z6018 u68 68),Z2233,Z2233⟩,⟨(R Z3077 u52 52),(R (R Z6670 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z883,Z4921,(R (R Z7337 u52 52) u116 116),Z883⟩,⟨(R u96 Z1599 96),Z5459,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2347,Z6178,Z2347,Z2347⟩,⟨Z3261,(R Z6779 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z1143,Z5055,Z7490,Z1143⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z5649,(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3538,Z6893,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3615,(R Z6982 u98 98),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1190,Z5081,Z7514,Z1190⟩,⟨Z1959,Z5691,Z1959,Z1959⟩,⟨Z2749,Z6404,Z2749,Z2749⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3866,(R (R Z7112 u52 52) u116 116),(R (R Z481 u2 2) u9 9)⟩,⟨Z1356,Z5189,Z7641,Z1356⟩,⟨Z2110,Z5836,Z2110,Z2110⟩,⟨(R u50 Z2961 50),(R Z6552 u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z677,Z4819,(R Z7249 u98 98),Z677⟩,⟨Z1507,Z5306,(R Z7750 u98 98),Z1507⟩,⟨(R u112 Z2273 112),(R (R Z6078 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3141,(R (R (R Z6725 u52 52) u68 68) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z992,Z4951,Z7375,Z992⟩,⟨(R u96 Z1644 96),Z5532,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6238,Z2401,Z2401⟩,⟨Z3339,(R (R (R Z6812 u52 52) u68 68) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3672,Z7014,(R u66 Z285 66)⟩,⟨(R u32 Z1216 32),Z5108,Z7532,(R u32 Z1216 32)⟩,⟨Z1996,Z5727,Z1996,Z1996⟩,⟨Z2797,Z6444,Z2797,Z2797⟩⟩,⟨⟨Z518,Z3883,(R (R Z7152 u52 52) u116 116),Z518⟩,⟨Z1401,Z5230,Z7666,Z1401⟩,⟨Z2165,Z5868,Z2165,Z2165⟩,⟨Z3005,Z6590,Z3005,Z3005⟩⟩,⟨⟨Z724,Z4868,(R (R Z7282 u52 52) u116 116),Z724⟩,⟨(R u32 Z1523 32),Z5368,(R (R Z7782 u52 52) u116 116),(R u32 Z1523 32)⟩,⟨Z2312,Z6118,Z2312,Z2312⟩,⟨Z3180,(R Z6743 u68 68),Z3180,Z3180⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5001,Z7409,(R (R Z1090 u81 81) u117 117)⟩,⟨(R u50 Z1724 50),Z5564,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2433 112),Z6280,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3436,(R (R Z6844 u68 68) u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z334,Z3733,(R Z7058 u98 98),Z334⟩,⟨(R (R Z1275 u9 9) u17 17),Z5139,(R (R Z7553 u52 52) u116 116),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨(R Z2835 u117 117),Z6478,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4750,Z7184,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5259,(R Z7695 u98 98),(R u32 Z1431 32)⟩,⟨Z2217,(R Z5978 u68 68),Z2217,Z2217⟩,⟨Z3041,Z6628,Z3041,Z3041⟩⟩,⟨⟨Z773,Z4907,Z7318,Z773⟩,⟨Z1570,Z5407,(R (R Z7822 u52 52) u116 116),Z1570⟩,⟨Z2335,Z6150,Z2335,Z2335⟩,⟨Z3224,(R Z6766 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z1126,Z5035,(R (R (R Z7447 u52 52) u98 98) u116 116),Z1126⟩,⟨(R (R Z1817 u67 67) u97 97),Z5585,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),Z6318,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3465,(R Z6867 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z372,Z3827,Z7084,Z372⟩,⟨Z1317,Z5160,Z7605,Z1317⟩,⟨(R u48 Z2050 48),Z5810,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u116 116),Z6514,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z634,Z4779,Z7223,Z634⟩,⟨Z1483,Z5285,(R (R Z7722 u52 52) u116 116),Z1483⟩,⟨Z2238,Z6030,Z2238,Z2238⟩,⟨(R Z3100 u116 116),Z6686,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u66 Z921 66),Z4928,(R (R Z7347 u52 52) u116 116),(R u66 Z921 66)⟩,⟨(R u96 Z1603 96),Z5476,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z6186,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6793 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1160,Z5060,Z7494,Z1160⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5658,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6360,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3553,Z6920,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3561,Z6955,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1174,Z5065,Z7501,Z1174⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5675,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2613 113),Z6372,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,Z3832,(R (R Z7089 u52 52) u116 116),Z383⟩,⟨Z1338,Z5173,Z7615,Z1338⟩,⟨(R u112 Z2067 112),Z5819,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),Z6524,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z647,Z4789,Z7231,Z647⟩,⟨Z1489,Z5292,(R Z7737 u98 98),Z1489⟩,⟨(R u48 Z2243 48),Z6042,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,Z6700,Z3108,Z3108⟩⟩,⟨⟨Z941,Z4933,(R (R (R Z7356 u52 52) u98 98) u116 116),Z941⟩,⟨(R u96 Z1608 96),Z5506,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z6202,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6798 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3620,(R Z6992 u98 98),Z160⟩,⟨Z1196,Z5091,Z7520,Z1196⟩,⟨(R Z1972 u98 98),Z5703,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2775,Z6416,Z2775,Z2775⟩⟩,⟨⟨Z498,Z3872,(R Z7130 u98 98),Z498⟩,⟨Z1376,Z5198,(R Z7648 u98 98),Z1376⟩,⟨(R (R Z2134 u73 73) u97 97),Z5848,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2979,(R Z6566 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z694,Z4843,Z7258,Z694⟩,⟨Z1512,Z5330,(R (R (R Z7757 u52 52) u98 98) u116 116),Z1512⟩,⟨(R u112 Z2281 112),Z6088,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3152 u117 117),(R Z6731 u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z1036 u68 68),Z4969,(R (R Z7384 u52 52) u116 116),(R Z1036 u68 68)⟩,⟨(R u96 Z1649 96),Z5540,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6252,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3392,(R (R Z6829 u68 68) u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3701,Z7032,(R u66 Z291 66)⟩,⟨(R u96 Z1232 96),Z5116,Z7538,(R u96 Z1232 96)⟩,⟨Z2007,Z5738,Z2007,Z2007⟩,⟨Z2818,(R Z6454 u98 98),Z2818,Z2818⟩⟩,⟨⟨(R u3 Z529 3),Z4734,(R (R Z7160 u52 52) u116 116),(R u3 Z529 3)⟩,⟨Z1407,Z5237,(R (R Z7676 u52 52) u116 116),Z1407⟩,⟨(R Z2184 u98 98),Z5883,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6600,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4885,Z7307,Z739⟩,⟨(R u32 Z1535 32),Z5380,Z7792,(R u32 Z1535 32)⟩,⟨Z2319,Z6128,Z2319,Z2319⟩,⟨Z3191,(R Z6753 u68 68),Z3191,Z3191⟩⟩,⟨⟨Z1096,Z5014,(R (R Z7417 u52 52) u116 116),Z1096⟩,⟨(R u3 Z1772 3),Z5569,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2457 48),Z6292,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3446,(R (R (R Z6850 u52 52) u68 68) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3760,Z7063,(R (R Z348 u67 67) u69 69)⟩,⟨Z1284,Z5144,Z7571,Z1284⟩,⟨Z2027,Z5773,Z2027,Z2027⟩,⟨Z2864,Z6488,Z2864,Z2864⟩⟩,⟨⟨Z591,Z4758,Z7193,Z591⟩,⟨(R u96 Z1446 96),Z5264,Z7701,(R u96 Z1446 96)⟩,⟨Z2225,(R Z5994 u68 68),Z2225,Z2225⟩,⟨Z3046,Z6648,Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4913,Z7325,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1576 32),Z5417,(R (R Z7837 u52 52) u116 116),(R u32 Z1576 32)⟩,⟨Z2340,Z6160,Z2340,Z2340⟩,⟨Z3249,(R Z6771 u68 68),Z3249,Z3249⟩⟩,⟨⟨Z1131,Z5042,Z7460,Z1131⟩,⟨(R Z1843 u52 52),Z5597,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2480 112),Z6332,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,(R (R (R Z6873 u52 52) u68 68) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3574,Z6966,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1180,Z5069,(R (R Z7506 u52 52) u116 116),Z1180⟩,⟨Z1934,Z5683,Z1934,Z1934⟩,⟨(R u113 Z2617 113),Z6384,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z404 u68 68),Z3858,Z7094,(R Z404 u68 68)⟩,⟨Z1343,Z5181,(R (R Z7622 u52 52) u116 116),Z1343⟩,⟨(R u112 Z2074 112),Z5826,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2937 113),(R Z6534 u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4797,Z7239,(R (R Z665 u69 69) u73 73)⟩,⟨Z1500,Z5298,(R Z7741 u98 98),Z1500⟩,⟨(R u48 Z2253 48),Z6054,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6713 u68 68),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z980,Z4940,(R Z7360 u98 98),Z980⟩,⟨(R u32 Z1631 32),Z5520,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2378 112),Z6214,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R Z6802 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z262,Z3658,(R Z6997 u98 98),Z262⟩,⟨Z1200,Z5100,(R Z7524 u98 98),Z1200⟩,⟨(R Z1976 u98 98),Z5707,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6424,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z502 66),Z3876,(R Z7134 u98 98),(R u66 Z502 66)⟩,⟨Z1389,Z5206,(R (R Z7654 u52 52) u116 116),Z1389⟩,⟨Z2143,Z5855,Z2143,Z2143⟩,⟨Z2991,Z6574,Z2991,Z2991⟩⟩,⟨⟨Z703,Z4858,Z7268,Z703⟩,⟨Z1516,Z5342,(R Z7761 u98 98),Z1516⟩,⟨Z2292,Z6100,Z2292,Z2292⟩,⟨(R Z3156 u117 117),(R Z6735 u68 68),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1042,Z4975,Z7397,Z1042⟩,⟨(R u96 Z1653 96),Z5547,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6260,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,(R Z6837 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z300,Z3707,Z7045,Z300⟩,⟨(R u96 Z1241 96),Z5129,Z7543,(R u96 Z1241 96)⟩,⟨Z2014,Z5744,Z2014,Z2014⟩,⟨Z2822,Z6462,Z2822,Z2822⟩⟩,⟨⟨Z545,Z4739,Z7174,Z545⟩,⟨(R u32 Z1414 32),Z5248,(R Z7688 u98 98),(R u32 Z1414 32)⟩,⟨(R Z2188 u98 98),(R Z5956 u68 68),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3030,Z6612,Z3030,Z3030⟩⟩,⟨⟨Z749,Z4899,Z7311,Z749⟩,⟨(R u96 Z1549 96),Z5395,(R (R Z7805 u52 52) u116 116),(R u96 Z1549 96)⟩,⟨Z2328,Z6136,Z2328,Z2328⟩,⟨Z3204,(R (R (R Z6758 u52 52) u68 68) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z1102,Z5019,Z7429,Z1102⟩,⟨Z1797,Z5574,Z1797,Z1797⟩,⟨(R u48 Z2465 48),Z6302,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3452,(R (R (R Z6857 u52 52) u68 68) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z353,Z3764,(R Z7072 u98 98),Z353⟩,⟨(R (R Z1304 u73 73) u81 81),Z5149,(R Z7590 u98 98),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z5784,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2870,Z6498,Z2870,Z2870⟩⟩,⟨⟨Z614,Z4767,(R (R Z7209 u52 52) u116 116),Z614⟩,⟨(R u96 Z1456 96),Z5269,(R (R Z7706 u52 52) u116 116),(R u96 Z1456 96)⟩,⟨Z2230,(R (R (R Z6006 u52 52) u68 68) u116 116),Z2230,Z2230⟩,⟨Z3050,(R (R Z6662 u52 52) u116 116),Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4917,(R Z7333 u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1580 32),Z5436,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨Z3258,(R Z6776 u68 68),Z3258,Z3258⟩⟩,⟨⟨Z1140,Z5050,(R (R Z7478 u52 52) u116 116),Z1140⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),Z5618,(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨(R u112 Z2484 112),Z6340,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3525,Z6887,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3589,Z6973,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1186,Z5073,Z7511,Z1186⟩,⟨Z1953,Z5687,Z1953,Z1953⟩,⟨(R u50 Z2746 50),Z6398,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z472,Z3862,(R (R Z7101 u52 52) u116 116),Z472⟩,⟨Z1353,Z5185,(R (R Z7637 u52 52) u116 116),Z1353⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5833,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2957 50),(R (R (R Z6546 u52 52) u98 98) u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4816,Z7246,(R (R Z670 u69 69) u73 73)⟩,⟨Z1504,Z5303,(R Z7747 u98 98),Z1504⟩,⟨(R u48 Z2260 48),Z6066,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3135,(R Z6719 u68 68),Z3135,Z3135⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4946,Z7366,(R (R Z986 u67 67) u81 81)⟩,⟨(R u32 Z1640 32),Z5529,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2388 112),Z6224,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,(R Z6806 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3666,(R (R Z7003 u52 52) u116 116),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5105,(R Z7528 u98 98),(R u32 Z1209 32)⟩,⟨Z1989,Z5720,Z1989,Z1989⟩,⟨Z2787,Z6434,Z2787,Z2787⟩⟩,⟨⟨(R Z508 u73 73),Z3880,Z7140,(R Z508 u73 73)⟩,⟨Z1397,Z5225,(R (R Z7661 u52 52) u116 116),Z1397⟩,⟨Z2156,Z5862,Z2156,Z2156⟩,⟨(R Z2997 u114 114),Z6582,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z720,Z4863,Z7274,Z720⟩,⟨(R u32 Z1520 32),Z5362,(R Z7768 u98 98),(R u32 Z1520 32)⟩,⟨Z2308,Z6112,Z2308,Z2308⟩,⟨Z3165,(R Z6740 u68 68),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4995,Z7403,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5559,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R (R Z6270 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3432,(R (R Z6841 u68 68) u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z309,Z3715,Z7055,Z309⟩,⟨(R u96 Z1247 96),Z5136,Z7549,(R u96 Z1247 96)⟩,⟨Z2018,Z5749,Z2018,Z2018⟩,⟨Z2832,(R (R Z6470 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4744,Z7179,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z5253,(R Z7692 u98 98),(R u32 Z1425 32)⟩,⟨Z2205,(R Z5970 u68 68),Z2205,Z2205⟩,⟨Z3034,Z6620,Z3034,Z3034⟩⟩,⟨⟨Z765,Z4903,Z7315,Z765⟩,⟨(R u96 Z1559 96),Z5402,Z7815,(R u96 Z1559 96)⟩,⟨Z2332,Z6144,Z2332,Z2332⟩,⟨Z3210,(R Z6763 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z1121,Z5030,(R Z7444 u98 98),Z1121⟩,⟨(R (R Z1813 u67 67) u97 97),Z5582,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),(R Z6310 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3460,(R Z6862 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z360,Z3824,Z7078,Z360⟩,⟨Z1309,Z5155,Z7598,Z1309⟩,⟨(R u48 Z2045 48),Z5791,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2888 u116 116),Z6508,(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z621,Z4775,Z7220,Z621⟩,⟨Z1472,Z5275,(R (R Z7718 u52 52) u116 116),Z1472⟩,⟨Z2235,(R Z6020 u68 68),Z2235,Z2235⟩,⟨(R Z3078 u52 52),(R (R Z6672 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u50 Z901 50),Z4923,Z7340,(R u50 Z901 50)⟩,⟨(R u96 Z1600 96),Z5462,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z6180,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,(R (R Z6783 u68 68) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z1145,Z5056,(R Z7491 u98 98),Z1145⟩,⟨Z1871,Z5651,Z1871,Z1871⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z6352,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3540,(R (R Z6895 u52 52) u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3616,Z6983,(R u3 Z146 3)⟩,⟨Z1191,Z5082,Z7515,Z1191⟩,⟨Z1960,Z5692,Z1960,Z1960⟩,⟨Z2750,Z6406,Z2750,Z2750⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3868,(R (R Z7122 u52 52) u116 116),(R (R Z483 u2 2) u9 9)⟩,⟨Z1359,Z5191,Z7642,Z1359⟩,⟨Z2121,Z5837,Z2121,Z2121⟩,⟨Z2962,(R Z6556 u98 98),Z2962,Z2962⟩⟩,⟨⟨Z678,Z4821,(R Z7250 u98 98),Z678⟩,⟨Z1508,Z5308,(R Z7753 u98 98),Z1508⟩,⟨(R u112 Z2274 112),(R (R Z6080 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3143,(R Z6726 u68 68),Z3143,Z3143⟩⟩,⟨⟨(R Z1014 u52 52),Z4955,(R (R Z7377 u52 52) u116 116),(R Z1014 u52 52)⟩,⟨(R u96 Z1645 96),Z5534,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6242,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,(R Z6818 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3680,(R (R Z7022 u52 52) u116 116),(R u66 Z286 66)⟩,⟨(R u32 Z1218 32),Z5109,(R (R Z7533 u52 52) u116 116),(R u32 Z1218 32)⟩,⟨Z1999,Z5728,Z1999,Z1999⟩,⟨Z2807,Z6446,Z2807,Z2807⟩⟩,⟨⟨Z519,Z3884,Z7153,Z519⟩,⟨Z1402,Z5231,(R (R Z7667 u52 52) u116 116),Z1402⟩,⟨Z2168,Z5869,Z2168,Z2168⟩,⟨Z3006,Z6592,Z3006,Z3006⟩⟩,⟨⟨Z735,Z4875,Z7293,Z735⟩,⟨(R u32 Z1531 32),Z5374,(R (R Z7783 u52 52) u116 116),(R u32 Z1531 32)⟩,⟨Z2313,Z6120,Z2313,Z2313⟩,⟨Z3181,(R Z6745 u68 68),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5002,Z7410,(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u50 Z1729 50),Z5565,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2434 112),Z6284,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,(R (R Z6845 u68 68) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z335,Z3739,Z7059,Z335⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5140,(R (R Z7554 u52 52) u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2022,Z5767,Z2022,Z2022⟩,⟨(R Z2836 u117 117),Z6480,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z567,Z4751,Z7186,Z567⟩,⟨(R u32 Z1432 32),Z5260,(R Z7696 u98 98),(R u32 Z1432 32)⟩,⟨Z2218,(R Z5980 u68 68),Z2218,Z2218⟩,⟨Z3042,(R (R Z6630 u52 52) u116 116),Z3042,Z3042⟩⟩,⟨⟨Z774,Z4909,Z7319,Z774⟩,⟨Z1572,Z5411,(R (R Z7833 u52 52) u116 116),Z1572⟩,⟨Z2336,Z6152,Z2336,Z2336⟩,⟨Z3234,(R Z6767 u68 68),Z3234,Z3234⟩⟩,⟨⟨Z1127,Z5036,(R Z7448 u98 98),Z1127⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6320,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3467,(R (R (R Z6869 u52 52) u68 68) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z377,Z3828,(R Z7085 u98 98),Z377⟩,⟨Z1330,Z5166,(R (R Z7606 u52 52) u116 116),Z1330⟩,⟨(R u112 Z2058 112),Z5813,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),Z6516,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4782,Z7224,(R (R Z639 u5 5) u9 9)⟩,⟨Z1484,Z5286,Z7726,Z1484⟩,⟨Z2239,Z6034,Z2239,Z2239⟩,⟨Z3101,Z6688,Z3101,Z3101⟩⟩,⟨⟨(R u66 Z923 66),Z4929,Z7352,(R u66 Z923 66)⟩,⟨(R u96 Z1604 96),Z5488,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),Z6188,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6794 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1161,Z5061,(R (R Z7495 u52 52) u116 116),Z1161⟩,⟨Z1899,Z5661,Z1899,Z1899⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6362 u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3555,Z6921,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u66 Z87 66) u68 68) u98 98),Z3564,Z6957,(R (R (R u66 Z87 66) u68 68) u98 98)⟩,⟨Z1175,Z5066,(R Z7502 u98 98),Z1175⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R (R Z6378 u52 52) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z400 u68 68),Z3852,Z7091,(R Z400 u68 68)⟩,⟨Z1340,Z5174,Z7617,Z1340⟩,⟨(R u112 Z2070 112),Z5823,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),Z6528,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z648,Z4791,(R (R Z7232 u52 52) u116 116),Z648⟩,⟨Z1497,Z5293,(R Z7738 u98 98),Z1497⟩,⟨(R u48 Z2247 48),Z6044,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,Z6704,Z3109,Z3109⟩⟩,⟨⟨Z967,Z4935,(R Z7357 u98 98),Z967⟩,⟨(R u32 Z1627 32),Z5508,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),Z6208,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6799 u68 68),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3632,(R Z6993 u98 98),Z161⟩,⟨Z1197,Z5093,Z7521,Z1197⟩,⟨(R Z1973 u98 98),Z5704,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2776,Z6418,Z2776,Z2776⟩⟩,⟨⟨(R u66 Z499 66),Z3873,(R (R (R Z7131 u52 52) u98 98) u116 116),(R u66 Z499 66)⟩,⟨Z1380,Z5201,(R Z7650 u98 98),Z1380⟩,⟨(R (R Z2135 u73 73) u97 97),Z5849,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2984,(R Z6568 u98 98),Z2984,Z2984⟩⟩,⟨⟨Z695,Z4847,(R (R Z7259 u52 52) u116 116),Z695⟩,⟨Z1513,Z5333,(R (R (R Z7758 u52 52) u98 98) u116 116),Z1513⟩,⟨(R u112 Z2285 112),Z6090,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3153 u117 117),(R Z6732 u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z1037 u116 116),Z4971,(R (R Z7385 u52 52) u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1650 96),Z5541,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),(R Z6254 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,(R Z6831 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3703,Z7039,(R u66 Z292 66)⟩,⟨(R u96 Z1235 96),Z5120,Z7539,(R u96 Z1235 96)⟩,⟨Z2009,Z5741,Z2009,Z2009⟩,⟨Z2819,(R Z6456 u98 98),Z2819,Z2819⟩⟩,⟨⟨(R u3 Z530 3),Z4735,(R (R Z7161 u52 52) u116 116),(R u3 Z530 3)⟩,⟨Z1408,Z5240,(R (R Z7677 u52 52) u116 116),Z1408⟩,⟨Z2185,Z5887,Z2185,Z2185⟩,⟨Z3026,Z6604,Z3026,Z3026⟩⟩,⟨⟨Z740,Z4887,Z7308,Z740⟩,⟨(R u96 Z1546 96),Z5381,Z7793,(R u96 Z1546 96)⟩,⟨Z2320,(R Z6130 u98 98),Z2320,Z2320⟩,⟨Z3192,(R (R Z6754 u68 68) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z1098,Z5015,Z7422,Z1098⟩,⟨(R u3 Z1783 3),Z5570,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2458 48),Z6294,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3447,(R Z6853 u68 68),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3761,Z7064,(R (R Z349 u67 67) u69 69)⟩,⟨Z1287,Z5145,(R (R Z7572 u52 52) u116 116),Z1287⟩,⟨Z2028,Z5775,Z2028,Z2028⟩,⟨(R Z2865 u52 52),Z6490,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z595,Z4760,Z7202,Z595⟩,⟨(R u96 Z1450 96),Z5265,Z7702,(R u96 Z1450 96)⟩,⟨Z2226,(R Z5998 u68 68),Z2226,Z2226⟩,⟨Z3047,Z6652,Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4914,(R (R Z7326 u52 52) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1577 32),Z5422,(R (R Z7841 u52 52) u116 116),(R u32 Z1577 32)⟩,⟨Z2341,Z6162,Z2341,Z2341⟩,⟨Z3250,(R Z6772 u68 68),Z3250,Z3250⟩⟩,⟨⟨Z1134,Z5043,(R (R Z7462 u52 52) u116 116),Z1134⟩,⟨(R Z1844 u52 52),Z5601,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2481 112),Z6334,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,(R Z6879 u68 68),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3575,Z6967,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1181,Z5070,Z7508,Z1181⟩,⟨Z1937,Z5684,Z1937,Z1937⟩,⟨(R Z2626 u116 116),Z6388,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z405 u68 68),Z3859,Z7098,(R Z405 u68 68)⟩,⟨Z1348,Z5182,(R Z7633 u98 98),Z1348⟩,⟨(R u112 Z2076 112),Z5827,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2939 113),(R Z6535 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4799,Z7240,(R (R Z666 u69 69) u73 73)⟩,⟨Z1501,Z5299,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1501⟩,⟨(R u48 Z2254 48),Z6058,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6714 u68 68),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4941,(R Z7361 u98 98),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1635 32),Z5524,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2385 112),Z6216,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R Z6803 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z263,Z3661,(R Z6999 u98 98),Z263⟩,⟨Z1201,Z5101,(R (R (R Z7525 u52 52) u98 98) u116 116),Z1201⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6425 u52 52) u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u66 Z503 66),Z3877,(R Z7135 u98 98),(R u66 Z503 66)⟩,⟨Z1390,Z5211,Z7656,Z1390⟩,⟨Z2144,Z5856,Z2144,Z2144⟩,⟨(R Z2993 u114 114),Z6576,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z706,Z4860,Z7270,Z706⟩,⟨Z1517,Z5356,(R Z7762 u98 98),Z1517⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨(R Z3157 u117 117),(R Z6737 u68 68),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1044,Z4981,Z7398,Z1044⟩,⟨(R u96 Z1654 96),Z5550,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6262,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,(R Z6838 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3708,(R (R Z7047 u52 52) u116 116),(R u3 Z305 3)⟩,⟨(R u96 Z1242 96),Z5131,Z7544,(R u96 Z1242 96)⟩,⟨Z2015,Z5745,Z2015,Z2015⟩,⟨Z2823,Z6464,Z2823,Z2823⟩⟩,⟨⟨Z548,Z4741,Z7175,Z548⟩,⟨(R u32 Z1418 32),Z5250,(R Z7689 u98 98),(R u32 Z1418 32)⟩,⟨Z2189,(R Z5958 u68 68),Z2189,Z2189⟩,⟨Z3031,Z6614,Z3031,Z3031⟩⟩,⟨⟨Z761,Z4900,Z7312,Z761⟩,⟨(R u96 Z1556 96),Z5396,(R (R Z7806 u52 52) u116 116),(R u96 Z1556 96)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨Z3206,(R Z6759 u68 68),Z3206,Z3206⟩⟩,⟨⟨Z1103,Z5024,(R Z7434 u98 98),Z1103⟩,⟨Z1799,Z5575,Z1799,Z1799⟩,⟨(R u48 Z2466 48),Z6304,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3454,(R Z6858 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z354,Z3820,Z7073,Z354⟩,⟨(R (R Z1305 u73 73) u81 81),Z5150,(R (R (R Z7591 u52 52) u98 98) u116 116),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),Z5785,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2876,Z6502,Z2876,Z2876⟩⟩,⟨⟨(R Z616 u68 68),Z4769,Z7213,(R Z616 u68 68)⟩,⟨(R u96 Z1457 96),Z5270,Z7708,(R u96 Z1457 96)⟩,⟨Z2231,(R (R (R Z6008 u52 52) u68 68) u116 116),Z2231,Z2231⟩,⟨Z3051,(R (R Z6664 u52 52) u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4919,Z7334,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1581 32),Z5453,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,Z6174,Z2345,Z2345⟩,⟨Z3259,(R Z6777 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z1141,Z5052,Z7482,Z1141⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),Z5641,(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R u112 Z2485 112),Z6346,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3528,Z6889,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3613,(R (R Z6976 u52 52) u116 116),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1187,Z5078,(R Z7512 u98 98),Z1187⟩,⟨Z1954,Z5689,Z1954,Z1954⟩,⟨(R u50 Z2747 50),Z6400,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z475,Z3863,Z7103,Z475⟩,⟨Z1354,Z5186,Z7638,Z1354⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5834,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2958,(R (R (R Z6548 u52 52) u98 98) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z671,Z4817,Z7247,Z671⟩,⟨Z1505,Z5304,(R (R (R Z7748 u52 52) u98 98) u116 116),Z1505⟩,⟨(R u48 Z2261 48),Z6067,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3137,(R (R Z6721 u68 68) u98 98),Z3137,Z3137⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4948,(R (R Z7371 u52 52) u116 116),(R (R Z988 u67 67) u81 81)⟩,⟨(R u32 Z1642 32),Z5530,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z6230,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,(R (R Z6808 u68 68) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3668,Z7005,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5106,(R Z7529 u98 98),(R u32 Z1210 32)⟩,⟨Z1990,Z5723,Z1990,Z1990⟩,⟨Z2795,Z6436,Z2795,Z2795⟩⟩,⟨⟨Z512,Z3881,(R (R Z7146 u52 52) u116 116),Z512⟩,⟨Z1398,Z5227,Z7663,Z1398⟩,⟨Z2159,Z5865,Z2159,Z2159⟩,⟨(R Z2998 u114 114),Z6586,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z721,Z4864,(R (R Z7278 u52 52) u116 116),Z721⟩,⟨(R u32 Z1521 32),Z5363,(R (R Z7770 u52 52) u116 116),(R u32 Z1521 32)⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3168,(R Z6741 u68 68),Z3168,Z3168⟩⟩,⟨⟨Z1070,Z4996,Z7404,Z1070⟩,⟨(R u96 Z1658 96),Z5561,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R (R Z6272 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3433,(R (R (R (R Z6842 u52 52) u68 68) u98 98) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z310,Z3716,Z7056,Z310⟩,⟨Z1250,Z5137,Z7551,Z1250⟩,⟨Z2019,Z5752,Z2019,Z2019⟩,⟨Z2833,(R (R Z6472 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R Z561 u73 73),Z4745,Z7180,(R Z561 u73 73)⟩,⟨(R u32 Z1426 32),Z5256,(R Z7693 u98 98),(R u32 Z1426 32)⟩,⟨Z2209,(R Z5972 u68 68),Z2209,Z2209⟩,⟨Z3035,Z6622,Z3035,Z3035⟩⟩,⟨⟨Z767,Z4904,Z7316,Z767⟩,⟨(R u96 Z1560 96),Z5404,(R (R Z7818 u52 52) u116 116),(R u96 Z1560 96)⟩,⟨Z2333,(R (R Z6146 u52 52) u116 116),Z2333,Z2333⟩,⟨Z3211,(R Z6764 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z1122,Z5032,(R Z7445 u98 98),Z1122⟩,⟨(R (R Z1814 u67 67) u97 97),Z5583,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),(R Z6312 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3462,(R (R (R Z6863 u52 52) u68 68) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z365,Z3825,Z7082,Z365⟩,⟨Z1315,Z5156,(R (R Z7599 u52 52) u116 116),Z1315⟩,⟨(R u48 Z2047 48),Z5792,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2890,(R (R Z6510 u52 52) u116 116),Z2890,Z2890⟩⟩,⟨⟨Z622,Z4776,(R (R Z7221 u52 52) u116 116),Z622⟩,⟨Z1476,Z5277,(R (R Z7720 u52 52) u116 116),Z1476⟩,⟨Z2236,(R Z6024 u68 68),Z2236,Z2236⟩,⟨Z3081,Z6676,Z3081,Z3081⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4926,(R Z7343 u98 98),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1601 96),Z5463,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z6182,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R (R (R Z6787 u52 52) u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z1147,Z5058,Z7492,Z1147⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5652,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6354,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3542,Z6897,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3617,(R (R Z6986 u52 52) u116 116),(R u3 Z147 3)⟩,⟨Z1192,Z5083,(R (R Z7516 u52 52) u116 116),Z1192⟩,⟨Z1966,Z5697,Z1966,Z1966⟩,⟨(R u50 Z2753 50),Z6408,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3869,Z7123,(R (R Z484 u2 2) u9 9)⟩,⟨Z1360,Z5192,(R Z7643 u98 98),Z1360⟩,⟨(R Z2130 u97 97),Z5839,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u50 Z2964 50),(R Z6558 u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z679,Z4822,(R (R (R Z7251 u52 52) u98 98) u116 116),Z679⟩,⟨Z1509,Z5309,(R (R (R Z7754 u52 52) u98 98) u116 116),Z1509⟩,⟨(R u112 Z2275 112),Z6082,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3144,(R Z6727 u68 68),Z3144,Z3144⟩⟩,⟨⟨(R Z1015 u52 52),Z4957,Z7379,(R Z1015 u52 52)⟩,⟨(R u96 Z1646 96),Z5537,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6244,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R (R Z6819 u68 68) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z288,Z3684,(R (R Z7024 u52 52) u116 116),Z288⟩,⟨(R u32 Z1219 32),Z5111,Z7535,(R u32 Z1219 32)⟩,⟨Z2002,Z5730,Z2002,Z2002⟩,⟨(R (R Z2809 u51 51) u53 53),Z6448,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u3 Z520 3),Z3885,Z7156,(R u3 Z520 3)⟩,⟨Z1403,Z5233,(R (R Z7673 u52 52) u116 116),Z1403⟩,⟨Z2172,Z5870,Z2172,Z2172⟩,⟨Z3009,Z6594,Z3009,Z3009⟩⟩,⟨⟨Z736,Z4876,Z7294,Z736⟩,⟨(R u32 Z1532 32),Z5375,(R (R Z7784 u52 52) u116 116),(R u32 Z1532 32)⟩,⟨Z2314,Z6122,Z2314,Z2314⟩,⟨Z3182,(R Z6748 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5007,Z7414,(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5566,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2435 112),Z6286,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3439,(R (R Z6846 u68 68) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z336,Z3756,Z7060,Z336⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5141,(R (R Z7555 u52 52) u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2024,Z5768,Z2024,Z2024⟩,⟨(R Z2837 u117 117),Z6482,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z573,Z4752,Z7188,Z573⟩,⟨(R u96 Z1440 96),Z5261,Z7697,(R u96 Z1440 96)⟩,⟨Z2219,(R Z5982 u68 68),Z2219,Z2219⟩,⟨Z3043,(R (R Z6632 u52 52) u116 116),Z3043,Z3043⟩⟩,⟨⟨Z775,Z4910,(R Z7322 u98 98),Z775⟩,⟨(R u32 Z1573 32),Z5413,(R (R Z7834 u52 52) u116 116),(R u32 Z1573 32)⟩,⟨Z2337,Z6154,Z2337,Z2337⟩,⟨Z3235,(R Z6768 u68 68),Z3235,Z3235⟩⟩,⟨⟨Z1128,Z5038,(R Z7449 u98 98),Z1128⟩,⟨Z1819,Z5589,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z6324,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3488,(R (R (R Z6870 u52 52) u68 68) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z378,Z3829,Z7086,Z378⟩,⟨Z1333,Z5168,Z7611,Z1333⟩,⟨(R u112 Z2061 112),Z5814,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),Z6518,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4784,Z7225,(R (R Z640 u5 5) u9 9)⟩,⟨Z1485,Z5287,(R Z7733 u98 98),Z1485⟩,⟨Z2240,Z6036,Z2240,Z2240⟩,⟨(R Z3103 u116 116),Z6692,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u66 Z926 66),Z4930,(R Z7353 u98 98),(R u66 Z926 66)⟩,⟨(R u96 Z1605 96),Z5497,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z6192,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6795 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1164,Z5062,Z7496,Z1164⟩,⟨(R (R Z1919 u69 69) u97 97),Z5666,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6364 u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3557,(R Z6922 u98 98),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34333 ok34333)
