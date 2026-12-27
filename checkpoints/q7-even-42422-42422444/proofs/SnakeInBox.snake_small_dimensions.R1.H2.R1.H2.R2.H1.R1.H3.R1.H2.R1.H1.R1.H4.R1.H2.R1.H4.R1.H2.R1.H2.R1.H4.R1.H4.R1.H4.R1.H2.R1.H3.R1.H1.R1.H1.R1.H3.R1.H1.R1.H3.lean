import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1108019656671526934) (lf 57349)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 1486230763086635018) (lf 9372062994310682837068) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 7047028777) (lf 141301337882706) (lf 7047028777) (lf 7047028777))) (node (node (lf 900812294652502150) (lf 3375485) (lf 8707809048879858073636) (lf 900812294652502150)) (node (lf 130304812884109) (lf 9371720695450234617886) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448465) (lf 88520081489932) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 8707610875103090622472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854089) (lf 8855220860888101011472) (lf 130855977467986) (lf 26939175854089)) (node (lf 3422871575) (lf 9150422822457658785832) (lf 3422871575) (lf 3422871575)) (node (lf 5973401673) (lf 141298384551958) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513306) (lf 666610813532012558) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119309428007049) (lf 8043564126041450856472) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819226783) (lf 8855401021365870575662) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 1157540564095877158) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 8781388850795878055956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 115454224252954) (lf 2483101701)) (node (lf 1035923583082487942) (lf 8855274910680699322396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323595) (lf 9372062995410194464846) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 1157559260625666158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944059559947) (lf 878304192388087836) (lf 129753513033766) (lf 15944059559947)) (node (lf 131404458746023) (lf 7822257243650597011486) (lf 131404458746023) (lf 131404458746023)) (node (lf 133605361377491) (lf 1157554856002420748) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 639588116256112652) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422724115) (lf 9371873810140984098832) (lf 135256305746036) (lf 3422724115)) (node (lf 12416622745) (lf 7896161319033439420456) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 134151224066070) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 8707601871202370748430) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85231410240267290920763402) (lf 8855337958876459368472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564833) (lf 9150485882748046737466) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 141300800766002) (lf 17114587343) (lf 17114587343)) (node (lf 3522833) (lf 137448886583316) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 747687701452734500) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 8043708243428550230044) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100948774286038799349235726) (lf 9372081014206750490710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 639585917232857096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479126669) (lf 5829855753602429288464) (lf 14093533234) (lf 112710479126669)) (node (lf 11879686313) (lf 8043699237328807100446) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530389) (lf 891801246435426318) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310323415) (lf 747674506507763724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 83418980840614172431630340) (lf 6862900447727854010392) (lf 9003083080138081812562) (lf 83418980840614172431630340)) (node (lf 4094124061) (lf 8043699245025388494892) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 141300800765978) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889919) (lf 9530310670) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 85837127663781805736230924) (lf 8043744270026546003992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 1319016) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 945846087204503574) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 11006705700) (lf 79790579942186610048679940)) (node (lf 11068532865974057410572) (lf 9372080982320913285148) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8781587041621250719886) (lf 1157506477221642248) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279994892218925104) (lf 9076464691784659927048) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 81604190059559036492267526) (lf 6862900443329807499280) (lf 1126030756914511922) (lf 81604190059559036492267526)) (node (lf 93089501971846011145191444) (lf 9372080983420424912926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65427317907479) (lf 747686058761961492) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058410315055288) (lf 747674510937079820) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 954862087519273109) (lf 7895963151853741735960) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091053) (lf 9371783754641110941742) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1157536165915082788) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 9932292116) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798350) (lf 7600770212876601507868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8486466154191170060422) (lf 9150548940839411433544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 958569) (lf 1157554859894734918) (lf 958569) (lf 958569)) (node (lf 3195187) (lf 14093533206) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 90166933094426) (lf 155655)) (node (lf 98967590600869) (lf 6862972507520915324956) (lf 98967590600869) (lf 98967590600869)) (node (lf 113813212455051) (lf 8043744299713359953998) (lf 113813212455051) (lf 113813212455051)) (node (lf 66527500509225) (lf 1157562557281550418) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812045835) (lf 3473789) (lf 9003083054849314373668) (lf 1812045835)) (node (lf 11879702695) (lf 7600842271570151194654) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 747686058225090572) (lf 16174948553) (lf 16174948553)) (node (lf 8389566549) (lf 111059801817096) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907429036952849072140) (lf 8043618164838932889616) (lf 15838576744) (lf 82209907429036952849072140)) (node (lf 7986274327) (lf 7822320299542938452008) (lf 7986274327) (lf 7986274327)) (node (lf 8120901717) (lf 2105366) (lf 8120901717) (lf 8120901717)) (node (lf 1144052310303523002) (lf 738668406630432782) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 972878685320454280) (lf 7379508360984463310872) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516157) (lf 9150666020136072118318) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1157554857747251238) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 747678908983590932) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3195219) (lf 13556596762) (lf 1105927)) (node (lf 22542605918217) (lf 7527172387765978988572) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 9371909876321398472788) (lf 130305886871693) (lf 130305886871693)) (node (lf 138554371571884) (lf 1157560360539963508) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 24740957921293) (lf 900827138461597726) (lf 137450094542886) (lf 24740957921293)) (node (lf 3288719405) (lf 9150422816960100646942) (lf 3288719405) (lf 3288719405)) (node (lf 8043744303020015894674) (lf 1157560353560641548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982617780) (lf 666609712141336588) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 5570224147) (lf 9298239956233342550032) (lf 9224317901636362715206) (lf 5570224147)) (node (lf 16711622809) (lf 9150548923247225389096) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 137449758998550) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345000124) (lf 91268994875406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85232590957989897410068490) (lf 7600977376260437671960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548449) (lf 8043708259921224646714) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 141303082745906) (lf 778321) (lf 778321)) (node (lf 3211543) (lf 1107966880113295380) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 747687705076613156) (lf 13356032135)) (node (lf 828759099802173576) (lf 8855392004271011168284) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131405666967755) (lf 9298276037806919712880) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 7748272096877392019464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918820095555379338) (lf 7895891089861657165840) (lf 16375513138) (lf 918820095555379338)) (node (lf 16174686377) (lf 8855364983772758523934) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771093) (lf 88520216346638) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117028513516142806) (lf 9395453964) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 117108257235091) (lf 7822131139562495524888) (lf 1099009158747635816) (lf 117108257235091)) (node (lf 8389107765) (lf 8855364991469339918380) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 141303082745882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099733975230) (lf 135249460641806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853224596) (lf 9371909843336049639448) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1468220762757849094) (lf 9372062984415078187066) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1810593) (lf 17248911468) (lf 1810593) (lf 1810593)) (node (lf 3522845) (lf 1107975676205760534) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 135250937036836) (lf 92918464454791)) (node (lf 15906250925) (lf 6862945487022662680606) (lf 15906250925) (lf 15906250925)) (node (lf 5436465225) (lf 88519813251080) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731837136) (lf 891787497707847688) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 96216999387271) (lf 8043492064049366286352) (lf 129755660517446) (lf 96216999387271)) (node (lf 134702591025317) (lf 7600842277067709333544) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 10805739540) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979451) (lf 108861046964236) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1677910023) (lf 9297915701458217795608) (lf 1677910023) (lf 1677910023)) (node (lf 4228341807) (lf 7896107279136445759534) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 1157559255659610148) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 1071938082556788756) (lf 3227907) (lf 3227907))) (node (node (lf 122058542678175) (lf 8855148809891132719132) (lf 122058542678175) (lf 122058542678175)) (node (lf 99135754527527676485877768) (lf 9298239987019668127816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 958501) (lf 1157562556476244038) (lf 958501) (lf 958501)) (node (lf 3326259) (lf 16375513110) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3490121) (lf 1125990074983677978) (lf 1204359)) (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 9371909873022863589454) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 68727060930637) (lf 141303753916520) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033385995) (lf 3383707) (lf 11140481062) (lf 5033385995)) (node (lf 131403519221927) (lf 9371729702649489375262) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 17248124940) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 130851011411976) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6493974569610265067656) (lf 7896107262643771342864) (lf 16778215528) (lf 6493974569610265067656)) (node (lf 466969) (lf 9150485872852442087464) (lf 466969) (lf 466969)) (node (lf 14564384981) (lf 141300800765974) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084797) (lf 78068681228302) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50029859676187) (lf 7600896311467144855576) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056829) (lf 8043618184630142189620) (lf 1056829) (lf 1056829)) (node (lf 8523603999) (lf 1107976778603741222) (lf 8523603999) (lf 8523603999)) (node (lf 3326221) (lf 108861583835156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 15972810778) (lf 4764803079)) (node (lf 89464347826477860678565896) (lf 8043681221830785957916) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8707854109071898132620) (lf 9150566962934502342742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 6124949611188743929864) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000833945388945089052676) (lf 981891933633462330) (lf 8781559997477323096102) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 7600959365160463040542) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 88520215707662) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 81373255860236) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 6862891440528599253016) (lf 1071967769371410506) (lf 14161191059)) (node (lf 67624193450011) (lf 9372026945722454507560) (lf 67624193450011) (lf 67624193450011)) (node (lf 50033349713947) (lf 91270269943834) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243729007) (lf 9529868302) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 51129237069845) (lf 8043708241229526974488) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105529) (lf 8043744288718243676218) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 141303753916466) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 3355656214) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541129293829) (lf 3514795) (lf 909817289648783396) (lf 22541129293829)) (node (lf 12550774923) (lf 9371909845535072895004) (lf 12550774923) (lf 12550774923)) (node (lf 113813078204559) (lf 88520216551438) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788341934) (lf 666607513118081032) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1171471) (lf 6862891436130552741904) (lf 945866977925742642) (lf 1171471)) (node (lf 1482805) (lf 8043744273325080887326) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716052) (lf 1098966829294845966) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 66528306077785) (lf 738667308058443788) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516339658901) (lf 9150296712871999160344) (lf 9076870070726705397868) (lf 99516339658901)) (node (lf 12685107381) (lf 9371927868729675431980) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 141303753916442) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056895) (lf 8707809036785230168078) (lf 1056895) (lf 1056895))) (node (node (lf 17044242358287) (lf 9372080980121890029592) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023060679) (lf 7822347338732888768584) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 17248977012) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 945847186716147734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261111943) (lf 3473785) (lf 7748542328248197529636) (lf 110512261111943)) (node (lf 12684992653) (lf 7822176178857304195102) (lf 12684992653) (lf 12684992653)) (node (lf 7583965261) (lf 141296371826696) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011597390000) (lf 738665109035188232) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6420178585566483398790) (lf 7895963147455695224848) (lf 13556842570) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 9371729708147047514152) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 1157554856539291668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702429936633724986) (lf 129751768203276) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 5838725143) (lf 7895981166252251250712) (lf 5838725143) (lf 5838725143)) (node (lf 516127) (lf 7600977388355065577518) (lf 516127) (lf 516127)) (node (lf 14832804045) (lf 141298384650278) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 9932324884) (lf 3293443) (lf 3293443))) (node (node (lf 270367) (lf 7379454319987958022172) (lf 270367) (lf 270367)) (node (lf 114362699792520) (lf 8043708269816829296716) (lf 114362699792520) (lf 114362699792520)) (node (lf 16577781959) (lf 1062960573539254346) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 115455700910102) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 91266444738586) (lf 1597587)) (node (lf 127004935774343) (lf 7600896313666168111132) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124504285802504266) (lf 9371927887421373104206) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792233005) (lf 1157559260491448428) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171595) (lf 3539327) (lf 108862791794726) (lf 1171595)) (node (lf 12819226767) (lf 8043591150937750011934) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846519826) (lf 945844441829752844) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 139104933028021) (lf 8781559980984648679432) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252833928) (lf 9371864802941729341456) (lf 137454792163436) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 7822347321140702724136) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 129753177489430) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 738668407570071566) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50029859659787) (lf 7600959361861928157208) (lf 50029859659787) (lf 50029859659787)) (node (lf 96718788214909369626001440) (lf 9372026952319524274228) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 1318962) (lf 14967070879) (lf 14967070879)) (node (lf 3408145) (lf 129752305074196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3490133) (lf 111057654333466) (lf 2617434119)) (node (lf 97318121824393) (lf 7600977378459460927516) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028197556295) (lf 9298239994716249522262) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 9076428662987640897544) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 95118293049483) (lf 1144031966183538774) (lf 1098969576328986662) (lf 95118293049483)) (node (lf 11879702701) (lf 8855337962174994251806) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632852) (lf 1157516373229092878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672231) (lf 9076464693983683182604) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 46731190542357) (lf 6198817661073102192664) (lf 9224444004624952574026) (lf 46731190542357)) (node (lf 137451705696443) (lf 9297942734051098345516) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357895706) (lf 2105370) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186097745982) (lf 1125977980355887118) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85835946946058649289785356) (lf 9371873814539030609944) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445588753034933305504) (lf 8855419042361449857082) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827037) (lf 13557309514) (lf 1827037) (lf 1827037)) (node (lf 3244315) (lf 135247849275414) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 1107975676205875236) (lf 22541666230281)) (node (lf 12483657866) (lf 9371927859933582409756) (lf 12483657866) (lf 12483657866)) (node (lf 131406606491847) (lf 137449759055994) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 81372987424776) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 8043483056850111528976) (lf 1071972167417741362) (lf 43433863553039)) (node (lf 64324987412517) (lf 9150566932148176764958) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232641470487) (lf 1125988427059118094) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955257345633878072) (lf 9002749775282748817420) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 810733705035423890) (lf 6641584554839210524696) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685058221) (lf 7379508373079091216430) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 11007172644) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 81365605466132) (lf 2105599) (lf 2105599))) (node (node (lf 52228882915343) (lf 6641539521041959993372) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023044231) (lf 7896161336625625464904) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 17249026170) (lf 1892547) (lf 1892547)) (node (lf 3391789) (lf 134148203626518) (lf 3391789) (lf 3391789)))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 9002920925262728740900) (lf 110512261243017)) (node (lf 130304007577741) (lf 6862963501421172195358) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965201) (lf 725160913262510092) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 8781388844198808289288) (lf 16846348531) (lf 16846348531))) (node (node (lf 7600842271574581174406) (lf 7527055287578597376016) (lf 135253487173706) (lf 7600842271574581174406)) (node (lf 1098981675520925844) (lf 7379535391378320605224) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1108007568621101254) (lf 10804740118) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578857179) (lf 137448349712396) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 84628054252200188107210772) (lf 7527055291976643887128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341855) (lf 9150512897748741242926) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1157533967026012198) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 738671706104954900) (lf 3416479) (lf 3416479))) (node (node (lf 1319071) (lf 8043537106642709839900) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 1107996569813041226) (lf 8121098345) (lf 8121098345)) (node (lf 3440961) (lf 135247849914390) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 11006148634) (lf 90117)) (node (lf 10773132750418941878276) (lf 8043555121041219354652) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1486237360156401674) (lf 9372081008709192351820) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 66528037642313) (lf 1157554860700041298) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812294652559497) (lf 3391869) (lf 8781596025174830497828) (lf 900812294652559497)) (node (lf 8707709976289488437388) (lf 6862972508620426952734) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 141296639623180) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 9127215112) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361898505) (lf 9371729694952907980816) (lf 134154512400466) (lf 44531361898505)) (node (lf 7986372647) (lf 9371783751342576058408) (lf 7986372647) (lf 7986372647)) (node (lf 8120901719) (lf 10804936726) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663513274) (lf 81373390077966) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 828750302635262088) (lf 9150368770466037219352) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 17114325167) (lf 9150548926545760272430) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 91270270484518) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 9076536755975767752724) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 6979731482) (lf 1409392645)) (node (lf 126455112851590) (lf 9150422815860589019164) (lf 126455112851590) (lf 126455112851590)) (node (lf 114912724082829) (lf 9372081009808703979598) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554573168844) (lf 1157560360137310318) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 42332338626571) (lf 981891931620196380) (lf 130853024677926) (lf 42332338626571)) (node (lf 131403384938639) (lf 7896044219945569435678) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 1071945231396356108) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618382004) (lf 78074720927756) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5570207763) (lf 8855391997673941401616) (lf 137455329034356) (lf 5570207763)) (node (lf 16711622837) (lf 9298113868637915480104) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 141303619682326) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 8781388847497343172622) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85232590831888008332066826) (lf 9150485864056349065240) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2105535) (lf 7600977394952135344186) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 141301337702450) (lf 14966972575) (lf 14966972575)) (node (lf 3178773) (lf 8781559987581718446100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 91270471270436) (lf 13355786375)) (node (lf 828759099802173604) (lf 8855364982673246896156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 100949364644900102929465358) (lf 9298239996915272777818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 78074452492296) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552868493) (lf 7379382255796850196496) (lf 852018) (lf 112711552868493)) (node (lf 11879686289) (lf 9371864810638310735902) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206611) (lf 1157533965415399438) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363734) (lf 9395421196) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 83418980840616371454885892) (lf 7379409281792660979736) (lf 9224444009022999085138) (lf 83418980840616371454885892)) (node (lf 8389107771) (lf 9371864818334892130348) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 141301337702426) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578824415) (lf 129751902421006) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103914386137229) (lf 8855401009271242670104) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468220762757857351) (lf 9298239979323086733370) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 2105448) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 90166933094422) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 129753378816036) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 6346436652957855711262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297806) (lf 88519813021704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 738665108095549448) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81605370651179753903570950) (lf 7379409277394614468624) (lf 1126035154961088562) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337364) (lf 7379472340983537303592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1157516373631746068) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410180837560) (lf 8707610877302113878028) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1677910035) (lf 8043537104443686584344) (lf 1677910035) (lf 1677910035)) (node (lf 16980091037) (lf 7527172397661583638574) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 90170758856740) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 891794094777614356) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614550765582) (lf 7822131141761518780444) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8486466157489704943750) (lf 9298122893429356281928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 860197) (lf 1157555959406379078) (lf 860197) (lf 860197)) (node (lf 3227955) (lf 851990) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 1071946878649925658) (lf 155659)) (node (lf 11544101029) (lf 7600842270470639566876) (lf 11544101029) (lf 11544101029)) (node (lf 120410282221707) (lf 8855401038958056620110) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 141303082745960) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3506557) (lf 9076870031144286797860) (lf 5033271307)) (node (lf 11879702671) (lf 7895990176750040891422) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 1157516373094875148) (lf 14027399313) (lf 14027399313)) (node (lf 8389566517) (lf 115457848393736) (lf 8389566517) (lf 8389566517))) (node (node (lf 82209907429036952849072136) (lf 7527172381168909221904) (lf 15972810856) (lf 82209907429036952849072136)) (node (lf 11437512784544570589206) (lf 7896107275837910876200) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 5973385241) (lf 108862456250390) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 747675606019391502) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161560200) (lf 7600869289869380583448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516153) (lf 9298239972726016966702) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 1071947981584711718) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 9932521492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3227987) (lf 14093533210) (lf 1006706695)) (node (lf 57727112241189) (lf 7600959364060951412764) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298815690) (lf 9298239993616737894484) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135039063399170220) (lf 1157562559697469558) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 42333143965709) (lf 981891931754414110) (lf 7453376409769309945894) (lf 42333143965709)) (node (lf 3288719401) (lf 9297996769550045495326) (lf 3288719401) (lf 3288719401)) (node (lf 8929188018558074372242) (lf 1157562552583929868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 9372026932528314974224) (lf 1071965570348154950) (lf 3422773267)) (node (lf 1531963) (lf 9298122875837170237480) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 141304022384662) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445872513899808129212) (lf 7305658328797149446158) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 9371864807339775852568) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 9298086856935755857978) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 141303216980018) (lf 761945) (lf 761945)) (node (lf 3227927) (lf 9076861015148939018260) (lf 3227927) (lf 3227927)))) (node (node (node (lf 891803995215036551) (lf 3440993) (lf 9076545771971115532324) (lf 891803995215036551)) (node (lf 828759099802157192) (lf 8043744272225569259548) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912858300559) (lf 9372063014101892137072) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452463) (lf 8781289765007005958152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828891648401546) (lf 9297843639466133225488) (lf 16509747250) (lf 918828891648401546)) (node (lf 16174686353) (lf 9371873817837565493278) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206549) (lf 141296774479886) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144050661371723990) (lf 76972793479180) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 99516339626131) (lf 7895918115857467949080) (lf 1108019656671527016) (lf 99516339626131)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 130852689133594) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445881521099197104318) (lf 137448483930126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282853224588) (lf 9298239960631389061144) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393167559) (lf 9372080998813587701818) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 15973228654) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 91262820859926) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 137449960325156) (lf 110510650499207)) (node (lf 12684992677) (lf 7379454321087469649950) (lf 12684992677) (lf 12684992677)) (node (lf 7583965263) (lf 10805641224) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837104) (lf 74773770190856) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 113809185431687) (lf 8855148803294062952464) (lf 134153707094086) (lf 113809185431687)) (node (lf 134702591025301) (lf 7895990182247599030312) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 17248190484) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 111060070252556) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 5838675991) (lf 9371702677753190219800) (lf 5838675991) (lf 5838675991)) (node (lf 4228341791) (lf 8043681231726390607918) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 1125990077601628196) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 1098959680723664916) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609742) (lf 9150296715071022415900) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125705) (lf 9372026963314640552008) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 1157540566511796298) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 16509747222) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 91262820859930) (lf 1597575)) (node (lf 1324083581899038726) (lf 8043591149838238384156) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 981897982089117834) (lf 8855419053356566134862) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930605) (lf 137449758998632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3408255) (lf 909818389160411174) (lf 9597722763)) (node (lf 12819226791) (lf 6862999530218191224862) (lf 12819226791) (lf 12819226791)) (node (lf 50033618231379) (lf 891801246301208588) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 134149546344456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674566190327676371080) (lf 8855337954478412857360) (lf 130857722298476) (lf 7674566190327676371080)) (node (lf 991289) (lf 9298059825442386935848) (lf 991289) (lf 991289)) (node (lf 14564384969) (lf 115459526115350) (lf 14564384969) (lf 14564384969)) (node (lf 68727732019261) (lf 9529671694) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437539397643) (lf 7896044216647034552344) (lf 32437539397643) (lf 32437539397643)) (node (lf 466993) (lf 9297996781644673400884) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1157560355305472038) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 111060607123476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 16375513114) (lf 1543626759)) (node (lf 97318121824421) (lf 8855337961075482624028) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472097464460) (lf 9298140915524447191126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856700463) (lf 630578717978099720) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81000834017446539126980612) (lf 927851487487967304) (lf 9076707902657212792870) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 7822320294045380313118) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 141296773840910) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523800663) (lf 7748299120674179547148) (lf 8523800663) (lf 8523800663))) (node (node (lf 14094074003) (lf 7822122132363240767512) (lf 1098989367538286666) (lf 14094074003)) (node (lf 67623924949019) (lf 9372062974519473537064) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 141298384551962) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243663423) (lf 909805195020877838) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 33537051025421) (lf 8855364980474223640600) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 9150548933142830039098) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 141304022384690) (lf 1056857) (lf 1056857)) (node (lf 3490073) (lf 213014) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133315338245) (lf 3539297) (lf 945846087204618276) (lf 40133315338245)) (node (lf 12550791307) (lf 8855419025868775440412) (lf 12550791307) (lf 12550791307)) (node (lf 131406606491851) (lf 88520619204628) (lf 131406606491851) (lf 131406606491851)) (node (lf 1080995317645164718) (lf 6051198663690790535176) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 17043571204103) (lf 7379400270195359711248) (lf 111057654333490) (lf 17043571204103)) (node (lf 31339638579237) (lf 9298122870339612098590) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1157559254183215118) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 90169349013516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525703317) (lf 9297870665461944008728) (lf 9224471044914414518380) (lf 117108525703317)) (node (lf 12685107373) (lf 9372026947921477763116) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 141304022384666) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056893) (lf 1062927584633618446) (lf 1056893) (lf 1056893))) (node (node (lf 34636696870935) (lf 6198817663272125448220) (lf 34636696870935) (lf 34636696870935)) (node (lf 118210990497927) (lf 8855365006862502707272) (lf 118210990497927) (lf 118210990497927)) (node (lf 1712289) (lf 16510099574) (lf 1712289) (lf 1712289)) (node (lf 3309863) (lf 1098969576328445974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 909817291662245924) (lf 92919001391241)) (node (lf 15906349229) (lf 7895963155152276619294) (lf 15906349229) (lf 15906349229)) (node (lf 5436448785) (lf 1157555955245629448) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 90169080578056) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600770206283894702214) (lf 9297915697060171284496) (lf 129755928952906) (lf 7600770206283894702214)) (node (lf 134702322458773) (lf 7379508369780556333096) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917878962176198) (lf 1157555956050935828) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204713140411) (lf 130851279847436) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84023517438318590189256710) (lf 6641611576436974796824) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1040447) (lf 7896134300734210031662) (lf 1040447) (lf 1040447)) (node (lf 16980353237) (lf 11141390374) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 945837291111399444) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 7600815248872875294748) (lf 270365) (lf 270365)) (node (lf 118760746303624) (lf 8855365009061525962828) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781927) (lf 1157554860163170378) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 1098993765584617494) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 106662426919046) (lf 3293515) (lf 1071947978161569818) (lf 106662426919046)) (node (lf 127005338427527) (lf 7822257242551085383708) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249052440094493458444) (lf 9150666037728258162766) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104396091597) (lf 1157560360003092588) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 878288798419763216) (lf 111061815083046) (lf 13624270987)) (node (lf 16040583343) (lf 7379535385880762466334) (lf 16040583343) (lf 16040583343)) (node (lf 120410953392339) (lf 1157540562351046668) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 1071931485487693832) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1204243) (lf 7896134284241535614992) (lf 134156391448686) (lf 1204243)) (node (lf 8120639529) (lf 8855364989270316662824) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 141303082745878) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 90169483231246) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738740763) (lf 7822320290746845429784) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 2105394) (lf 14967038159) (lf 14967038159)) (node (lf 3440913) (lf 130851816718356) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 130849266532378) (lf 4764917767)) (node (lf 101716168335497) (lf 8043699236229295472668) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 9372026971011221946454) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740299874350) (lf 639585915353808904) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 112710479093899) (lf 1144046259834699888) (lf 9076861025044543668262) (lf 112710479093899)) (node (lf 11879702697) (lf 9150485867354883948574) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262509879316) (lf 141296774037518) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672215) (lf 9224038646573628030988) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46732801155093) (lf 6346391613663047041048) (lf 1062964968028962898) (lf 46732801155093)) (node (lf 1548349) (lf 8043618180232095678508) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 108862456250394) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711701987074490430) (lf 108861181181966) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 85837127537679366701088780) (lf 7896161310237346398232) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 9150566947541339553850) (lf 1630403) (lf 1630403)) (node (lf 1827033) (lf 17248632906) (lf 1827033) (lf 1827033)) (node (lf 3277083) (lf 747687700647411734) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852274697) (lf 3309935) (lf 108862657576996) (lf 40133852274697)) (node (lf 12483674250) (lf 9298239962830412316700) (lf 12483674250) (lf 12483674250)) (node (lf 131405532684431) (lf 725156514947497992) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 7748299118475156291592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789794827) (lf 9371648630159615164432) (lf 1108000964973576242) (lf 43432789794827)) (node (lf 64324987412501) (lf 9298140884738121613342) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 1157562552718147598) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 9076536751577721241612) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 954848893111279762) (lf 7379454317788934766616) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685058205) (lf 7600869301964008489006) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 17248321572) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 738671705165316116) (lf 2105597) (lf 2105597))) (node (node (lf 52231030431771) (lf 6862900449926877265948) (lf 52231030431771) (lf 52231030431771)) (node (lf 8486466157489772093634) (lf 8855392028460266979400) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 1157536168196784198) (lf 1990851) (lf 1990851)) (node (lf 3440941) (lf 137447141163030) (lf 3440941) (lf 3440941)))) (node (node (node (lf 756688309946753158) (lf 3244411) (lf 9076707901557701165092) (lf 756688309946753158)) (node (lf 103915460010125) (lf 7379472335485979164702) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 666609719321985036) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842271574514024582) (lf 7600842263873569800208) (lf 137452510462026) (lf 7600842271574514024582)) (node (lf 1098979476296204436) (lf 7600896320263237877800) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108007568553951430) (lf 17247191062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204578857147) (lf 9076707888363561631756) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 84628054252200188107210760) (lf 7600842268271616311320) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 909818394999078950) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 90169885884436) (lf 3449251) (lf 3449251))) (node (node (lf 1319069) (lf 9297915703657241051164) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 9298140910026889052236) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161865) (lf 1157560357721391178) (lf 7584161865) (lf 7584161865)) (node (lf 3473729) (lf 1108015258624950294) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 909817289648668698) (lf 155653)) (node (lf 99517413531813) (lf 9297933718055750565916) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290619402) (lf 7896161339924160348238) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 66528037642281) (lf 1157555960211685458) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3416479) (lf 9224317882944665042980) (lf 1138699)) (node (lf 1433647) (lf 7379481342685233922078) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 738678858970333196) (lf 16174948557) (lf 16174948557)) (node (lf 8121131061) (lf 1098953083654127624) (lf 8121131061) (lf 8121131061))) (node (node (lf 44531361882121) (lf 7600896307069098344464) (lf 135254024044626) (lf 44531361882121)) (node (lf 7986372631) (lf 7527172394363048755240) (lf 7986372631) (lf 7986372631)) (node (lf 5973401625) (lf 17247387670) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663316666) (lf 666610817155891214) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 972865490711117960) (lf 9297942723055982067736) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17114325151) (lf 9371909855430677545006) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 141298385092646) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 9224110708565712601108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 130849266090010) (lf 2483134469)) (node (lf 126455515504774) (lf 9297996768450533867548) (lf 126455515504774) (lf 126455515504774)) (node (lf 130306960629963) (lf 8855401042256591503444) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554573168812) (lf 1126030759531855982) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 42333143932939) (lf 878294296917508126) (lf 134151559610406) (lf 42333143932939)) (node (lf 8781505959783715618958) (lf 8043618172535514284062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133605092909203) (lf 1157555955514064908) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004367540) (lf 7453124193896525578252) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1812127763) (lf 8043744265628499492880) (lf 137455463252086) (lf 1812127763)) (node (lf 12416524441) (lf 8043744278822639026216) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 135250735710230) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 9002749776382260445198) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85232590957989897477251090) (lf 9298059816646293913624) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1548473) (lf 8043699252721969889338) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 10805379122) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 9224317874148572020756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 7305658340891777351716) (lf 11208351879)) (node (lf 792726454291169416) (lf 7896161312436369653788) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929432590) (lf 9372026973210245202010) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 7305550239107557474312) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552966797) (lf 7600743184681767469072) (lf 15838576690) (lf 112711552966797)) (node (lf 16174686381) (lf 7896134291938117009438) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785941) (lf 1157536164438687758) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144050661371822310) (lf 738667307118837772) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 86321931657363) (lf 7526983234382605828120) (lf 9076897078030818508882) (lf 86321931657363)) (node (lf 4094074925) (lf 7896134299634698403884) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 10805379098) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824383) (lf 130851414065166) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 121506572181645) (lf 9150548914451132366872) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468216364308684806) (lf 9372026955618059157562) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1810641) (lf 15838576673) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 1071946878649925654) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 130852890460196) (lf 79791760605869319544422404)) (node (lf 11879686309) (lf 6420223629252828135454) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125265038) (lf 88519813054472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 747672307484508168) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723237347941498886) (lf 7526983229984559317008) (lf 111063962566726) (lf 81605370723237347941498886)) (node (lf 93091568025198314593222676) (lf 7600833269868454576168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151126) (lf 88520618557460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 9395650572) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 8855193843688383250456) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 7600959373956556062766) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 141298250874916) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 945837291111366676) (lf 3195139) (lf 3195139))) (node (node (lf 104464343359630) (lf 7895918118056491204636) (lf 104464343359630) (lf 104464343359630)) (node (lf 1646665) (lf 9371909869724328706120) (lf 1646665) (lf 1646665)) (node (lf 958573) (lf 1157560357452955718) (lf 958573) (lf 958573)) (node (lf 3277107) (lf 15838576662) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1161938600137375748) (lf 3424585) (lf 1098968476816801818) (lf 1161938600137375748)) (node (lf 12080971941) (lf 7895990175650529263644) (lf 12080971941) (lf 12080971941)) (node (lf 981897982156300482) (lf 9150548944137946316878) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8389533805) (lf 141303216980072) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812062219) (lf 3539325) (lf 9224443983734231646244) (lf 1812062219)) (node (lf 16040468655) (lf 8043564129339985739806) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 141296639819788) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 9127657480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849055752) (lf 7600959357463881646096) (lf 16375513192) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 8043681228427855724584) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 141300532297750) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 9529638926) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 17044376608779) (lf 7896017195049270280216) (lf 17044376608779) (lf 17044376608779)) (node (lf 516145) (lf 9372062977818008420398) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 1157555957258895398) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 945837291111596052) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 851994) (lf 1543577607)) (node (lf 57727112241161) (lf 7822320292945868685340) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989769868) (lf 9372026969911710318676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 5239505895649074839560) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 900827139132686376) (lf 8781541983078813581350) (lf 42334217707533)) (node (lf 3288719377) (lf 9371783745845017919518) (lf 3288719377) (lf 3288719377)) (node (lf 8929206032956583854226) (lf 1157506477624295438) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511255) (lf 6124985642184786214924) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5570256915) (lf 9372080975723843518480) (lf 9002956974950468698186) (lf 5570256915)) (node (lf 33539064487963) (lf 9371909852132142661672) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626341195803) (lf 90170758299674) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872510601273245884) (lf 7453232281387094294542) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15944730714125) (lf 7822347312344609701912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 9371873833230728282170) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 141303619682354) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 9076870022348193775636) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3473761) (lf 9224119724561060380708) (lf 1122313)) (node (lf 12550791341) (lf 8855401011470265925660) (lf 12550791341) (lf 12550791341)) (node (lf 122609439695047) (lf 9372081028500401651824) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773255855) (lf 9076437670186895654920) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 918828892453707914) (lf 5829873768000938803216) (lf 16778215474) (lf 918828892453707914)) (node (lf 3959857203) (lf 7896161313535881281566) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854716114) (lf 1157554856136638478) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050111280365782) (lf 1107962482066145292) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 117108525670547) (lf 8043492068447412797464) (lf 1126034055449444456) (lf 117108525670547)) (node (lf 8389107757) (lf 9150548925446248644652) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 141303216979994) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881518900173848766) (lf 891790798524825614) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8117414157133615890572) (lf 9372026936926361485336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 8855355999663247949896) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 17248927854) (lf 2105561) (lf 2105561)) (node (lf 3490079) (lf 11140382742) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 7748524313849688014884) (lf 92919001325703)) (node (lf 11611185293) (lf 7527028273677414498334) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 17248092168) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107209818288) (lf 738665108095582216) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 113811198713999) (lf 7379454313390888255504) (lf 135253218738246) (lf 113811198713999)) (node (lf 103915996881045) (lf 8855220874082240544808) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 909815645347594260) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 115458116829196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2080563219) (lf 7379472332187444281368) (lf 2080563219) (lf 2080563219)) (node (lf 8523341883) (lf 8855337970971087274030) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 1157562554194542628) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 1107966880112623636) (lf 3260675) (lf 3260675))) (node (node (lf 999903581619609742) (lf 9297870667660967264284) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 118761216090310) (lf 9372062992111659581512) (lf 118761216090310) (lf 118761216090310)) (node (lf 16040911047) (lf 111061479784522) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 16778215446) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 11140382746) (lf 1204363)) (node (lf 96218610196615) (lf 7379535384781250838556) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679437) (lf 9150566958536455831630) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 141304022384744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155211) (lf 3441023) (lf 945847186716246054) (lf 1155211)) (node (lf 11745419407) (lf 7379508364282998194206) (lf 11745419407) (lf 11745419407)) (node (lf 1522263958689046546) (lf 909815644810723340) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 134706483601589) (lf 135249057988616) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850316) (lf 7600977371862391160848) (lf 134156257230956) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 9371846801737359360040) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 10805379094) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 78072305106958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50029725442059) (lf 8043618169236979400728) (lf 50029725442059) (lf 50029725442059)) (node (lf 1056825) (lf 7896107282434980642868) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 1125991177113255974) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 115458653700116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 16509747226) (lf 2617368583)) (node (lf 101716168335525) (lf 9298059818845317169180) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472298815628) (lf 9371927891819419615318) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826438094895) (lf 76974940848136) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81000834017453136196747268) (lf 981896882039767116) (lf 8707809049979369701414) (lf 81000834017453136196747268)) (node (lf 7583703081) (lf 7896107270340352737310) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045589) (lf 1157515273717448718) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672243) (lf 8707529812508821061644) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1220629) (lf 7895909108658213191704) (lf 1107996566927245386) (lf 1220629)) (node (lf 16845873339) (lf 9372080988917983051816) (lf 16845873339) (lf 16845873339)) (node (lf 67626072629275) (lf 17247387674) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634747966) (lf 945833992576712718) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129237069837) (lf 9150512885654113337368) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 9298122885732774887482) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 13288874054) (lf 729121) (lf 729121)) (node (lf 3522841) (lf 115454224056342) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 90166933209124) (lf 40133852209157)) (node (lf 12483674284) (lf 9150566931048665137180) (lf 12483674284) (lf 12483674284)) (node (lf 122609439694991) (lf 17247830049) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788145326) (lf 6124985639985762959368) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 25840603766799) (lf 7600761199080276983824) (lf 1126010965704917042) (lf 25840603766799)) (node (lf 33538661834789) (lf 9371909846634584522782) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587159) (lf 1107974028549603342) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950812216) (lf 7453223273088327909388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136316053) (lf 9371657641756916432920) (lf 9224471046013926146158) (lf 117110136316053)) (node (lf 12685107357) (lf 9372062976718496792620) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 747687708901818404) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 1071934784022577166) (lf 1056889) (lf 1056889))) (node (node (lf 52228882915351) (lf 6346391615862070296604) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023109831) (lf 9150512912042392404040) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445732885817342951584) (lf 17248993398) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326247) (lf 409622) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110511187435657) (lf 3539321) (lf 8707773020082839044132) (lf 110511187435657)) (node (lf 15906218125) (lf 8043537107742221467678) (lf 15906218125) (lf 15906218125)) (node (lf 7583965257) (lf 725157614727577612) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 7453223270889304653832) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 8043555114444149587984) (lf 130855440597066) (lf 7600842263877932630150)) (node (lf 846777897163456660) (lf 7600869298665473605672) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1108007568621101266) (lf 1157559254585868308) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067229371) (lf 134149814779916) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1253401) (lf 6862972505321892069400) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 8043708253324154880046) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 17248337958) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 81370839990292) (lf 3326211) (lf 3326211))) (node (node (lf 270361) (lf 7822176177757792567324) (lf 270361) (lf 270361)) (node (lf 972891882211819656) (lf 9298086866831360507980) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503777959) (lf 1157555959674814538) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1126015363751493654) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 409626) (lf 872488965)) (node (lf 95668787273862) (lf 7896044218846057807900) (lf 95668787273862) (lf 95668787273862)) (node (lf 100344827939109294114947084) (lf 9298239990318203011150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 1126029660020228204) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1663115) (lf 878288798956634136) (lf 115459861659686) (lf 1663115)) (node (lf 16040452239) (lf 7527109338470707314718) (lf 16040452239) (lf 16040452239)) (node (lf 118211795902611) (lf 88520082128908) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664330421) (lf 639588114645499916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1543675923) (lf 8043708236831480463376) (lf 135255903092846) (lf 1543675923)) (node (lf 8120639513) (lf 9150512894450206359592) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 130852689133590) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 7453223274187839537166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738707987) (lf 7896107267041817853976) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564857) (lf 7896107285733515526202) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 108862456250418) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 134150351650836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 135247849914394) (lf 4765048839)) (node (lf 97318121808009) (lf 9371864809538799108124) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197556239) (lf 9298276023513268551766) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735783) (lf 6051171642093026263048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835723) (lf 1144052856904466556) (lf 13288128562) (lf 112711552835723)) (node (lf 11879702673) (lf 9298059819944828796958) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230484) (lf 10805690382) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775440087) (lf 76967558955020) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 46732801187861) (lf 6420178589958019465240) (lf 1098993765584797778) (lf 46732801187861)) (node (lf 4094124085) (lf 9371783753541599313964) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 141300532297754) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889967) (lf 111060204470286) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 85837127663781805736280084) (lf 8855392002071987912728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 9298140900131284402234) (lf 1663171) (lf 1663171)) (node (lf 1827025) (lf 14094180434) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 11006148630) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 111061680865316) (lf 40134926016521)) (node (lf 1417261) (lf 9372026939125384740892) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 1157502079175065608) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 666607518621007880) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43432789794823) (lf 6198817656675055681552) (lf 1126015363751493682) (lf 43432789794823)) (node (lf 64325524299813) (lf 9371927861033094037534) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 141297176461332) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 9224110704167666089996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954862087250813074) (lf 7600815246673852039192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091061) (lf 8043618181331607306286) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1157533966891794468) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 747678904554274836) (lf 2105593) (lf 2105593))) (node (node (lf 34636696838159) (lf 7379409283991684235292) (lf 34636696838159) (lf 34636696838159)) (node (lf 7896134315035445444742) (lf 9298113886230101524552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16242229442) (lf 1157540566243360838) (lf 16242229442) (lf 16242229442)) (node (lf 3457325) (lf 13288128534) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900803498022609030) (lf 3277179) (lf 9224281854147646013476) (lf 900803498022609030)) (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448521) (lf 1157506477490077708) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 9224110701968642834440) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 7895990169053459496976) (lf 14093713490) (lf 1187857)) (node (lf 1098981675319459988) (lf 8043618178033072422952) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777753) (lf 90170758299670) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 8781713105571002810380) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 7822203197156533583896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 9371873826633658515502) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1157536166049300518) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 7748371182666264117268) (lf 3482023) (lf 3482023))) (node (node (lf 1319065) (lf 9371702679952213475356) (lf 1319065) (lf 1319065)) (node (lf 1486237360290627659) (lf 9372026965513663807564) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7584161833) (lf 1157562556744679498) (lf 7584161833) (lf 7584161833)) (node (lf 3506497) (lf 1099009158747635734) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 945846087204503578) (lf 90119)) (node (lf 98967590600869) (lf 9371720694350722990108) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416455883) (lf 8855392031758801862734) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 1157560358258262098) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1006739467) (lf 3441021) (lf 1062939679261524004) (lf 1006739467)) (node (lf 61026049777679) (lf 7527055295275178770462) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 1157515273583230988) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 108860778528776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44533509398537) (lf 7896044212248988041232) (lf 137453047332946) (lf 44533509398537)) (node (lf 7986470935) (lf 7600959370658021179432) (lf 7986470935) (lf 7986470935)) (node (lf 5973385289) (lf 1318934) (lf 5973385289) (lf 5973385289)) (node (lf 1135045111048782010) (lf 78067070582798) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 972878685320454292) (lf 9371729699350954491928) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1144019321196232862) (lf 9371927869829187059758) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6376054863) (lf 1062940782329954342) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 91269397528596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 13288128538) (lf 2483200005)) (node (lf 1384489) (lf 9371783744745506291740) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 9298122900026426048596) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957301805228) (lf 1157562559160598638) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 15944059559941) (lf 878304192522305566) (lf 135251071254566) (lf 15944059559941)) (node (lf 1450033) (lf 8855274911780210950174) (lf 1450033) (lf 1450033)) (node (lf 8929206034056162730178) (lf 1157559254048997388) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513849524) (lf 639588119879991308) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3422740499) (lf 9298122862643030704144) (lf 909835983359918150) (lf 3422740499)) (node (lf 16711622825) (lf 8855401018067335692328) (lf 16711622825) (lf 16711622825)) (node (lf 51133398212635) (lf 141303753916438) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131196) (lf 9224110705267177717774) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85232590957988797898440714) (lf 9371846792941266337816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548465) (lf 7896134307331279798330) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 17247830066) (lf 778329) (lf 778329)) (node (lf 3326229) (lf 1098959680724336660) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 7453232293481722200100) (lf 13355835527)) (node (lf 828755251310133384) (lf 8043735265026314502172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858300615) (lf 9372081016405773746266) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 7453124191697502322696) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 774704907479523466) (lf 7822104113566684741648) (lf 15972810802) (lf 774704907479523466)) (node (lf 11879653521) (lf 8043708244528061857822) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319253) (lf 1157540562485264398) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050661371822294) (lf 747674506507796492) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 99516071190675) (lf 7600770210677578252312) (lf 9224480037820018114642) (lf 99516071190675)) (node (lf 4094074909) (lf 8043708252224643252268) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 17247830042) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204310388927) (lf 134149948997646) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990879889489035404) (lf 9298122867041077215256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1468220762355195910) (lf 9298276008120105762874) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105565) (lf 15839010924) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 1098968476816801814) (lf 3490077) (lf 3490077)))) (node (node (node (lf 84122371432583) (lf 3539313) (lf 134151425392676) (lf 84122371432583)) (node (lf 11879686285) (lf 6641584558137745408030) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092016033906830) (lf 747686057956655112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191877809) (lf 9126985736) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044522893318) (lf 7895918111459421437968) (lf 13288407110) (lf 81605370723245044522893318)) (node (lf 101716973625493) (lf 7379481348182792060968) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 141297176690708) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 1098955282677383180) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47830836387863) (lf 9150341748868272947224) (lf 47830836387863) (lf 47830836387863)) (node (lf 516155) (lf 7822320302841473335342) (lf 516155) (lf 516155)) (node (lf 8389369885) (lf 1157555957124677668) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 81370839957524) (lf 3219847) (lf 3219847))) (node (node (lf 122056529404046) (lf 8043492070646436053020) (lf 122056529404046) (lf 122056529404046)) (node (lf 57729259986953) (lf 9150666034429723279432) (lf 57729259986953) (lf 57729259986953)) (node (lf 892965) (lf 1126008769299300422) (lf 892965) (lf 892965)) (node (lf 3309875) (lf 15972810774) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1107975676205760538) (lf 1138823)) (node (lf 12081004709) (lf 8043564128240474112028) (lf 12081004709) (lf 12081004709)) (node (lf 927853687049044106) (lf 9298122896727891165262) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194637) (lf 141303619682408) (lf 7584194637) (lf 7584194637))) (node (node (lf 5033287691) (lf 3359103) (lf 9224471005331995918372) (lf 5033287691)) (node (lf 97318524477583) (lf 8855220868584682405918) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855378520966094717072) (lf 10805673996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641320629) (lf 129751499767816) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 79724190736521) (lf 7822320286348798918672) (lf 16509747304) (lf 79724190736521)) (node (lf 466997) (lf 8855337967672552390696) (lf 466997) (lf 466997)) (node (lf 8120901657) (lf 111061479538710) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084829) (lf 891790796242731022) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 32437673631771) (lf 7379535382582227583000) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056831) (lf 9372080992216517935150) (lf 1056831) (lf 1056831)) (node (lf 6375989279) (lf 1157559255793827878) (lf 6375989279) (lf 6375989279)) (node (lf 3260685) (lf 81370840186900) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 15838576666) (lf 2617319431)) (node (lf 57727112224777) (lf 7896107269240841109532) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062963875027697804) (lf 9372081013107238862932) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574799) (lf 630578716099051528) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217805837) (lf 900827139535339566) (lf 909818391173873702) (lf 42334217805837)) (node (lf 3288702993) (lf 7527172388865490616350) (lf 3288702993) (lf 3288702993)) (node (lf 8929206034056095482002) (lf 141296773808142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8523817079) (lf 666609714020384780) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570453523) (lf 5829873772398985314328) (lf 9224317903835385970762) (lf 5570453523)) (node (lf 67624059232283) (lf 9298239969427482083368) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694859) (lf 141298250317850) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089087) (lf 8781397854696597929998) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 7896134288639582126104) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515681) (lf 8043735281518988918842) (lf 1515681) (lf 1515681)) (node (lf 1056861) (lf 135250735710258) (lf 1056861) (lf 1056861)) (node (lf 3424537) (lf 91262015455254) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 11006263332) (lf 13745036271621)) (node (lf 11745468555) (lf 9298122869240100470812) (lf 11745468555) (lf 11745468555)) (node (lf 131405532717255) (lf 9372081032898448162936) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788341966) (lf 9224011622776840503304) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 918828892453732493) (lf 6198808649475800924176) (lf 1126008766681628722) (lf 918828892453732493)) (node (lf 1378133375302656018) (lf 8043735266125826129950) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 990910679573217428) (lf 1157555955648282638) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 66528440393833) (lf 6125057699778824273932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117110136283283) (lf 8855148807692109463576) (lf 9003083094431732973676) (lf 117110136283283)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 141303619682330) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105473) (lf 909805197034340366) (lf 2105473) (lf 2105473))) (node (node (lf 1302559) (lf 9372062965723380514840) (lf 1302559) (lf 1302559)) (node (lf 113812943986823) (lf 9371864833728054919240) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777825) (lf 16375881844) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 909818389160312854) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 8781541981979301953572) (lf 110511187370119)) (node (lf 15906218149) (lf 7600815249972386922526) (lf 15906218149) (lf 15906218149)) (node (lf 5436448841) (lf 945844441561317384) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011731607728) (lf 9127018504) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 113811198697607) (lf 7600815242275805528080) (lf 115462277578826) (lf 113811198697607)) (node (lf 134702859460773) (lf 9150368779262130241576) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 141297177133076) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702428837122097210) (lf 9396092940) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 2080563207) (lf 7600833261072361553944) (lf 2080563207) (lf 2080563207)) (node (lf 516143) (lf 9150485876150976970798) (lf 516143) (lf 516143)) (node (lf 14832853149) (lf 91270270042150) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 81367216111636) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 9371657643955939688476) (lf 1318945) (lf 1318945)) (node (lf 972891882211819656) (lf 9372081006510169096264) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911015) (lf 141300801011786) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 111057654333462) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 945847186716147738) (lf 1597579)) (node (lf 127005338443943) (lf 7527109337371195686940) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 9298140911126400680014) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 1157555961956515948) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 3506559) (lf 91266444836902) (lf 13624254603)) (node (lf 16040452263) (lf 7896017198347805163550) (lf 16040452263) (lf 16040452263)) (node (lf 1522266157712302098) (lf 1157536164304470028) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 139104933028053) (lf 137448081276936) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 8043699229632225706000) (lf 135255768875116) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 9371864816135868874792) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 17247830038) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 6125057700878335901710) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738724379) (lf 7527172385566955733016) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056817) (lf 9371864822732938641460) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 1157562554328760358) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 9932963860) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 16778215450) (lf 4764852231)) (node (lf 92919941079177) (lf 9371846795140289593372) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 1648386740367253582) (lf 7748263089678137262088) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 95117487743115) (lf 1144026468625399884) (lf 1062940778773151782) (lf 95117487743115)) (node (lf 7583703057) (lf 8043681222930297585694) (lf 7583703057) (lf 7583703057)) (node (lf 12544200349672429731860) (lf 747686058359308302) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775538391) (lf 9002677717688710758412) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 29139004497941) (lf 8043483061248158040088) (lf 9076870052035007725642) (lf 29139004497941)) (node (lf 16845889723) (lf 8855220876281263800364) (lf 16845889723) (lf 16845889723)) (node (lf 104575551798932480008470554) (lf 1318938) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138711704186634616894) (lf 1107963581577969678) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 51131384569883) (lf 9298086838244058185752) (lf 51131384569883) (lf 51131384569883)) (node (lf 2105505) (lf 9371909862027747311674) (lf 2105505) (lf 2105505)) (node (lf 106390194915959185433296928) (lf 17248600134) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195163) (lf 6979534870) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40134925950981) (lf 3260783) (lf 1062939679261081636) (lf 40134925950981)) (node (lf 11678351498) (lf 9298140883638609985564) (lf 11678351498) (lf 11678351498)) (node (lf 131405532717199) (lf 141303619682337) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712428351662) (lf 666607514997129224) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 43432789811215) (lf 7822122127965194256400) (lf 115455700910130) (lf 43432789811215)) (node (lf 29140480991253) (lf 8855419026968287068190) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470535) (lf 1157560353694859278) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445145505848) (lf 7748371178268217606156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136348821) (lf 6420223625954293252120) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091067) (lf 9372080991117006307372) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 141298250432548) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 1098956382189453326) (lf 1056881) (lf 1056881))) (node (node (lf 34636696870927) (lf 6420178592157042720796) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393151111) (lf 9371873840927309676616) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 16778535034) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 6979731478) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 8781559996377811468324) (lf 110512261177481)) (node (lf 97318390243469) (lf 9150341752166807830558) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 1157503178955145228) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 7748371176069194350600) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842271574581174410) (lf 7379481334988652527632) (lf 134153975529546) (lf 7600842271574581174410)) (node (lf 1098981675520925860) (lf 7896017203845363302440) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108004270019068102) (lf 1125988427461771284) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 139105067032763) (lf 135249326424076) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 13745439023113) (lf 7379481339386699038744) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 8855364992568851546158) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 891803996489564198) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 7895963154052764991516) (lf 270353) (lf 270353)) (node (lf 118761216090248) (lf 9371900864724097204300) (lf 118761216090248) (lf 118761216090248)) (node (lf 1108016365720617126) (lf 1157559258209747018) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408193) (lf 134148204068886) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1409359877) (lf 3391821) (lf 111055640870938) (lf 1409359877)) (node (lf 126455515512999) (lf 8043618171436002656284) (lf 126455515512999) (lf 126455515512999)) (node (lf 12249124504285802504204) (lf 9372026966613175435342) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057627309) (lf 1157562559026380908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1155085) (lf 878288799225069596) (lf 11140923430) (lf 1155085)) (node (lf 105015105872015) (lf 7600896314765679738910) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410819158163) (lf 141296640262156) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 6051171644292049518604) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1812111379) (lf 8855364976076177129488) (lf 137454926381166) (lf 1812111379)) (node (lf 12416622761) (lf 9298086847040151207976) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 141303216979990) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 738668411193950222) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738707979) (lf 8043681219631762702360) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564849) (lf 8855337977568157040698) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 141300532297778) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 135249863294996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 1099008059235991578) (lf 9597689991)) (node (lf 101716168319113) (lf 7896134290838605381660) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197523471) (lf 9372062999808240975958) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 6124958618387998687240) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293082253) (lf 5756068777307456864272) (lf 13556596786) (lf 95118293082253)) (node (lf 16174686383) (lf 7600977379558972555294) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771155) (lf 17248141326) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310421719) (lf 738667307118805004) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 83417800140907063963435012) (lf 6641539518842936737816) (lf 9076861049233799479378) (lf 83417800140907063963435012)) (node (lf 4094124077) (lf 7600977387255553949740) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 111061479538714) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889951) (lf 115458251046926) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 85837127663781805736280076) (lf 9298113859841822457880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 9371927876426256826426) (lf 1728707) (lf 1728707)) (node (lf 2105567) (lf 17248698450) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 909817289648668694) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 115459727441956) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 9372062967922403770396) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8191291231262545068174) (lf 1157503178686709768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 9002677715489687502856) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 43433863667727) (lf 6346391609265000529936) (lf 134148204068914) (lf 43433863667727)) (node (lf 64324987297813) (lf 9372026940224896368670) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 141297176494100) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 91268860657676) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954862087519248530) (lf 7822176175558769311768) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 9297996778346138517550) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 909817295487451172) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 81367216078868) (lf 2105585) (lf 2105585))) (node (node (lf 52228882882575) (lf 7526983236581629083676) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486430125394151096454) (lf 8855401035659521736776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893033) (lf 141300532576326) (lf 893033) (lf 893033)) (node (lf 3506477) (lf 13556596758) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294115631238) (lf 3309947) (lf 945846088681275428) (lf 900812294115631238)) (node (lf 130303739076749) (lf 8043555122140730982430) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948559) (lf 88520081457164) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 8043564121643404345360) (lf 129756465823826) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 8855274917277769089064) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 91270269943830) (lf 5973401685) (lf 5973401685)) (node (lf 138005018534075) (lf 9076861010750892507148) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 101715094446217) (lf 7895990173451506008088) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 7896161322331974303790) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 945847192018108454) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 738671709728833556) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 6862963500321660567580) (lf 1319057) (lf 1319057)) (node (lf 12175256455500821782538) (lf 9298276018015710412876) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121032777) (lf 115459526295634) (lf 8121032777) (lf 8121032777)) (node (lf 3522881) (lf 1126030756914511894) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p31360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99e133827104da47526b5cd6b1ada0ee28fcc1fd238617341dc51f3a3e647de102824aa3e7120c0b0851907ed3e160fe81832386051c0a485210a462a545598abb062e15843438f8383820b943e188a990de1fb2452d05703560744029804f00a2040407e80d1003e0074010804d012a031c064826d11520e748f088a5113a24e400d831f02b23de47c28f77060a08647c191eb8cf21772452c1f7064a47c453488a514d6093400d85210906299406c8a6f23d30f3c1f748a9835603f404a80c704da09c413381f701a2476c8ea83a123d606ac04a80c704da099c8e191f30a4222a4535801b048208642ee51d5849647528f1c1fd23d2060a8edc0d103f207948ed819723c547ce0d58183238616ec2e185cb0a3a14840f3815f14d62acc2b091f7019e031c53d8097069647ca8fbc20523ea19d483551f5840a0d6417b51f38856070430587c704c61dfc3ef51f186820c34190832514ce47be16683670b5e0b828f6c5f50bb947ae1258938a3d307f48e185cd0a3a14840af8a6b23cf0d6416083b8a3cb07043e187c70ef61dfc41b888b097a1c6c28489530d3225428f1c3a101a2079c1c085bb0b32168c8e1898101b226c28f0c1f903c9477e28c91dd89060fda8edc3a101a2079c1be83810b76168c8e18975932203644ba51d994d20c944a04ce199c2338c1dc51d78aee1cb24b4c969238a2c4a8ead1d503ca0ee449c85cd238547560fc81fd1271474e17391d1846a08328e5c1592396057a8e7ca85238a24f28e6c5f50449472e28e91c2a39317bc2ee51c784660ee28e2c1fd0a4206228e1c1fd031147060fc837d03c91e4e3c988791029012e2ec85f30be2012c00d4817902e20aa422c84510fd415e82b801d06023b928dfd161102946f62f685dca3770d3c8d651b990d21e5226cc3bd0825135626c84d50b6d46de2f585dca36b1cf42f586cca36704c400d43db87760f6a8d8c8630f891cee3a8858d0e7546be3a8873aa35b1d4c2b3839903821fdc44287c0a3571d5c32f91a58732218443187faa0af0c040d5802101fa415c04a91a48edf001400181a90f761dbc40c840490bf221442f51a9905621ee434887aa0af415c8d3c095018d415e136827520ad469606385df04da41528d1c09504da031a41ec891107946864488824a33f0bcc10745af8fd61fb43bc877b0fee1f0c1cc85af038146762999156960317441db83b50186045257fc75f0eba2c0457c860315fd1d8e33d876290132114404519b807e03ca8ccc11f004638a4006917b0f71461e00d803f049138a608f8e288fab1d7c3ae91868ee700343b8c7730ee11dde3bb87d4a32f1f541e491958eee202a342c685231e19e42f58762a32704940e881a901ce1edc8c8c8790f2536fe26d8dbea31f366c1818dd4a313126443bc8770791461e3038609186d455e26d83c922b621de40188791051205e43488168d0b1d6c3ac8685230e1c02417c75f0eb64622342c6851b351e8e43b87a28d0b1a14292875b0eb2339c8ab85d70e060cac8ac882f1b7d38a60d681a6905f175c3ae875b105e126424b84d309621a7c3ae875906061b1c714482f8bae1d743ad882f0ee61f9c16782d10d423742646c2cf191a125a8c6c845105d462e42c882ca31309bc3125157a2ae461e33a8dd122b317842f285e91c161d7c3ad862504de356a8abc6850b8e16fc2a58d61877a1772673c12f22b1323641788450fcd1d8e3ae87590d891a163ad867d0a8e1d7c34287631b5218941378d5717fe17a46d647639a6a1494108860b0ec635845ff85e51b59127e24f801a8ec73684048875d0eb6323420b840310261d8c3d185e51b5a1a7c350918109620b446738ca9823e1a2e0d6802302851a1633e85470eb61d64381868b0a4a1a1418085e51a451f462e685c709a11a2e10885251b9a1a14305868b1ac20efc3ae875b0d3e1a848ab849b093e1f442e885bf076e0ed41d1820b049a094400d8ca9008e00fc0f4845d023203da654c5d10b7e118c654875d0eb21b1a3e8c2d10eba1d642e885bf044e08143e882570132118c3638ca98606182c2e385d1086237ec66b8ca9087a0a1c20b8b708fa30cac1428253003600a410987d10ece1f841674df78602349a6b0c3bf0ba2171c21591868d172ffc2f285e71ad11a163af875b0d0a37cc312826f1ac22ffc2f48df68d0b0cac3af875b0d161a1420a86231b91461e2e383b7076a0eac1d1809504da032c1078257019a0a9407481c90296006a5ffc75d0eb60ec41d586a123020bd2345c75f0eb602440458d49190609d431246858ebe1d743ad8403102e1dac3f191870c46352409586851c321a8416882ce8d0b1d743ad82cf0d0a1a2c5ff51878ebe1d6c2e885c7230a17442e3842a8f1721dc3c551858c4a460e13a842ca3031d743ad84c70d3d1f9642c87e4a2ff100c8bec00d102e45ee4348768a2f301ac08b51778d662e328b7c6b118412ce6049916e966f1d7c3ad8b39166d45d61df85dca2e7211440d5171812210128b7c047003545b621c916b880a0f248b288149c4317947104b398ebe1d6c30a861917152cde59c8611166d45a60499167807e006a8b2c8791005458e6a68df50a6238125adc75d0eb62d6c5bc868316f5458643c87d0a2bf10e41e4515d8ebe1d6414b8650a2b704b424c51598256350a8abc121025e04ac66f84c71a85) (ReplayFast.packedGroup 6 0x7c081805100a6097c26a893f1d7624bc0fd8943127203f41dc82c105920aec49d894f239e0d143ab80d9128e15f476d81cb0aaa15d42bc857b129225144a9868d0c32098c38f87dd10c6222276dc1fb038a3b6a2bec757068a15f42d0859b12aa252c1bb8631061e1acc1cc91af20af1fd47c2c891111d3b6e23e893f0baa13f4289851f0a32252c4a8815d12920c5c00a81310d0e099c0658557129a3b3e203854a9d77007c010874f0eb21d6c3ae895512a625441a48683062e0b943f587790fee0dcc1cc4eb590f21ea26b6c74f0eb21d6c3ae895512a625441bb8abd86920c5c270c68309c113560268021003a007c0fb810302020144027805303a2081c12f80d103f207940f383810b7616f42d184d5157725dc06c8998955f1abc35989c4952b4214298907c89ab01341fb42e1867a0c3c166839909aa0b8253dc8850fd5261e4c380d9137129a6124804907e915964b980d91315097e06881fd0306470c27e85bb0b86173428e85210a46145c0f38a6b156a2acc55d89dd0eaa054454a8687062e097c133855d0abe2abc55e83630772072c1b280c514f60d14270c2e5073213563f588850fed099e3aa84bd106a1de4424886b0b6e138436a425f858229ec1a282e50fda1dec3ed825e840f07440278051020207dc068801f003a008410386e504ce0c341ce83a523c2135449c831f127e475419c91d889ab0e941ce832523e20ce45344267840e415c0e88053009e0144080810303ee03f400f801d004201348ed8267127213542b28eb0914b147c37045659286007c00e8021009a15941cf824b114a0e8c1cf839b0356081449d8ebb02b614647728edf066625041f9837b18f701248e648a58dca06ac0ac816102621464776853307ee25342de85c50a99159600f801d004231ec2b2835105da25041998ed08acb22942b24c7b8356007c00e8021000a000c0ac8161026212c463d8c851da23b5c1998533092e356e0d4882b0f7321a43dc4c8584d6083a63dd1b10acb471c49d44d5809a013c8ed81d100a6008400e801f01fa07dc0818051040e099c26a804d01fa013c0288939073e159412544d5809a013c8ed8051127206ac07e802109aa15940d58c7b06b2469a63dc1ab0b5e0b048d345af9ab635641dc45658356468a26ac04f00a224e407e801f0042468c7bd8159002a031c1608d5b1ab2413c1dc833306a62502133c1ab03fa060c8e18d6d0a3a14842d7815f14d60e7c26a824b040a469a103d05703a2013c028810103ee034400f801d0042099c2b2839d23c23ad410389391dbe08d4769420780220c8419291f114d232141038ecf1da231ec1114eb583563ad449c831f02b23aac11a8eac9d6b0c8419291f114d232141038ed2990b0834767824d1da2087c63dc3050be63b6a2b2c26720ae0744029804f00a2040408181f7003e0074010804d23b615941cd839f074631ec642893912863ad449d91e31d623aee1a58131029e25242b081c10f8a1df43ee882104c6092c30582f31d76251420d86191dda14c44a9894d0ada1cb275dc60b0906475c338894f0c26254a75ac0151d6a081476e8f851d9d3ad60e88c851286005475a8ebb1d5a3e1619b829304b53ad600c81ab0262058428c8ef91dbe0fcc1fb85f50b8a321e2ee8675099931ee0268021003a007c0fb810302020144027805320ae099c8ed856507460e7c1cd81ab03a2135449c89431f0a24ec643834b23ba31ec17c867f1d6a25242b091e49d6b24ec8ef869d128a254c30c86291d6947760d58c8702b63b4c28c889d05e6092437189511dea0fcc1fb8eef009217d42e2847d0d9e13341f184ef1ded3e16027804d23b607440288021003a007c0fb810300a6099c08090570aca135449c8f85009a013c8ed81d10042007400f81f70206014402982670202415c2b284d50356056449f8ebb1d5e0cdc166894089ab0e840d58183238613f428e85210a46145c0af8a6b156a2acc55d85610eaa3e1453d834b09a93e161028ed28acb07442b28c851272477449d834b238e0e9c7c291e3841e092a8e3c34b04be1f743be87c50382159c4a9875b1da6323c8e38edea3bb32144a188a5127e0d1c64891b106c2254c3a9856703821f1c3bf888b0e3619fc34686831292254428c86e2a36332441608c8f077132160fe8d6c8acb06ac2d78939190a24ec1a58c870aca31f47558c791d5a08cc1dc8f8586ba254c2b3825f038246c43ee45658696250c0d5815b0a32097c3ee877d0f8a07042b291dd1289321e0ac820f1d55321616088a502b231f47558c7904d60ee2452c2c106b208146438c85077116be0d591c323c613f428e85210a46145c53d8ab515662aec1a585610eaa13560e087c10f861de43bd8849106e135425b426783560744029804f00a204040fb80fd01a2007c00e8021009a229400a80c70192099c186839d074a0ec48f08f8512720c7c49f834723aa47641268275127a0dbc8dd85af12a60b9433f91d6a3ab0d1c8f74f85875e0c341908325065247c45348a6b14ee299c1268521068e29940c2836f029216bc538868705c9099e07e81ab002a032406381f701a2476c13383a11ada24e44a183a307363e1409984911ef6081449f834704fe477c4a4856103821f0c3bd8837097619fc34691d712a53e161cf81ab23e535b60c191c31f0a051c29083471529)) (q (ReplayFast.packedGroup 6 0x19f42a74565a00603f48d18ec8896f12dc06c80d7150912de55880d516c9079e06884b703cd085682b839883cf07e406888210f520e141c0837d0746085405d8053009e04040fb801f0042013455d898712ea1d441c8856503ce16ec2de859f0ece2abc411c6c72069079e0fc80d103cd012e363804b0d8a176c33d801b07a613ca410c5a303cd135626a89a68fbf07e40f347b787760f3c00d47a981a24782363c6c70bae1b2a3b3c6e307ea1b8434786f78be21b322c4c7510eaa273a2bec78110a513563a884bb93120e444c7421581a2013410a84b7873a4782249c77b10d90e1e2db87c1110a212210ac1f9238616ec0f342078aae124a05dc053009e0144080810303ee034400f8021000a000c00081d1040e02ec1ce83a5075e478410a892f12720c7c193893f12a21d541c881a10f6e1d9c3d48173070e07242aa856f0aea25344a484938afe124a1c3c1f702060404028804f00a6074410380bb01a20e748f0821512720c9c4a88001000a000c010801f063e24fc3aa839103421edc3b387a902e6140c26991d91286227449783b1074a0c341c381c50cfe1a1c341894912a615d428c814d0e521bd437b84af09990e461b382e0870f07dc081810100a2013c02981d1040e02ec068839d23c2085449c832712a20c7c49f8943125e0ebc1d2830d003e0134002800300020d141a4833d1276254c8ec81a1083615ec3db894503961d9c05c87a902e6140c18389490d0e15741334307913a14640a6801b049a208c49e4215875e0e94186801f00420134002800300020c84192832913a629ac5338a770a4206140a98a710d0e14240e28345067a298c0d0841b0f6e29b43b3855d0f52099c0b941c58eaa0b943f587790fee21ac1cc83070da902ee10381d100a6013c0288101020607dc00f801d0042013412f84d5125e24e44a181fb0afa0e6c1cf83a3070e02ec0e485750af215ec4a4894512a63dec102893b069a085205dc3870afa0e8c1cf839b03a2013c0268021003a007c0fb810302020144029820704be135449781fb128624e40ab894923ee24ec05d8945042a0d340e289530af6072a10ac55d23aa253c24486710c161f7a0e2c0fd01760134010801d009e014c00f81f70206040402881d1040e097c26a892f127215f41cf838723ee032c04b81c502ae25244a2855d12760014001800107220cfc1a689410342254c1bf837b0f6e25548e7876701b21ea44a381730b12124c4a685950dee153a05dc1d1009e0134010801d003e07dc081810100a2014c103825f09aa24bc49c857d07360e1c0a581fb128622742bc81cb0176006c10a8947079e013424183f0842b0e7c06c91cf042a092220dc1fb0af203140e543878afa0e6c0e8804f009a008400e801f03ee040c080805100a6081c12f84d5125e07ec49f8387039215542b785750af215ec4a6841b12910e1e0268021003a007c0fb810302020144027805303a2081c12f84d50afa24fc1cf893923c615f41cd81d1009e0134010801d003e07dc081810100a2014c103825f09aa24bc0fd91c712920e1c0e585550ade15e42bd894d083725144a991e50ea61a348f486eb0e36221c444877b0efa20dc41084bb0a62106a1c3c1d1009e13540268021003a007c0fb810302020144029820704be471c4a489430afa47748e780d9128e24bc0fd81c5018a25142ae91e523d20cac8f78386892713fc24985b7096e47ce42491f1910a20d28f7c47d07460d942d085d505c2147c3aa8950a3d30d940028003000225040d0837f0f6e25543b3830f0ea21ea41cc81730ffa13fc2c4884f8efe213c2db51dd86f647744a051e58aba15f41b284d5009a008400e801f03ee040c0808051009e014c0e8820704be0014001800107220cf44a081a106fe0dec3db8955239e1d9c06c87a902e613fc2c486b30b6e211c42487830ef2223c40f8737083614d43b751c78afa0e8c1cd81d1009e0134010801d003e07dc081810100a2014c103825f09aa24bc0fd8943113a15d428c814d039602e400d91c7065647748e780d9128e11f42ea85a1070d47761b2838312aa476e3a882e0a38f0134010801d003e07dc081810100a2013c02981d1040e097c26a89430a3215f44a0837b239e208e06c894708fa47a22bec1d1009e0134010801d003e07dc081810100a2014c103825f09aa24bc0fd89390afa0d6c8e381c90af215ec2d7894512a624ec1a68822a38f0744027804d0042007400f81f7020604040288053040e097c26a892f0afa0d6c0fd8943127222740a58157129216bc49d87db07720b2415d894f239e03644a391c723aa25142bc91cd039547562ae86150fbd473623e80bb00360f3c1f851c7809e014449c892f06b607ec1dc82bb004216bc49d834d12a615ec0e58ebb812a095a3edc75b0eba1d7c4a98951129e157c1a686810a12184c25e8263106e21bc3ed45af86b60b0410285ae8afb0134010801d003e07dc081810100a2013c02981d1040e097c26a8939125e24fc75d857d238e07ec0e483b90af215ec160894512a624ec1a488228afb0744027804d0042007400f81f7020604040288053040e097c26a8939125e15f48e3c3a723630d7c8f151a789fa144c28f8519129625444a483170d0e157c13348238ac618643efc263083e1f7c42888228afb07dc080804f03a2081c0268021003a) (ReplayFast.packedGroup 6 0x2af44b344a992b6135425485898b12144c170458992be11f419d88af12c6081c4b044a992b6146425444d588fa1d443ab896b12ca193415f866e8953256c23e81fb0aea107e2ea859b05c305c44b0418383f607dc0c191c3238a05440a9814509fa16ec2e185230a2e29ac4568af316122c4458580d70d0e1d5418b8207160e099c586855d238e2c1212fc56503f6079c05d8053009e0144080810303ee034400f801d0042013412f82e1128603540ee81df01ae25dc4cc82bb083e0d6c26a83b909520e0c4d38171133a14544d186af0b9616ec80e9035060213ac80a82a108c913563a7875b0eba26944d18cdf02ae1cec4cd44a986b60aec0fd83b907060dec4d3898f0952268c357876b13361424347899f067611fc23d89a1132e13544b682052005135619f91d48953400c7b882f30dc5107e15d81fb1312135420f83b90e9e1d6c3ae89a5157a268a20fc35506c626943a984ba85c30134010801d003e040c0808051009e014c0f3856504be07ec05d82e106b612a420f85cd0a26147c2c482bb07720e0c363817113922abc81a458981aa05c44bf441f81ae077c0ee81f70e8e107c3a7875b0eba162437b88af136a26dc4d6873b8a12208a37bc75d0eb21b1c0b889c9155e35422d7c171137516260ab8cde883f0aec1ad81fb07720e0c1bd85af0b121bdc45789b9132226d435783130ed626b4284868f136215bc2c985d5090612244d489b30aba16dc423884910961e0c3bc877b111e207c43691af0e76107a37bc35b03f60aec1dc838306f616bc37b847d06761dac0b889c51392264c4dd89c10a122abc34745af8dc61a6c2d786e10cfe1a6445786ab136e26e44c889ad0ea622723a3c1df01aa07dc41088af12fe1dac4be84ff0e8e1d3c3ad875d130a260c411c6810abe1f6e2db91f309791d1e23e833b1302081c3a98755130a260c34c86e289530d6c0fd81f709520aec3a385cd0a26147c1dc894b12a20e0c35888228e8f1d1c5b589468e8f0aec3a3874f0eb21d6c3ae875f12aa254c4a8894f0b1a0dcc18986af0c5e46bc44787830fea0e641a691f712751d1e15d835b03f60ee41b2838306f625544a0858d0fb625144a886af0ed6252428487470d1e25342b7897a8d1f1d442ab86ed0b6e1a3c39b49458ea21b8c34d86e10cfe1a644a486ab12a622761a186e90abe2d8a3edc35b03f60aec1dc838312aa252c35985af10451d1e2c68751090612244a2894f0aba18bc2db91af0d1f3e1442345af85761b8c34786e10492085c36644a983ee03f406888210b5e16ec2e185cd0a26147c28c894b12a225243aa8207129a12a43d58951129622743588747104512a63d5889d06b607ec8f381fb039612a404b91cd01951eae1ad81fb029607223a3c47d06b607ec0e584a9012e101c3db80cb08ca08143a3900e8b5f11f4457894b0f5625443aa876b1292081c4a6833b07461f6c2d7893a8ed70d6c0fd876a8f5711f43ae86e30d360cec34c8949129a254c3a982068ed715d4270c15703910cee0fd897885c30134010801d003e040c0808051009e014c0f3856504be02ec0fb82e103ba035c3b584e109fa1734289851f0a321eac15d81fb02e227144dd830f0eaa1a1c1c881c513260cec64846f782e226ba270c2bb12e6138437b88af130d2e561df84f2930f07ec0b889c50eaa0e444c9835506f60ee43ac86c713921abc6a849798ade261a270c2bb03f60c3c4bc8b95136a1d541c8899106aa0ee43ad84e1136d25e61c1837b1372476c4c84973931622bc3d5c17113191bde23e82bb0eba1b8c5ca88af0dc20fd433983830ded1dae06a81f7104225cc23e8b6b09fa170c289851f0a3225fc4c1897d0eaa0c5c343820704ce26042ae8979080e10b4062820f200513861a484e08e77196c36b42e1809a008400e801f02060404028804f00a6079c2b2825f017607dc49f82e1050a0aec8ee873b172a254239dc56503f6079c027810103ee007c0108005000600043aa831707221cec4a080e706aa1e541dc876b0eb61eac4a9817306921a0c28181c48e770c5c3aa81fb072225041aa83b90eb21d6c3af895512a6253c1b986af069218bc10a873a972b07ec3ae91b107710b8649f81fb03ee03f441091cf05c22dac2e191a712a60d8c0e44b6b88fa0fda5b1c7370e36223c448888096b30d542aac1fb03910b8649f8d6d03f60b844a883170aaa13f42dd85c30a2614648d3894b1292254c34383630396099c76d8ab18aba106c4a245558aaa22be23e8ab08aab24fc0fd8d6d05c225443aa831708fa252c28188af12921a1c13382070aaa261c4a648af92a2252c358847d03f615d42ea85a110450b8623e851f07ed097e0fd81f70306470c8e2815102a6051427e85bb0b86148c28b825f01aa077445782bb16d62d645b182e10eaa05c45f04b6b86aa0dec8fc4b6382e22e725acc171172922be0fb84b716ce2da44578b5916de1a1c18b875504ce081c2ae8b6b16c6471e20384a98952152a12fc1ab04bd415e23e83b1075a1d443ab896b12ca1934337493d81b2035c49e4c9186f60ee255dc6750bb92ac61e583ee950b09340634a6d90060f1a4c3c5950ba9208641087a892f7164c2ea4975991e32441dc46718ebe19c2410c0d901ae473a26ac38306f613523d4c94701aa25ea3b3c7f70731159605d801d00421592254c4a90956))) (q (q (ReplayFast.packedGroup 6 0x27c10087590eb6300c3af8bfd09c2013403b891903ee0adc23c810d0f321de43ec87f7172e08145a18613069a098a3fbc75909c201e44d5807712321d74600875b18061a0c4aa44e1839a1d643ae8c010eb6300c2e383b707561fdc3418681172e2fdc10284e10ba20edc1da80cf019a024c08b47f7839a027c100875d0eb230043ad8c030ba217341db83b507621fdc48c81170126255c51e80cd0ace0d3c1028b97062e257c09a813712b9257e0f98f8292af0edc0e681850eb21d6c601875f17fa171c1d580bf1686184c70c8957041d1fde0e681850eb21d6c601875f17fa171c1db83ab01fa1fdc1028b43019e184c70c895785e607223fbc75f0eb22ff423c82b703ee073404f82010eba30043ad8c030e9e17341db83b1172e0d2418b89551356062c09a82e50fd61fb43bc877b0f321fdc3e181090732255c1f18a3c92af03443ae875b0eb20edc0a980530d522b0c0eb8d4e92ab1d642e383b70756255c09a813712a9255e3ae87591802143c18b875b18060d243af8bfd08f20adc0fb81cd013e08043a785bf076e0e8c17287eb0ef21e643d687f7021205e41cc80d103ba07b456141cd840206143ae875918021d6c601875f17fa17442e685c7076e0ed41d883ab12ae180c3028bcf162e257c48c896303ee25941028b97069225a40e68a3d12da0fd4124818b0bea26ac8ae813719e6196c678496d862e013403c89ab0a1e04dc0be82e514f61eb24b4c75d0eb2300418b875b18060d243af8bfd0c0a2c5c3018bcf026a0b943f587790f5a1cec02680791356143c0be49678ba217341da83b100e229a24b2c9630eb21d74600875f17fa255c3018bcf0c0a2c5c4af8919030a1d6c60185c7076e0eac5a18613194238640548a3d233e07324b1c7590eba30043af8bfd12ae180c5e78605162e257c48c81850eb6300c2e383b707561a0c3408b9717ee08145a188ad147a055c0e6495f8ba20edc1da8077023125760c589aa92b30c0c6c44957830a1d643af8bfd0c1b1d6c601860d1c1525560e48a3c92a30ec41d582f6929f1d743ac8c010eb6300c1d883ab0cfe1a0c3408b9717ee0bfc09a815702aa28f44d581f30ace0d3c0e0850f063a05f44a2c7c1110a1eb249ec77d10c124ee0228116816f143c2c4407f8ba20edc1da801b115e081403f80b701320452457c3b50756025414148ad8356097430980a9019e328244ec75f0eba1d6c3ac8c4f18962d5430880c31801223e034801a9047011400d4821876a0ec48c347db826a13423dac5d10b8e10d23d4c6031b851dae0d68d468e8f18446e4473b8ba217341fb46f78a6a37aa347c2b708f219822d7c3490e3d16261a785670db21c7c4358565910a220a26ac7810f6912ee3ae875b076a0ec42ee86a10bea081412144a98eba1d6c17986a0883f1bac6a943e38ace07021c8c5cd076e0ec40c343878132006a1a2c5c7076e0eac0e5433b87560e8c3428338861b023c20043078932099e006882d10b21db212fc5eb0c9d081e2f680ba83cf46541e341858ebe1d6c31141838ade072a081c10306860cfc502410393fe0d3451241018eaa140c2bf85b681770eec1f140b9870e0702029c3a30b7e07aa028c053009e0144080810303ee007c010804d0176079c2b281830762061405c893912b6035406b895712ba415c2c4847d076207ec2ba8519083d071604a801a817306141d2830d03ee03f418f832701720c1c06b8207133226244d181710eaa267425d82671336142434381c5068a0d244b689a5083615ec12f42678b360ec40fd85750a22097c23d85d484bf0e940fd825f0395081e193831f061a099c0b8833b040e16bc4c689c50a121a1c0e2834512e20cf4126899286770c9c18f830d131626d44d687550a121a1c1c881c513220d14126896e84cf0c9c18f851902e20cec457898d138a1d541c8826713250cee193831f131626d43aa839104ce2642183c327063e0c340fb8943127e25443aa839123b20c1c4a485090d0e07141a2824d12750c1e07e82678aea0e940fd81cb23be097e129824d019502e60c2893d0f5202e406a817112ee25fc103c513115d02e60c2893d0f520c9c18f83b1074a0c340fb8943127e25443aa839123b202e44a485090d0e07141a2893b040e144c4a58ab104cd081e23e88af0676252c103894c817324f43d4847d064e0ec40fd85750a32175445785a11296255436386b316b215d418f83a503f6072c807820f01720c1a0c2c3b1061a07ec0fb8321064a0ca412f84a903be035c26a8af3162205c43aa8b0b0722145c57c818502a62c242848687038a0d141268ae289ab0ca41928321076207ec290818502a6135423e833b02e222bc57b8b2916422c943aa85090d0e155c3ed44d5861a2c7457a8b190eaa14243438391038a2bec1a2824d15c912a6194832506420c340fd8a6b14ce29dc2908755030a0e440a991d914e2142434381c5068a0934531425f84be29ac06a8ae684bf097c0fd81f70a4206140a984a901aa05c44578aea895311f419d8a7714e229d44578755040e29ca12fc25f01aa035c574425f94ca036453741838aca079c029804f00a2040408181f7003e0084026825f030624e44ad80d503ba077c06b895712ba12a426a874f0eb61d744b489670d1e1cec4af468f82ae33aa26ac4d50ed61622254c95909521d3c3ad875d12d2) (ReplayFast.packedGroup 6 0x22dc3fb496992ae131c05c85cd0b7e256427a87f7116e06143d0496388c602ea4acc75d0eb217c436249578ba217341f68956916f1d7c3ae8759116d255e05c8069016e06144ab875d0eb61a84270c6731b3613846ea47a98b8e16fc2a684110f5236824abc14f00fe05346e448ad8b7e17342788759115a2f941f7cde11c06136c70d40b7816e17342e883ef017231b46db8dc307ce22b40c28dc8915b1d7c3ad875917de18445f544e1860a34220a6c75f0eb61d640a684e118991ea62e385bf0a9a10446fd83051a211e866d489591c3502de03480b9076a0ec41d583a3030a47e405b4747915e006a0a9c609166102de2e885cd07ee0eec3ae875b0b7e0ed41d880b70496092417985f50d521a841f084c70ce613d205bc5d10b9a0fdc3ae875b0eb2217c6e48611189e2fbc4e88b350c061e82034c0b90ba217341da83b100d202dc4aa83f702a606143d4804904921d1c42f47a980d206140a980b712aa02e41da83b1115a1ea4179824a915b004c05b806902a6258c4aa80b90eba1d6c2e685bf076e0ed41d883a3030a1aa426387a90492086402285dd09e607b433989571ba91ea62e885cd07ee1d6442f88ad0c221ea470589658c0a2c520a9c75d0eb6054c0a886a892c717442e683f70ebe1d743ac89cd139e1ea44d3495d80ba31c24abc75f0eb2257456a8c3b02ca255a4aec75f0eba1d64358816b1896255e3088d1a92ab1d6c3ac85d10b9a0edc1da83b11232011c08b91c3125a27444a7c75b0eb21d74627875f189a17442e683f717de180c49dc05b18e124663ad87590eba313c3af8c4d0ba217341f781cd8f522fba05bc043008201a405c875f0eba1d6c3ac85cd0b7e02dc33986770c4613c40e687f7116f055c3088c4b113b1ac461d41578eba1d6c3ac8c4f0d62310205bc75d0eb61a840ab869e80d31d7c3ae875b0eb202dc6268c4f00d2185659a86051b85138630a8b5680d301a40748041076a0ec412140e980220bcc0ac806d041901a605b8011076201a417991ca80d3003c05c80690192061427040698eb61d643ae8c4f0ebe31342e883b7076a01a408b8b3501d203ac3028b8f0caa308c3198e0c89c31d6c3ac875f189a17441db83b507560464141892d16ae02b430a8ca0816f00441da83b107560e8c05b815b02be0bcc8fc800f01720ed41d58067019206140e68283029902de008800f017202dc0c28159113a01b403380c909c105363af8759029913863af8759076a0eac10684e0913b0ed41d883ab074647e23c0c3b507620eac1d1804123f102de263867f01720ed41d882f302aa1e0444e8049049617342e883ef0eb21d3c42f8611115a0c4c3d48b15146e02dc4d348ad8eba17342e883ef0eb22fb44e78b3300be31b244ec5d10b9a0fdc1d883b504821d743ac885f0c2222745f689cf1666181c3d0489d87620ed4120885f0eb21d3c44e8b15146e269c18d80b78c0a02da44ec3b1076a09043ac874f0a1a180c6b28d8518e208a44fe896b063a162242fc75f0eba1d6462589cd16622fac30487a180be31c23c0c3b5076201043c082430746010c2e685bf09e600fc1db81ed001e02e43af875b0ba20ed40418115019a09743d0862303991fde6d88df71b251e863af87590c22227461d8adf16622fac0b886091a2d1e0602186198ba217341f644e1839a0a0c0a6c6110c322d4a0a5c75d0eb605340a586a887c70ce412d40698ba20edc1da83b100d224ec12041cd9b5201046c483011a3502fe3c087a0817302fc0e6875d0eb230043af8bfd01722c5c3028d65030a138445788b70b7e0edc1d1801b10be1fdc6c2822918e200fc1f1485f8eb21d74600875f17fa02e458b86051a8d1fde3ae875918021d7c5fe80b9162e18146a385bf076e0e8c02283e39a2e07a466581d1158502fe3ae875918021d7c5fe80b9162e181462a82b5063606141d583b5039a1384141809f0eb6300c2df83b7074600441f181351a8e345c0f48ac303a646ec51e80bf028a246403d89ab0c1b016463843e38eba1d64600875f17fa02e458b86051b4e07346b283b1075633bc17a87f68173073427083b50eb21d74600875f17fa0ec4125860d179e180c6d3875d0eb230043af8bfd09c207341da83b10496090c020860d179e180c62a84750a1a06141d58283115e22dc00d809f0eb6300c3a785bf076e0e8c1f182f5028e04d40a7814b00fa2fdc51e8d1703d2043c2b0834f01722b0c0ef8cca87c707340c283ab076a1384141809f0762092c026894f0eba1d64600875f17fa090c020860d179e180c7078c551aca143445788b700361d6c601874f172e1aa41a4831705ae1b64677886b029a1de451e87c107c51fde16b8b968c1b06141d583b5039a0a0c4578759013e01343ae8c010ebe2ff42e383b700ee01e448c80c9135607dc15b8479021a143c18e879b0ef61ebc0be8135039113860e681850eb21d74600875b18061d7c5fe85c7076e0ed41d883ab1686184c70586030c0a2f3c58b824b00ee24644568a3d03960ac604a80ca839b1d743ac8c010ebe2ff40e68b170c0a061430641cd839a027c10087590eba30043ad8c030ebe2ff43a784e1179e143423a860305622d0c1028b970d060d2418b86d910d61de43f582e5026a383c3ecc75d0eb617342e386a10d5219dc26742b18562184c1a682630cc2217c3ec44e1839a)) (q (ReplayFast.packedGroup 6 0x1d6c3ac875f189a02e41a783130ef2220c2b3874f0c2e1c7a3b5c0b90eb61d643af8c4d0eba312c61686810a121dac41a856709791dae0a2875f0eb20ed41d883ab074604e44e68075125602ac4ba407f86261de444188350eb61d643af8c4d069e159c0a2875d18961d3c2e885c717d6143403f8c2d0d021c7c3058435017205346e884bd0d5208143b544098862053405c407f8eb21d7c03f876b08122e6409b89cd076e0ec409a85cd030d1dae0a2875f0eb21d7462581530ed6327a204c07f026a0c4c3bc88830eb61d643af8c4d069e159c0a2874f0ba2171c10287d10cfe1c7c305814d113901fe0c5820106261de43f587c10eb61d643af8c4d069e159c0f9814511761d7462585d1076e0ed44bb873b173210244958115007e01fc33f885f046e26a40a78099104126a61d883ab05f1217e040815302aa33ba03fc18b0ba20ed41db81450eb21d7c3ad8c4d0ace07cc18987790f8225dc3ae8c4b069e1fac100873b173210244958115007e220c45d874f0e3e182c42f820500fe054c0a78cee90bf1d6c3ac875f189a0d3c18987791106159c3a7871f0c16062c01f875d18961fac100873b1732051445d85d10b8e053405c84310136082c00d8237029e338c19d825888131d7c3ac80fd015210245a9473b8d060c5c1724409840a020c0aa839083170c4c3bc87c10eb61d643af8c4d0ace07cc0a2875d189617441db83b5023224ac2048c2d031619fc3418b99135225dc0548b53040a1cec5f5885f02aa26aa4d4c75f0eb2102461687db8b9a171c3ed418b8ebe1d6418987790ba2220c3e0875b189a0d3c2b3874f0b9a1c7c30589a907ee062a3d6c0591661062e3ac875f076e0ec42e681350316273409b8b990ba20ed40a2811912562fac42f87ad040a02a45a949a98eb21d7c2e883b5076e051408c892b0eb631342b381f30b8e26a24d5c7590ebe17441da83b7028a046449585cd0762062c630805b139910263ac875f0ba20ed41db8145023224ac44187c10eb631341a7856703e61d74625874f0b8e1a0438f860b081226a64bb80ab113b10d405c44098ebe1d642e683b7076204d409c84088f5b1d643af85d1076a0edc0a2811912561d6c626834f0ace07cc2e683b10382317409a805b0813062c4e643138eb21d7c0f981450eba312c2e885cd076e0ed43d68313139a143c18e817b009a0464495805b07ee2faa189c7590ebe10245cc886b0eba312c2e683b70762061c0aa8c2d0a120c4c1db83b10b9a061c4c28d230eb21d743af8c4b0e9e1b54355889d0cee4602204c7ad0eb61d643af8c4d0eba312c34189a9139a26ac284850d185a2fac4d881450ebe1d6445d85cd076e0ed41d883ab0746061c8fc8d2300d201bc20449b18b9a0edc1d88149030d26ae3ac875f0eba312c3d689a9139a17341db83b1135604d40c349ab8eb21d743af8c4b062e1d6c62686830e9e21ac36a86ab05a226ac3ec8cf493571d6c3ac875f189a1d74625868305a2348c35484c711391026204801a93530c5c0f9850f026e05e24d3c1651399107e0c8841e8faf1ec443187d6934709b410544a983ea12a20a2c7590ebe22bc56f8145139a0594684489d8eb21d743af8c4b0b9a16fc69384f51139267e43787ae8ff31fe41cc48b9876e22e24cbc3391789261e3af875d0eb61d642e685bf130e1a7c0b58c3b093a13cc4ac84f4930f1d7c3ac85cd0b7e19cc33b84f5130d264e0f4816515bd1ede42f80590ba217341fa8011001e1d7c3ac85bf076e0e8c3db8047183e317c0f680d715bd26460fa817d021a263e3d7886f0f35262e0fa886d10e61dec3bf879b0ff21ecc084839903ba05e24c4c5d10b9a0ed41d8824907ea217a4c3c16b187520e63bf8838930b1d6c3ac875f189a1d7462586810d0630b40aa8b988fdf22443f74145876a0ec41d583a323f2027c3af875911761d746258095028a006c036806f115e00fc0a98adf1307345c4c0cccb03a2351a0a2c3b7076217340c381350eb61d643af8c4d0eba312c3a785c70b7e0e8c0988149028e05140f48c2d17321aa452e8adf0abe1a041a48c5712ee353c3e381910efe3114445854d0dca1c6a3ccc24b0f32013408644098ebe1d642e885c7076e0ed41d5842d0816026c2048c45022a072c0298c1f1256297456f80d7032232ca4bfc60b086925f642887b292f736fc6ea48238136208a4aec60712b925e60a7801a92ef0d3c0e04973826212aa2d7c6830b5d25be6368db707ce370a4b2cdad1b1e0c0469141538ebe1d644b2860302a525963af875912ca2faa306c6050c1925ae3af875b0c49258e3d4884692af17441db83b501d6045245cc09300a51df63be879c916f00fc0f648af8b7e0edc1d181e88f5322443e54747803600fc1fa46958a6614bc6a044e187da2f5a254c17d128a070205bc75f0eb61d64570861115bd01a63ad80690eba138434f406981721d7c3ad87590b9a16fc26380690776176445d88bd0c4618446f08e0312d613c470d84db117101a60c2806901721d743ad8dc9029a02dc2548747029e1a8205bc0b900d202dc4ab88b71b9205342fa84c70ba217342df83b5075619cc33a869512da1d1c457828302961ea4064915d09ea0fe4087896292db08dc106496b8eba1d6433986c492d3346c6d483051c3522de26380b90ebe1d6c4b486730c461e842e685bf09ea) (ReplayFast.packedGroup 6 0x1d6c18980b882af1d6c3ac81570812310224fc8510f8d107e33985dc881305ac69340b787560e8c2048339077601ac3428675016e17743af875b0bea17b4312849e816f19d434283bb0bba17d46c2806b0d0a19d43ae875b0d3e1a8420f85c707560edc0e580b707761d641da83b1074617d425d8c8b12f233840d6862a893f36346c284418cb6362220fc3bb083e1a1433a91ed1a65107e1d183ab067210262e383ab076e072c05b875b0eb2127c20f8259115e14e46a9844104de10245308a590dd6289a29cc53914b2289c0cd89ee888334bc2f18d4688130eec05b849f083e102403587590ba2171c1db843109b2061c22780530a7211046a445398a722ab40c88bbe8883353432d8d468813171c1d583b7039601ac3af875b0eb202e403484110c461bfc22086110cc2102237fc06b0eb61d645308a59144e1bac3088e1e8cc3311c0cb8bca893f1d6c3ac86750e05107e2e385bf016e153433b83bb0eba1d6c24f869e830f0eec2288412816f026405b414d8eb61d645ab8a8116a2107c59e40b7816e02742e883b5076e04542e383ab03961d644b58431017201a40a684411942061c46d44419a9232840d68cf0837b469433040b7876e014c2e885c7013a094422080b7085a06f2315ca5f0c0a27f230bc06b0eba1d645e48605160514e60cb818f15b902de2e885c704de10c405c80b70f42140e3398958816f171c1d583b7039601ac3ad87590c22102405b8a61031e2f2a220c09d049e17d411085d10b8e10b403481bd040a1f620dec3b5075606f20dfc5ed0c9d061e05580ad140d05166c28e1101d30c0c6d3406b8ebe1d642e383b70756051403581cb14b901ae0a2875b0eb21d7c626875d189617441db83b507620eac1d1806b030e04648fc892b139a03a405c80ab18ba05dc02c8c7d166201a46538683173206fc189c62b029a32820dfc3b5075608140dec185050503a62e8814501d20c4a0c3c0e9028a17442e38187085a02e20c3c1bd03e61d6c3ac875f189a159c1a7804d088230b42818539037e061c4e6806b028a22ec2e883b7076a02ac4958115007e02644c3801a837b1d6c3ac875f189a159c1a7804d088230b42818187139a1d74625850f063a1f6c0de45398eb21d7c0268441185a061c4e6875b189a159c1a785030eba312c287831d037a04d42e685c70a7219fc26845398f8e1dfc44587c10ef221ac3ac875f009a11046168187139a1d6c6268567069e1d74625850f063a1d3c36c85df0e3d10266a08417190506f60f98538830f140c074875b0eb21d7c626834f0ace07cc0a2875d18961d3c2e885cd0b8e0edc1da83b10756061c4c28155026a2e640de87c30f8e1dec3bf87ed11161cec38f82010c160a0c204450381d21d7c3ac85cd0b8e16fc1db83b1074607a456f818f03222f14622854f0a961bfc28189cd030e26148c08dd0888303a43ad87590ebe31341a785670eba312c3a785cd0b8e16fc1db83b107461a04284861703d22b7c0c88c450a9e152c37284910e36221c3bd8837097204d409c84408c2f1d643ae875f189614243ad8c4d0d020d3c2b381f30b9a0edc1d88617139a061c09a81bd03ce1f0a30bc50903e60c7409c853982fa25140de4441830e2732074c3f900d61d7c3ac85bf076e0e8c0f48adf01d231144d387590ebe0e8c2df83b703d22b7c2c281910eb631341a7856703e617341d883ab030e04d40de87bf0f06210c29c86e50dd6265a074c75b0eb21d7c626834f0ace07cc0a2874f0ba217342e383b7076203a428189cd030e04d44c281bd1a9e1f1c034877f111625fc38f40e9813a11043ac875f117603a400d45038eb21d7c1d185bf00d60edc4c944418eb21d7c1d185bf00d60edc0f48adf031e2f143ad8c4d069e159c3ae8c4b0e9e17341d583390dca151c0998135088230b40a781491732273434183170a1e059c38d8c3b110613d43bc86ab10d61b52220c75b0eb21d7c626834f0ace1d74625874f0d02142438d888703cf1dec41b84bc81d31d643af83a30b7e01ac1db81e915be07440a288bb076a0ec41d580e903ce02e42078957125602ac63b803f008a47e462e82410f5a27320f3c3f90ebe1d6420381e7183d03a603581d1035605142e683b1088231dc0d68cad0a06470c4c280e919a5140e3af8759134e01aa220c3b507620eac1d1803f008e01148fc898883cf00a43ac875f074616fc03583b703d22b7c0c6812503aa07440a285d1076a0ec41d586171102220c3c18779104a21240f3803f008a04648fc8241125627343db8b3083cf1d6c3ac875f189a159c0f981450eba312c3a785d1076e0ed408a8c77196a24ac012846d001a16dc22087750a0614340f34617828a17442e3897f0eb61d643af8c4d069e159c3ae8c4b0e9e0ec41d585af0e3e2e6433f82f68627171c216406b8eb61d643af8c4d0ace0c4c3bc806b0e9e1d7462588830c2e182c2d78b99069e1c7c33f89508c2f185c0a287b48c2f01ac0a2875f0eb20ed41d580b9030a0a0c5a9814d015e32820c5c03f070d01ae41781450ba2171c21a806a80ff027400d406b8ebe1d643ad8c4d0eba312c1d883ab0c2e19fc3418b9900d604d417c406b8eb21d7c3ad8c4d0eba312c30b8683173219fc0c5807f06261de43b580b90f82159c0f98145117617441db83b512ee26a4055814f1256045403583868c2f)))) (q (q (q (ReplayFast.packedGroup 6 0x1b40268391026a01a43ad87590eba313c035874f076a0e8c49681f700ce181459a8079046e27441e78d8f063a143c0be899119a61ecc1a2885110ca01bc32e43cf8eb21d6c0a5875d189e01ac0338605166a01e44e88237125a07dc0a6806d009a0e4409a874f076a0e8c36986d102fa26443d987af10a221bc432879b02160d1432e862d054a2e3c143882f1b110d1604f875b0eb217442e3860b068a10d453080ab180508c618d823080df18b4143806e872301a46e8875b0eb21d7462780690b9a171c2688c2f07620eac1c4c68705f22e6a0f0c3b700a5055e3ad87590eba313c03585d10b9a019c30183ed17dd053602680690eb61d643ae8c4f00d60edc2e885cd0b8e0ed42d885ad08f211c44968c03022a01dc03a80c30182027c59a89d116ae298418d834b095204e40ab410199de0bfc16f8b9a80db01ac3ad8759056a0adc59a80771259019e3ad87590b7e0e8c1db81ed13062b82025c0690eb61d643ae8c4f00d61d3c1db85d10b9a16fc1d1804b17de11d4301850d0202013402181ed15c2383c6658ddf1a2e077c0f089d100ce01b44968b35056e035c18d8c2308ca18b432f886110c621c40a686d683c307c43ad87590eba313c286806b0c0611d4034874f0b9a171c2df831d02ce310427c86ab0dae21b4439886f10a2212c3d985b702fa12d40abc13509a230ba0a6c6ab09c60532080c06b0eb61d643ae8c4f00962fbc30183b70ba217341da83b1022e24b40c4893b13a101be1528b8e809717442e6804b079e0fd402581e10c5a0f3c03587590eb604044968479056e07dc3ae8c4f0e9e0edc2e685bf07460134038806f03da2cd44e88ae10c0a0c6c287865f10c2218c43887b10dae05ec355815680971d6c3ac8c230096040449683b70b9a16fc1d883a3031207b44e88ae101ae317c02c89671669012e025806b08d61d643ad8101125a0adc0fb875d189e1d3c1db85bf0746013403881ed166a2b8430280d70cbe042c43281e590a21e7a080c3b70ba20ed48bc404b8022003c3ad875900d61d742e685bf076a0e8c3168633171e0a943c0804100922744025810083c317442df83cf08c9073615b8479021106ee1db85d1076a046401f811482af059c0a6c4f91881040627c815680d301a41db85c7075607240a6875b0eb21d74627810100d60edc2df83a3008600fc0f68ae10c322fbc3018982829b1d643ad806902020e444e8875b0eb20edc2e885cd076a0fdc4a78bef125a25bc023811682031d643ad875d189e01ac2e885cd02020fdc0e641018eb21d6c0808b9b14c207cc034875d189e22f403585d10b9a01340a6831d0a1e370c301860517de2cd41f68077016e24b404f82b708f204343ce88630f6205ec0dd801b1172059457041bb87620eac00a80c7040a0bd20a7c75b0eb222e4049898115c105363ad87590eba313c03589d1029601e430a414b8eb21d6c3ae8c4f039a01aa080c06905a21f6205ec67717fd01a63ad8759017a01a40a5875d189e01ac2e885cd07da073205ec0690eb61d641db85d1076a467c05e80470086045c0a6892c817b1d64080875d0b9a16fc8c080bd018b13cc36340698eba1d6c034814e817b1d6c3ac84bb115e2b82034c0690eb61d643ae88bd098e02f435085dd02aa2744062875d0eb217342df84f303731b1c0ab40c58be20f640ab40bd898e01a43ad8759076e16fc1d18673017a011c25d81ed15c102f633984c700d21d6c3ac80bd09762b8205ec3b70b7e0e8c45b891880d302f4034875b0eb222f43ae83b70ba2171c2df83a30376131c216809d037219cc06241bb8eba1d6c0a7c1010d3d051e0a3801a820316fc33b86730eb61d641db83a3018b12ec0f48ae0817b01a409a867f0eb61d643ae8c4f117a01ac1db85bf0746027c05e80c3018a24b453082b708f2040400d813103d22b8425d8673029e30bc3518509028e274418e81e4829f04c425d86ab00d611e415b81350eb61d643ae8c4f0e9e053c0a48b9b13a20c5c1a3850f13161b520dcc6a112f21a7a080c06903c21d643ad80c3125a0314530809f026a0fe4035847903ee1d6c3ac875d189e17342df88af15c206e46118407188e156c2c2819103761efc3e488911002210c42985370202124462083d709e506e60358479056e07dc3ad87590372035c2c7818f02122f2c3cb8891104a110c319824d171d07964c8804d129d07863ac875b00d2030c49680c514c202f404f840903c906e60fb80d70b1e04243cb879d1122218c3e587c503c20e240dc44098ba2171c13f842a83cb01ac23c82b703ee04d43ad87590eba313c45e83b70b8e16fc1da83b10746079400d81310a9607a46238ae10ab606440dd8d470f8218144428799166907963ad87590eba313c03583b70ba216fc1da83b1074605342048041007e090c22f8b351846181466581e501ae2b82204c06b0eb61d642e885cd076a0ec412583f5166a25745f7414d8eb61d643ae8c4f00d60edc2e683b507620124021824303122cd430689d0829702dc04a83bb0cfe02dc09a809f0eb61d643a785c70b7e0edc1d583a30036052c09881e912d610245ab8a07069e07cc2b381c10f8e1dfc445871b0dca0ce42a6814c88130e8c2df83b703d201ac3ad87590812184c570850309771d6c3ac875d189e17342df84f518821ac40b88d268813140c4b443138ebe) (ReplayFast.packedGroup 6 0x2ea45d686e717550b76317890101ae2a3a129c5d10b7e17bc2fa845c8463008c05941ed8c6a18cc03541df9a9a14d471340bd8ba216fc04c809d017a077c23140bd8132027404a82310d0a1d642eb875b0e06094416e875f0c4a094c2e383ab076e072c1da85d1022a195405e8c971bea35f46f985f51bde376c32d843f14862d24054891e817b1d642eb875b04621c0c129875f0caa026404e80950d0a094416e85d10b8e189421883b700a60ed408a80bd03da0d146508ca506262cdc21e8631123d0d1604a83b5076e174404c811500a61d642eb875b04621c0c129809d0b8e1d7c128862508621a1416e80bd03da105c6e441ed91f2245406f88e4817b1d642eb875b04621c0c129875f0caa026404e80950d0a094416e85d10b8e189421883b700a602f46508ca503da10f41c48b36817b1d642eb875b04621c0c129875f0caa026404e80950d0a094416e85d10b8e189421885bf0e02152c1db80530756072c07f80bd04160d1421e831b01aa2dc40558a0a868b363411b8c72817b1d7c3ac86550eb618941d883ab017a0bdc1a28e171c3210f45ad838981aa0c6a1a2c4171c4207b621e81ec85bb17442e3875f0eb6189421885bf18ee331465c8ccd0bde17d420b8463199e330c21c81ec84630edc04c8053012a0ed42e88115013a1d7c3ad87590b8e16fc2a782dd0bda117c32a824f04a618942188231071236ec2e383ab076e072c1a283cf07ae14d447a8917015e23621c4c099013a025416e875f0eb217442df85ed08be1954127875b0c4a08c42e3843104a6153c1db80531b76171c1d583b703960d141e783d70a6a0e245a38a41015e2fc21ebcde91c3e10ec20b8bf11472064455f43cf9aa634f46a4843b082e02e45f886ed17450e2621d80d71bc2105c56043459942177c64f42318ba2171c21885bf0a9e1d7c3ad8c77198a32cc66d8ccd0a6a105c11842dd813a171c2df854f076e026402983ab012a072c1da85d1022a1d641d1846305ba35046fe8cc51bea0d1412982a50a7217cc3988dfa868b1d7c3ac8345071235f4143890111f618bc48143898eb217d42f98ddb1bf610fc3988920868b1d7c3ac834501ae0364547862f15210b7604e85c70b7e153c1db809900a602541da85d1022a0e8c16e8389087a10ec6a68e271bc614d42fa82a5072223a406f88fe8723035c06c8a8c87131d641da83a3199e32cc66d84390a6a330c2fa85f1054a335c398806b0c662e1a16ec09d0b7e02642e884630b8e153c1db8053075602540e583b5022a1d6c3ac82dd1a9a32946678e270a6a305c5208c19123a2b1c37480a901aa2ea45a3824d16e90b7604e85c70b7e153c1db809900a60eac04a81cb076a174408a82dd19b6354c1c4824f04a20c6c1a28905031e23521c4ccab0ebe1d6c2e885c70c4a10c470f841703d90d1618d80d5141606445ba431b8ebe1d645658ac90c622a2216ec2dd0a6a34e216ec75f0eb61d646098c17183218c43748b7504a62ea2118cbfb17f2184c5a041ed81721d7c3ad8bf30c5e2cfc3098bf483bf17b422f41dd96ca2f5c3188bd2838304940e8803301ce00348bd8794837307cc09c831902f9062634885dc82ff18e4200917310b5055e2cb874c82ab45dc5c1414f82fe05720a6c48d0596045a0a4c3f10b960fca0a3c4830ad61752080c7570cbd01e6245811480e70d3c38e406f8b6e258c0f1406d83e60d2c05481c080d319dc1df8131098e12b2025c3910eb21d6c03689d1009601e401f809900d21d7462788bd076e16fc1d1814700362e6c0988149185e07a43438ae112ca12ec2f98295044201cc078406d809601e401f804d013203443ad87590eba313c45e806b0e9e0edc2df83a303ea0c74287810102fa1ecc3d7885110de21cc3cd806f003604c40f48ae109761aac36b86030c0a2fbc59a806d00ee24b423c810a820304d41c84079809602643ad8759117a0edc2e885cd0b7e0ec41d18391026a255400d8131031207a44e88ae109761aac03c83f717dd01e63ad87590eba313c287831d03ea01ac3a786030dae21cc42887b302ca05e2037c75b0eb201a42e685c709a230bc3ae8c4f07620eac1c48cf480cf0a5412d404b80de012c65a80690bd2334a025c04b00de055c3ad87590eba313c03583b70b7e0ed41d883a300ce181459a824b00ee01e449689d103da2b8406b8c23079606e2025c06f02ae0f043ad87590eba313c0358bef08ea180c286814d07d2203c43187b118aa040409a804b13a20c740be404b8eb21d6c0258b9b00de01ac3ae8c4f17de180c0a6810118aa11d4286815707820fa4406886f10961d3c1db85bf074605540a881ed1a2e30bc5308ae103be15842db404b829a01ac3ad87590eba313c5f7860300de040409a8c5500d2383c6b284750a1a055c1e083e9101e218c3d8881110a21ff402588bd0e9e0edc2e885bf076a0e8c18b868705ba05f461789d10292006c0f68d17029e2b840ee811507320adc496410180d2383c6b2875b0eb20ec41d58100829b1d6c3ac8bef00de0edc2e883b50762013408b892d00ba092c59a414b99a6332c3678cd680df01bc3ad8759076e17341d8818913a21d643ad85d1076a0edc0378117129e24b2037c391026a08043ad87590eba313c035804d029601b4037807700ea2cd44e88605063608c40fa850f0fae05f2037c14b029a)) (q (ReplayFast.packedGroup 6 0x303421886af1c4501de2df80b901a21e643ac85d70eb6094c38185c70e02152c2f985cd09e20edc02986d1017a17642df85d1017203442f78465081e17cc3af875b0b9a01dc10b824d0c4a18cc1f783ed08e10fbe6ef843f1c1901de05c80d1017a095c03b8b010c222b1406a891a84a71e642f986ff04a60fbc2df85d1017203442f78465017a1d6c3ac85c70a9a13640dd844106891bfe3cc83ef0b9a16fc2f984f10bde171c2a685bf0ba202e40688465017a1d743ac84d907d206ec71586ad8dfe304234ac1c91c4518ce3ae87591822303431986af1c35184606c80df11cd0fbe2e685bf0f3217cc27885d1017203442f78465017a1d7c3ad85c70a9a13640dd86ad0f360934312879d0d2a184412983ef08821e7a34ac6950c66387a3cdc5cd0b7e13c43ad87590f362df45bd8b750dce094a356c5bf0b8e15342e684f10ebe1d743ac82850f36094c2208c151826306435686311c451e6e21886951c4d1e6605c80d107460ed428185eb054a02f43a3c25b067635d224ec75d0939077606883a3076a0a942df85d108ca1d7c3ae8d8d1b0a12d40ee815308ea18c43a344758ebe1d7423a42539bd2094c71545ad8b5a364a37bc3ab07460ce2319c75f0eb6302c6078613168918466ef8e1109b6380225acd79087e363203bc0d10ebe1d743ac83b70ba20ed45b98b81170a2e0c545862f01ae383447e86110c06045c03b8b68837712d40dd8de2893b12743198aef0c062b9a369c54d08251a562e385bf0a9a1e6a2d6cd7909b6360225ac43d087e376a129c4db1c1107266f184db1c0906ee21d8df4817302e465d81c90be6335c1828cae817307240228295096a1d642eb875b0e0202f41db85bf074602e42a3825303d203ea05cc0b9039217cc6ea40b983920a54022821d0bde17d42f987590bae1d6c25a8701017a095c2d685bf0b8e152c2e684f10ebe1d741db85d1076a05540dd882f046e09b41fa811901ea101c4b780b9115a18c436986ad17cd02e63af80b90c622f320ddc7590bae1d6c25a87010b7e171c2a583b7076a0ec41d1824b03d202f40e4829504ae01143ac85d70eb612d43808703076a0eac07881bb021e0a0a2d6ce231b560c1468f44b58b5a07242f985ef096916b60e480bd07c70eac1d1829507c512d666d8ccf1996335c398806b0cb6333441785e3196903a6398815301d23612220c6950dee350a0e4c1c90be2140a1e7c75f0eb601ac62186e9177107262eb875b0eb2072438187010a4a1a1465c8d711a6604ac28185eb0b5a0f3c2208547018911066c28d8d1af20cac3af875b0ba216fc22e8d7d087202442028815103221e442c88550f7606a40e784b5050a093431c8625088116b6062875d0eb216b20ddc0bd0ebe1d6c311862504ea101c12680fb037603da25ac79903b911c63ae84b508e11e7e32d8c128f3b1d7c3ad91631c2e305c6098613168d07763af875903b91e6e3ad8759181e30443738c088f3302f407d803f12dd0fa63ad875907d2012c5db86e717691e5e8be84048f071cc43784781811238a225ac5f90bfa12d23bfc0910e9f14d420247478c12306a1f4c75b0eb20fa45d841c98e8e07243a746178c2e36123b8c5df1c2d07260e480c48cbf14cc1998bb90c5717e45dd40c58eba1d642e685bf0189185e2ef8d88893b1d7c3ae862a83931d743ac81c90d8d0f5e00687710fa507261d583a3067217ac2eb875d0eb61d641db85c70b7e0ed41d881e90efe0f5c6cb8d851ae234cc199865f094604c424e81c919c21a7c29c8d8f05f21e0a1ebc3a30b7e0edc0f483ab06721d7c3ad87810c2e369c3cb879907ae2f0c32f86e709462ee21ebc0bd0bb21d7c3ad804b0dd2310c2518821079e0f5a3ccc65b1b5220bc2f18d568f2f369c69a80bd04b21d7c3ad8759076a0ec41d5806b0cb636a4311882f0836090c29c815309460f3a30bc5d70eba1d6c1d883ab0602345c67d83330c2e197c2518131093a337434f82f91a461e0e16d8b930dce2e4232fc0bd0bb21d7441083cf15fe197c30386051741185e68b83b5076201ac30b865b048620bc68d47819b660c04695477f9b1a36ac1808d1e8e9f1d3c2fb477b9bca35e41818d9e8ef3378c3b5ce2309c6347a3a7c3a30e8e02f41d5829d07c51b464bd86d11bc91d1e66585e30bbe32d44178ccc88631d7c3ac843116e51cee3ae875900d630fc3018be48dff1abc60646d38ebe1d743578c368da3377426f8d0c88e31d7c23846a389ba1a1e01d85368cc317846c745038a0634043fb83051ae1197e0a9875f0eba0f5c3748aff178218245cf43d78ebe1d743ad83d688e32c9c3ea8bde82a71d743ac806b02a611c43038bec8c6b1bc48d484988c231d7c3ae86108c6718143038b6e8c572e24576860916d918563ae875900d630fc3028b2c8c232e0c57586051701183601d84e30a6d16b625186c68a6f0f24286c00d100621e43b2450990f229b2281c7f706060c2468244bb9c560c0c6d944b58bf62c4223acb1b163a180c58344718eba1d640a98b3288871cc431d41558eba1d640aa4431982218c4605415582aa1abc3ac875d02aa1ac45c24409902a18ec1f9c87910a90fc61818da287d330cc3748c3487b3134c1e443d798922cbc3048be8879f02f42ec85d10b9a1d1a025c6ed0dd6012a1c4c5df1b910d161898c190dd2305a189c75b0eb2) (ReplayFast.packedGroup 6 0xcec1a28e111c0e37ec66b8d51011e00dc298831308090d1602585d103ba16fc22e80c502aa06ec220833b0b9a13c403541c98b9a16fc278806b1c5506ee062804b02aa07740298e2702a607747118dab039238140978441199e00dc0dd9163231105562e881dd0b7e117402985cd1b1a364c6be8d97087201ac2788153877e051633e85dc80d705543ae87590d59012e0ee85d10b7e0eac1d186e5028a012c04e81530672096c14a84650b7e173427c85d107da0d14035843f197d0d167088d170e62138c1f4406b80d6077e3988dd480d71d743ac806b1842180c5eb4153818a17442e683b5076236146c9873100d6196c6c4882f04860fb40a9404b828a1b9406281dd0ba2171c2df845d03be0d14220833b0a9e012a23ac03722d511060298252879f1bc4422881a876f09d412c433b837610e466241df8eba1d642e885cd1b0a364c6be8731087201ac610860309c105160a283bf0dca03140ee80530ba216fc1d583a31b1a38340ef809d0672096c14a846508260cec25085dc867703140ee8d8d028a38340ef809d0dca0eac1d1833904b60a5412c83bf0b7e1744232840f16020edc0f58ccf1b563534199876b15462e9c06b890683bf07746d586e50eba171c2df83ab074637d42a783391a9a077c199862b079d0c4e3af875d102a21e440183c50bfe17ec60d414586761b940ee85d10b8e16fc18983bd013a05141a2825b052a119436943e98eb217442e68c11087e332c1f6873a828b17342df84f1018a0ed41d88d851b2616b439881450c2a20bc121431386761b941d583a306250cee2e685bf09e21b9406281dd1b1a38146d58e0d1c461a54097833b013a1bdc1f4825b04b2149414a87710932333c4178275105a00dc6b38ca510b2021c01283f18eda003219dce050dca1d743ac85c70b7e15246fa852f18621abc61a4253852a011411240c584a6014c3b180c486270ce42e385bf0dca15242e881dd08ba012c21c8da10b8e16fc37285490eb211046a083cf066618bc5df404b8626012c19d43458dca1bda19dc75b0eb20d120a2c06b028a196c3d0425384a60efc02985dd0cee08441f8814484a70cec10885cd0b7e13c4342877b028a12ec2df85c70d0a15343af875d07d2094c6a88e070cbe36c2238c0ff01c910c66ae882f1bc10fc62f085e30bbe35a44178e188637364c6bc875b0eb217342df84f11b0216b409783c9100621e43f0882909321254292831b059e0cac02587051b2d0c6e258875d0eb60b443548d8f0d9e1a3461e425389b60fc210cc533092d07763ac805303ba16fc3b1875d0b9a13cc36541e18a6612620eec5d10eb2014c3af864f0b7e194414e845f086e45743ae875b0b9a463c65c8d791b263614699803701d2077433e867509e236042d68d8f22ae1b3c2928c37187a1c141268625169a184c3d041dd9a6635c43ae875b0eb20eac1d183391b2e0ccc8ce8d810cee363c3678bc9178e1acc3738bb309422eea074c3bd017b014c2ee40b989c60f2203bc53322b5014e02983b10bea03a41da80bd04860e8c05c80d10bda0a9412d882f0676185a029c1dd01d2085c05e825b017207742f780e9043202f42ec85d70eb61d641d583a306721c043cd81bb003616fc2e880b901a207742f7846501d2085c2f980770946094c029877883bb02e406880bd076a0e8c0ee82a504b6078419d84b483c302f405c80d107460ed40ee82a504b6095c2df85d108ca03a42eb875d0eb60edc1d8824303c220bc1368205022a1a8419d80d107460ed4152875f1b1a36146c48d8f0636196c5ad80d5123d078605c80d103c1014e1db80d100a60c6c0aa8d5103a2349a16ec043003505563ae87590d6645ba074c0e90be6055416e8e1087a31da400642dd9b4e0c1468b415581d217d42df85d1017203442f784650be60b7414283d11bca388c01b843f02aa0f941e288051a4e354443481d1011a1e5407343d181d20b7410d85f50b7e174405c80d10bde119403b80bd0bb20f440a9815503761acc20984710946006a1f7c43f1b990f4607485f50c310b7607485f50ba2173416e83f50082087216ec3b7017203442ec80bd01d217d42df85d10bde11940aa81bb00a6103c3af8257093a2c0406c80df11d6238c30388dc83db010400d40e9817203441d183b501d20a940eec5eb0a0505563af847502aa18243028bd282ab1d7c3ae8c1b0c0e2f52074c0b901a202f42ec875f0eba1d641db825701d205542f685f11b2638447118287093a0f3437f843d1bf6103c580805305ba18ca0aac0e9017203442e885bf02aa10c46c985eb08ca12d437f8d8482ab03a405c85d10b9a10c46c985eb07da0772074c1ed07de055407483d10d0a12746c240e98bda05541e8849d1c1a03a470a43ef886207b42e885cd07de3612218c0bd0676096a0f6c6ab017a096c05c80d1076e17dc2f6833b1b1a07b421880531a660c6c0e88d0088630f3430884308bef1aac05e825b017203443af87590ba216fc1d583a30bee195422f83390f3701dc2eb875b0eb21e662a387008e8f216443e46ff8ebe1d745748b790c0a2dda319c06b171a18145784077817a02e406880770bea0e8c1da85ed054a1d1a308cd851b261acc0a94431817203442fa83a3076a17b415285f1079a0f542388d851c1a3844143815487df0fb424e42538be617bc3ae87591822))) (q (q (ReplayFast.packedGroup 6 0x1494189480f8f6e2b6a406c191144920165af8b610dce2d72401c3790d8d20062c8837903b91ffe4f2816512691ff617c820e8ff7275453f819714f11f163be87c48097012c6e147f787ca0f123dbcbbd031e295a3afc09904ad1d6e24985cc8c6b1cc431a46df811a00cc8c945d1954605ac4a045c78dce2ab22dfc09d04b10ed65878b150c622b9a1d1c04907c10e2602082370101077e1dd85dc80970e243af875b0ba2171c02591850c4503a611b820a817b04bc64640b7844e1eda025d1590095014e0e880e6809702f46e8804b0dca03a433b875b0ebe188c2df86df0625012e3ad875f0c4610a40748053076a0e8c025844f08a20a9402480b703be373205ec3bd1ba2376433a80bc8feb0a1c01a821280a7014c02583bb01791fce13a8eba8a0715942d6405380a617a42f087f280a7374402986730a05014e029804b00921d7c3ad86250fea077e33a867303be37623fac275016d02ce04380b28fe720bc6b2465f8cbe202a029c0531b991fc604b8429081d1fb602082208f1300c43ed47598f12006a029c0530ebe1d6432847eb8c9a106a1c9c1f70bee17343be899f02160e4c0be435b838e072c1ad815c87030e040f547e98a3214441ed47e1997a32fc2ea47dd805e00e473347db8a1a0f123ecc02f007239a2200c43908011f5e68b8d150771198605a866110391f5635487d18aca1d9a3e6c3f10c2a068a15cc35905720ee23e5c5ed07bd1f2638487030ada1e6a3e3cc9b19320ee23e1c5e50bbe44323e0c5df21cd1efe24286708f7b179477a47bb882e3b7a3dbc2d104191ed624986d08f67177c87e47b188fe0f7a3a5c02f0e95085610a86c68f5f0c7c12447ad8962125a3d5c5df1e811e9e21c80b88f4b1f941f847a19ce6007c7bd479f824a15223cec7090e020d5c220479b86ba11023ccc19b01cd1e562ef907e898b04c426284668f23149426987848a8714f42a185d48f1b009c7c3478982361dca3c2c67d08c11dee016801f07e11de62028817092d1dd60158f0c8ee340cc2598f708e4f14c4393476d863a07723b5c0311cc91da60238f0c8cdf19bc1cc4765807a0f1a3b1c0211cfd1d861f383c68ebb00ac3b9474d903a10023a5c01f0a911d2617491d08e77121c08b473985da083a39bc7430c9d0a462f782910e6b08cc110472d80760f1a395c5df0bce4182394c4d3086e02ea393c405102e1bfa059c02b01fe00741e8860901651c7e1dd85ed15751c762ef909e8e370b4410745098a1213c237bc0370ded1c6620b84008e2f19b440e46ff8a62456a37bc43b07911b8e32e86e1927a17da36fc56b0a991b661a3895e8b131d4c2c446d783e646b205cc03b017106e628581b880e71d4c03945af8eaa16ba36ac1f312ed1b4e18f91e68da31d5436c46cf8eaa1b5a365c7510e6d1b1e3a887388d671d4439a46af8eaa1b52356c7530e3104360fb810c821307dc084417d83ea05f20bcc1f502f105ee0fa817a8d531d4c38d46958ea61c7a347c7530e2d1a163a9871c8cbb1d5c32e466f90a21f322a4c7f30a9119b63f987e88cd71fcc3de46698fe61e9a330c7f30f21197e3f987888cab218c3ee463390de20fa315c86f106d186643787f08c2f221440f461590b21eea308c8590f491826434878c8bf721e43c245b790a616da2fbc84d0b6d173642585b68b5b21242db457d908e16da1ccc7fd073115be3fd8398801b1d8400645498eea0032278c7650019042e0fb810a83c707c40f141578eb2055a271c75d114901e60ff8078839b07dc0e644e18eae1a3a25dc3bf12e5060e0fd8182896b1d6c8eb44af863e47d208cc1ff0231044e0ff8112822307fc088411783fe045a08ac1ff0229071e0fd81c6839707ec0e5440f877a103a0f4c1f903d112b63af866e89571d7c33644a78ebe19aa251c75f0cd112861df84aa893b0efc25343e187760f821eec3bb07b90f7e1dd83de88cf0efc2564461877e12ba206c3bd081910461de841088831d6c39644318eba1b8a20dc7590e99104e3ae86e087df1d7436f41eb83f207aa1f4c7590e950f8e3ac8748876f1d6c39543b18eb61ca21d5c75b0e4d0d1604a83b6829b07fc0a6433b8ade1eaa18dc35f08350c4e04e84d883bb0e642db857d0ffd07263fa839880170e6440087fe8013136c297800b000e00240ddc405102e1262005c4db0a5e06ec00591888383178c2ef90628377136c297916a830b119c2de846082ab02340e0414b8cee1772025c04b1bbe178c2ef8430818b026414a804501f5012e029804b018a19ec8ba40678132019a062c5cd0b7e13cc025875d0eb21b1a035c09d04b5012e3ad875902aa01ac025867d0f31012e0258dd880d707740aa809d077a06ec2098525018a012c0c281c90b9a16fc27880530ebe1d74035843f198e335c26d83e90c5e30dc55d814a80d7055404e83bd0376104c29280c50b7e1734278806b1b62381c66b8ce7006e1b448c441c99c4638146a68ccf006e0fbc8ab4185830a389a062c155013a012c06281c9088205541de80c500a636142ee86750cc107261f18d96837716fc0ee80530ba210dc2328253018a36146b8831b007634020c2ccdb087e07220aac04b018a077402985d10b7e11740aa81bb068a0efc220833b028a38546fe8cdb006e0c4c18684150bbe061470f4345809617440ee85bf08ba03140aa81bb0882) (ReplayFast.packedGroup 6 0x12cc7bd492b92fe24aa4d3c59309e5265e092817293270c8c34d8430931f0b0c08c498b811a04ac2a44989853a096a4c3c12f060d261610381470f95260e01e85488e4f02443934981888e1362073c43d050e039a4bfc3e108fa02ea0f0c1e10a66356a4bdc41108f613624bbc6750e421c1a31fc63f08fe12b24adc3f10c221f94485c143032e0b3a425c02b087a1e5a404c81d08091e1614c828b05f90f762dd85bd07ee0f7215cc47b0cfa0ae433e87851096119a3fbc6750e421c1c38185dd0706192c0ab4241808e03ca051c5c90b82028c248854b0482101c04283fd191e022469b47e18bc633f2120c2411b81097e39e825e8483173c0518491010a09044bc85c103fe07e407984f3076603bc1d780450492174c1fa8db51ae631ac68384dd07ce08b458542419b8209043f08087191d18be19582ce848307fc0fd87f123460702077c1ff03f2466a051c9770482173c2e083af03fe07e42e983b303fa02140778c81010e32c44bc886d12f61fdc12483f51a76202405184070c5e35fc6378dff09e6344c1168b0b12b6059c535462f87660ebc12485d3095a17041d0854707d235146988d4b18ca08b431748099a8a0f9c63240a383fe07ec051890b014228a23fbc08503fe090407789771902021c65889790f8f173c2e981fd031b00fc1f6807c81df25dc12085c1075e07fc0fc83a90ba60ecc1d081fd000e0214046808918ea1f1c4bc886d0a8e324c644897b19460fa4256897f086e03bc0788285031a0ed411382130fa601f440487f6876b07fc0fe807a831b02246448c93193a173c1d781f903f6174c1d98c5b04920fd411683e713e2063453540ef9912324c64e85cf075e174c1d9803f01de316c12483f5045a0f9c1da497f9912324c64e85cf075e07fc0fc85d3076603cc01f8c5b04920fd411683e70c5f2c54583862f161d25ee0ff81f9053a115c07b497983fe07e4023845101e525de120896992d207fc0fd91a31ab221be2f38dc690d307fc0fd80c6848336e4120808f0fc3173c2e085d30b921f82120c24103fe07ec04280c912ee21a21fec1ff03f60322120c1ff010a07e412080f107fa0244042886f1a6236641808cf892ef02440458c8087fb0ff4434cc95011234fa1fec1ff03f6021454281ff03f6468c6af834512ed090620a81ff03f602142928045007e011c4bd825904b60a741208d3f011225e464a4241875e07fc0fd83b3000e022c0488cf9190234c46328d3b1a96468c21c82411a5a0ff41148869102925ee1d781ff03f207ec1d98007010a25ec045809119f232046988c651a76031c8d1824d048234b407b8229086e21a440a83fc92f707fc0fd80851a7e022464a80c712f3468c13a8d5f12ef179c6f84975802625ce2f5896f8cf617724b5c99f0ff125a60ff84290561259e1a786a892cb08b46b140a583f207f4535816512b5028e0ff81fb014602944694963863e088a07cc27f041d03de07b800f01f1239e47381651191257e01b843b0a6d2576040807b0a26122c1dc4959856e11e408049578bb61a7c352835d063e0bf24aac31d0a1e05ec27dc98f021513de27d85bb09ed157606a837503c509ee239855d0b990866096821884ef09dc13d82fc91bb026c228840e8f6323743d884ac92a317d4024885f0176144c1fb494f857e218446e885e928b17cc8f5493b89ba1252496c4810713165423240cb885209fc0654079808201e4190820c80f301ec03c838892570fdc1f041eb870a16940f5456d8ada0eda490c3b70d4d247e12c825b04d6099448ec29305f91b4e13686d2923711fc430825704ca09bc338491984de189a369c25704b21b4c47c491784da09bc21a49158b7210d237ec5970dfa0f8a483c38306fe01aa482c70512071c2433a84408c9f193c32b82bf0ce1240645c831307be02ec0a3c593028d23fe137862891f309b44d188eb11f2083a3bcc52f0ef123f600788fb84b2095c105820f11ea0d4447d48f986a223e247dc37b11f30aec17e48f5841e0c7c105423f847e0832475c26d13460c7c107485f8092217a46ec4890959236e11b88da854701142f782a30449236e1058359041922f602480ba917709ac1d3820f06ba216245cc09d081d22de2978498886711ec231442f8866171421747eb8b421faa457c04104760872032c17700c906ee29781ba915b136c39348a58a8e1e1244ec25b06a6095a448c29704ad22162f78656828f144c0a34883887a101243ec27310f30cd412c42b184ea0ac23c9c25b10f2095a073c4050f26039a43cc2c106a60bf2436c04510d921c60ff81fd008208dc03d486f83fe07e4436c29501e121a60fc81fd22ca0f240b581711271218e312862706ba15dc1d8486188fe191c15f84ac90bf17d41ef48598c5221563128853890a12b2428c2970bde096c0078224909b167c3ef484b8a2221262cd83b8908f151c208484586fa16640f446b1a2ca1ac43b248438136104241fc51508251f56288849b09e916d62d585b30b6a1ba41b687d4906f0c9c2184317862e1a0c357483595761102417c6930bb920b633c91b6904b0a5c3f946d3812a095c1bd8258857315ac2b884668097012c15c45438096150a0a3c04b028d175602586d28773012c2ea42fd80960ee217dc2fd074a0bea251c4ad09460afc410c26904ad207e01b83c49037149421b84d89023)) (q (ReplayFast.packedGroup 6 0x2b5c3ab847906ce0c6415980590732085c0f2832c850707fc0fc88e903de174c1d984ab0c860a0c56380f7151a11b41c8836918a219ba2d4c7ef063207fc0fc818f11d20acc02c834103de174c1d9875106da085c0058399035a22640f2810d0b5211e43638ad70c5a12aa0f1c7ef0622078a2e8c6990881162e2e783af0825078e1b381e285cb17041d0841b07d219e438342838ba60ecc32284aa83c7074c0c781ff03f223a40f18205856e0a0a0f1c1d3031e0b940fc8341020e173c0f7800b111a081454c81e315b220dc33f8699100a0cc63548ada83c7074c0c781f903de0b941a0863115ae002c44688750752172419884410cfe078a102c1ef03a6063c17283410ff2267c3f78137040a05f2198c1d30682063c08381f903f6201456d80730d521a0c309867f153212bc3fd432d835a0432172c1f90eae0a0e3188ad6840b074c0fc818f0fde07fc474805b156e01342e785d307ed074e3f783af03fe07e40f781fb075217241d981fd13ce23641b581d314ae110433f82050d321a5c5098161148e0cf418a813b0a16314c10b89f90c62294c15b87f9133e22a40be82e5009a0804125421780b20acc4b5817c840b17241d481fb03a6295c1db84410cea07e44f3836b11461fbc2e983b314aa19c45298331067e0cf41968a031426177410289f90c0a3692102c3af07520ecc10282830486025410b825a866307ec0ff88d9056e143c18e87550cfe07bc198438d92060eda198c00b10ea078e2fc86d083a707e40fd89e706d61fbc1a181d314aa1c2c18e850f03c61c143a981fb03fe23642e081ef0ba60ecc1d0867114a60adc23c800b10ea0cc436791ab0d5618b420d433183f60ecc2e986710bf2294a0f1c75303f607fc46c81f913ce041c2e081ef0ba60ecc1d08e1d03c60f8c29c8591066219c452982b70cb60852198c1f903f6279c2c8875303fe23640f7833114a60adc23c800b03ba21d438a86d0866307e40fd89e70b221d4c0ff88d903de174c1d984ab0c5a1b1c44a88971132124c00586d1055a1c54507884f0c8e11b452041e38d56041c70e875303f607fc46c81ef0ba60ecc3388e1314a60adc3028613001627e450188750d5e0c5c33f84af1425074e1a187530e1607e40fd89e706d607fc46c87ef020e173c1d781ef0ba60ecc0e987050a72387433884130862384c52986ab0cfe196c15b86b3112622642b2800b0d520c542af8a130d36291a0e9c70b0b9e17041d783a103a60f8c1f786750e0d074e38581f903f6279c3f781070d6a05943838d28820f17040fd83a10dca078c1f183e90bd6074c35a86bb020e0cc41c6818f114617721c6c1f911561772198c1f903fa17241d486e5076e07fc0f781fb0ba60ecc5528909177a287c4ca8bb10ea6159c1a785050b160c441b8867117720adc23c81dc820f1b942e083a107c61aac1f485c907520edc0fc81ef03fa14a4299852d06620e2c3f58753020e06441c685d115461414272c5cd0c661392083c75303f207fc0f781fb13b6234450e816506220dc428284e51a32210441e871309aa07242be810702f50cc60fc81fb1261074e0f185c907521b941db81f903f6074c19889318336065c37589ec86631b942e083a107c61aac1f481ff03f6219c1988931071a0644468847908da28843218a1892630e2c287831d0b920ea437283b70fd61d4c296852903fe07bc0fd85d30766213c43986710d5e1c440ee838f0322234415b8a20871f07fc0fc88e1056e2a9a198c5c907521b941db87eb071617041d083e90c5a0f8c355838f0661219e0fc81fb1552064451147eb83f207ec3f5438f83fe07ec1c6819106ea234450484790c8a28821c6c1ff03f2238423c846d154e190c54f438b83f207ec0fe893103222502198c38d07160e3c296852903f207bc0fd85d30766143c427887310ca19c4357870d0cba2a9c0c88a2083a71b942e083a103c60fa431683e30d5617241d483b703fe07e40f785d3076607f433889b906622a944848bbd132a2eec5dc8753069e0c7428782b708f2219c05f84d50016075c0e989b7839a06b40bc433183fe07e40f7832f06621fbc0c78ad915b623a44db8ad6937307fc0f781fb03fa287c52b8a5511b224dc529832f066226de3a9831d0a1e0adc23c800b10cf21d443386af0e1a19724daca55031e2b62402c18f0ace2b6a3f7c1f903f607f44a6818f126d1d6e3aa831d0a1e1d6c36741e38b920ea437283b703fe07e40fd85d3076614e44d5880d1212078c3f782b713611fbe0fd8a1f0b920ea437283b7177a159c1a781f9154a16441bc875103de174c1d987ef001622648d786ab100a26c63388bb8900b07bc0fe899503fe24242e783af08f20774287841317751fbe0fe8311132918c62e983b30ce1078e2e483a90dca0edc0fc81fb0a7226ac40685d3076618b42558bb90c62078c402466f82161df42b741e38b920ea437283b7135620342e983b30c5a12ac5dc81ff12120adc39881f9154a07ec50f8bbd069e16441bc81fd132a1d440f783a103c60a941088165062207243f7830a83c718b40ff89090ba60ecc2558bb9056e07ec50f834f03fa26540fc8aa503de03440b283110cde078a4d5c1f903f61bb4374880e901b07e40fd86e70fd7203455540c9812a03223a7c67d0a8e0c4c3f58708879f024419985350e9e1cc41e749a9a0ce) (q (ReplayFast.packedGroup 6 0xedc70e89ed0ab20d0c30985ad0b9a1fec2b284930d5219fc21889eb0c0a0c5c4e984af13b107560fd81f90b9e0ebc20985f913d5013e0fd81ff03f2233423c82b703fa24bc2e783af0bda17bc2f5864b0c92104c4eb80f713c227ac06c8cd51982332465b8603007a1ac418484f1009e255209bc1f903f606c4080819b032e18c44f481fd125e17041d0813703aa106c36089e502d6347468c865b1a2907560fd81b10202066c0fc81970c6227a408383a90b9224140ea413780e207ec0d88101033607fc0fc8197119a18c44f48479056e1d5c44f81fd125e173c1d783a90b9204dc22089ed0ab20d0c0ec853906da076c282850f13ca27ac1f786b70bb9076e0fc81fd03f624bc0f7831103b907662e483a908820b920dac1fb03f207f449785050a1e279410b89ea826f01c40fd81b10202066c0ff81f9032e233431889e908f20adc3ab81fd125e041c0f7867f026e27b42ac83430d52222c427850b0a0a143c4f189e513d61a6c10b89d90a720c542da4137836204040cd819703f607e42e483a9076e19d444f85dc80e306c4080819b03f607e40cb889f0b820e842bf858313ca14e410281fb036204040cb819b03f216044f085830a72227c1d485c90c9201c41a1833d13da2764417844080e304040d8819b032e07e40fd85830a7216044f0864d13ae0da4324862d03fa24bc2bf89e5042e27ac18e85a703fe233431889e908f20adc3ab819d033e041c2e781ef0ba646ac1cc86030c0a07944be89dd13a60f2c1fa82b3009a01c46f3810d02fa08941e180231b2a260c405410183fe07e42e983b3036a23840ed863103620e2c09b88670a1e07bc0fc81fb036a276c2ad81d9020214e42c1884f10ca21cc18e81ff11c22a9c14186d10bca1382141c1f9036a06c409b88670bf22a9a080c1b1071604dc43381f903f606d44ed855b0b8207bc2e983b307420a0c08084ab08362a9c35585f90eb504062e983b30ce207e40da862d03b206c41c5813710ce143c0fd89db0ab607bc141884f10ca2a9c1c785f902010a0e0d8813710ce07e40da88a70b820e842bf852b0b022a8c54f81cd154e0a0c324832d0566078c1f142b38e7a0aca196c1f90796113c54d86031bd90ace2e785c109f10a0e0fc88a70b820e84102c41b0d82078e35f85dc839b174c1d98643095504de0ec81f9036a06c40fd81e3026e07342bf85831546085c29c41d983f206d42e983b30eae076209bc1f9036a07ec4ed81b10716173c1d7850b0a0a2a8455182170a7218c41c782050862264c34b8a930fd60d2409b831506e61b5a102c1f903fe23840fd89db0ba6172404f80ab086a2a720f1c1f903fe23842e983b303b711e40ec41cd836207e40fd81b513b6156c0f7884f0b5a222c8f881cc83b319c455341cd836207e40fd81b513b6156c1c581070b9e0ebc0e6867f086107360fc81fb13b60ea42e489671556110434b8aa1027212f20dac3a90b9206d41c681cd03f606c40c88631144206d4083870503ab3874712865b1c2507360ff81fb036206444688631144211e40fc81b50a721d441b885850716041c2e783af03de0ea42e4862d0d8e225c0e983b70fd61564427850f10ce073421841d38752172448241cd8cfe224c2b2889703de07ec2ac86a9109e0d242858a110d36286a0dac1fb036206442e983b3036a19c451041b583620e2c08385cf075e06d40e981cd10ce0594694873d082507360ff81fb0322234450480d508f21d5c2c2838b03de143c0e6857d0f5205942ae41cd83f6173c0ff81f90ba607342f6864901ee332430183ed1429074e0e981b0836b0dc40d881b503a70e841c583af07520ecc0b28d191a3a196c3eb41b583fe07ec0c888d108f21d5c2c2838b03de18b4325864d1432035c0e681b510ce085c50e81650a0a01ba0dac50f036907360fd88a1075217242ac8557144a286c0c4c189088106d60ff81fb11a211e415b87570b9e07bc2e9884f0afa16dc43291a1017e0404222810b0c060f0402683f5142906c60e985d3076606c44d841b38b22200a0d8c1fd03a626540f18bbb0a1e0c7410281fb143e07fc48481f9154a0ebc0f783b3056e11e41968179068e0d2c0d781b317222cec4c8804d00b247dc57e417983aa11e415b81dd073206c40da81e512fa07340e8817883ab0adc0ed81d903aa0e640f2897d136d078e10281d303fa265418881e2840b074c45881f9154a041c0fd83a90ba617241d987570ea21d4c62c8bb90a721edc255863d1069078e0e9832d0566078c0fe899503f6287c0ff890903f22a9408385cf075e07bc1cc876712fa15941418afd00b206e45d7820508610a0e0e9832d0566078c0ff8909020e18c4141847917710cb60fc837115490ace0fd81d3143e07e455283a90b920d1c1a78b910ba21eda141c1fd132a07ec50f81f9154a173c0f783990ece25f42b28837040a2ebc2b0850b027207740ea8178840b19fc34b87b70ace1aa20f1c1ff12120adc3188bb883a7041c0ff81f903de07ec3f781d3031e0d0447481e30b4e16cc2d5850b0a0a143c5678ad115b20d9c10b853905060acc102800a8567173c0fc8319062a29d454c869b106d0a0e2e783af03f2226444686cb0d560fbc33f86970661085e2e783af0d76104a0f1c1f903a6063c0ff88e906821fbc08381ef03f6078c53a805905660c642d485390506) (ReplayFast.packedGroup 6 0x187c1598ba50ace1a542398502831f04ec082810103ba1d5402781db12ee19fc69b860b03fe07e40f781fb0ba60ecc3f7818f06820c7447488ab032214e41b681bd062e072415989ab100a259c440888d095a3e14005862d055a1b1c546858d10c22b1a0e4cd37020207bc027860b020a077409d83410fde0c740ff81f9031e23a40fd81db12ee22ac0c8853906da06f418b87550c36187456087fb01560abc2b7865504c106f63aa85f903370adc23c81bc8277041408081dd0eaa013c0ed89770cfe34dc0ff81f903de07ec0fe88a3143e236449b89e70a1e0c740c885390b2204ec19f8343067a280c52b8a130c42187434e8a3b062e291c13d85f90f6904ee09d81f903f604044f38d37009e076c4bb88a3032214e42c88a1f06d604140ee81fd126e0c7428781ff11b21d5433f860b03de066c15782b704aa280c18b82b30c3e1ab451d856508e6158c2d6419b8eaa07bc2e983b30ff207242498f850da21b1c2fc862d05c504ee0fc81fb1a6e013c0ed89770202228c0c88539143e279c1b5810503ba07f449b831d0a1e1d5433f81ef0ba60ecc1978333135604ec0cd82550ff2124c36885f905c712b418b425583f607fc46c8a1f1a6e013c15782b71406187418b413b83fa07ec49b86910d26291c5098161027633920cdc10103f6228c08281dd0b9e174c2ee85ed033617fc1f68a30833734dc08081fb143e0ccc6d241918b820e840c84101809e076c4bb8d370b8207e40fd83a10202065c0cd889f04aa1bb429c819187d2074c1f14101809e076c4bb81011bad040e2ac868e820307e40fd810113b616140ff88d11a6e0e2c08288670a1e1d54027860b03de14d42948103142e11cc2d686170831040e69b852903f207ec08089db0b0a07fc468838b020a219c287875503b619fc027860b03de064443588730aca213c23c8a210c36187c3f581030d2906460808d3707160414433831d0a1e013c0ed89770cfe17040fc81fb07421abc36886ab0bf20f8c51085390c362032080cd3707160414433850f0eaa013c30581ff03f207bc0c8855b11c204043f582550a6a14b41718a9d0c362a9c2fc84790dc21382171c473015616b430b841c84ab013c0ed89771bad04060fc81ff1a6e0644470855b07160414433831d0a1e1d5402781db12ee19fc30585c103de07ec2e983b307420d3c34a85891102221c44585f91f0a124c55386af095a1aac31683e30a7204042c186c7109e0ddc2368a8310c22a7a082c04f03b625dc69b81f903f6095417183310322229c1728539020a20346eb410583f207ec69b804f12ee0b8c1988191114e0b9429c85830ea207fc470855b071619fc0f781fd0d2e1a640b08aa11526142c09c831502090cc669b82e30716013c4bb867f0c1607fc0fc81ef03f607f445088d113b60b942c285390ea20cc434b869902c2286c50885570a160c5409d810599ee14d42998ced097204dc41d91f118f213542d6810502f90cc60fc81fb13b60de42c285cf075e1fac406855906621a3a171c04f12ee19fc69b860b0b9e0ebc0fc81fb032e066c44f82e50a721bb42c1836d05c627b41a186ad066322047c286cb0d56104a171c1f903fa07ec49786970d3205844f189d9027633da12ac5cf075e104c69b825506620c5c3ab87ef009e076c4bb867f03fe07e40f781fb06e2063c1a088e911560d9c15b82e50a720dcc4d583330d2e1a645678a9902720c54171437383f234dc0278977031e0d9c1a087ef0cfe182c0f783730566201434a888d0622002a1b9c1f903f607f434b869902c22b3c09c8cf686e3076c3558d3704aa0cc418b87570fde013c4bb860b075e07fc0fc81fb07520ecc1d088a311b2279c17282b706d614e42c883711c261b2c2f18893113235ac2b28373067e09bc50143738cfe07bc0fd86ad0016295c18a869914250dc60fc81fb1a6e013c4bb88a305ca14e44f3836b0fde19fc0f7832f13560ccc34b8699148e284c18a813b05c71d9c53d82e2866309540ed8d3703f6162c1b8818f11460cc21b8c1f911560cc218bc1f903f6294c0c78ad684ab173c1d78413062e076c4588673236e09521b4c5f107d90956458804f0bba17cc12a431783b622c42c58673062e1772198c5d307660cb633991b709590c5e1d985d303b622c433991b7095a2ee40fe899503f22a941d785f30d7a090c5d88afd02ce17f468a42e58b820e841f186b9083d077669b81dd17750ace69b81f903f6203a141c0910a62261a12ac26f07660e8412c825501320a92102c26f04a9079634587a3001907760fc81fb1369076e6e785e11b81076604b841083ab17cc2ee41d38bd6107a0d8c67b09de11820cfc2b70cb9067615b84790dc50626287876c826f025c2148410820f1f14086410182021bac3748adc8203171c552404f809e34da038c67113d1013e2e783af03fe07e40f781fb075217240fe8107036204040cd8197125e233431889e90eae11e403881370c5a013c29c81d306da0edc36389ed11263e142ac83430aca15f4354850f0cfe10c44f5404f826e18b403881fb036204040cd81ff03f2065c466863113d211e43ab889f033a067c0f783a90b9206d402781d512b2219442785590aae27b40c489e283ab06c4080819b032e06d409b807103f607fc0fc88cd0c6227a423c8757020e173c1d781ef075217240ea86ab0e7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10422e6c0331315171e26c840f080e217c0a381b6871702441c545b78966125a2dac091087614a440445b3a1ae04c47c74475887611d22d7cfe102623d822d4cfd102623d722c5d0ff02623e622c4c43b02a907ae1cc91c103d61c22200c81d080116162c08ed28b07168c0f443d9886e0f622c0c02500463dea29cc5390d99079604482df03c905e603e8081058e05e22becec300463d822b7cef100463e622b1c2c50ce1135626a888c8abb0b5c75b455ba29242e41518f568ab34304098904f004e3e2a2abcf9d004e419a2a9c285042512fe25f849c8aa300dc04687728a731cbc31d452d86660782294c0370a51031e08780c68a5721dc24a4529811a152228bc54906df202c418836e878f136c1e3450fa0aa08b4820450592b620c424b437380760dca171c53101220b8a25ac4b50e0d138601080271cb1134626e803b07910dce26e887706e512be26e872c89570a5c11244938a22133a223c5b90b8613ca1f2c4d3036d06d61f284d303690cc604b83310772111c2074473889a0cc2066c0c70e760332158c42905621fc2224c3210a2e470a222c1290883137401d91888863171423242b783e20ada213c13105f5108e19d80cc883b070c13880c68663108c198441982560b3a1f7c4d912f621221f4c37b04490e8e1d182fc879716e42dd84d087871cf438043a38476088a1ccc5990fbd0e461c88a9702ca26321c8c17102d624fa1c7c36d09a10e360fe81fb02b10af615e8116867b025419e4281852e227213cc28104f20bf2158c595104a0ac42408464871714c42014373825224ea1b8c44f09b22614207436fa2b6206c1e4436d8ad215c4208436b81221e7a1b3c0970892108c20743618792206c24c42b98a8e211c15c84d8869314c4048917e868f04c40e2434386560a1412d43418de20cfe39786cc867b09c443c4331884e0ee2197c3330a6602f218ec14709b10c5e04b8547108e04dc213879c862b470c8e282e58a2e0f6a171c267092d0ade3a88800833707dc0cd419d83ee0672159c08f12bd0ab63a7806a80f308dc03c427b812222b20f0c12d03c1098e1bd88f884c304743bd4247852608720cfc479033d091612383ad0489095613788fc8197025c06542178b261f520f7c09910d9079e33c91b483c70a5c44241dd807a084a039c56700e507362b386d4839302644c441bd813625e20dbc5f5117906d62fa83a2835f0dfc37e41918a4a134c230418984de083a0bdc223044a08d4119891c82f3120408a4169813a10420b1c361028715cc1db413b877647b2085c5530b721542082c3570dea0ec2081c27f041502fe7a68f5508723d3a038c04f03f207ec4f3810503f207ec081813b13da15644f085810ba60ecc0c4807103f207f40fd892f036a04ec4f6875303fe23344f0846d03de16dc26a817913d60c740be817b017e213c44582b7021a042c0b181690046021c06c83f113ae184412689d5069a184c34a85af0d02050a0c4c1f903fa07ec49781ff119a173c2e9804d00b60fdc4ee4179836a07e40fe81fb125e07fc46685cf075e174c1d9821713ca0c440b5817b009a016402d89d313ba0fd420982490be222f2082c1f903f6279c0278103113e07344f481050c5a19242ee875703f207ec081813b13da15640da81fd125e07fc46685c103de0e8437d83e30ce61afc4f2857f02d634840ce870d1a5104ee1d485c90de60eda082c1fb03fe07e4466804f13ce040c0e689e908f207f4497889f0b8207bc1d083e908361bec37986ab13da15642ee86b90d8227ac4f2857f02d634743ad865b1a31040e0fc81fb03fe2334081847908da27a408289e0820707e40fd889f02f227b42ac87530c1606d40ff88cd0b8207bc1d081030c5a04ec32189e9033a15fc4f281890c920f8c37d85dc831307e40fd889f0bd6078a09dc1030c5a07e40fd889f02f227b42ac87530c1606d40ff88cd03de27842c0813b033a27a20bcc6f302f104ee0fd81f913c207f449781ff119a227c2e081ef0742191431e89d701ee0ab406c8c510bba1bec1f181790322336435a89ed19a21c4438789eb06de0622081c60b036a07e40fd85c103de0e841f486e50de627b43a98559035e27842c085f7109e24f4445868502060d341a4867f13aa27640fc81fb0c16174c1d984ad027627a20d7c1f903f617041d083e90de627b42ac87530df606d444f81ef036e2194427857f035e27920dbc1f903f617041d083e90de627b42ac87530df61b9430581b503de06dc4f2857f109e222c3428103069a0d2433f89d513b204ec08289e8827707ec0ff81f9119a173c1d7843113d604ec25789d2836f07e40fd889f035f17742e083a1031f1924360841a82f30ea42e48191076104ee30284e0820b174c1d98643095904062b38694809f34dc02781ff03f207bc0fd81fd03b619fc4bb8105020207743aa813b031e22c455289951212064428785390b2205e41a58347036e06bc1a78b3b17222ef434e8621175e2e940f3827a82f304040fc818f154a07ec69b804f03b625dc45881910a720de408281dd03fa265418e850f03fe242409d87550cfe182c0f7817916760abc05487f90ade124c32a86d10bc6098a0bcc101031e07bc69b81f9154a07fc484813b03fa265408281dd0eaa0c740fd804f03b625dc45881910a720de428781791772164433f860b0c3a) (ReplayFast.packedGroup 6 0x1f861dd91ea8faf116c8f5475990922102052c1ff03f207bc0528d72848317c420f40a583fe07e40f7884b014a011c0de824101e203cc21b87590fae0c046cc47d7875e0ea41d983a10fc21f5a3acc3b3075e092414283bb03fe07ec8d187590d6a21946e388351b72323c6e5808b107921966c58d83191235ec0458d87107b196c20b817e906b0c046d2471981161c623acc3af07520ecc1d08cff1a1e1f5c63f802f045a007404582130eb21f4a052c84b03fe07e40f783af03f60ea42e983b307422214448883d08b6029467f82490fae20b41f3822d1a3a12b447689f1161e196c68c883519fa468c1378c7f01522b8a41ac3b307420ebc1d480a50bc61f5a22dc3bd00261172052c45b107a221442581ff03f207bc432883d09a60ebc1d9824903fe07ec05288352346224c180822d1b49224e0188d6f1a623224093801d01121422448c1ff03f207bc44888491ade0c146c8489183fe07e40f78840910b07fc0fc81ef1b3a342c1808d7688bb17040ff81f90ba603cc22e80f090f313741b0484b83fe07e40f78c6718c60c0463440639096018a3a5c08d023e1d2a1ebc03d07ae077243bc43d0da1117614e845c906b21dc41a8d8290ef08a44b248758e421a8206ac0d501b22afa439c09310d10ff604b83fc90db19f41df91c890d7361c2ef8d8290cf34dc2988db88f4b1e94167486583f207f4432894302e22672432c16b02ca2ad222dc45b1b69215e00f884b8bf613c2424c301061236ba22dcdc107ce31aa120c1ff03f2116c12048419a4a33fc1818d02907b173c2e983f4907710f421d8dcb237a36d23c7cd590bc6370206ec11f03fe07ec0d680b50f1e182430a83d10346034c06e88d48ba304942e8442b8ba617248c1842a878719e41e14835845e08b46aa47b782521eda35ec6770b9e170434f84a10d7a13e2397c0490e5d20be292832b009d208e193856d858209221d5c3ab0ada130c1db481b9e5a3cbc21c8f2a87630d741d8457788f610b421785770c491ff604b801a8ff3121421646a78cee1a9a060c0c10ff108f6132823d04151cd62fa86548987130c3f546af825a1dca147c0450be60a3c39a45758e4225dc38185970ad2152a197c4b3065d110e22187310ff905660ac815d0aea072a14dc08d024a1aba146c29b0519203e4078817902e14c429990fa902f441c29a90ee901f40dc815852f205120364069011200e14bc802480d952a14d42999070901309bc1368917085e11ec1894805813a247a401c2c904150fbe1b683ee9003027412b47fd8de21d1c42b47fb8ff6042a1f9c81507e6110a3fdc54d0ad622e23f7c2330fdd160e078858301e90876022821c8ff315e40e5415182a215523f7c26504151fae33b84668e6f19d4353869f0a3e0c8c20944598bda116439b414182ee007c0a043ef8a220fba3c4c3e70f111f562b485110b260ee23e2c5230652104a37fc6ff102e0e2a3dbc5330ba111c68dc84708f6b0bcc1064361901620c41b043a38be60e8a2a1c67d0a85091e020824688eb023c23a419d8eae06720cdc7570335039e04780e68f530ef40a2465580821952032c01f00c90c5e33e831680f30eb403c429f8be60a7a290c5ef0955107604a841c85cb1484172407f877a01fa3cfc0450132006c3cec5d904a5145e01d84dd0a2d1dee1dd8b388edb025c1b84767852e17bc110475b877a47aa3aac91b0ca10a3614682fc8e9f19d409d473b87760e1a39cc7210e011cbe22787ca8e5b17cc129471584de467a389c44f040d1c4619588508d2f04bc34b4631812a18c216ec3bb05b91c3e8e185c303951c3604c8258820b027413782590c4e18942128104863b026c228804706391c261de88228dfb0d7417c46fb8e4218a2211c01508451ac600a891b0d621bd613786f38e421892376c2e9047d1b0633a86c0848f236c438823701d2099412346eb8a221b2213bc20d041e08d413b429f853e0892374c52f08721102123c24705f918d626d86348dc719cc6b046e1896218163f28747059e181437741d58ce60752158c2b1026d1b5e21c87268dab1f4c3fa46d384fe467a368c53122e1108e09b842904fe108c07c46cf858e045a0abc5d70e4225dc3818859073e055a35bc6a1047e1ada363c2750852189a322c7210c8a25da360c7210d4d1afe34591d305f91ade28d84128d6b09bc10546b384de2242358c6ad04de0ea41d787fc85ef173c2e484cd05ed1abe0e881a882df05bc0d446ad802a09bc47d46a98be200648f5469b811e212a197c2db065d1a66431820e863b0f7c18e80ba8d2f14cc19985d1811a00cc0e885d107e11a566fc86d31df51a4629983330dbd1a2e13587388d0b022c7634683852e31ea18ec1bd08a20c7446e468184da467a338c17701fe231a337c26d041d197629a840282c7058c3504655846e088a252c4a50bb9193624189508c97258c02546458e02190e1bf841a8c6715dc21a4065805a0192318c6d304da21a230fc2ef041d187614a8c7a8c2f0c8c41f46138056262a302c70b05a21a9a301c5f123d517fe01a898a8a870ee42a184c30939038612e80a904ae0a1407045fd87ae1fd22fcc5311062207437f84d3017610dc8b843a385120e8a17bc1fd075207ec1d782f702c117de0448ea487470a4c1d14473805a38f2198c4730a8a14fc19845d18c2a06a2239c4d908e6)) (q (ReplayFast.packedGroup 6 0x1552146c2791ce239ec16d8e5284f309e474282df1cad09e616c82d71cbd09de1d2831f02b1098e097808f087606ea12ad19703b9094623e848904bd0036006864a849f0034146424d801a0fba0ffc00d100907f600687d483f7003413b41f9801a1afa0f7c00d0d59076e00685c6837b00341d141a1801a150a0ccc00d0661065600682b8831b00343b6417b801a0dc20a3c00d04f10416006898481ef00340bd40f3801a255a077c00d123d038e006825481c300344ae40dd801a1e1206ac00d028d032600687928187003447e40b5801a098a059c00d1201012e006804a815f00342ea40ad801a0ee2055c00d05f9029e061898e814b023c21d80370a1a207a051c43709a101861138060814319f424e407d88721dfa038c2610c2204fa027c4d30a11003605385d30b92003429280a300e2013c03e842d10ce36f40508ce900d2076a03ec969014601c40278d070192323a038cd37014a003429280a703f207ec1d485c9011202340cc8195191e32f403889ef085201f41db8dd70dce27b2052cdb9012234da051cd0703fe07e401c80331ae607bc65e404f809e003405385d30b9234dc051842d1b7210ac4338535054a21cc6de8dd7197a19f441d40a3809e10dc408800c809f17242e980a7014610b4052854910161e3c0278dbd1a0e02ac65e81bd09a236d2055cd37014e341c2e985c90155013e3c785c90ba6029c051842d1a0e34dc0278cbd01570554142809d122e095a027c5c90ba6029c051842d086a1e3c052854910160034292804f1a0e0ea41d081bd013636d426c80b91ba619ec29b84d308c20ce409886b08147028c4b48db88147029c20a874d1a0e0dac69b400d801a323c0ff81fb234635640068c8f014e028c214886e8147029c215800d191e025443440a183fe07ec01391a31ab1003668380c9014236f40068db50b92174c053809f085a02746838d37037a32f40e880330112029420a84f1015e46440d680e119d202cc09882dd18d500360508dbd0b92174c053809f085a00341d483a10b7e0cac19c807d01dd0036683803b0b92174c053809f085a029469b8089001a1e2c1e08435082a097431080b5035a33a4098826f1ab217a46e784c70cee1af46b040a1814e341c2e985c90252035404f842d014606f46da803b09ba34dc044830701aa02b405040a3814e17242e980d5013e10b40518407014232f420a825d013a021c21a8621077a12442e08d370a9a02ac19580ad01ba33a4071806b05ee1fdc33989450209038e05385d30b92245a056c0a70ba6172401289171ab102ae6838cbd014e1054050825d01aa04a40598c6b01de00946ac80ad1b31028e05080d5014e1724051802510123562051c04f065603ba050c5c90ba6029c06a809f085a124468380a1002a026c2058d37197a013c0e8832b01c602aa050c5c90ba6029c06a809f085a341c09484910b9e17040ff81f903fa06840de8db509e600ec26e818d049a31ac05084d901e603dc0518045050a15246b9880b07ae1d9402e88e68143341c26e812903fe07ec21b84070d0e292c0508924849b17242e980a701aa027c21681bd03fe1f1a0c6c5c90ba6029c04f842d037a173c0ff81fd003a063463541a181aa341c0d080c9804a00746ac80c91b310686077832b04b103560538c8f01aa09340d0842b1a0e21a469b80930eb109362e480d5092217042a541a181aa323c24880a7009e02ac19580e3002a10ac43440e383f607f41c6815b05a212c405e8d9881ab25a464740ab83f607e44f381fd129a173c2e48ce9099e04e456740a7814e0ecc05380ab0a4a05a2055cd071b3202ac012801d1ab2032663580ad90e20ed2055c0ab197a029c69b8d07013a22e421b81a08157029c05283cd1a0e026c0de88b91086211c6da84370a4a11046de40a7879a02b403e8cbd04ba03246478d071b32049c2e081ff03f207ec2e98d3703a202ac47289df016606b46358ce9014e013c5608251049a219c5438dbd01aa04c416e845e814f366469b8d07079a02b403e8cbd03fe07440fc80ab11ca032464781fb13be029c2e6881d035a33a412e8127016631ac6dc808b0b821724292854b07fe04c421d80d91b6a2a1c12782dc8157341c1e680ad00fa32f469b81d1006636e40648c8f0116366409385c103fe07e42e484171b8e09bc6ac802509e2464405780ab1136038c1fd843d087623a46e58db50a9617b40a240af9a0e00cc1f88615015d02b60648c8f015a0f34683807d197a074469b40c983fe07ec06441a18ba20d0c0aa40ad815a11c2057c1d1034220bc22e40ad83fe07e40fd80ad13be02a447240ad83fe07e40fd80af015a23323ebc5350ba11f3626e83068eb3074465e44df89be0c1a238c1ff03f207ec53e89d50156237a052c0a51a0d117601981d10f99116e024807e87fb11c41e843cd9a0e17040ff81f9075217241d08339009e14942a788b900d610dc1428d991a6e375c19986df197a07bc1dac3011ae50ece1fe8c8e875f00dc3b942a5802e21a203ec09900f9041603e83b30742096c381873d054903be69b8cbd0ba2341a052c1271b3101f60ff81fd014a00fc0778105075e0f3403e43af83fe1f1c0524105820a0eec55d81da820b07fc0fc80a5007e03c414e85d3076612b40f783af076a116c22e87d704862aec6b0810510d607fc0fc81ef0eb1) (ReplayFast.packedGroup 6 0xd4433a87210d3e189437d83230156199415f815100ea1afa0a8c4850ad6128c3f9801506b504367e085e31fe1042627e851f0181035e2b585951d9d01b637d86c10cea1c8434f862506a20c8c17a806d0cca1102060c17102d6251c4a1892f12a602a62c384690ea60fea036c485100612b2005c6fb0e42189424286750d3e1b04191806d018215ac00580ad0b2e1c0c1a8841308fa082c17a400b8df61c8431284850cea1b0400583a706a212b4381863d0bb9002e36086750e421a7c312806d01822aec33a87210d3e1b6c28a851f0a4613f437d856b0c4a121436083230c1619fc37281570e062d6400580ab0c7e0f34256837d0c5a02a46138c2916962dfc5ec89bb148a3014566834f0552159c06b40a9842a07c40548a4f14a228bc49a8a01141a28fc4f2834d0552035e2348311056d02a60f98139133a27244e389af0ea21a3c1ff888a80170a9c16482bf0596035c10a800b17c62d3c4e38b2b124e293c18c805f01520d2c09c84a880171d4c347888711122234315877d0972042449a8a0113ee28340fa834d0632002c1bb8a50821304e44ce89711192258405484770219035e61386eb18522d2c5908b7f137629143a9834d06320ddc3e8807281830c8c33a86bf12ee0dfc1a880ab0cca177403ac6b9082616ec322406d8e4219d434f86c106460aac27e806d0d7e2024209406d855616ac2d384fd0d820bc409a86fb0e42189424286750d3e0c8c305867f0dca15ac05685970b32164c0368c27159a30a434788811f0a104c355837880db121427e856b015a15142c985990b8e16c42d583230cea19fc37285070a1601b4347888911161df424f842d013e073403a8151018225c44a589af1192035c157810880eb28bc2ee836909c501b61918be3169e271c27183f502a201d40268a4f00da249a155c8050d820bcc17881350df61c8431284850cea1a7c191860b0cfe1b94408856b015a148c28a86db097617740ab87030a96102c25184290c5a17bc332864103061b9c055836506fa06cc0f882158ac2157c52741f1835e12e20d9cb7f03e2309c5668c29164226ec5a582ab069a164418c8214835f20cc41c8f8511161a3c56981b31881055e3908625035e18f40ab48118d820bc439086250cea1a7c19186bf12ee0dfc05586650836202635c85dc900b1bec3908625090a19d434f85bb100a1ba435f48058b7616e437d87210c4a12143eac6750d3e1b041918545085a104c19682bf0fe51f1e2f884ef07b5153e2c984f90b86153a34dc12d0a621a6a286c50d09411eae2a3840c8f3310f43cc85cc89bf04a426f47938aba0b6c16c8eaa8f1f17c43c6c3bd12dd1e1604d804702f51db604b81030846223c06540b5868a02d43f9475d85e6057a3acc78d2085114e2de845280e3007c0bb811d00e1088602485f504411d361df89728e8700843ae422f845208bc7c447399ec61ce47b6473f9fd21cfc7f04371845e0dc239fc4b31ec11ce626d8f6483e307c40fa89488dd707dc0f988d687d3004c2ec83e88dd31cfc3a18413075a12b2229c4530c9d1b9e16482428d9739cc830822d208508ae72e822b1ca508563a882148d8f439c2f1905a8abb3b642ae8ee686f30de436544f38b7a172c27946bf8cea1ce235ec40d03fa02ea358c1290dd11ab6179919f0f6a208c352406d855e01b2351c08923311a3638985ed001e0f6c1ee840e8d0f175c35243f58cf217742f883f4890315c405640ed890203b2333c4db092919461af8182853f149423a428f853e0a3c0fdd1d303f518a61508224854b0eec024801a83f707ec17680aa819f033c1528628829b053408b864b890e189a310c7f1085209fc0658457029a189a2eac5d51cb2007475845d58046007c71a45d38f563d0a17bc08705ed173e08f81251ec9102620485cd811e220a0c3c09b030d17262e585c30859066604b81988b8f165423d80ac8b830994055837f0706096a064c2bb075a0e7c06445a5812e06522c7c51b0dd513a61f3806488e317ac23844678fe61b1c43087f0857b19ec23384a10a7613a405641e1811a074426e81e081db03b415e458d8bda113c059457b84de1ad42aac25904ae083c47a82bb0799150e39e825f0c9e199c3df448b91ea093c12b43ed825604bc815415b8af2056a040c09d032901ee040807b09160fb2287c65308be06fa1adc35b02b51436224815a8a07151c23344fb825a022400e83f087df04a43514107870a0fba036c06d0152041a23ec2c9065a20da238c73d0ca106f602081bc88c71654231446d86720dec12b445f87060f8a1cbc2d705b640321cac35701550e4e1c98395072e05f627d817c86a70d4c220c337015510ae33b84c7097504061a7810087ff1634234884e87f707cc2b3850300e50fce0f8846d01ae163c03743ef8b4a07a21eec571090602b21ebc487014d0b861eb816505c10f5e539816b12710f361a8837b01550ee609787e523161d1c16784970d1a1bba1dac12d060d0ece2878229045e425a1d4cf77045a3dfa115c22b1ca90e8e84f85e320850e867e485e31ff10e364d4905e85bf0b7c757437186e20b5c16f90de86e33e9c16c8f8e86c704bc16743438cda17e2086c05d02190cc62ca83dc85fb005400780bb0bae128217bc11f004606b422e42b9887a0fcc202423b83de01fa11cc239047602aa152c57b06c6))) (q (q (ReplayFast.packedGroup 6 0x20a48b284dd0ec2055c1848305028e059c1b590d282cf004480f901322be1484812415780621374414805522ca1d8409c8147802a0c4c2cc8399108a07a414c825a827320c409c814706d6434c18090ae828f408c1809018827320a48b288310022046c29081392072457c81d413986d614a47a7872d2269036e36686c5088e13cc2cf85150159015e4148eb5023600c426e8057039e05cc0bb91650ec23e5a02bc82922ca028c02b80311062046c02a85491052459426e87611d6a3e5c0bb8173018a04e406d84d0827320a401884dd22ca1d847a040df8bce3d0a02bc0311052459426e876100ae0c048614057806220a48b284dd0ec2427a02ac8291d6a046c01884dd22ca015c09c84af00aa05cc0e783c9087e10dc00e80210ec212448618305060204cc77780df1e363ca4008910f051e3d0206fc0c5213d015e4149165006213748b08eb5002200540a3815101be42443b283c900ae015421b8213132e0a140e781d101f703ec79840df81be054400e882922ca00c426e8761060218c477040df82a2051c010800309ba20a400c80df060a0c04825882d209a0ccc29681cf03c23c5c14e80110236005407d843708ae06ec82340df8042458475a91650062004400a90410eca0f2402b8055086e084c4cb828501be073c07d8f1882a317bc00884aa828f20a48b2803109ba1d8400f8f751052459401884dd0ec200840a390090bde00748b280310ec200441488ecb0c5207ea0a3c82909ba40548b08eb522ca00c4008811b002a1d941e4805700aa10dc109817306020a140e780df01f63c4209cc82922ca00c426e87612215045620b808b0a5e45fa084c59b0b3a195a080c0270b09036623f865681af123432540c1807a095202cc059015902a67c584b32181029e2f4914a81071e4c2ae82df1da101ce7ec8303200100fe292916c801719d439086c10d3e0c8c0058359007e0b1405583370e4219d4060406f8b3a190a02cc7070b2e1c0a01fc7210c461b0400583590cea1a7c191860b0cfe1b940b884130f8a185c39b85cb0b7613f40e680d7021201bc214831b007e016403980a90c5a241c20d4073920e02ba02cc31b044e020c02c810103ea017c0538115028e01cc2c3846902a203644944073948601cc60e40d983ea161c0a88a5b1716158409c80d90725051e5268c3900e706e426a8072822b248c5248c2b184a301c23b87530229029e02f80a68203089c04181f108ee040449989bd137e26ec4d68757022b161c1fd410188ee07dc08a89cb138604044d9411580ba029e3038e8c80b30c6c02c81f1133626944ce89a1133207dc0ce403f8586029c08a80ab007e026c1c280fa80df1b0433a87210d3e0c8c00585cb0b86055c216837f028d01660fa831b033e01641c281e880b301645ed890f17b22f445ee8b6715661d5c2b3806e80b3158409c805912262f7c5f48bd316da2ae43a9806f86ea059c1f940598eae016447b890d11c611ac1ba80df122207d42c3816700dd016615a831900b212dc23c817c833f234c5198a2b145e28d4516819d88f204062c381ae8153085405488ed16262c2c5878b070ace0672054c0a903e611dc3a9810107f6222449e819f164e161c58d40a991e223bc05488f2842b27cc4f888cf13ea27dc4fd858708d207dc0a841f396462cac58f8b2f0ac206762c3819c83e3232445f88c5118602a446541098e4205c436086750d3e185c19184130c460424383840702af1b0400583590cea1c8434f83230b9209fc17a84bb02ad04260e686750e421a7c360832302e2104c2dd810906fe106c32485dc839b002c13487210cea1c0c360800b06b21a7c191844082e31c84360800b06b219d434f832302e202ac3a083370e0506ce115822f075106be27f81518ea6157c0a8417184d2002a084c6c1001619d4390869f0646005c08441578e0e1c0c2cb854b0b8617142b584130c461cf416284ac82a316b42b2868e82130d6413480ab066e1c0c12d80d78706012a060c7030e8a1d0425685cb082501b62b585930159002e33a87210d3e002c03683bf077613dc28a89a70d761afa036c06d00160efc1de86fb018215ac2a540c18016005c37d87210c4a121433a869f0d820c8c35f897706a20dfc0558665094501b600585d90df61c8431284850cea1a7c36083230b7601b4366841280eb1ffc0b8816b125d002e37d80750d7e15ac00587210c4a12143ea80ac80172aec37d80750d7e1b0439086750e060d4400584910c4a121434f83230c1619fc37284fd0a46147c28a86db0212005419d84a301ae18b433285ef0c8202ac1b2837d026604d4179824302a203040d98215035e12f20a8cfd51fd604361818fcc821319d4390869f0df601d435f86c10e06002c1a884910c4a0c8c08482f504160b2422041098a4616ec2b5854b08520d6a03ac6fb0e42189424286750d3e1b0403a856b0b2e02b436d81570bb901d637d87210c4a1214191867512ee0d441bf80ab0cca01b44048644801719d400585dc80db16ec374400b8e4219d434f800b0e0e1c0c35c8156801719d4390869f0c4a1bec242800b0a461f1435c832d0d7e0afc2b580ad0a8a1fcc216400b8016134c33a806d09761b0417983510e421a7c31286fb090a0c8c30586e500ea0e7c1bf837d065a18fc35f84130ad616ec2a584290306042408640758d82) (ReplayFast.packedGroup 6 0x13bc22f40ad831a02b47f1418d889e0c4a056c15d0a8214ec05684e7094219dc145416b8f6643fa084cfe100db113c089816b00da06dc84e8301218101b60898109089e10840c6806d06250636089816b0a2613ac3979105061242720b5c105089e17b40c683df0e26144c27784ed02ce103429d816b0159059e2128166831b094422787f102ba17b43c2800f0092010c26c840f0a8214ec1cc8421015a139c17284a106b619dc071824505f60e44170818d0d95094622785ed0fd2051c00784d9081e0db42a08167884202b20a3c44f0bda0f7c38984ed0936051c20641138226041422785ed02ce103c206800f012e150429d83df0e26144c277825102d712242874167820a057422785ed02d61c4c1ed800f090613642a08147057a059c327416b820a113c2f684ef09da139c0b587cb001e136403681cd890a143a0b5c3d30b19044e22781130625059e22f83e30ca60e7c3df4113821215ac08285ed0a9a165c2294109889e22e2082c15d089e1e14082858d001e01240ca84d9081e149408481131fc2059c3f88eed1f2a40ac17b8f3e82cf073489f83092169044e0b582b5089e0574082858d001e06540b385ed09b214fc2a2840f04be02b417285250572010c0148785077a09e43f8871f02260adc7898e431e8e3a8c27d918b0b6d0ade2ea82b71cde1dc43388ec8856f023417b84df105a3bda13cc16b056a0424227858d001e13642078525008600a43c281cd1d1e445c7a1902f003e09e20b5c2b5089e0574082858d001e06540b381090bda136429f8545081e097c05682e50a4a1e141cc804300523e6472c8f031ee21fc404681d102261754758854901fe20c4460816b09310ad60ae81051ec2113c0ae81050b1a003c0ca816709b2149415a871f106216dc7f442b5808601247d98e670ed21d2c7e641098c16113c2c6800f09b215140ae8195081e097c2f6810884f3023426f425f8bda172c242848304be13d41ed4251815a10d42c9840c831b0dc413c41678246059c0948f58830744240bdc5e12229057600a801102f5041622785ed077a0414207840d001e151429f83df0e26144c0568489056e06fa0adc15b004a0074739415b9da6008471a4105889e04143f8844f0bda041404b84d906ce04261de82b70c9d04162f6844f02ba04140ad8109001e0ae426c853f06b5056e1908314821304140ae844f0e26060c224815b06b504160ae844f0bda010c0c683df0e26041428984830306059408480ad084a073427a41098bda16e422c81090b3a0d6c21a86650c361c1419083cc82bb0574128815f06be0d542df4251874a113c2f687e903320ae41ef871303061eac20686bd0ad2094426684e305690ae62f6844f0fd20afa0aec44f0bda05743f482b9057f003c0ca836d0e3e133215cc5ed02ba113c3f481990e260ef40c187ab081a15a464341838bda0f7c3f48483020a051c2b884ed0b3a10d435f84cc82bb113c0ae815f05ca06640e581830af21032119c233046a02aa15bc6f90bb90ad633a87230d410abe81685df205d0aae2f3913a8553177c77842a78a520dba14fc5df1ddd0a6626d86f6851f3f8c145c5e11fd1012e145829900960f3438642898122023c74e4269811e1dca130c12f04ab136c1b0424389a60a7a0f4c12503d108ee1bd8394845f0eec5ca422b84e2025412c4113890e044a110c2390fd908561de87fc8427115405641fd803e39e20fdc08d0056007c4c5850480a702340198052807307f401c81fa83fb07f4785802f1c7507f601a803303f902ee42687df0b4602ea0fec02b1cc907ee019802d1c7d07e620b8023033d07de0108e6683eb0a4c055419d860206720a0c2610c2205020f9c5310dbd031618980c5108a019a0f8c50d02bd07a6046845c83cb15d40054139823e04e20e7c44f0d1907362f58542837717bc31441b984d617020d7c43d0811069604782b8833f04b41a4417d825a0b8a0b9c0910cb905c600b8554828304740a040e7806a039a080c135020105be1de876c82cf04b42e741658cfa140a0b0c0310ec1055e071823a828f14641ee4007800e05ba09cc02303c9045e33a864481f71fbc0fc40d58d92167436240a38512208202fc94f0441015e07181ef003501564149165014600c4414916509ba1d84816883102360154294813910523ad401884dd00be015c0b981cf01aa0c0407d87f10c62045c0628f430bce3c6a08bd0a10bce410a07dcedf018a3a8a06ac05f02723b943f88631218a179c827405f806220c408d80550a9220a48b284dd0ec2462c27d808b207200c48c584fb02e200c4418811b00aa1524043918b09f6405478981470189015e018882922ca13743b080572059016e2f3902e80af055c02a84dd105245848b288310062004408d80150a52015c3b2830100be084c14280fa80af20c408d80550a5204e40ab817500ae00c42a484dd0cda20ac3dc882922ca01341e08491062622e4292816702ca035425781a506c6016c02f81ab05a205840be88e714e6121c1eb82c7022e083c0628244833b0c14853417d89e607f206ac16502ea013419581930b7e0f5c18d88cd00ea016c06a89dc82cf42440628f308273059c01880551052459426e8761027105c6180901c82cf055c01880550612137441491651062046c182816706d614a484980c51e65055e018883100aa)) (q (ReplayFast.packedGroup 6 0x1d1c1a0418d8bea19ec0ef4007864a001c0c6830d0bea118a186c5e11e8d06367a08007861a00ac1928007031a00cc2fa865509050636019818c800f17d400386551d190c3619285f5061a118c1b084b50bbe12dc2f09152896f023c2a4881d0d0617848a7843d0efe40fa1b0c5f50776052c1b085e30bc2423a244c48920d50d860478549103a1a0c25b843d06c112de2f085e321110d863bf82e4861b0c942fa800708c612dc18685e522990c3625b808f0a922074134830d0d06442a186c85b087a0c343bf903d0e620d8225bd109096b01242fa87ef04de1a0c3d88698864b0c9479444a3844e1ad2192c4a3064a12be2f887e0895312ac84f4325a1220c947e644a3894600cc7e644a38746128c84f808f0a922074252871f095212ae2ef90a089531c84851830d082a23fa252c49b213d128e848909f0936128c2f690a72152428c21e83cf2029128e33b81de8937178485244878bc6427a23ecfcb02563eba1b0c60f0c6d0c968548f29090e40520fdc12103f5025e0438096862300d41b0412982520c4213bc32504ed0f5e04c83d68663164c198406d892201b217dc11f05f5051e0968146857f15a415f42b5877e0ad2235c3bf09490a26045828888c70efc0a542418776090216cc16f0c4107c60478798836f04c40f8400788fa126c84f90c3000e13bc2358fe2800f01242fa83f9036e25fc231843705b201a41729111012214d4199877f0f2e206430a87e5000e0b3c7e182d71ecd0b661729111012214d4199877f0f2e206430a87e5000e0b3c7e182d91fed11f624f847d1fad127e09582e489371a0c2f683bf209217a40a590b889270244246c5350f2d12262f49122890f0ccc3eb44859e8210f48854473806611ca241c7751ccd1166048812d08b1120604c825a88ff009c2f185b288fb0494172447b808e1cea237c09113062174405803d08720bdc8af87970fb611bc2bf85270a0213943ab87510c6d11e62b884ce88ef136c26e8fea85fb0bf4257417f8df61bcc20a865902fd11d62f490c880df25dc03786be88db11a4235c305221d11a61818ff888bf10e4368445d88721e5a22cc549103a1b4222bc4d30e4d0c3621e830c88ab10e418c424380d2090c21540c18fea03043e984d322e6118429285cc81b31cf42f580d908e1114e1828392889f17a47f4444986023f9a216c52503610c5633e831488530c047f044258bc63fba210c3011fbd106e021801b012a3b0a16ece8305ba3b92206c5e31d35102e09685310b6910261dd91bc880f178c78244018bc63d3a0f2c67503c90ffe2f38ef087f7105c0cf43f7a1920fd61808fe887e7178c88643eb8bd243da1f2d1bf0fe90f56048808d0bed0da61d9904e845b166c1ea8464833300743c44097806a007407f83e7045a018a036c7a90cfa025c0368369034206621f1d027020a40c21f0c12f07bf048c0948f5e87bb178c7ba43db8bc63b2a1ecc5e31e2907060e0908687af21f405580dd10410f4e1bf83cd860641a218ec5f106390f2e7e185e11f8d0f2679285e11e3d0ea61d483b786fe0eca1dacf1f0bbe3c821d9c3011f790ea61bf904e874f1e5484043a5a0c21784833439b8bce3f921ccc5df1fc90e5e86285df21850e562f190c28727178c7f142ab8bc60aaa1c2c5e31f2d0e0e2f1910e86ff178c86185e306023f8a1bec5e922050dee098808086f3178c77743778256047c78043758112023475341dd8bd607721b8c4b10ccd0dbe26d83b486d7179c74743698be21d6a1acc5e306b10d9e2f185e722110d962f18f4086c302342fe435f8bd23a4a1aec5e91e8d0d6e01780351c850d660128eee86971f048744229811a08a218bc0251dd907662f190fc8333151c0cc8317026e07642dd834a86af04ac08f81251ebd06862eb854706ae13644bd83d5089a06821abc4e7097d0d3e2f190e6869b0f2c24e434b88360e6c1bf84b4845308a43a186d48693026414e8256834b0a1c0d2433b8086071201fc069007e10aa196c08b1d91087e125821e817302e426d8fb48647136c1594239852608e201fc4d3007d0c86297879685bf1e5c16f830686370b7c45b43198a6e1e443cb43158a7a1312188c03b0f9907768b091650e7a00f40ee828503ce0f6432b42fd8cbe019217dc11d02423ec216ec09505b90bde4c18400801310e400442f58bc640b2178c5e920650b9681685e320050b8e258800a85bf10dc1f240c1887e0a1c060423f85ce08fa165c53d09850b1e208897b0c650b163948306858711ec24042bf8936124a15ec5e321e102fe05f82bd226210ec89542bd887e10f489342b985ae1e9215bc52f0a6a408215ac5ef0295045e35f85a1022d09e6137870c82870d5c0a1425f86660b3a109c44b042509462eb825108260e94191892084a3175c343869f06ba0eda0bcc04308a21134203842902ce0fac1f085d7093a14740bc415d8e0e01bc38041138b26166c206410989ba11d2082c06d092204140ae844f0bda01fc45c8313008615ac08984210211070e0e1846c839f178c74641cd9d1e177c74641bf9fc606362f18fbc828f04bc0948fb0821315342dd859307ee0f6a056c397076501b60368109015a113c2f687e9028e003c26c85410936073a056c105089e17b405685bd031a1f2c3e3800f039a103a0c6c5bd020a113c2f684830912103c32981bf05fa) (ReplayFast.packedGroup 6 0x46cc27a4229838e001c30e90a6842f1ef477841c78606071a0d0c1a1221507ae1548eee838f001c1dd81c70c3a026484f85e300ae410a0e3c0070c3a12a2080c01b02620402037c21700dd06ce164885880e701cc88541a18bc641920c6c1211eb105e61cc8fe2821b0e0c8344083810641aa03acf0d060a3d22003c0750f1e001c08690cb09de3f52086c10d214e0c047f5410d833a0432003c0070bea0d8423184b50305055687885df21e500e687885e121ed001e01c800702aa041482e4155800e00e4082840907d5020e2f191108073120c041803900db0ecc8214039810600e422490a280730fcc0368131010600e42488155023605e401a818d060216bc0508fb2831b0c0427d4179a02a3f343ac8f87011a0ccc01982b880db0fcc0c6808300da068403f804303663f347d981791ccd06ce0d98301202906ce1998301060a174421690a68343068403f804303ed068603f830106750636041803902a905e6095822882ab42a409cc3011fd9020e0368083209e17d46b0867708e902b62f491548107020c03685f51ac219dc1ae4083810604ec33b8324810701b404185f5060a1e3483440a185ae023419987a4810701b422d8131010601242fa8d6118f602cc33b8285086e055417840838bea35842f486770aad01b603680070106414482383011f7d020e00382bc80eb001c85f8075000e3f7a03ac06d000e0c0484d406d800e063485f80071fbe0c1487c4039892219f403683090752151c1b0841b002a04c426c8981108e1ea40f5844d045a0684050842709620db41618435038e14740bc803900ea16a47608fbb1f5e04e47e94075848a0b841c8807503660a3404181ad0159106e0408309800e0d8420d80070776180c18442a59dd6009482e406d80da0a941b086a9000e0c2420dc3a91f9d0c2618490b3060a424a152c00700da0a941d4909a86130dfc83d83091f7d0516266847e824b04947cb40738bc2446a003c073000e17c40a243b7876e007c0118e32876f395c00e8eae82bf3ab400e8e54800f0edc0af80071f16009c011904f0c623b921dbc00702be0edc2be800702be0edc080841b0e6a0672280ceef00463e5a27fcef700463e7a27bcf8700463b7a1dbc631000e057c27b83b70eb113ee7de80271ec113d683480271f3d057e27a84ff09f6057c25e44ff89ea13ec0af828f083613d439a84fb02be0c0425244fda21e178489044fb8c6213d627a84f70752424227bc36100e513d6039867d0276106c02181310776071400383b709c7410c0128ede8837001c20d85d50c62139a20dc131000e0eec2718fd5098a432c20d84ef86124242271c4e30c6213ba279c0b5214113be039867d000e0eec8f681a506021392276c5e11ddd138e00384e3076e135409883bb0836056a0fbc1f71f7901ce03981df8cf617c40ef44eb9cfe007c7c344e789c21e82272ce7f003a3b7a080c58102023ac2271d04f00423a0a26ac763208501ce0398f0d00e6135479483011e61137e751801d1c8513562fa8463067d134672180211e3511f623e8021004a38b223ece3d003a3a7a039c0731faa01cc23480731f9a17d423e8fe2899b007c0118e2e88ff394400e8ea8834b3b0c00e8e6680e701cc23f84cd0e6a424486690cb2186407429a81a5218e178420490c882bf057c8cf44cd899a11fc03980071d06007c7c590c30bbe178486286d32191133623f8007098b3a0c00e8ee488ff0c0423f415f8262131c03482f30ca2057a261d1170bbe443a25fc26f030512ee74785e51d2512de25b8e390046398225bc01d003e3ae223fc07308fe0c1439a90a688ff0c1474a80070776007400f8f9f214e3bdc098841b80920712152c095054901ce00380731f7a1244013802500420eec73385af083501ce0038073060211fc184905888ff0c0423f4073800e01cc827847f89220084012847f05b901ce0398007096e41ac17281d1066614d43b78305087a422a25bc3bb004a009c19d84b71df20d1c7d044b785ca074419985350ede0c1421e911c86770124021876280e7001c2488073060215648278021004a0b72039c683000e0eec3ac9043026200943b1833b1dbd001e00380731e19047608e8f02867f3d1c143c5e11e81001e003830100e63cc20d7c7c302f63d4a039c073095e06bc25d8fea835f001c0d78309000d06c6106856d041d06be1818fd481cf3fe42ef8ffa80e701cc07384b70be219ec277808f000e00d47f3843d050e12fc08d81b10a4a0cfc0d744bf8f2e3fb429a8fb283071f0c0c144b781ce3f54073800708d30c0c7f54073896e039c7ea8073081319dc2044073800e039c03985e108d109a67f485e51fc9039e26184bf000e12ec134811b0362149407390c684d319ec27785f1006a09a442d90c7087a0a1c29c44c38602001a25fc4b7097512f686485e1218512ee00383010612432a25cd0c90bca431225bc3bb12e5029e83485e3014d070639583670381120e861844f8bc6413a1f9c3651e350f2e0458e9e87930e940b6c5e907e5039e0b680e686bb113c1e5432586ba0f22092c5e11f39001e1928125000d0d5e1ab8f6e824b3f54092901c864b001c1928483000e04ac0938fb68907049c2fa847d8bc2118c7f44325a122001c093847c800f0c9400383618bea05161dd8144800f0c940c68006868314d43bf83331032)))) (q (q (q (ReplayFast.packedGroup 6 0x10e401080310631094e74b911f006200fa057c04320dd029e24180a708a60e0a053c067000e0dca033c61d00cd026e372839080cf0cc4151809b065e029c1be8067066e0f5c14a88af015d029e04d82a30799026e198829504a6175c03383370e5a07041eb831f0136029c83485e922420bac09940a781360704198872d088a029a04dc09b0d8d111622480ae81370a541988067066e07041eb84db0f3e026c45782e5054601b422280af852a019c19b83d7063e094c2eb82eb015d026e151806d066204cc04d816c889302643ce916685d70bac43a444581a208442f485e322661b5c2ad40af852a019c19b83d7063e026412985d7113a1c8435080af04390f4e0108e8a879b0aac197416780423a2204dc00b0992132c0b3854501350e36894912f22863e947fa914708720244013860c86630e3415482a3071a0cc21ccc04321050e3630e837301060d3c241872d0546068417a844907050dce15184b486630764197c37320d90c7e193821c863b1b8c0b642ffa19e1e9c7ed42c585ae097a125c5f3083e05b2110c3e1092e111439f40af863e092c05782ff05921bca021c62d0085086634d82e4808712d402182190441017e02485f500be0b243d842198e9e0e92023d0730bc21d3c83c404380da010c003905a8087120c25a8047033a400c835804320be3dec197904320ce0c0c25190688087400c8358219096a011c021819d0bea31ec0598285086e417c19985331e361b7c7de4219896a011c0ce831d0c3a0f348214047a09e417c02383d320d6400c27383331e361edc7318f5b027b023419985330056184c35783f110621f9c30a813d0431011e827906b096a011c1e98187101a0b9419982a909ce187482e80911ce6410c01783f102fa0b1425883990719061e0238451030e0cc43fd413d834e04f412f44b580da416a251c5f10dc5084e015821289030a1421b821288df146c3614429827a069a036c373209e10a41e483bf029617cc03643cb82560c042374191856606443cb433d811e0f2a110c06d209d06f604a833d037a096c19b822088cf119c0e0416982d20c4c4bd891508c91126097844886e7419482784271f7a120482f84a306e64172251cf1b007610fc26e8301208617cc09391890a4a0f0404e831312f611942cd85a1094641ac33c86cc894714cc8014485803a3b52240cfbd084e1cb41809042870f01141c3447f811600743cb4213810e084a218c59508621532213c4271f7911d621c845888af022418444498a660ccc31a442d86660a6a214cfbd209e109e1829068849b0934230437388723ef4358837320d612c41e4800b0381106e01b843f0a6d0f4e1e9905302463de21fec5310211084e00e83fc8137026c10984d886130074184426784ce0862204c12b025e401a1d9c33307650fce21f808707dd0f4e090812f1ef90f3e370821886df02241b743b38a661a8a1b7c53306dd0e9e21f808d0fb5059e04d821302ce103a184c03107ce14220e7c1cf0092121a0e7c3a3039e023c2f1861d1e81073e0e782a9025e0c242f88021074e00b41c943a7858a14bc1d0c39107450d0e1a1825e8733175c302430987060c0c18442c5858a1e5a184c3a30d0618742f1839103420c24172439182da1d3c04141cf87f20b740e7419d833a0b7480e436185560e9a16ec2dd033a0c047d942df81ba120216ec2dd033a405216ec19d0e6a0b92114c52f05bd06760ce90bf045206742104229833a0af484d873520b9067616e819d077608a424182dd85ba06741dd873505720b842544341a216177c88942e1860205e216ec19d0c3a0f241d1824107a50ae60f7818a833b06741a082e105723cc439a909106c2431c2f68035218604b40488043009a17842fc90c90a9207bc38a828d05b90d8643b881522c20d821a0c2b9072d0b8615c800721810b0e19591610aa6081215cc043033a0ae4170834105860e4402185f10bf219b41dd91eb06020624168825f1fd90e462f883bb23d614c479490a9066617e4335829b1f990b0e161839106063d221c8c2c300860e442f685f90bfe0c0c05a84ff0e2a13f21c8c399103a21dc1c843998eee0d841c8c30322390d8625187f48587010c79490a70586428c2f6860b0a6217e433584a50e3e13cc85487151dbe0ccc3c08f86858714c409582c310ee42a440c84a523161eb4005434185c20e442e983410776074c0c143418be20d840c186730732177c888848506810e668899119087a0d0622b834087230ae4254836d8606130a1b0c3bb1576060a170c2b9000e0b8484e432d8bc2440a170c00708510ae639a819d800e0ae440b82e1090601b41b0819d07e617c402185f90cd60cb20cec19d07250d86003833ba18210a484e42e1800e0ae440b80430bea0b84835905f209e3c6c19985f90cd60a6c7de42e1800e0ae440b82e1090617d402185f90cd60fcc196c08306660a6c1c94309a21e0b0c7a042e1800e0762161c43d079d0ae615c85f107760b0a15cc2b909050b0e55d83c885730ae483483c90e9e0c0c82142b986fe121c3a783c88553001c87e85e320bd01be037800a84bf04ac12f41df8bbe40b2003c1df000d0a360118f8a838f06b403840e781220cb2003c1c701ce0eec00382298132015c1cb41c78906039e00380990776071c114828d0602015c073428d8452071c18083a0848b) (ReplayFast.packedGroup 6 0x59e09585e900523e74050912282c3399c3c48fe2825304ac04683f10c2215443f3898b106210fc04f80e583aa0392093c08d087e0aac1f7839a813f440c1f782210e7e0c7c7b5405d824e0632028c01900a2017409482e502ce056c0b0809f07a505862688531021207da094c021017f0f040ad82b106d5017602e82e4813f0efc1a3405d80ba027c04680bb8122100204fc01900ba022404683c11d460ac42e9405d8032017404f8365025614a440e80bb0579027e02e80510032027c1b240ad83aa066a04fc521025614a42f4880b013e02b4206911b0856134c0b0910a815b10fc20d84d3085602fa04fc12b075e1f9c12f82d3013a1484108809f220204ac19983af006e0fc430a8529106221fc299869700ee098426b81a903ae0c2c30c8895235e1bc204fc12b075e1f9c12f82d505a600dc278919110b614a42f385e3013e0a1411285f301c901760568f4b015a01740958051003204a4098819710da3d120cbc40105d6390a094c1290a423d12094c12b1e7a390c01880631e7d02b602e8051003204a40cb81cf015a0ad41299138815b148405641cfa1f6102c88341978256106c2698197006e04ac87d8063220d04a600c80510252073a0f8c3eb08160df20e7c12b0a4217a40e7911b0856134c15990f4839f1484880803721ea10ec22c4129803201442f4812b0836134c01b8129026210ac0dac45521ed04a60958529103a076422f82bc80bb04ac028801902523d2c04e837b00ba0ef44a2854903373cfc1308f4882a700c471d41298a42014400c85e90252447c09585290836134c0a98197885612220a9c037013a04f61de9123220e075413091248253027409580370a520ef41bd85e3128a037a076c37d04c24482072c5e301bf443c13090fc819b098474a40bfa21a1e24749405189c201441c240bb88761dfa04fc037087e18e431d80e50e66066a028c0510032027c05d83d900320f0404884010bc6037c15883748177023417a40b38a6a1e0204fc09b00ba04841f887e5058a0f6204dc121006e02841724071806e00c47274051810613840284063812214c422e405180a20d9202ec0311c85014624f852105ca014400c808d013617cc02e8071060a018a02ec5f30aa21f9c294880b011a00dc1e082d70bd2178c167832b013e02fc40f805d002a02cc05d8319057902ee0f2836081670df418c83ea80bb0b5c01b808d09e246442a887cf04b2096c12e82850406014c072805d1cd5027e2f985d900d60a4c15683610fee44f2029c037011a13c48c88589060a014c21f91368137014404d81531f29026e00c8051013600dc04684f1232215443f38529103a0b5c2f48153059e0cac1128285013e0794155409fa25a07c48a040639ece39440318f68813717a41de81530eb62aec7f98305228901c67d48fad1cc2018e21f878880a3006402882e50816018c212808d09ba04a420d8197059a3a640388fa280c71244099807e80a3124409982e50032154420587e706c60b5c03f8f92808f023426e830508363eb2021c3bf05b900660e7905b039e413c0e780190086026c8354043839e0064023868300a23c8c02180cd0769014602881cf0032011c3418007021620342fa82e50552018c04f8049016604d406680bb0bea012409e805f01d904f683b8fc50bf219ac21640ed811a0ccc09780490bea03b418d83430bf221dc21e887f0cd620643bc86ef034e0ee4187855f0db103b67df907520e6074432d8ad6816704bc02183cd03fa04f473c4051839e01240238f1b0bea02cc226843718f60a140768063003206d41c0805081db046c10a40518bea01240598c7b01da0a4c08280070432107482f8fbd0672400c34b81d10666014447042198086139c1cc83cd027a402a023c1cf008e018c04dc19d009217d40038c7b01660a1421b8fbd1e36400c348905e80c7073c00c906a808f1a0c00381cf0812018c0e7809b05520cf402485f505ca17e463d828504320a0c23e804704510a0e33582e506660aa429786130536007475f42199c7a39e421e81b48137018c0e7809b05523c741eb82e50d2e3efa04dc0490bea31ec0598285086e06d478d85f5009202cc21b8c7b050a001c04d8ed71d8a14cc19986df1d7d06d60038e771c7a39b429983330dbe398a031c007039e006479390851dba39f410c908d020a41f4015801d025e01243b3822705ca018c0da82828433001c842812f003a001c842809b043241f218dc52f22e6463418d8404838719dc26381b6819b02540518275068a070c066424d8cee09343f541cf839e0d3a16ec13103d905460a8807e84cf023413341cf839e120a04dc02b009217d404d41cf86ca0b740e740638056018a0e7c211039e0af2031c08700c50b7600381d905ba0064012831d020a447c1f186971fcd0c762fa8049016610dc63d82850422178c1d0831d070640b4199853308850b762338378813731ec24080b280c703fc031404788e63c2200cc483008e026c00c8945084d07f602181fd0799011e04d905b1e36116c15482dd0776012422d81c502b601242fa82e51ce6184c2fc804687af121473a43cd80863e021c8c5df1ea1026e04d834e83f712cc0fd4033806600b47224373804a3b0a0a0c2d702810cde2f3858a814f1cb40534331804a3be2197c1a107060e4c21c860c863f04ac16b890a85d7)) (q (ReplayFast.packedGroup 6 0xc0402b91b701320a2c81690f122163d041f2845e81db0b643f880cb125a04da072c32d21f9036623880d90ac5037e2ef90e8817f179487440bb85ce02ec10580c9049102ee13281b906a61f22057c173014f1c5c12f4069811201a2025c04b04ad028e00e81148143001c0c3408f80ba023a019c03b0065027e03680ae812b0efc8d940838bbe05ea03cc079000101fe053800080ef0fe40ce406780ce000202dc571086901061b4804080a704b413340418002410a013c5bd08690096331864712a100660448f12801300247234001890600640008f1a8033009400c800100da0ad41d240258002009400c906b20be009c82e826309ba3ef2013c01900020094013806d02a201040ad88250381010e01b8052804f41ac7de86972005009600c800100da21b4012801900020b9482f905d0a6204247de40258032000403685ef077a2aec1d2402185b607ea000c365072a0064010804300fe000415e83bf0922010401282e500b60d1c21d802700823e8429a8333038a1dbc0e885ae80b7009c1df84910082025402d81c501460912012c3590085000603f80190002076415e808304c613741c9400589ba01da000c1c100320084021807f004a209403f80190042010c012805b03820064010804300fe009400280030002027c21d80a1220209d43f9828502fe0df2050c019008610ec00087f3068a0a1419582e503e614c48ab8fea813f43bc87a90f9087e136c29584b100160faa02dc5f30379009618b8025013e0a9421d80050002028477b8945002e21f402d40a189b617a429582e31de9027e01283fe80ff010c0108019013e010424883bd004e0f0404e807f02020ac419b409f813e010c00c80bb0782028205dc02506620c5c764833303c20dca051c3050b5d027e1de804300320f044a2809f01430ac41b3409f804a3bdc18283728087010c1b2409b87be4302043d0c1025a4072021c483093e010a02dc5f3010d010e04d805b0136010c00c80a1057a0efc125832e8137008404d80410a41026e0218019013e0d9c00c8021008605b404d841f002e028c04382730e4a216204fc5f301370af40ec83230705021e02082230472089202dc2b502d9010e010804102a20ef4010809d0086046c0f64043813a0d9c00c802100b6010c04385e31f2e026c0414087813a0f0433e85470f520c4c4bd85f3022e1194116834c80b702741b3801907820ac401b805b0a92027c20d80871dda1374761409fa20221e47f34087813a0ef42f180370a92027c1be83f306b9016e2f480871dda016c77a40b9811a021c76440ad88761c62050c08d05c90176095805c811f0bec1ab4069813a145a031c43b011e00dc0c8405b8bc60f041de81d506ce0ac41c181a11dde136c043841a80a7023c21d8320804300842414051813a00dc09684db054d011e1de91c88043014c26880530042011c02880290032016c03181f71d120c1474a806912ea3a42034c021000600fc1af40638032016c1728053004207dc74483fd1d15016e0298021017e0062029c36505ea016c02380510052003c095808d07e21854029806300d2070c29281ab03d2069c195825b052e3f9a031c5e922360d7418289752241014e0288029025602341f8861500b6004c007801900a6018c05085ef052e2aec12d880f065616d414d8fde814343d488083fd1fcd018e02980291316004c00780e480a707c4014898b0026003c2f4911b052e096c195837d06ba014c3db813c80b7011c028801905ea04ac046841b09a6016c215816c80b704ac046841b087e004c2f4805b03aa11dc88283051fc1016e88183ef1fd1014e4a280ec808f13840288029001e011c029806305ca101c09582d71e8a02ec02d406380a60f640298047080e0144008800f0032018c0ca8f450bde0a5c140806b06720e741cf821e80c70b5c0958f45052e01ac1958325002600a400782cf0cda02b202dc3f10fca0282029c04700a2006403182e5070a016c00981d500a5028614b862f04b5018e02380510052003c00c80630142014400982f10cee472481840a187ba017416b9031052e01ac19582cf0cda40ac43c8fb280c7004c014800f0bd2018c0508f9d0cee47247cd40a18022003c0ca812b005202840414063870a04ac2a887e713160b5c0728062813f075406f4063a2360a5c035832b06c6440a02dc0290256028416b85510fce004c00785e900b60b3c388915480a700a409580a105ae15443f38013001e0b3c195825b10a20a1410d805315763ffa02dc2d7025615443f382cf128a0cac12d8851050a014c7fe404786ca0064028805b05ca04ac046841b09a600a44c5881d0022011c031867708c2128429284b10b9a3e4c74481411fbd018e095808d0bd200a400881b502cd011e095808d0bd200a41f886110aa21f9c4c58831083610fc31680130782027c09381d500c61ce40238f9480c700a409585510fce18b41e080a1017243ec031838c81730b5c31781e480b70064028801300220f0409480b900b60ac41788677029605842f980871d9a0c1475e416180ba106c26984a11ee239bc7d984b1028102e61e080b9010e016c15883da8173017421f80130052106c27885e922ca02e4819902b07de07547dc4129887e004c0088029001e04ac04683f10bd21854094819502ce09340a58525043601ac195829b02c1) (ReplayFast.packedGroup 6 0x13e027839708da013c1cb85df0171013e01a8241005d00f6390810304fe06cc31240358c6200f4872804f024200f402b80ff1dd2439c04580df006a01da027d0bd007b013c01e805b010a15ec0aa405b817e04840548154809f42fc01ec02f00ae013c01e809b014601f4090802300b501f677c826f041e3b2416880a700f9028e09080bb0152008c05140bb810a15ea051c303005e3bdc0e980a1802e15ea04dc26f001602b4050403d80ae0424027803d0176430404d90c708ea407204dc05702123b94045809b1306202c860802f04de0d247988043053243348658675014502ee772808b00ae0424027803d005e02ec05680c7219902ee017867700ae0424027826f03de0d24798808f00c502b60f7826f0dea0b2c3fc86fa809f02b41cb803d009e02ec0f580bd222611d481740bd8242022c01e81f9082e0bdc818404f80ae02f42b78303222e3bc40458121007a13c488480c903ba079c300804e81933bc488c83b3205d02f601e81eb03f2077a05dc02303d502b61cb80ad21fe015c2b783bf1b8a02ec889902f06060f2a05dc02f03a602e2056c397024200f414f80230116105c4c182f7103a02b438c84370176048401183d10c1200bc8808f3f01320d2414e830304ba441411881d301fa004c07a40bb872e022c20b802302420bdc1a0802f077e074c1b640b384ca0324105404b847a1bb404c804b04d6045a025c04b041d00e604e8038805f00bc092408d91ea1bf202dc08b0151014e19985330246014c04683f10f4a1854214402f805e055c0c140398cfa151c0ca8847062625ec163805b093a1c04235859b120e063a017c0bb007200bc1fb40a9807a01de137871b027100be05980570bc2140406580a902420b6c276808b030604e4017803500ee3a2c1ad84b304f20cac05e85311cdd02a602b814f005e02a2065c0570bc2140401e80a902420b6c065808b0279032e02b85e10a0200f405482db0242049c0738138815302a408090c0806b00d40658f3a829f42f403b8e82820305f480e40b3816600e205fc0231dd502ce05980bb80ae19bc47582f906a208aa059c4bd0242001c02b80bf02023bd405990eb01160efc01e87c3222a07bc22a8303017502ce00390eb0116048401e83f10c2a40cc8918333016502fe25e812100ae0b6c2f080e70a0202fc09ec139030502fe003803d027a02fa0a3cefd0e9a3bfa09ec035000e0efc09a82b91e7504e635a822702a1031e863901d011e10e424640938126031a039c16f00e5035e2ef8faa8187030c09c8e5a819702642bd4073884601cc065810304fe1dec06b86ce824b015c09241398186008c71b4135807a1f62094c5332051049e33f821680fb3be403e8ef282130a3477241019dea008c7ce40ff9dd2008c7c840a38e42028c00540a181421bea061c01f003a3aca030c3e100c1028e2f583c30e7a15a415f846f099d02862e4847880c30184090811f204101867c6812b1ee5015e02b80a100c2025c25e40a180c2015c08480978d1604c438a83ab098e0bcc3534069816a1a040c1406180c201a438a80e480d305ac030c06102520e5c030c05700c208fc11e868b05c209bc0ab8715041e203c168886301d6093c102832b06c602f43f1887b00ae04e4377868907e901860308681016a12e405a8681029d018603480610132021e2bd816a80d3018404c857b00ae01a4050847b02361f7405180570236021a034c061013215ec02b80690fba025c0a380a39d06433477290bf0146431204bc057025e021e3ee83011fca3f7c7f68e6701463b0a034c061013215ec0a380c31dca131485e901d00d23f52030c68b00ae04d41ad8019010e430479f91071d163bb4815812b01fe0074199830109e21e942d785fb05a20564106817500c1021e04b801906b6015c080880f024e3a0c8668ee5098a3cc480e8087217e0c1c051847f0d36134c8628437218e038c103412780ae025c0808211024e09bc38a86b5041e04f4431412786b6049c18081a4824f0c047f28fdf1f660fec761410187f2055c0808147097213147988127203a1ed41138310812f056c7418ee51e6242f404380972185056e00c835b025e030c13786b5041e089c18082d1034a0542061c0570422030a0a8c4f105861e92080c0570422055c061c14f018604020a7c30104d1052e00e84ba828304ac3d2413d85921eba060c0c102b104de1738277041904561ea8289205103b643180eb895a214c2e283b111fd030e17987b5233e19cc0d886ad064e058a060c70f239502ee890882d223501ce0768423042a1fc407580ca80af015c1bd807300ae0c54318868b0396025400390eb000e1784873407380e6015c18a86310d16072c25e80958262131c3ae40738c62015c33e83bf0422108404a8073105a084409b830309f9025618a86310d16072c33e8131077e02640c580950af6070c06180bb04ca0454106407381ce00f40398f45007e0cfa039c1310486060c03986b5044e030209bc131098e10ac17986a50d5a053c41f405780ae0e5c094c7150979049e85f8105218d015e02b84af020102e61819116803302e400c8ea280af015c87385e121d61c5406f4057824e1c5402b816a824f039402bc0570e2a0b8208bc35305bd045613b824880af015c080410986020a3a080c30108d1015e33c818302ae09bc35a822702e2))) (q (q (ReplayFast.packedGroup 6 0x1524054c13f03261062053c06100a6029c05440ad860a014a054c3052069029e037808100fd02860088222813f01ec037807f00c204c40298305013e01fc0f7808101ad027e0408fa880df01cc0379042811318c427b40878f764282037c06f213d0106029811b0112010405b802c80c34244030807e810b02140039098810b02140f78131000e032404f4085800e0d2a03dc07b0675020600880150066083c03e835104b101f62f980f680f7019c00a8086806717cc0194073872a01dc038c30100a501be00a857b095501b62bd84a8809f19cc027406b8fde039a032c015041e0834160823501cd01860f7839680a705e40f781be8093012403c403384d603da013c0270065014606880190001012611b89a2805b00b442b8064807b427c054849a806300c4853402b89b6098c37f802b1e5100c60539090805718c404c87bb0af64282004c26f022e0022010c74901e900660688631013a0ef40108007006201ac07681690a7601f42e5863100f2001c01380d10032060c1cb82af0e92075404b84630cee094407784130baa050c19586a105a20502013c03700563a1a010c631013a01e401085f50092076c63d8437050a0a4c07d802701ea1d3c25f803c804f17540138e971d0639bc74586971ccd009e030802b04263b947768ef91d92014c758402181a218c404e802100d603b40b4843111721fec2b58026804318c40688019013a01e41de894501ea474c03085d500da00dc2a480211d060334745402181ea474c030863101a2006404e80790baa00dc2a483bd128a0144072825521963e7c89080212069014607a91d300c218c4068801900f217541de89451576055c051834103d60abc261843f00a2066487e406d877a251485e90ed060a3f7202fc0231f0d016e0af810100b501760178f8680b7008c7184047826a00ec3b540418112071a01cc0910d0900c604081ef0071002e8b486310015005e00b90ab087a42b200bc43f087642c2005c017077e002c1d1402580ee01b48224017802e02ec01283ad073a0efc00985db0776176436480d5088e08bc0c0858f01c203cc1e4402580260eec19383290dba01ea00bc0bb004a01041df80130bb60eec00b85d9021e03c408380da804b010400b80dd04e2016c12c400b8bb2031a004c00b00120a1c0378f468017011c1438f4700161d3c012400980123cea012c05f000203b40128918801300041438f47001217cc00ec0a1083d002600082871e8e1d241e08047001601cc05a871504de03b42bd8103041e0024042805d06560b4400e84df0f49002601880711c9639240048e4c803b0f040058073008e3ce47208f351d423cdc018801d06de3c42023c001046e1ad2012c0490bea02b4219859b0b7624aa006c26f0d31002e19f800b1e763d0415a80010bde19540068025044e390c7818f3f008e3c32012c6b500010036000826f0002467c19f400b867e000400680f9001617bc32a8049052209fc0a682d1020a1b4c06784151e963cf479880af1e25003663d80010bde195400680ff004a189a07fc105015a191c2bb40ad8c9a217a01ec23512c60822006c2a1000201242f7800d0239002e01e8f3f00161d3c19f400b9e6202b479d80010bde1954097800b1e9102b64a2873d002e03fa005ce43006202b41e3833f100e002c8c5837080e73cec0958f3f1e923d147a0830d1e82136c00086750e42002c25881391e7a01cc7518f13003204b424a8309104e390c3d186b705a20bcc6548f02827310e413d8f12825700044a285f30eb619547a28149030a390c79e80ad087222ca094c0751e8d049e21c8492822705e418284c2815b0f9c7a04075805e3ca4037c06f0be6118a037c0751e61011e1f382fc806700cc0a98f0e807b0cfc0378047024e00047a085df1e8600f4056406f90da049a023c1270cfa011c78681270252001c2a3867d1e921ea40378015026225ec26c8465045a16842dd849d0e020e3c3908305072d01be00385470cfa16940b288a50a22057427c85730b7a044c21a806f067d04a61df8944824f3ca4020c02f06fe0102092c7ef01be040a08ec20d041e09f411941038fde040c10288bb03e9045e14a875e821b18c403f41098fde03ec06f82930409040e14b82048203013400f815e80fb10d403e406b813a0a5c14080ff00d6241c19c40ff80fe0a5c2f7875503c501e611b824700f20a5410e40ed8fde0274359826f100216fc07e823b046a082417480ec81fb09bc42a88fe81eb1fbc06f81fe807318c401c40b3866a18c424580b3026e0d4a073c0ef01bf0cd422040cb848e18c403c40c985460002063c65500cd02fe0968e81217642dc77184db08ad02f601783a88147028c01785eb0177043418180348153427c2ef83a30e2a4282051c0a9014502e676f8631074502a62f585ef214e029e1828fcc814717bc8484093812604ac09790168127404c096909480fb10441c4840e80ef121c100807e80bb04741bb8f0680b70d5404940578a5e04a201ac483005f00bc0ab8034809f0ccc299812f23160f3a01ac2e1072d00be02780b5006a0844017819d00b6013a01ac057006a3e4402b804f00ee15ec042805d01520c042be407780ae00d47c5404f806a015c7cc8057006a177c7cb4035809e00d40ce802f0422016e13786b5041e1ebc16482ef073e0aec37983390409) (ReplayFast.packedGroup 5 0x426c0218f29004a024401c82e504da0d2480d86b11f5d009600f80150126002484d80110a5e12941f8830709b6008e8489015009e429a00fc0152139004600890988033008c004909b0116048c29881ad033e0e2c00f8813103209743c5861501621e040d1832b01a61c347944015800e4264012804d002a002484d909f074600f42ef83e70c623e1c02d90a104de0d247948019014900961df8025006a39fa012c0b9004a19dc25240259e52002484d84a50486009402f8048804b090c7c380198242424200ac4a50032428c80a800921360efc0488015007e3e1c08f80890122049c02290a88033001c0124015805200dc79480990035002602a8015001200648504055802a002438e4005800a02ca029c005018101460028136809300140314047800a0e1a022c00508a9010600287ea801700140054035800a062a010c0050941006e002801a8033005400481570745002603f802100320022010c07f004201440208075035d008687e807f003201041c84015802a00142488067004203b401a83bd070e174a01ac4910032019a010c49100ce03d408680790fde00640048021035e0e7404e8045052a00d2010c4910042019a020c0050e1100d6062858308960462018c715013500060658000802f005c40d402f81de01fa016c3c1008d007e3308402802b0e8c84f81570955004600885f1006100467e6909107760c14853841f0949001600a8035000a01dc0369042800b007c2488133003e1244033800505e60044041802c8023007c2488040800b007c2488067000a17d400880f7003e12446428066805b0124029802f0059014e01a801f0922019c84f4049806a427a002c0050696007c2488005006a4264020c1ef00cd0016002803500dd001600f849100ce001404084fd005f014c182802e800b007c248806703de0abc00f849100ce014c09987b5046e012430585df039a015400280412221012600f849100ce014c09987b5046e005402480550af63a3a024c01f0922019c02984dd0236001424c8041101e03b488c4041803e1244033813305e6019201ac071005f430c030802f089d007e00f803500e2007e03d8073010a0184037809f014e007c056807f005b0204887401f803e01fc2ef804903de3a3a00fc07f0102014c1f3830500fe010405480af05a2177c00f8227014217bc0f79150803f0f9c00f805302ee046c01640af8bbe07bc33781468153014c1f3830500fe010405482d10bbe07bc3378efe81530f9c08d80530076007c1d3830500fe01040bb85e1015e202c1e28437087202da016c4e9005a1e1c30887e5015102de00a8695018a04a2057c6690cda)) (q (ReplayFast.packedGroup 4 0xa40068772801f0044179800f002d00360a582168003000c00080fb002100060088001001e000c1ce806b012e001e07181828003000c00887ef077e011c00680fb002a129c0048007030a00040088097002f00340c140158376000a006c01100061fbc13787150312003447a81250a4203aa000c0110d160efc028800d001200542178003008e001c3f780df062a00040e581110292014c04a81b7091e1e6c2608058801b0044001826f0e2a003447a8108802b004400185d70d1603da008c07f0005002e001810d0006002408a80058f3a011a001d015094a0e8c00190a90c62007c00880092136002c2058f29013200540e4829d069200c400280d9009602fc0f587bb0032017200ac01f0022002484d800b08163ca400190a9094a0e8c025802d08ea428a005c0092136007c25283a3000642a4318801109ca012c01c40038022000c012803b1f99000e004909b0022007c00a8003007a1294021803700561b94085852f002e026401a800b0af600fa00bd09b0a5e0f0400b840500462062021c4a5007a18c400a80a300121b94085909b003e14bc008802b214e007433991b7007f10bc04388b4805742440159014807b0b9426a84e3003e0044004909b001600e679483fd1f9900de26a84eb094a1a042724025802a024c00f80110012) (q (ReplayFast.packedGroup 3 0x1d2400c8005001a00043f7800b001209bc05a80fd0312040c00a812501d21c2c34e869305a20cac09d802700461dcc43f80210036007400f40218042153c0204023896e0edc1828144803f15243d2880b21c2438c17f90d4803b015c377401b81861dcc3d2887f21ba436c86c90d1056e1e0a00bc019002e060a002c005000500662908002802f000400180110fde09bc07e808d0311005600185f3003a0042007c07d0066187a006c08f0003004403480030022474c000801100061a2c4b680528003003c00882f3000215ec25c83ed0022000c03c857b0fde0b9c17680ab05e60b44005802f06560fa4167801b0fce) (ReplayFast.packedGroup 1 0xbd00020044003800300220004071801303aa0012000c001002e0044007800280030004002c113072d00060088003002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31360 : (runProg 6 (evenMask 217) (s31360,get4 s31360 0) p31360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h27 h34 h50 h66 h75 h77 h85 h89 h98 h116 h117
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u91 := (R u27 Z1360 27)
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
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7395 u75 75),(R u1 Z3 1)⟩,⟨Z883,Z5096,Z883,Z883⟩,⟨(R (R Z1894 u33 33) u53 53),Z5815,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 Z2644 50),(R Z6632 u116 116),(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨(R Z191 u66 66),Z3873,Z7547,(R Z191 u66 66)⟩,⟨Z1141,Z5221,Z1141,Z1141⟩,⟨(R u112 Z2065 112),(R Z6042 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z6813,Z2958,Z2958⟩⟩,⟨⟨Z359,Z4822,(R (R Z7750 u34 34) u98 98),Z359⟩,⟨(R u27 Z1374 27),Z5370,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u48 Z2247 48),(R Z6244 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3152 u117 117),(R Z7042 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z611,Z4974,Z611,Z611⟩,⟨(R u96 Z1606 96),Z5573,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),Z6424,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7211,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R (R Z7437 u77 77) u89 89),(R u1 Z38 1)⟩,⟨(R Z985 u81 81),Z5144,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1953,Z5836,Z1953,Z1953⟩,⟨Z2780,Z6692,Z2780,Z2780⟩⟩,⟨⟨Z249,Z4148,(R (R Z7592 u34 34) u98 98),Z249⟩,⟨Z1192,Z5261,Z1192,Z1192⟩,⟨Z2121,Z6084,Z2121,Z2121⟩,⟨(R Z2994 u114 114),(R Z6890 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u1 Z414 1),Z4882,(R (R Z7766 u34 34) u98 98),(R u1 Z414 1)⟩,⟨(R u96 Z1451 96),Z5397,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2286 112),(R Z6282 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3189,Z7090,Z3189,Z3189⟩⟩,⟨⟨Z639,Z5017,Z639,Z639⟩,⟨(R u96 Z1646 96),Z5714,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R Z6504 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3399,(R (R Z7256 u34 34) u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R Z7490 u89 89),(R u65 Z117 65)⟩,⟨Z1036,Z5167,Z1036,Z1036⟩,⟨Z1999,Z5862,Z1999,Z1999⟩,⟨Z2820,(R Z6737 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z288,Z4734,(R (R (R Z7690 u34 34) u89 89) u98 98),Z288⟩,⟨(R u96 Z1238 96),Z5280,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2166,Z6134,Z2166,Z2166⟩,⟨Z3042,(R Z6919 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z483,Z4926,Z7827,Z483⟩,⟨(R u32 Z1522 32),Z5476,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R Z6320 u77 77),Z2332,Z2332⟩,⟨Z3250,(R (R (R Z7131 u34 34) u98 98) u116 116),Z3250,Z3250⟩⟩,⟨⟨Z697,Z5042,Z697,Z697⟩,⟨Z1765,Z5747,Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R (R (R Z6546 u34 34) u98 98) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,(R Z7313 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3829,(R (R (R Z7525 u34 34) u98 98) u116 116),Z162⟩,⟨(R Z1119 u21 21),Z5192,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2026,Z5964,Z2026,Z2026⟩,⟨Z2866,Z6762,Z2866,Z2866⟩⟩,⟨⟨Z321,Z4773,(R Z7729 u89 89),Z321⟩,⟨Z1328,Z5312,Z1328,Z1328⟩,⟨Z2208,Z6182,Z2208,Z2208⟩,⟨(R Z3103 u116 116),(R Z6965 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z511 u66 66),Z4946,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1560 96),Z5541,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z6372,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R (R (R Z7178 u34 34) u75 75) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z748,Z5065,Z748,Z748⟩,⟨Z1815,Z5776,Z1815,Z1815⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6584,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3555,(R (R (R Z7355 u34 34) u75 75) u98 98),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R Z7405 u77 77) u116 116),(R u1 Z9 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z5104,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1901,Z5823,Z1901,Z1901⟩,⟨Z2648,Z6652,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z199 1),Z3877,Z7561,(R u1 Z199 1)⟩,⟨(R u85 Z1175 85),Z5227,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2073 112),Z6050,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2963 50),(R (R Z6840 u34 34) u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z377,Z4854,(R (R (R Z7754 u34 34) u98 98) u116 116),Z377⟩,⟨(R u27 Z1380 27),Z5375,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u48 Z2254 48),(R (R (R Z6256 u34 34) u75 75) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3157 u117 117),(R Z7054 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z616 u75 75),Z4981,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1627 32),Z5581,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),Z6432,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3359,(R Z7221 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3699,(R (R (R Z7445 u34 34) u77 77) u98 98),Z88⟩,⟨Z992,Z5148,Z992,Z992⟩,⟨Z1960,Z5842,Z1960,Z1960⟩,⟨(R (R Z2785 u114 114) u117 117),Z6704,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z261,Z4216,(R (R Z7596 u34 34) u98 98),Z261⟩,⟨(R u32 Z1203 32),Z5265,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2131,Z6096,Z2131,Z2131⟩,⟨(R Z2998 u114 114),(R Z6901 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u1 Z421 1),Z4899,Z7781,(R u1 Z421 1)⟩,⟨(R u96 Z1458 96),Z5405,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,(R Z6290 u75 75),Z2305,Z2305⟩,⟨Z3207,(R (R Z7097 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z644,Z5021,Z644,Z644⟩,⟨(R u96 Z1650 96),Z5727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),(R Z6516 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3424,(R Z7281 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7495 u116 116),(R u65 Z130 65)⟩,⟨(R Z1040 u116 116),Z5174,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2006,Z5869,Z2006,Z2006⟩,⟨Z2830,Z6741,Z2830,Z2830⟩⟩,⟨⟨(R Z295 u66 66),Z4745,(R (R (R Z7694 u34 34) u89 89) u98 98),(R Z295 u66 66)⟩,⟨(R u96 Z1245 96),Z5288,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2178,(R Z6146 u116 116),Z2178,Z2178⟩,⟨(R Z3049 u91 91),(R (R (R Z6936 u34 34) u77 77) u98 98),(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩,⟨⟨Z489,Z4930,(R Z7837 u116 116),Z489⟩,⟨(R u32 Z1532 32),Z5484,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R Z6332 u77 77),Z2342,Z2342⟩,⟨Z3260,(R (R Z7135 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z720 u77 77),Z5046,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5751,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z6552 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3458,(R Z7318 u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z173,Z3854,(R (R Z7529 u34 34) u98 98),Z173⟩,⟨(R u85 Z1125 85),Z5197,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2035 48),(R Z5986 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2887 u116 116),(R Z6770 u75 75),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z332,Z4779,(R (R Z7736 u34 34) u98 98),Z332⟩,⟨Z1348,Z5332,Z1348,Z1348⟩,⟨Z2218,(R (R Z6194 u34 34) u98 98),Z2218,Z2218⟩,⟨Z3109,(R (R Z6992 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨(R u27 Z520 27),Z4950,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u32 Z1574 32),Z5545,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z6392,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3321,(R Z7184 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5069,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1843,Z5784,Z1843,Z1843⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6600,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3561,(R (R (R Z7359 u34 34) u75 75) u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R Z7410 u77 77),(R u65 Z25 65)⟩,⟨Z936,Z5116,Z936,Z936⟩,⟨(R Z1922 u117 117),Z5827,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2748,(R Z6668 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z212 1),Z3881,(R (R (R Z7578 u34 34) u89 89) u98 98),(R u1 Z212 1)⟩,⟨Z1181,Z5234,Z1181,Z1181⟩,⟨Z2083,(R (R Z6064 u34 34) u98 98),Z2083,Z2083⟩,⟨Z2978,(R (R Z6844 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z400,Z4862,(R (R (R Z7758 u34 34) u98 98) u116 116),Z400⟩,⟨(R u32 (R u27 Z1419 27) 32),Z5379,(R u32 (R u27 Z1419 27) 32),(R u32 (R u27 Z1419 27) 32)⟩,⟨(R u112 Z2269 112),(R Z6264 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3165,(R (R Z7071 u77 77) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z622,Z5004,Z622,Z622⟩,⟨(R u32 Z1635 32),Z5603,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2411 48),Z6442,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3380,(R (R Z7248 u34 34) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R (R (R Z7449 u34 34) u77 77) u98 98),(R u1 Z92 1)⟩,⟨Z1015,Z5152,Z1015,Z1015⟩,⟨Z1974,Z5854,Z1974,Z1974⟩,⟨Z2796,Z6718,Z2796,Z2796⟩⟩,⟨⟨Z269,Z4536,Z7608,Z269⟩,⟨(R u32 Z1216 32),Z5269,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R Z6110 u77 77),Z2136,Z2136⟩,⟨(R u27 Z3009 27),(R (R Z6907 u34 34) u98 98),(R u27 Z3009 27),(R u27 Z3009 27)⟩⟩,⟨⟨(R u65 Z441 65),Z4910,(R Z7804 u116 116),(R u65 Z441 65)⟩,⟨Z1482,Z5414,Z1482,Z1482⟩,⟨Z2313,(R Z6298 u77 77),Z2313,Z2313⟩,⟨Z3222,(R (R (R Z7118 u34 34) u89 89) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z678,Z5031,Z678,Z678⟩,⟨(R u96 Z1654 96),Z5738,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R Z6528 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,(R (R (R Z7296 u75 75) u77 77) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z153,Z3763,(R Z7514 u89 89),Z153⟩,⟨(R u85 Z1076 85),Z5182,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z2016,Z5883,Z2016,Z2016⟩,⟨(R Z2835 u117 117),(R Z6748 u75 75),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z300,Z4757,(R Z7705 u89 89),Z300⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨(R Z2188 u98 98),Z6158,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3066,(R Z6948 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z497,Z4934,Z7844,Z497⟩,⟨(R u96 Z1546 96),Z5502,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),(R Z6344 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7153,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z735,Z5056,Z735,Z735⟩,⟨Z1799,Z5761,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R Z7325 u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z177,Z3862,Z7539,Z177⟩,⟨(R u85 Z1129 85),Z5201,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2044 48),(R Z6008 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u116 116),(R Z6795 u89 89),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z347,Z4793,(R (R (R Z7742 u34 34) u98 98) u116 116),Z347⟩,⟨Z1352,Z5339,Z1352,Z1352⟩,⟨Z2236,Z6216,Z2236,Z2236⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6996 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4960,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u32 (R u27 Z1578 27) 32),Z5551,(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,⟨(R u112 Z2385 112),(R Z6408 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3325,(R (R (R Z7192 u34 34) u77 77) u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5078,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5791,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2615 113),Z6610,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3575,(R (R Z7377 u75 75) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R (R Z7417 u77 77) u116 116),(R u65 Z32 65)⟩,⟨Z972,Z5140,Z972,Z972⟩,⟨(R Z1945 u34 34),Z5831,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2754,Z6680,Z2754,Z2754⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3886,(R (R Z7588 u34 34) u98 98),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1188 85),Z5242,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6074,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2985,Z6859,Z2985,Z2985⟩⟩,⟨⟨Z405,Z4875,(R (R Z7762 u34 34) u98 98),Z405⟩,⟨(R u32 Z1430 32),Z5390,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R Z6274 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,(R Z7084 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z633,Z5013,Z633,Z633⟩,⟨(R u32 Z1642 32),Z5649,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3393,(R (R Z7252 u34 34) u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R (R Z7462 u77 77) u116 116),(R u1 Z102 1)⟩,⟨Z1021,Z5157,Z1021,Z1021⟩,⟨Z1989,Z5858,Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),Z6729,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z281,Z4692,(R Z7620 u116 116),Z281⟩,⟨(R u96 Z1229 96),Z5273,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨Z3030,Z6915,Z3030,Z3030⟩⟩,⟨⟨Z472,Z4921,Z7814,Z472⟩,⟨(R (R Z1515 u77 77) u89 89),Z5429,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2319,(R (R (R Z6312 u34 34) u77 77) u98 98),Z2319,Z2319⟩,⟨Z3235,(R Z7127 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z692,Z5035,Z692,Z692⟩,⟨(R u96 Z1658 96),Z5743,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2472 112),(R (R Z6538 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3445,(R (R Z7305 u75 75) u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z158,Z3823,(R Z7520 u89 89),Z158⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5186,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z2020,Z5951,Z2020,Z2020⟩,⟨Z2840,(R (R Z6754 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z310,Z4763,(R Z7714 u89 89),Z310⟩,⟨Z1316,Z5304,Z1316,Z1316⟩,⟨Z2202,Z6166,Z2202,Z2202⟩,⟨Z3078,Z6956,Z3078,Z3078⟩⟩,⟨⟨(R Z506 u66 66),Z4939,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1556 96),Z5511,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R (R Z6362 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7173 u75 75) u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z739,Z5060,Z739,Z739⟩,⟨Z1811,Z5768,Z1811,Z1811⟩,⟨(R u113 Z2513 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3528,(R (R Z7350 u75 75) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z187,Z3868,Z7543,Z187⟩,⟨Z1137,Z5211,Z1137,Z1137⟩,⟨(R u48 Z2050 48),Z6034,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z6802,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z351,Z4817,(R (R Z7746 u34 34) u98 98),Z351⟩,⟨(R Z1356 u89 89),Z5363,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2240 u75 75),(R (R Z6234 u75 75) u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3143,(R (R Z7000 u34 34) u98 98),Z3143,Z3143⟩⟩,⟨⟨Z588,Z4970,Z588,Z588⟩,⟨(R u32 Z1582 32),Z5563,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),Z6416,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,(R Z7204 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5083,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,Z5807,Z1871,Z1871⟩,⟨(R u50 Z2639 50),Z6622,(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3616,(R (R Z7386 u75 75) u116 116),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R (R Z7401 u34 34) u77 77) u98 98),(R u1 Z4 1)⟩,⟨(R Z904 u17 17),Z5097,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5816,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2645,Z6636,Z2645,Z2645⟩⟩,⟨⟨(R Z193 u66 66),Z3874,Z7548,(R Z193 u66 66)⟩,⟨Z1147,Z5224,Z1147,Z1147⟩,⟨(R u112 Z2067 112),(R Z6044 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R (R (R Z6829 u34 34) u89 89) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z360,Z4825,(R (R Z7751 u34 34) u98 98),Z360⟩,⟨(R u27 Z1375 27),Z5372,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u48 Z2248 48),(R (R Z6250 u75 75) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3153 u117 117),(R (R Z7043 u34 34) u98 98),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z612 u75 75),Z4976,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1607 96),Z5574,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z6426 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z7213,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R (R (R Z7438 u77 77) u89 89) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z986 u81 81) u91 91),Z5145,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z1954,Z5837,Z1954,Z1954⟩,⟨(R (R Z2781 u114 114) u117 117),Z6696,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z251,Z4172,(R (R Z7593 u34 34) u98 98),Z251⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨Z2122,Z6086,Z2122,Z2122⟩,⟨Z2995,(R (R Z6891 u34 34) u98 98),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z415 1),Z4885,(R (R Z7767 u34 34) u98 98),(R u1 Z415 1)⟩,⟨(R u96 Z1452 96),Z5401,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),(R Z6284 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,Z7091,Z3191,Z3191⟩⟩,⟨⟨Z640,Z5018,Z640,Z640⟩,⟨(R u96 Z1647 96),Z5717,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z6508 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3412,Z7268,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R (R Z7491 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R Z1037 u116 116),Z5168,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2001,Z5864,Z2001,Z2001⟩,⟨Z2821,(R (R Z6738 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z289,Z4741,(R (R (R (R Z7691 u34 34) u89 89) u98 98) u116 116),Z289⟩,⟨(R u96 Z1241 96),Z5284,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2168,Z6136,Z2168,Z2168⟩,⟨Z3046,(R (R (R Z6922 u34 34) u75 75) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z484,Z4927,Z7829,Z484⟩,⟨(R u32 Z1523 32),Z5480,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R Z6324 u77 77),Z2333,Z2333⟩,⟨Z3251,(R (R Z7132 u34 34) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z714,Z5043,Z714,Z714⟩,⟨(R (R Z1786 u33 33) u51 51),Z5748,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R (R Z6548 u34 34) u98 98) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,(R (R Z7314 u75 75) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z164,Z3830,(R (R Z7526 u34 34) u98 98),Z164⟩,⟨Z1121,Z5193,Z1121,Z1121⟩,⟨Z2027,(R Z5966 u75 75),Z2027,Z2027⟩,⟨Z2869,(R Z6765 u75 75),Z2869,Z2869⟩⟩,⟨⟨Z322,Z4774,(R Z7732 u89 89),Z322⟩,⟨Z1330,Z5317,Z1330,Z1330⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨(R Z3104 u116 116),Z6966,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u27 Z515 27),Z4947,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u96 Z1561 96),Z5542,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),(R Z6378 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,(R Z7179 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z749,Z5066,Z749,Z749⟩,⟨Z1817,Z5777,Z1817,Z1817⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6588,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3557,(R (R (R (R Z7356 u34 34) u75 75) u98 98) u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7407 u77 77),(R u1 Z12 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5107,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1906,Z5824,Z1906,Z1906⟩,⟨Z2734,(R Z6656 u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z201 1),Z3878,Z7562,(R u1 Z201 1)⟩,⟨(R u85 Z1177 85),Z5229,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2074 112),Z6052,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2964 50),(R (R Z6841 u34 34) u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z378,Z4859,(R (R (R Z7755 u34 34) u98 98) u116 116),Z378⟩,⟨(R u27 Z1385 27),Z5376,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u48 Z2255 48),(R Z6258 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R Z7055 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z617,Z4983,Z617,Z617⟩,⟨(R u32 Z1628 32),Z5582,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z6434,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,(R (R (R Z7238 u34 34) u89 89) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3701,(R (R (R Z7446 u34 34) u77 77) u98 98),(R u1 Z89 1)⟩,⟨Z993,Z5149,Z993,Z993⟩,⟨(R Z1971 u98 98),Z5848,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2786 u114 114),Z6712,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z262,Z4236,Z7597,Z262⟩,⟨(R u32 Z1206 32),Z5266,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2133,Z6100,Z2133,Z2133⟩,⟨Z2999,Z6903,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z423 1),Z4900,(R Z7783 u116 116),(R u1 Z423 1)⟩,⟨Z1466,Z5406,Z1466,Z1466⟩,⟨Z2310,(R Z6292 u75 75),Z2310,Z2310⟩,⟨Z3208,Z7098,Z3208,Z3208⟩⟩,⟨⟨Z671,Z5028,Z671,Z671⟩,⟨(R u96 Z1651 96),Z5730,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),(R Z6520 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3425,Z7285,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3760,Z7499,(R Z139 u75 75)⟩,⟨(R Z1041 u116 116),Z5178,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2007,Z5870,Z2007,Z2007⟩,⟨Z2831,Z6744,Z2831,Z2831⟩⟩,⟨⟨(R Z296 u66 66),Z4749,(R (R (R Z7695 u34 34) u89 89) u98 98),(R Z296 u66 66)⟩,⟨(R u96 Z1247 96),Z5291,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2181,(R Z6148 u116 116),Z2181,Z2181⟩,⟨(R Z3050 u91 91),(R (R Z6940 u77 77) u116 116),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z491,Z4931,(R Z7840 u116 116),Z491⟩,⟨(R u32 Z1533 32),Z5488,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),(R Z6334 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3261,(R (R Z7136 u34 34) u98 98),Z3261,Z3261⟩⟩,⟨⟨(R Z721 u77 77),Z5052,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1796,Z5752,Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,(R (R Z7321 u75 75) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z174,Z3859,(R (R Z7530 u34 34) u98 98),Z174⟩,⟨(R u85 Z1126 85),Z5198,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2038 48),(R (R Z5990 u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2888 u116 116),(R (R Z6773 u75 75) u116 116),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z333,Z4780,(R (R Z7738 u34 34) u98 98),Z333⟩,⟨Z1349,Z5334,Z1349,Z1349⟩,⟨Z2223,(R (R Z6196 u34 34) u98 98),Z2223,Z2223⟩,⟨Z3115,(R (R Z6993 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u27 Z522 27),Z4951,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u32 Z1575 32),Z5546,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z6398,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,(R Z7185 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R Z774 u77 77),Z5070,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1853,Z5785,Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6604,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3564,(R (R (R Z7360 u34 34) u75 75) u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z7412 u77 77) u89 89),(R u65 Z27 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z5122,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1923 u117 117),Z5828,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2749,(R Z6670 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R Z7580 u89 89),(R u65 Z221 65)⟩,⟨(R u85 Z1185 85),Z5236,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2084,Z6066,Z2084,Z2084⟩,⟨Z2979,(R (R Z6845 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨Z401,Z4864,(R (R Z7759 u34 34) u98 98),Z401⟩,⟨(R u32 (R u27 Z1420 27) 32),Z5380,(R u32 (R u27 Z1420 27) 32),(R u32 (R u27 Z1420 27) 32)⟩,⟨(R u112 Z2273 112),(R Z6266 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3167,(R (R (R Z7072 u34 34) u77 77) u98 98),Z3167,Z3167⟩⟩,⟨⟨Z626,Z5006,Z626,Z626⟩,⟨(R u32 Z1636 32),Z5606,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6444,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3384,(R (R Z7249 u34 34) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R (R (R Z7450 u34 34) u77 77) u98 98),(R u1 Z99 1)⟩,⟨Z1016,Z5153,Z1016,Z1016⟩,⟨(R Z1975 u98 98),Z5855,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2797,(R Z6720 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z270,Z4560,Z7610,Z270⟩,⟨(R u32 Z1218 32),Z5270,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,(R Z6112 u77 77),Z2146,Z2146⟩,⟨(R u27 Z3018 27),Z6910,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4914,(R Z7805 u116 116),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨Z1485,Z5416,Z1485,Z1485⟩,⟨Z2314,(R Z6300 u77 77),Z2314,Z2314⟩,⟨Z3226,(R Z7120 u89 89),Z3226,Z3226⟩⟩,⟨⟨Z679,Z5032,Z679,Z679⟩,⟨(R u96 Z1655 96),Z5740,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),(R Z6532 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3437,(R (R (R (R Z7297 u34 34) u75 75) u77 77) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z154,Z3764,(R Z7515 u89 89),Z154⟩,⟨(R u85 Z1082 85),Z5183,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2017,Z5887,Z2017,Z2017⟩,⟨(R Z2836 u117 117),Z6750,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z305,Z4758,(R (R Z7706 u89 89) u116 116),Z305⟩,⟨Z1309,Z5301,Z1309,Z1309⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨Z3067,(R (R Z6949 u34 34) u98 98),Z3067,Z3067⟩⟩,⟨⟨Z498,Z4935,Z7847,Z498⟩,⟨(R u96 Z1547 96),Z5505,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),(R Z6348 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7158 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z736,Z5057,Z736,Z736⟩,⟨Z1800,Z5764,Z1800,Z1800⟩,⟨(R u112 Z2485 112),(R (R Z6562 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3505,(R Z7329 u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3863,(R Z7540 u116 116),Z184⟩,⟨(R u85 Z1130 85),Z5202,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2045 48),Z6016,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),(R (R Z6796 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z348,Z4797,(R (R Z7743 u34 34) u98 98),Z348⟩,⟨Z1353,Z5342,Z1353,Z1353⟩,⟨(R Z2237 u75 75),Z6220,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3135,(R (R Z6997 u34 34) u98 98),Z3135,Z3135⟩⟩,⟨⟨Z534,Z4966,Z534,Z534⟩,⟨(R u32 (R u27 Z1579 27) 32),Z5560,(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,⟨(R u112 Z2386 112),(R (R Z6410 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,(R Z7195 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5080,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5792,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2616 113),Z6612,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R Z7380 u75 75),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3668,(R Z7419 u77 77),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z981,Z5141,Z981,Z981⟩,⟨(R Z1946 u34 34),Z5832,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2774,Z6684,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z233 65),Z3984,(R (R Z7589 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R u85 Z1189 85),Z5258,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2110,Z6076,Z2110,Z2110⟩,⟨Z2988,(R Z6870 u116 116),Z2988,Z2988⟩⟩,⟨⟨Z406,Z4877,(R (R Z7763 u34 34) u98 98),Z406⟩,⟨(R u32 Z1431 32),Z5393,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R Z6276 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R (R Z7085 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z634,Z5014,Z634,Z634⟩,⟨(R u96 Z1643 96),Z5652,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6496 u34 34) u89 89) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3394,(R (R Z7253 u34 34) u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R (R Z7475 u77 77) u116 116),(R u1 Z103 1)⟩,⟨Z1023,Z5160,Z1023,Z1023⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6732 u75 75),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z282,Z4720,Z7625,Z282⟩,⟨(R u96 Z1232 96),Z5274,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2161 u34 34),(R Z6128 u89 89),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3031,Z6916,Z3031,Z3031⟩⟩,⟨⟨Z475,Z4922,(R Z7818 u116 116),Z475⟩,⟨Z1519,Z5459,Z1519,Z1519⟩,⟨Z2326,(R Z6314 u77 77),Z2326,Z2326⟩,⟨Z3236,(R (R Z7128 u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z693,Z5036,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z6540 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3446,(R Z7307 u75 75),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z159,Z3824,(R (R Z7522 u34 34) u98 98),Z159⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5188,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z2022,Z5954,Z2022,Z2022⟩,⟨Z2841,Z6757,Z2841,Z2841⟩⟩,⟨⟨Z315,Z4767,(R Z7716 u89 89),Z315⟩,⟨Z1317,Z5305,Z1317,Z1317⟩,⟨Z2203,Z6168,Z2203,Z2203⟩,⟨Z3081,Z6957,Z3081,Z3081⟩⟩,⟨⟨(R Z507 u66 66),Z4942,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1557 96),Z5513,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7174 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z740,Z5062,Z740,Z740⟩,⟨Z1812,Z5770,Z1812,Z1812⟩,⟨(R u113 Z2518 113),Z6572,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3530,(R (R Z7352 u75 75) u89 89),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3869,Z7544,(R Z188 u66 66)⟩,⟨Z1138,Z5212,Z1138,Z1138⟩,⟨(R u112 Z2058 112),Z6035,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z6803,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z352,Z4818,(R (R Z7747 u34 34) u98 98),Z352⟩,⟨(R Z1357 u89 89),Z5365,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2241 u75 75),(R (R Z6236 u75 75) u77 77),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3144,Z7014,Z3144,Z3144⟩⟩,⟨⟨Z590,Z4971,Z590,Z590⟩,⟨(R u96 Z1600 96),Z5564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6418,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,(R (R Z7205 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5086,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,Z5809,Z1873,Z1873⟩,⟨(R u50 Z2640 50),Z6624,(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3617,(R Z7390 u75 75),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7403 u77 77),(R u1 Z5 1)⟩,⟨Z920,Z5100,Z920,Z920⟩,⟨(R (R Z1897 u33 33) u53 53),Z5817,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2646,Z6640,Z2646,Z2646⟩⟩,⟨⟨Z194,Z3875,Z7551,Z194⟩,⟨Z1148,Z5225,Z1148,Z1148⟩,⟨(R u112 Z2070 112),Z6046,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2961 50),(R Z6836 u89 89),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z366,Z4851,(R (R Z7752 u34 34) u98 98),Z366⟩,⟨(R u27 Z1376 27),Z5373,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u48 Z2249 48),(R (R Z6252 u75 75) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3155 u117 117),(R Z7047 u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z613 u75 75),Z4977,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1608 96),Z5576,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R Z6428 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,Z7214,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R (R Z7440 u77 77) u89 89),(R u1 Z41 1)⟩,⟨(R (R Z988 u81 81) u91 91),Z5146,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1958,Z5839,Z1958,Z1958⟩,⟨(R (R Z2782 u114 114) u117 117),Z6698,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z256,Z4192,(R (R Z7594 u34 34) u98 98),Z256⟩,⟨Z1199,Z5263,Z1199,Z1199⟩,⟨Z2125,Z6088,Z2125,Z2125⟩,⟨(R Z2996 u114 114),Z6893,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u1 Z417 1),Z4889,(R (R Z7768 u34 34) u98 98),(R u1 Z417 1)⟩,⟨(R u96 Z1456 96),Z5403,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R Z6286 u75 75),Z2295,Z2295⟩,⟨Z3202,Z7092,Z3202,Z3202⟩⟩,⟨⟨Z641,Z5019,Z641,Z641⟩,⟨(R u96 Z1648 96),Z5720,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z6510 u89 89) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3417,Z7277,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7492,(R u65 Z126 65)⟩,⟨(R Z1038 u116 116),Z5172,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2002,Z5865,Z2002,Z2002⟩,⟨Z2822,Z6739,Z2822,Z2822⟩⟩,⟨⟨Z293,Z4743,(R (R (R Z7692 u34 34) u89 89) u98 98),Z293⟩,⟨(R u96 Z1242 96),Z5286,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2169,Z6140,Z2169,Z2169⟩,⟨(R Z3047 u91 91),(R Z6932 u77 77),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z486,Z4928,Z7830,Z486⟩,⟨(R u32 Z1530 32),Z5482,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,(R (R Z6326 u77 77) u116 116),Z2335,Z2335⟩,⟨Z3252,(R (R Z7133 u34 34) u98 98),Z3252,Z3252⟩⟩,⟨⟨Z715,Z5044,Z715,Z715⟩,⟨(R (R Z1788 u33 33) u51 51),Z5749,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R (R Z6549 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,(R Z7316 u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z165,Z3831,(R (R Z7527 u34 34) u98 98),Z165⟩,⟨(R u85 Z1122 85),Z5194,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2028,(R Z5970 u77 77),Z2028,Z2028⟩,⟨Z2870,(R Z6766 u75 75),Z2870,Z2870⟩⟩,⟨⟨Z323,Z4775,(R (R Z7733 u34 34) u98 98),Z323⟩,⟨Z1333,Z5319,Z1333,Z1333⟩,⟨Z2212,(R Z6190 u89 89),Z2212,Z2212⟩,⟨Z3105,(R (R (R Z6982 u34 34) u89 89) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z518 27),Z4948,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1572,Z5543,Z1572,Z1572⟩,⟨(R u48 Z2363 48),(R Z6380 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3319,(R Z7181 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5067,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6596,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3559,(R (R (R Z7357 u34 34) u75 75) u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3654,(R Z7408 u77 77),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5109,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1918 u117 117),Z5825,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u50 Z2745 50),(R Z6660 u116 116),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u1 Z205 1),Z3879,Z7563,(R u1 Z205 1)⟩,⟨(R u85 Z1178 85),Z5230,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2076 112),(R Z6060 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,(R (R (R Z6842 u34 34) u98 98) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z379,Z4860,(R (R (R Z7756 u34 34) u98 98) u116 116),Z379⟩,⟨Z1413,Z5377,Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R Z6260 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,(R (R (R Z7058 u34 34) u75 75) u98 98),Z3163,Z3163⟩⟩,⟨⟨Z620,Z4985,Z620,Z620⟩,⟨(R u32 Z1629 32),Z5585,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),Z6436,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,(R Z7241 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R (R (R (R Z7447 u34 34) u77 77) u98 98) u116 116),(R u1 Z90 1)⟩,⟨Z999,Z5150,Z999,Z999⟩,⟨(R Z1972 u98 98),Z5849,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2787,Z6713,Z2787,Z2787⟩⟩,⟨⟨Z263,Z4276,Z7601,Z263⟩,⟨(R u32 Z1209 32),Z5267,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2134,Z6104,Z2134,Z2134⟩,⟨Z3005,Z6904,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z424 1),Z4903,Z7800,(R u1 Z424 1)⟩,⟨Z1472,Z5407,Z1472,Z1472⟩,⟨Z2311,(R Z6294 u77 77),Z2311,Z2311⟩,⟨Z3210,Z7099,Z3210,Z3210⟩⟩,⟨⟨Z676,Z5029,Z676,Z676⟩,⟨(R u96 Z1652 96),Z5731,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),(R Z6524 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,Z7288,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7500,Z141⟩,⟨(R u85 Z1070 85),Z5179,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2014,Z5871,Z2014,Z2014⟩,⟨Z2833,Z6746,Z2833,Z2833⟩⟩,⟨⟨(R Z298 u66 66),Z4751,(R (R (R Z7696 u34 34) u89 89) u98 98),(R Z298 u66 66)⟩,⟨(R u27 Z1255 27),Z5292,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R Z2183 u98 98),Z6152,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3051 u91 91),(R Z6944 u77 77),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z492,Z4932,(R Z7841 u116 116),Z492⟩,⟨(R u32 Z1534 32),Z5496,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),(R Z6336 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3262,(R Z7139 u116 116),Z3262,Z3262⟩⟩,⟨⟨Z723,Z5053,Z723,Z723⟩,⟨Z1797,Z5757,Z1797,Z1797⟩,⟨(R u112 Z2482 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3465,(R (R (R Z7322 u34 34) u75 75) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z175,Z3860,Z7532,Z175⟩,⟨(R u85 Z1127 85),Z5199,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2039 48),(R (R Z5992 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2890,(R Z6779 u77 77),Z2890,Z2890⟩⟩,⟨⟨Z336,Z4789,(R (R Z7739 u34 34) u98 98),Z336⟩,⟨Z1350,Z5336,Z1350,Z1350⟩,⟨Z2226,Z6202,Z2226,Z2226⟩,⟨Z3121,(R (R Z6994 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u27 Z524 27),Z4956,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u32 Z1576 32),Z5547,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),Z6400,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3323,(R Z7186 u75 75),Z3323,Z3323⟩⟩,⟨⟨(R Z775 u75 75),Z5071,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5787,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u113 Z2613 113),(R Z6606 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R (R (R Z7361 u34 34) u75 75) u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R (R (R Z7413 u34 34) u77 77) u98 98),(R u65 Z28 65)⟩,⟨Z968,Z5138,Z968,Z968⟩,⟨Z1924,Z5829,Z1924,Z1924⟩,⟨Z2750,(R Z6672 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3883,(R Z7581 u89 89),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1186 85),Z5237,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6070,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2982,(R (R Z6846 u34 34) u98 98),Z2982,Z2982⟩⟩,⟨⟨Z403,Z4868,(R (R Z7760 u34 34) u98 98),Z403⟩,⟨(R u32 Z1425 32),Z5381,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),(R (R Z6270 u75 75) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3175,(R (R Z7076 u77 77) u116 116),Z3175,Z3175⟩⟩,⟨⟨Z627,Z5007,Z627,Z627⟩,⟨(R u32 Z1638 32),Z5611,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),Z6446,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3385,(R (R Z7250 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R (R (R Z7451 u34 34) u77 77) u98 98),(R u1 Z100 1)⟩,⟨Z1017,Z5155,Z1017,Z1017⟩,⟨(R Z1976 u98 98),Z5856,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2807,(R (R Z6721 u34 34) u98 98),Z2807,Z2807⟩⟩,⟨⟨Z272,Z4604,Z7613,Z272⟩,⟨(R u32 Z1219 32),Z5271,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2155,Z6116,Z2155,Z2155⟩,⟨Z3026,Z6912,Z3026,Z3026⟩⟩,⟨⟨Z459,Z4915,(R Z7806 u116 116),Z459⟩,⟨(R u85 Z1501 85),Z5417,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2315,(R (R Z6308 u77 77) u89 89),Z2315,Z2315⟩,⟨Z3233,(R Z7121 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z680,Z5033,Z680,Z680⟩,⟨(R u96 Z1656 96),Z5741,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3439,(R (R Z7300 u75 75) u77 77),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z156,Z3820,(R (R Z7516 u89 89) u116 116),Z156⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5184,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2018,(R Z5930 u116 116),Z2018,Z2018⟩,⟨(R Z2837 u117 117),Z6751,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z308,Z4760,(R Z7711 u89 89),Z308⟩,⟨Z1312,Z5302,Z1312,Z1312⟩,⟨Z2193,Z6162,Z2193,Z2193⟩,⟨Z3075,Z6951,Z3075,Z3075⟩⟩,⟨⟨Z501,Z4936,Z7850,Z501⟩,⟨(R u96 Z1548 96),Z5507,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,Z6350,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7159 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z737,Z5058,Z737,Z737⟩,⟨Z1808,Z5765,Z1808,Z1808⟩,⟨(R u112 Z2487 112),(R (R Z6564 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3506,(R (R (R (R Z7343 u34 34) u75 75) u89 89) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z185,Z3864,Z7541,Z185⟩,⟨(R u85 Z1131 85),Z5203,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2047 48),Z6030,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),Z6798,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z349,Z4808,(R (R Z7744 u34 34) u98 98),Z349⟩,⟨(R Z1354 u89 89),Z5344,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2238 u75 75),Z6224,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3138,(R (R Z6998 u34 34) u98 98),Z3138,Z3138⟩⟩,⟨⟨Z565,Z4968,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5561,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R (R Z6412 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,(R (R Z7196 u77 77) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5081,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1869 u116 116),Z5794,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R Z7382 u75 75),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),(R u1 Z36 1)⟩,⟨(R (R Z983 u81 81) u91 91),Z5142,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1948,Z5833,Z1948,Z1948⟩,⟨Z2775,Z6686,Z2775,Z2775⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z4056,(R (R Z7590 u34 34) u98 98),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1190 85),Z5259,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2113,(R Z6078 u116 116),Z2113,Z2113⟩,⟨Z2991,(R Z6886 u77 77),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z408 1),Z4878,(R (R Z7764 u34 34) u98 98),(R u1 Z408 1)⟩,⟨(R u32 Z1432 32),Z5394,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R Z6278 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,Z7087,Z3182,Z3182⟩⟩,⟨⟨Z637,Z5015,Z637,Z637⟩,⟨(R u96 Z1644 96),Z5711,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z6498 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3395,(R (R Z7254 u34 34) u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R Z7477 u77 77) u116 116),(R u1 Z104 1)⟩,⟨Z1027,Z5164,Z1027,Z1027⟩,⟨Z1993,Z5860,Z1993,Z1993⟩,⟨Z2818,Z6734,Z2818,Z2818⟩⟩,⟨⟨Z283,Z4732,(R (R (R Z7688 u34 34) u89 89) u98 98),Z283⟩,⟨(R u96 Z1235 96),Z5275,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2162 u34 34),(R (R Z6130 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3033,(R (R Z6917 u75 75) u77 77),Z3033,Z3033⟩⟩,⟨⟨Z478,Z4923,(R Z7820 u116 116),Z478⟩,⟨(R u32 Z1520 32),Z5463,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,(R Z6316 u77 77),Z2327,Z2327⟩,⟨Z3248,(R (R Z7129 u34 34) u98 98),Z3248,Z3248⟩⟩,⟨⟨Z694,Z5038,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2474 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,(R (R (R Z7310 u34 34) u75 75) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z160,Z3825,(R (R Z7523 u34 34) u98 98),Z160⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨Z2024,Z5956,Z2024,Z2024⟩,⟨Z2864,(R Z6758 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z318,Z4768,(R Z7717 u89 89),Z318⟩,⟨Z1325,Z5306,Z1325,Z1325⟩,⟨Z2204,(R Z6172 u75 75),Z2204,Z2204⟩,⟨Z3088,Z6958,Z3088,Z3088⟩⟩,⟨⟨(R Z509 u66 66),Z4944,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1558 96),Z5537,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z6368,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7175 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z741,Z5063,Z741,Z741⟩,⟨Z1813,Z5772,Z1813,Z1813⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6576,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3531,(R (R (R Z7353 u34 34) u75 75) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3870,Z7545,(R Z189 u66 66)⟩,⟨Z1139,Z5213,Z1139,Z1139⟩,⟨(R u112 Z2061 112),Z6036,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),Z6805,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z353,Z4820,(R (R (R Z7748 u34 34) u98 98) u116 116),Z353⟩,⟨(R Z1358 u89 89),Z5368,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2242,(R Z6238 u75 75),Z2242,Z2242⟩,⟨Z3147,Z7027,Z3147,Z3147⟩⟩,⟨⟨Z591,Z4972,Z591,Z591⟩,⟨(R u96 Z1601 96),Z5565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z6420,Z2401,Z2401⟩,⟨Z3335,Z7208,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5087,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5813,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 Z2641 50),Z6628,(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3618,(R Z7392 u75 75),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z7404 u77 77),(R u1 Z8 1)⟩,⟨(R (R Z930 u66 66) u81 81),Z5101,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1899,Z5819,Z1899,Z1899⟩,⟨Z2647,Z6648,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z7552 u116 116),(R u1 Z195 1)⟩,⟨Z1167,Z5226,Z1167,Z1167⟩,⟨(R u112 Z2071 112),Z6048,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R (R Z6839 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z372,Z4853,(R (R Z7753 u34 34) u98 98),Z372⟩,⟨(R u27 Z1379 27),Z5374,(R u27 Z1379 27),(R u27 Z1379 27)⟩,⟨(R u48 Z2253 48),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3156 u117 117),(R (R Z7053 u75 75) u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z614 u75 75),Z4978,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R Z1624 u91 91),Z5580,(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u48 Z2406 48),Z6430,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3355,(R (R Z7217 u34 34) u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R (R (R Z7444 u34 34) u77 77) u98 98),(R u1 Z43 1)⟩,⟨Z989,Z5147,Z989,Z989⟩,⟨Z1959,Z5841,Z1959,Z1959⟩,⟨(R (R Z2783 u114 114) u117 117),Z6700,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z258,Z4212,(R (R Z7595 u34 34) u98 98),Z258⟩,⟨Z1201,Z5264,Z1201,Z1201⟩,⟨Z2130,Z6092,Z2130,Z2130⟩,⟨(R Z2997 u114 114),(R Z6895 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u1 Z420 1),Z4892,(R Z7770 u116 116),(R u1 Z420 1)⟩,⟨(R u96 Z1457 96),Z5404,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2304,(R Z6288 u75 75),Z2304,Z2304⟩,⟨Z3206,Z7094,Z3206,Z3206⟩⟩,⟨⟨Z643,Z5020,Z643,Z643⟩,⟨(R u96 Z1649 96),Z5726,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3420,(R Z7280 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7493,(R u65 Z127 65)⟩,⟨(R Z1039 u116 116),Z5173,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2004,Z5868,Z2004,Z2004⟩,⟨Z2823,Z6740,Z2823,Z2823⟩⟩,⟨⟨(R Z294 u66 66),Z4744,(R (R (R Z7693 u34 34) u89 89) u98 98),(R Z294 u66 66)⟩,⟨(R u96 Z1244 96),Z5287,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2172,Z6144,Z2172,Z2172⟩,⟨(R Z3048 u91 91),(R Z6933 u77 77),(R Z3048 u91 91),(R Z3048 u91 91)⟩⟩,⟨⟨Z488,Z4929,Z7832,Z488⟩,⟨(R u32 Z1531 32),Z5483,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R (R Z6328 u77 77) u116 116),Z2338,Z2338⟩,⟨Z3255,(R (R Z7134 u34 34) u98 98),Z3255,Z3255⟩⟩,⟨⟨(R Z719 u77 77),Z5045,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5750,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R (R Z6550 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,(R Z7317 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z172,Z3832,(R (R Z7528 u34 34) u98 98),Z172⟩,⟨(R u85 Z1124 85),Z5195,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨Z2876,(R (R (R Z6769 u34 34) u75 75) u98 98),Z2876,Z2876⟩⟩,⟨⟨Z326,Z4778,(R (R (R Z7735 u34 34) u98 98) u116 116),Z326⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨Z2217,(R Z6192 u89 89),Z2217,Z2217⟩,⟨Z3108,(R Z6989 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z519,Z4949,Z519,Z519⟩,⟨(R u32 (R u27 Z1573 27) 32),Z5544,(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,⟨(R u48 Z2364 48),Z6388,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,(R (R Z7182 u75 75) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5068,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1828,Z5783,Z1828,Z1828⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6598,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3560,(R (R (R Z7358 u34 34) u75 75) u98 98),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R Z7409 u77 77),(R u65 Z24 65)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5110,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R Z1920 u117 117),Z5826,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u50 Z2746 50),(R Z6664 u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u1 Z207 1),Z3880,Z7565,(R u1 Z207 1)⟩,⟨Z1180,Z5231,Z1180,Z1180⟩,⟨Z2079,(R (R Z6062 u34 34) u98 98),Z2079,Z2079⟩,⟨Z2976,(R (R Z6843 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z380,Z4861,(R (R (R Z7757 u34 34) u98 98) u116 116),Z380⟩,⟨(R u32 (R u27 Z1414 27) 32),Z5378,(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,⟨(R u48 Z2261 48),(R Z6262 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3164,(R Z7059 u75 75),Z3164,Z3164⟩⟩,⟨⟨Z621,Z5002,Z621,Z621⟩,⟨(R u32 Z1631 32),Z5586,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2410 48),Z6440,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3376,(R (R Z7242 u89 89) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R (R (R Z7448 u34 34) u77 77) u98 98),(R u1 Z91 1)⟩,⟨Z1005,Z5151,Z1005,Z1005⟩,⟨(R Z1973 u98 98),Z5852,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2795,(R Z6715 u75 75),Z2795,Z2795⟩⟩,⟨⟨Z267,Z4384,(R Z7606 u116 116),Z267⟩,⟨(R u32 Z1215 32),Z5268,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2135,(R Z6108 u75 75),Z2135,Z2135⟩,⟨(R u27 Z3006 27),(R Z6906 u89 89),(R u27 Z3006 27),(R u27 Z3006 27)⟩⟩,⟨⟨(R u1 Z426 1),Z4904,Z7802,(R u1 Z426 1)⟩,⟨Z1476,Z5413,Z1476,Z1476⟩,⟨Z2312,(R Z6296 u77 77),Z2312,Z2312⟩,⟨Z3211,Z7103,Z3211,Z3211⟩⟩,⟨⟨Z677,Z5030,Z677,Z677⟩,⟨(R u96 Z1653 96),Z5733,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2463 48),(R Z6526 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3434,(R (R Z7294 u75 75) u77 77),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z152,Z3762,(R (R (R Z7512 u34 34) u89 89) u98 98),Z152⟩,⟨(R u85 Z1071 85),Z5181,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2015,Z5872,Z2015,Z2015⟩,⟨(R Z2834 u117 117),Z6747,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R Z299 u66 66),Z4752,(R Z7704 u89 89),(R Z299 u66 66)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5293,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2184 u98 98),Z6156,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3054,Z6946,Z3054,Z3054⟩⟩,⟨⟨Z495,Z4933,Z7843,Z495⟩,⟨(R u32 Z1535 32),Z5497,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R Z6340 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3264,(R Z7146 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z724,Z5055,Z724,Z724⟩,⟨Z1798,Z5760,Z1798,Z1798⟩,⟨(R u112 Z2483 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,(R Z7324 u75 75),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z176,Z3861,Z7535,Z176⟩,⟨(R u85 Z1128 85),Z5200,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2041 48),Z6002,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2891 u116 116),(R (R (R Z6783 u34 34) u77 77) u98 98),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z345,Z4791,(R (R Z7741 u34 34) u98 98),Z345⟩,⟨Z1351,Z5337,Z1351,Z1351⟩,⟨Z2229,(R Z6212 u116 116),Z2229,Z2229⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6995 u34 34) u98 98) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u27 Z529 27),Z4958,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u32 (R u27 Z1577 27) 32),Z5548,(R u32 (R u27 Z1577 27) 32),(R u32 (R u27 Z1577 27) 32)⟩,⟨(R u112 Z2378 112),(R Z6406 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R (R Z7191 u77 77) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z777,Z5072,Z777,Z777⟩,⟨(R Z1866 u98 98),Z5788,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2614 113),(R Z6608 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R (R Z7371 u75 75) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7416 u77 77),(R u65 Z30 65)⟩,⟨Z969,Z5139,Z969,Z969⟩,⟨Z1934,Z5830,Z1934,Z1934⟩,⟨(R u50 Z2751 50),Z6676,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R (R Z7582 u89 89) u116 116),(R u65 Z227 65)⟩,⟨(R u85 Z1187 85),Z5241,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6072,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2984,(R (R Z6847 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z404,Z4871,(R (R Z7761 u34 34) u98 98),Z404⟩,⟨(R u32 Z1426 32),Z5389,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R (R Z6272 u75 75) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,Z7082,Z3179,Z3179⟩⟩,⟨⟨Z628,Z5012,Z628,Z628⟩,⟨(R u32 Z1640 32),Z5624,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),Z6448,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R (R (R Z7251 u34 34) u98 98) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R (R (R Z7452 u34 34) u77 77) u98 98),(R u1 Z101 1)⟩,⟨Z1018,Z5156,Z1018,Z1018⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨(R (R Z2808 u51 51) u53 53),Z6724,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z276,Z4620,(R Z7618 u116 116),Z276⟩,⟨(R u32 Z1221 32),Z5272,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2158 u34 34),Z6118,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3028,Z6914,Z3028,Z3028⟩⟩,⟨⟨Z471,Z4916,Z7813,Z471⟩,⟨(R u85 Z1507 85),Z5427,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2317,(R (R (R Z6310 u34 34) u77 77) u98 98),Z2317,Z2317⟩,⟨Z3234,(R Z7126 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z681,Z5034,Z681,Z681⟩,⟨(R u96 Z1657 96),Z5742,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2471 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3443,(R (R (R Z7301 u75 75) u77 77) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z157,Z3822,(R Z7517 u89 89),Z157⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5185,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z2019,Z5942,Z2019,Z2019⟩,⟨(R Z2839 u117 117),(R Z6753 u89 89),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z309,Z4761,(R (R Z7712 u89 89) u116 116),Z309⟩,⟨Z1315,Z5303,Z1315,Z1315⟩,⟨Z2200,Z6164,Z2200,Z2200⟩,⟨Z3077,Z6952,Z3077,Z3077⟩⟩,⟨⟨Z504,Z4938,Z504,Z504⟩,⟨(R u96 Z1549 96),Z5508,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R Z6360 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7160 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z738,Z5059,Z738,Z738⟩,⟨Z1809,Z5767,Z1809,Z1809⟩,⟨(R u113 Z2512 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3512,(R (R (R Z7347 u75 75) u89 89) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z186,Z3866,Z7542,Z186⟩,⟨Z1133,Z5205,Z1133,Z1133⟩,⟨(R u48 Z2048 48),Z6032,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z6799,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z350,Z4816,(R (R Z7745 u34 34) u98 98),Z350⟩,⟨(R Z1355 u89 89),Z5346,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2239 u75 75),Z6230,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3141,(R (R Z6999 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z567,Z4969,Z567,Z567⟩,⟨(R u32 Z1581 32),Z5562,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),Z6414,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,Z7202,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5082,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5801,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2626 u116 116),Z6620,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3615,(R (R Z7385 u75 75) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3672,(R (R Z7436 u77 77) u89 89),(R u1 Z37 1)⟩,⟨(R (R Z984 u81 81) u91 91),Z5143,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨(R Z1950 u34 34),Z5834,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2776,Z6688,Z2776,Z2776⟩⟩,⟨⟨Z247,Z4124,(R (R (R Z7591 u34 34) u98 98) u116 116),Z247⟩,⟨Z1191,Z5260,Z1191,Z1191⟩,⟨Z2116,(R Z6080 u116 116),Z2116,Z2116⟩,⟨(R Z2993 u114 114),Z6887,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u1 Z411 1),Z4879,(R (R Z7765 u34 34) u98 98),(R u1 Z411 1)⟩,⟨(R u96 Z1450 96),Z5395,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),(R Z6280 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R Z7089 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z638,Z5016,Z638,Z638⟩,⟨(R u96 Z1645 96),Z5713,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z6500 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3397,(R (R Z7255 u34 34) u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7480 u77 77),(R u65 Z115 65)⟩,⟨Z1029,Z5166,Z1029,Z1029⟩,⟨Z1996,Z5861,Z1996,Z1996⟩,⟨Z2819,Z6735,Z2819,Z2819⟩⟩,⟨⟨Z287,Z4733,(R (R (R Z7689 u34 34) u89 89) u98 98),Z287⟩,⟨(R u96 Z1236 96),Z5277,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2165,(R (R Z6132 u34 34) u98 98),Z2165,Z2165⟩,⟨Z3037,(R Z6918 u75 75),Z3037,Z3037⟩⟩,⟨⟨Z480,Z4924,Z7825,Z480⟩,⟨(R u32 Z1521 32),Z5473,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,(R Z6318 u77 77),Z2329,Z2329⟩,⟨Z3249,(R (R Z7130 u34 34) u98 98),Z3249,Z3249⟩⟩,⟨⟨Z695,Z5040,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2475 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,(R Z7312 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3827,(R (R Z7524 u34 34) u98 98),Z161⟩,⟨(R Z1116 u21 21),Z5191,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2025,Z5960,Z2025,Z2025⟩,⟨Z2865,Z6761,Z2865,Z2865⟩⟩,⟨⟨Z320,Z4769,(R (R Z7720 u89 89) u116 116),Z320⟩,⟨Z1327,Z5309,Z1327,Z1327⟩,⟨Z2205,(R Z6176 u77 77),Z2205,Z2205⟩,⟨Z3101,(R (R Z6961 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z510 u66 66),Z4945,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1559 96),Z5540,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z6370,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7177 u75 75) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z742,Z5064,Z742,Z742⟩,⟨Z1814,Z5775,Z1814,Z1814⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z6580 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3533,(R (R (R Z7354 u34 34) u75 75) u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3871,(R Z7546 u116 116),(R Z190 u66 66)⟩,⟨Z1140,Z5217,Z1140,Z1140⟩,⟨(R u112 Z2064 112),(R Z6038 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,(R (R Z6808 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z354,Z4821,(R (R Z7749 u34 34) u98 98),Z354⟩,⟨Z1359,Z5369,Z1359,Z1359⟩,⟨(R u48 Z2243 48),(R Z6242 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3150,Z7029,Z3150,Z3150⟩⟩,⟨⟨Z605,Z4973,Z605,Z605⟩,⟨(R u96 Z1602 96),Z5566,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z6422,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R Z7209 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5091,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1893 u33 33),Z5814,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u50 Z2642 50),(R Z6630 u116 116),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3619,(R Z7394 u75 75),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31360 ok31360)
