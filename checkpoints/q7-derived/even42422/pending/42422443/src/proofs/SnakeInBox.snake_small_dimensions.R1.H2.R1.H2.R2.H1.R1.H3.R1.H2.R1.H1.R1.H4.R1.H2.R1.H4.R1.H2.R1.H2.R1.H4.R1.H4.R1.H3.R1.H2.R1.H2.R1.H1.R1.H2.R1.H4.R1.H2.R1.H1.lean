import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s23595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107212047745040) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 1116998268757737524) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519692063694914) (lf 8560090965708674318344) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147447) (lf 8707908146763358076998) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 927820693310439440) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446957) (lf 1044909887320743944) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215052822) (lf 9002839847275296391180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719037)) (node (node (lf 12013723795) (lf 1116998268757737496) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 129755190755376) (lf 66524816023593) (lf 66524816023593)) (node (lf 2007269) (lf 8560090982201348735014) (lf 2007269) (lf 2007269)) (lf 3375385)) (node (node (lf 846763051944411276) (lf 9298239969427482083368) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516155) (lf 1062968272133914712) (lf 516155) (lf 516155)) (node (lf 1135039063399416036) (lf 1062947375842721842) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 1116999922857476160) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 7896134307331279798330) (lf 128105521160329) (lf 128105521160329)) (node (lf 15839346828) (lf 846751502910849032) (lf 15839346828) (lf 15839346828)) (lf 113643749955258445950943288)) (node (node (lf 86321394720901) (lf 8043708236831480463376) (lf 86321394720901) (lf 86321394720901)) (node (lf 133053390700723) (lf 105012756348940) (lf 133053390700723) (lf 133053390700723)) (node (lf 2040025) (lf 747678905225494548) (lf 2040025) (lf 2040025)) (lf 909407)) (node (node (lf 3691192343) (lf 963856087935975452) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 107758515519556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 7231970447087142141994) (lf 15503777959) (lf 15503777959)) (lf 3227943)) (node (node (lf 1237135) (lf 864791188308672556) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151800) (lf 6789032397843495747592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129722695761) (lf 9002893914660080746552) (lf 62129722695761) (lf 62129722695761)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 8855139796094808195088) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 9298122896727891165262) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465169) (lf 1062924286098538504) (lf 5436465169) (lf 5436465169)) (lf 141303956054201)) (node (node (lf 11745222791) (lf 1116978477548142616) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 972882532805312532) (lf 1499191) (lf 1499191)) (node (lf 2097368) (lf 8707691946493453205524) (lf 2097368) (lf 2097368)) (lf 8658034801)) (node (node (lf 84628054252200188107210772) (lf 8855301932278463594524) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026805) (lf 1044943978019749958) (lf 35738222026805) (lf 35738222026805)) (node (lf 9150666052579048063144) (lf 846777889042399280) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309875)) (node (node (lf 319523) (lf 1117005965339246636) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 6272640657369000624136) (lf 5302181895) (lf 5302181895)) (node (lf 140753663541480) (lf 882808886426894396) (lf 140753663541480) (lf 140753663541480)) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 963849490866208784) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664227982) (lf 860278797419986952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443449555) (lf 7231889365801174908940) (lf 16443449555) (lf 16443449555)) (lf 16846250171)) (node (node (lf 720655664502898824) (lf 138546786959384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558581) (lf 882810541734133802) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990891) (lf 1062930883168305172) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 33537050976269) (lf 7084333443002902364200) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 6376095824) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250187) (lf 111056043720752) (lf 16846250187) (lf 16846250187)) (lf 3440961)) (node (node (lf 88859811120685952352403462) (lf 8855274920576303972398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159879) (lf 8560054936911655288840) (lf 7047159879) (lf 7047159879)) (node (lf 9224480056519836713138) (lf 9003074060844199149628) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 13086588952) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 1080981565829988404) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 7231952413996934955016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 1099005860212703312) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 1134986279256490000) (lf 13624270987) (lf 13624270987)) (node (lf 62125695639569) (lf 1098953083654496264) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108004270019068102) (lf 8560136003903971360780) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445872513900345131196)) (node (node (lf 14161436819) (lf 981902372551442456) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 972882534818578482) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274535) (lf 9002893904764476096550) (lf 7047274535) (lf 7047274535)) (lf 3490073)) (node (node (lf 221207) (lf 864786790262095916) (lf 221207) (lf 221207)) (node (lf 1564859) (lf 127550328922204) (lf 1564859) (lf 1564859)) (node (lf 7449731119) (lf 7305757431078695960632) (lf 7449731119) (lf 7449731119)) (lf 3490127))) (node (node (node (lf 4630683653) (lf 783705503086870544) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 8855365002464456196160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 7305793433487435923464) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955257345633878072)) (node (node (lf 1171471) (lf 8043744265628499492880) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 972854491702034444) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 9002776801278559600660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105583)) (node (node (lf 14429642899) (lf 7084333436405832597532) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 1044942878508122180) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642281) (lf 7305793452179133595690) (lf 66528037642281) (lf 66528037642281)) (lf 3522857)) (node (node (lf 2214830105) (lf 1135007169977434156) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 630578720796672008) (lf 565315) (lf 565315)) (node (lf 62129454063665) (lf 8560181064089500958776) (lf 62129454063665) (lf 62129454063665)) (lf 3195229))) (node (node (node (lf 13355786375) (lf 6420223621556246741008) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 9150666037728258162766) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 9003056017858387312648) (lf 1728595) (lf 1728595)) (lf 9445854497302812229816)) (node (node (lf 26939175854093) (lf 819747494782369816) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 1098983322371915796) (lf 101717107957927) (lf 101717107957927)) (node (lf 17181638816) (lf 846758099175309332) (lf 17181638816) (lf 17181638816)) (lf 17249050865)) (node (node (lf 1269787) (lf 8043744272225569259548) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 1098987168514957382) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117024664621449384) (lf 1044936275599491120) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424565)) (node (node (lf 1376388) (lf 1135024762163740716) (lf 1376388) (lf 1376388)) (node (lf 1035945575865442498) (lf 7231871349203642138632) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679219) (lf 891816085681651772) (lf 7852679219) (lf 7852679219)) (lf 3441009))) (node (node (node (lf 756683911430455428) (lf 1134986279256424464) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189365777) (lf 828737102455177224) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443400341) (lf 846753699786522636) (lf 16443400341) (lf 16443400341)) (lf 68727732084845)) (node (node (lf 87970662170760) (lf 105557411659800) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558569) (lf 93464864358442) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852597349) (lf 9002983966861419020308) (lf 7852597349) (lf 7852597349)) (lf 3244301)) (node (node (lf 85835946946058649289785356) (lf 1080956277062271016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 129749620613200) (lf 106115557187741) (lf 106115557187741)) (node (lf 68727060930605) (lf 127550328799280) (lf 68727060930605) (lf 68727060930605)) (lf 3547567)) (node (node (lf 100616656707719) (lf 9150449847353957941294) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047094341) (lf 846751500763267080) (lf 7047094341) (lf 7047094341)) (node (lf 13724918087124272316468) (lf 8707755023276515573828) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 107215269134380) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 1135039055815114804) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478159274122) (lf 828737104401334280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577781975)) (node (node (lf 24740152582149) (lf 8855274904083629555728) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 765688908842614796) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8707745985290935238668) (lf 1777753) (lf 1777753)) (lf 1153060609204256956)) (node (node (lf 29139004497941) (lf 8855193845887406506012) (lf 29139004497941) (lf 29139004497941)) (node (lf 1116998273120780456) (lf 1062950674377728056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040927463) (lf 8707908129171172032550) (lf 16040927463) (lf 16040927463)) (lf 3490077)) (node (node (lf 86441664369572614215221262) (lf 1135002771930857516) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738222010417) (lf 1062977062656868447) (lf 35738222010417) (lf 35738222010417)) (node (lf 16175194287) (lf 8707709980683172020280) (lf 16175194287) (lf 16175194287)) (lf 3195219))) (node (node (node (lf 13221568645) (lf 1080943082922508304) (lf 13221568645) (lf 13221568645)) (node (lf 128655344124075) (lf 9150548936441364922432) (lf 128655344124075) (lf 128655344124075)) (node (lf 131405532717255) (lf 8707745983091911983112) (lf 131405532717255) (lf 131405532717255)) (lf 136905775456441)) (node (node (lf 5301723143) (lf 9150666003643397701648) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 1062926485121916940) (lf 64324987412501) (lf 64324987412501)) (node (lf 1126020317460381850) (lf 1098959680723877908) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2056383)) (node (node (lf 13745439023113) (lf 1080949679992504348) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 1098986074036666436) (lf 138001260109995) (lf 138001260109995)) (node (lf 136905372803303) (lf 9002893906963499352106) (lf 136905372803303) (lf 136905372803303)) (lf 3326251)) (node (node (lf 4362346521) (lf 1135009369000722476) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 6124985639985762959368) (lf 1630403) (lf 1630403)) (node (lf 111225898279995991730552880) (lf 1044936275599687736) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 9150341744470226436112) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 9298140915524447191126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12470512451469747699730) (lf 8559955859918876213260) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8389615707)) (node (node (lf 44533509398541) (lf 95660598984728) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669479) (lf 860285396503117862) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 8707709960891962720276) (lf 942187) (lf 942187)) (lf 2105593)) (node (node (lf 10537361555) (lf 819747494782402600) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 972888583004946506) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742795) (lf 1044938474622779440) (lf 7315742795) (lf 7315742795)) (lf 3506487)) (node (node (lf 1867908) (lf 1135039055815114796) (lf 1867908) (lf 1867908)) (node (lf 8486466157489704943750) (lf 8707610875103090622472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 103360267681852) (lf 16846332147) (lf 16846332147)) (lf 3539313))) (node (node (node (lf 1138699) (lf 7084333429808762830864) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 891817738707189768) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443285653) (lf 1062926485121531916) (lf 16443285653) (lf 16443285653)) (lf 68727329235005)) (node (node (lf 3422724115) (lf 981884780365135896) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 107758515421232) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 9003074038853966594068) (lf 7852564549) (lf 7852564549)) (lf 3440913)) (node (node (lf 103914386186381) (lf 8855301938875533361192) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565801365660) (lf 115455097012306) (lf 105565801365660) (lf 105565801365660)) (node (lf 13429788191944845590572) (lf 1062977062656868400) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293509)) (node (node (lf 1035927981531660455) (lf 864791188308672564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7046995977) (lf 74772159791112) (lf 7046995977) (lf 7046995977)) (node (lf 16980549875) (lf 1098986069003206724) (lf 16980549875) (lf 16980549875)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 136352529055796) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 9150449851752004452406) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906414733) (lf 7231970428395444469768) (lf 15906414733) (lf 15906414733)) (lf 66528306077785)) (node (node (lf 9887652997285959254020) (lf 8855301925681393827856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 92487031319405306755432466) (lf 882782499154460684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901657) (lf 1062926485121794060) (lf 8120901657) (lf 8120901657)) (lf 1007735)) (node (node (lf 10537312403) (lf 819740897712635932) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 891820484734795844) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 7305739408983605051434) (lf 16040911047) (lf 16040911047)) (lf 3490079)) (node (node (lf 1564833) (lf 113254932578348) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 5460866824533992112136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911023) (lf 7969876246530466807864) (lf 16040911023) (lf 16040911023)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 702640709660016656) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 9298276011418640646208) (lf 33538393350187) (lf 33538393350187)) (node (lf 130855776895118) (lf 8560181037701221892104) (lf 130855776895118) (lf 130855776895118)) (lf 136905641238745)) (node (node (lf 11745239183) (lf 85765396856856) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299797) (lf 882786897200971796) (lf 64325524299797) (lf 64325524299797)) (node (lf 191323345494044) (lf 6936804515414115024916) (lf 191323345494044) (lf 191323345494044)) (lf 1153058960071049406)) (node (node (lf 48932092846101) (lf 9150404801462079504412) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150620029082) (lf 945864779774967878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132506789388457) (lf 8707908131370195288106) (lf 132506789388457) (lf 132506789388457)) (lf 3211569)) (node (node (lf 1319069) (lf 1116998268757737516) (lf 1319069) (lf 1319069)) (node (lf 1459221259480481796) (lf 666607517815701512) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1153054011731837160) (lf 8707908139066776682552) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 819734300642869264) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 118760074371160) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 8560036924712169029644) (lf 14430134419) (lf 14430134419)) (lf 16980599003)) (node (node (lf 82209907429036952849072136) (lf 113254932512792) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925142) (lf 1044940128051331110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 9002893894868871446548) (lf 1990885) (lf 1990885)) (lf 2105537)) (node (node (lf 12550627467) (lf 981877083783659560) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 1062960569982378058) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846266603) (lf 1044942872669356080) (lf 16846266603) (lf 16846266603)) (lf 3506491)) (node (node (lf 56628540137479) (lf 1080959575597154350) (lf 56628540137479) (lf 56628540137479)) (node (lf 4765294601) (lf 6936741458422261956616) (lf 4765294601) (lf 4765294601)) (node (lf 16577880243) (lf 9002983988851651575868) (lf 16577880243) (lf 16577880243)) (lf 3342709))) (node (node (node (lf 2885804043) (lf 9150368766067990708240) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605737) (lf 972882532000006152) (lf 35737416605737) (lf 35737416605737)) (node (lf 134154513055892) (lf 7305739392490930634764) (lf 134154513055892) (lf 134154513055892)) (lf 139105067245805)) (node (node (lf 10134659219) (lf 1135009369000722456) (lf 10134659219) (lf 10134659219)) (node (lf 31339638497305) (lf 6375997488) (lf 31339638497305) (lf 31339638497305)) (node (lf 1908965) (lf 882796790993518630) (lf 1908965) (lf 1908965)) (lf 3178773)) (node (node (lf 103914386137229) (lf 8855401018067335692328) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198940) (lf 118760074346584) (lf 138551150198940) (lf 138551150198940)) (node (lf 16980484331) (lf 8707691962986127622194) (lf 16980484331) (lf 16980484331)) (lf 3162443)) (node (node (lf 1384489) (lf 864793387331960884) (lf 1384489) (lf 1384489)) (node (lf 7047159817) (lf 1044909887320358920) (lf 7047159817) (lf 7047159817)) (node (lf 16980549861) (lf 9003074065242245660740) (lf 16980549861) (lf 16980549861)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 878297594512916496) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 1135012667535654964) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500754599946) (lf 8707664918298619166728) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 8707908148962381332554) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 963849490866274320) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 1062954524547579912) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748167) (lf 7231970430594467725324) (lf 119311441748167) (lf 119311441748167)) (lf 141304224653501)) (node (node (lf 14161207443) (lf 1135012667535654936) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 134148203995184) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876165) (lf 846767994779959334) (lf 1876165) (lf 1876165)) (lf 3408153)) (node (node (lf 846764701413179532) (lf 95661001654316) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 516151) (lf 1062968266563772504) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 8560262125584258891826) (lf 1957999) (lf 1957999)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 702640708586242064) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 8043744288718243676218) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129755929673868) (lf 8560136001704948105224) (lf 129755929673868) (lf 129755929673868)) (lf 113643749955258445950812216)) (node (node (lf 10537279629) (lf 8855364976076177129488) (lf 10537279629) (lf 10537279629)) (node (lf 133053122240658) (lf 76972189941772) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398278219) (lf 8560036929110215540756) (lf 51133398278219) (lf 51133398278219)) (lf 115457138689183988937637950)) (node (node (lf 5838675991) (lf 1080949679992438812) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 945863680263340100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266164902) (lf 846770193803214890) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863)) (node (node (lf 1564823) (lf 963870381587218476) (lf 1564823) (lf 1564823)) (node (lf 9445602264933595545760) (lf 6936606350433440595976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129722695729) (lf 891813886658396216) (lf 62129722695729) (lf 62129722695729)) (lf 3539287))) (node (node (node (lf 9597689991) (lf 9150287701274697891856) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 8855419053356566134862) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434513) (lf 1098953083654373384) (lf 62127843434513) (lf 62127843434513)) (lf 136904835801273)) (node (node (lf 13892706439) (lf 1134992876326060056) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 972858889748545556) (lf 31339772796967) (lf 31339772796967)) (node (lf 1769632) (lf 9002839851673342902292) (lf 1769632) (lf 1769632)) (lf 8658034753)) (node (node (lf 84628054252196339615170568) (lf 9150449837458353291292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026797) (lf 1044943972181205062) (lf 35738222026797) (lf 35738222026797)) (node (lf 1080992019110461608) (lf 882806686598234160) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3326259)) (node (node (lf 352291) (lf 981902372551442476) (lf 352291) (lf 352291)) (node (lf 47834057990151) (lf 747672308155727880) (lf 47834057990151) (lf 47834057990151)) (node (lf 140753663525096) (lf 7969876248729490063420) (lf 140753663525096) (lf 140753663525096)) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 981863889644126224) (lf 92918464454789) (lf 92918464454789)) (node (lf 8781505959233624260750) (lf 860280996443275272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 765688907835981836) (lf 14564352149) (lf 14564352149)) (lf 16846119099)) (node (node (lf 720655664502898824) (lf 864786790262095896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772813353) (lf 891817740988891178) (lf 31339772813353) (lf 31339772813353)) (node (lf 1089999768121016514) (lf 1098959680724140052) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3326211)) (node (node (lf 51129237020685) (lf 8855220874082240544808) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 127556167467088) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846250155) (lf 115454224498736) (lf 16846250155) (lf 16846250155)) (lf 3473729)) (node (node (lf 100617059377319) (lf 7600923345159537033262) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973270537) (lf 9002776794681489833992) (lf 5973270537) (lf 5973270537)) (node (lf 2007157) (lf 891820483728162884) (lf 2007157) (lf 2007157)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214061027372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582280) (lf 1117010363385823284) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14698537163) (lf 7305739390291907379208) (lf 14698537163) (lf 14698537163)) (node (lf 16712130743) (lf 1099008059235991632) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 7084369458605781860368) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446929) (lf 860268902083624972) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108004270019068054) (lf 8707709956493916209164) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153060609606975676)) (node (node (lf 7748434236364146507923) (lf 1117024657037197336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 882810542673657912) (lf 136901614297257) (lf 136901614297257)) (node (lf 7449927719) (lf 8560199068592405823526) (lf 7449927719) (lf 7449927719)) (lf 3375389)) (node (node (lf 221199) (lf 963865983540641836) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 129749620613212) (lf 1564855) (lf 1564855)) (node (lf 16175194347) (lf 846777890384609336) (lf 16175194347) (lf 16175194347)) (lf 3211601))) (node (node (node (lf 9463472261) (lf 79168327057424) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 9150512907644345892928) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 882780299124572168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905775554793)) (node (node (lf 3154255887) (lf 8855401004873196158992) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 1044940126306500620) (lf 64325255864371) (lf 64325255864371)) (node (lf 137453652033738) (lf 846758097833033748) (lf 137453652033738) (lf 137453652033738)) (lf 2105535)) (node (node (lf 12282159239) (lf 8855220867485170778140) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 1044942872669577284) (lf 103916399583387) (lf 103916399583387)) (node (lf 7584161833) (lf 882798990822244394) (lf 7584161833) (lf 7584161833)) (lf 3162411)) (node (node (lf 2214830097) (lf 864793387331960876) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 8559919828922833928200) (lf 581699) (lf 581699)) (node (lf 111225898279995991999184944) (lf 8707755016679445807160) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3244381))) (node (node (node (lf 11208351879) (lf 756683905725431824) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 9298239990318203011150) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 50033618214931) (lf 9003074032256896827400) (lf 50033618214931) (lf 50033618214931)) (lf 9187586568371679461560)) (node (node (lf 26939175854089) (lf 864783491727163416) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957911) (lf 1098959680724262932) (lf 101717107957911) (lf 101717107957911)) (node (lf 876645) (lf 7969840197942238478356) (lf 876645) (lf 876645)) (lf 2105597)) (node (node (lf 3959660571) (lf 9298239962830412316700) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 111063492853834) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925227) (lf 882808885621522480) (lf 1925227) (lf 1925227)) (lf 3359031)) (node (node (lf 1867944) (lf 1080983764853276716) (lf 1867944) (lf 1867944)) (node (lf 963883583311200390) (lf 7453232278088559411208) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255332403) (lf 8560181066288524214332) (lf 8255332403) (lf 8255332403)) (lf 3457393))) (node (node (node (lf 92368171745412) (lf 783705503489703952) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688749) (lf 860288693024784392) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449541) (lf 882782497342357516) (lf 16443449541) (lf 16443449541)) (lf 70926889558125)) (node (node (lf 87970662154376) (lf 131948911951896) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953558553) (lf 972882534281707562) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 1098959680724238356) (lf 7047258181) (lf 7047258181)) (lf 3293453)) (node (node (lf 85837127663781805736280084) (lf 1116985074618105896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 134148203995216) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314408036) (lf 129749620490288) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178821)) (node (node (lf 127005875314855) (lf 9298023799943902789678) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436383241) (lf 882780298319101960) (lf 5436383241) (lf 5436383241)) (node (lf 13724936101522781798452) (lf 972885277557784644) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 131954482479148) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 1135043453861691444) (lf 15637749927) (lf 15637749927)) (node (lf 15906463941) (lf 8560117987306438590472) (lf 15906463941) (lf 15906463941)) (lf 16577781943)) (node (node (lf 24740957921293) (lf 7600923328666862616592) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 105012756086796) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 8560181039900245147660) (lf 8120901719) (lf 8120901719)) (lf 1056887)) (node (node (lf 10182728842672787832836) (lf 9150341751067296202780) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136352328261814) (lf 882810542942093372) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577798375) (lf 9003056034351061729318) (lf 16577798375) (lf 16577798375)) (lf 3522845)) (node (node (lf 1319067) (lf 100059182432300) (lf 1319067) (lf 1319067)) (node (lf 96716463925156082222497824) (lf 1099005860212703327) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943823) (lf 9002857885863061717048) (lf 16040943823) (lf 16040943823)) (lf 3227987))) (node (node (node (lf 10000375941) (lf 1116971880478343184) (lf 10000375941) (lf 10000375941)) (node (lf 128654538793098) (lf 9150566950839874437184) (lf 128654538793098) (lf 128654538793098)) (node (lf 113813078204559) (lf 9002893888271801679880) (lf 113813078204559) (lf 113813078204559)) (lf 136905775325369)) (node (node (lf 5301985295) (lf 9298239956233342550032) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286613) (lf 1098983321835044876) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 6789203541226405904404) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 18143619751945) (lf 1116978477548339228) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109979) (lf 1098986069003329604) (lf 138001260109979) (lf 138001260109979)) (node (lf 132506789404841) (lf 8560181056392919564330) (lf 132506789404841) (lf 132506789404841)) (lf 3391789)) (node (node (lf 4362346513) (lf 927847081589604396) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 666607514862911496) (lf 1663171) (lf 1663171)) (node (lf 111225898279994892218925104) (lf 1062950674377605176) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 9297915697060171284496) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 9150666044325327929434) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512453668770955282) (lf 9002677717688710758412) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389615675)) (node (node (lf 26940249612297) (lf 3490021400) (lf 26940249612297) (lf 26940249612297)) (node (lf 135801968418983) (lf 860288695038050342) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 9002857866071852417044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018049)) (node (node (lf 10537361547) (lf 837761893560320040) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 972888576562495562) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 891820483057057840) (lf 7315742763) (lf 7315742763)) (lf 3359035)) (node (node (lf 1368103) (lf 1135043453861691436) (lf 1368103) (lf 1368103)) (node (lf 5436399685) (lf 9002758780282980319240) (lf 5436399685) (lf 5436399685)) (node (lf 16443662547) (lf 1044938474622943292) (lf 16443662547) (lf 16443662547)) (lf 3178869))) (node (node (node (lf 1006739467) (lf 7600842263873569800208) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622097) (lf 909832137216704520) (lf 35737416622097) (lf 35737416622097)) (node (lf 134154915823812) (lf 6789203536828359393292) (lf 134154915823812) (lf 134154915823812)) (lf 114852675792889672658419772)) (node (node (lf 5570207763) (lf 1080963973643681816) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542185) (lf 108864469516336) (lf 35737953542185) (lf 35737953542185)) (node (lf 15906709733) (lf 8560054953404329705510) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 88521223348365) (lf 9150449844055423057960) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551351550138) (lf 1044950569250971730) (lf 138551351550138) (lf 138551351550138)) (node (lf 13429788193594314358828) (lf 1099005860212703280) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342661)) (node (node (lf 1035923583082487942) (lf 1080963973643681844) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047159889) (lf 945830694041813000) (lf 7047159889) (lf 7047159889)) (node (lf 139104933028069) (lf 8560262135479863541828) (lf 139104933028069) (lf 139104933028069)) (lf 3539325)))) (node (node (node (node (lf 873778601320824964) (lf 1080969471201902627) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12416524425) (lf 9150666024534118629430) (lf 12416524425) (lf 12416524425)) (node (lf 15839346884) (lf 7305757404690416893960) (lf 15839346884) (lf 15839346884)) (lf 66528306077753)) (node (node (lf 9887652997286160605188) (lf 9150449830861283524624) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816619585683) (lf 891817738975625228) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777879) (lf 8707908114877520871436) (lf 1777879) (lf 1777879)) (lf 1007711)) (node (node (lf 10537312389) (lf 837755296490553372) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 909834889686761540) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 8560118005998136262698) (lf 16040911015) (lf 16040911015)) (lf 3522847)) (node (node (lf 1269911) (lf 131948911951916) (lf 1269911) (lf 1269911)) (node (lf 106115557171361) (lf 6124949611188743929864) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040714415) (lf 882806688208945208) (lf 16040714415) (lf 16040714415)) (lf 3359063))) (node (node (node (lf 1613957) (lf 6420169578360718196752) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 8043744299713359953998) (lf 26941055131661) (lf 26941055131661)) (node (lf 130855776862350) (lf 8707754990291166740488) (lf 130855776862350) (lf 130855776862350)) (lf 136905641238713)) (node (node (lf 13892722831) (lf 819740897712504856) (lf 13892722831) (lf 13892722831)) (node (lf 11363464596172608782356) (lf 909808494965243924) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 778331) (lf 7231952420594004721684) (lf 778331) (lf 778331)) (lf 8658067577)) (node (node (lf 48932092846089) (lf 7084387479601361141788) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150619963546) (lf 972886383981690950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835899561) (lf 9003056036550084984874) (lf 136904835899561) (lf 136904835899561)) (lf 3244337)) (node (node (lf 12953329809) (lf 1135012667535654956) (lf 12953329809) (lf 12953329809)) (node (lf 1613957) (lf 8559955857719852957704) (lf 1613957) (lf 1613957)) (node (lf 1153054011731837160) (lf 9003056044246666379320) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3309929))) (node (node (node (lf 1677860873) (lf 837748699420786704) (lf 1677860873) (lf 1677860873)) (node (lf 855780147877691534) (lf 127556167467103) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309248211) (lf 765688905688498188) (lf 16309248211) (lf 16309248211)) (lf 16980598971)) (node (node (lf 82209907429036952849055752) (lf 117653515894808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 1062954526560845862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 9002902902068126203924) (lf 1876163) (lf 1876163)) (lf 3162371)) (node (node (lf 14698373275) (lf 1080956277062205480) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 1098989367538212938) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906726091) (lf 108857020432432) (lf 15906726091) (lf 15906726091)) (lf 3350935)) (node (node (lf 88859811120685952419553314) (lf 1116988373152989230) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5973352519) (lf 7231889363602151653384) (lf 5973352519) (lf 5973352519)) (node (lf 16846315731) (lf 1044938474623041596) (lf 16846315731) (lf 16846315731)) (lf 3252619))) (node (node (node (lf 5033385995) (lf 9297942718657935556624) (lf 5033385995) (lf 5033385995)) (node (lf 26941055115281) (lf 972852292678778888) (lf 26941055115281) (lf 26941055115281)) (node (lf 134154915709076) (lf 828739302619283468) (lf 134154915709076) (lf 134154915709076)) (lf 139105067245757)) (node (node (lf 10403094675) (lf 927847081589604376) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 118760074313776) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443613413) (lf 91264834207782) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 6936696433977169445004) (lf 9150548923247225389096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138551351550108) (lf 118753631895640) (lf 138551351550108) (lf 138551351550108)) (node (lf 16175177957) (lf 9002839868166017318962) (lf 16175177957) (lf 16175177957)) (lf 3195211)) (node (node (lf 31339370061863) (lf 1116994970222805044) (lf 31339370061863) (lf 31339370061863)) (node (lf 12101532535097922191368) (lf 1062924286098276360) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1135043461982863588) (lf 972886377069412422) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 878307490117713936) (lf 286725) (lf 286725)) (node (lf 31339370061833) (lf 1080977167783411764) (lf 31339370061833) (lf 31339370061833)) (node (lf 12175328513094792527882) (lf 9002812823478508863496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130803) (lf 1044953867785797712) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624254603) (lf 1080943082922737680) (lf 13624254603) (lf 13624254603)) (node (lf 35737416572945) (lf 1062924286098661384) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804250415303) (lf 7305757406889440149516) (lf 135804250415303) (lf 135804250415303)) (lf 139104664527037)) (node (node (lf 12013756563) (lf 963883575726948376) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 860288695843356722) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892455) (lf 8560136018197622521894) (lf 1892455) (lf 1892455)) (lf 3424537)) (node (node (lf 270359) (lf 819750793317302316) (lf 270359) (lf 270359)) (node (lf 516143) (lf 1098997069152944216) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 8707908135768241799218) (lf 7584211023) (lf 7584211023)) (lf 3440975))) (node (node (node (lf 1409392645) (lf 756683904919994384) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7896134310629814681664) (lf 1400875) (lf 1400875)) (node (lf 15839297676) (lf 8707709954294892953608) (lf 15839297676) (lf 15839297676)) (lf 113643491687329514818043960)) (node (node (lf 10537246853) (lf 9150512881256066826256) (lf 10537246853) (lf 10537246853)) (node (lf 133053390676114) (lf 945832893937762316) (lf 133053390676114) (lf 133053390676114)) (node (lf 67626072694859) (lf 9002758786880050085908) (lf 67626072694859) (lf 67626072694859)) (lf 2105595)) (node (node (lf 5838921751) (lf 1116978477548273692) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 972885278027612228) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 8560136020396645777450) (lf 1908841) (lf 1908841)) (lf 3424553)) (node (node (lf 1564815) (lf 1080963973643681836) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151776) (lf 7231754255613330292744) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70926084186161) (lf 7969885253729721565240) (lf 70926084186161) (lf 70926084186161)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 9297861653864642740240) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 9150566958536455831630) (lf 59927477755949) (lf 59927477755949)) (node (lf 7583965201) (lf 8560262102494514708488) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812360920)) (node (node (lf 13892968591) (lf 92361929850904) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 1044916484390510612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17181638816) (lf 7231970434992514236436) (lf 17181638816) (lf 17181638816)) (lf 8657969217)) (node (node (lf 84628054252200188107210760) (lf 9298023790048298139676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 1062958376529264710) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117020816129425576) (lf 891813885987192880) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375413)) (node (node (lf 417827) (lf 1080981565829988396) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 6567788562548890320904) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 8560172059089269456956) (lf 1990771) (lf 1990771)) (lf 3285391))) (node (node (node (lf 756683911430455428) (lf 1080943082922672144) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189365801) (lf 105012487651336) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443400389) (lf 8707628891700623392780) (lf 16443400389) (lf 16443400389)) (lf 9298289549712696230074)) (node (node (lf 79724123619464) (lf 1080959575597105176) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813337) (lf 909832139498405930) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876069) (lf 9002956945263654748180) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 51131384569877) (lf 819747494782468136) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 127550328922192) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772246187) (lf 118753162035248) (lf 15772246187) (lf 15772246187)) (lf 3506497)) (node (node (lf 96218610196615) (lf 7896071250339426730030) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047012361) (lf 801715503818473480) (lf 7047012361) (lf 7047012361)) (node (lf 68727597867061) (lf 7969885260326791331908) (lf 68727597867061) (lf 68727597867061)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 3490021411) (lf 1106053) (lf 1106053)) (node (lf 10920940896786848227336) (lf 1117012562409111604) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 15772278987) (lf 828737103596027912) (lf 15772278987) (lf 15772278987)) (node (lf 16577880279) (lf 9003056061838852423768) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 8855256889685120040976) (lf 13624500363) (lf 13624500363)) (node (lf 91880723694654925561987088) (lf 860278797688422412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108004270018969750) (lf 7305793435686459179020) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1153060609606910140)) (node (node (lf 1220629) (lf 756690502258327580) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 882806688410271800) (lf 136902151184553) (lf 136902151184553)) (node (lf 7986798631) (lf 1062940778772955174) (lf 7986798631) (lf 7986798631)) (lf 3391773)) (node (node (lf 188431) (lf 1080959575597105196) (lf 188431) (lf 188431)) (node (lf 1564847) (lf 134148203995228) (lf 1564847) (lf 1564847)) (node (lf 16175194343) (lf 7969840217733447778360) (lf 16175194343) (lf 16175194343)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 819734300642705424) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 8043744292016778559552) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 7969876220142187741192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775554745)) (node (node (lf 5301739535) (lf 9298122862643030704144) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 1044912086343999500) (lf 33538661834773) (lf 33538661834773)) (node (lf 137453652033690) (lf 81369229557780) (lf 137453652033690) (lf 137453652033690)) (lf 2056439)) (node (node (lf 14429642887) (lf 837755296490618908) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 1062957277017636932) (lf 138001394393259) (lf 138001394393259)) (node (lf 8121032745) (lf 8560172049193664806954) (lf 8121032745) (lf 8121032745)) (lf 3195179)) (node (node (lf 4362346525) (lf 1080966172666970156) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 8707493781512778776584) (lf 614467) (lf 614467)) (node (lf 111225344864161882050265136) (lf 9002902921859335503928) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3277149))) (node (node (node (lf 13355835527) (lf 7084306408210998558736) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 8855419057754612645974) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 6789068428839538032652) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 9445854497302006923448)) (node (node (lf 26939175837705) (lf 1080956277062172696) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669491) (lf 860280998456541222) (lf 135802102669491) (lf 135802102669491)) (node (lf 876647) (lf 846758099980615700) (lf 876647) (lf 876647)) (lf 17249050817)) (node (node (lf 6107144219) (lf 783718697226567720) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 111057050402890) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 103359462211632) (lf 7449976939) (lf 7449976939)) (lf 3408183)) (node (node (lf 15302197380) (lf 1117012562409111596) (lf 15302197380) (lf 15302197380)) (node (lf 1035941177349128326) (lf 747672310303211528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7718199347) (lf 8707755018878469062716) (lf 7718199347) (lf 7718199347)) (lf 3482023))) (node (node (node (lf 92368641532038) (lf 6715398548333900709904) (lf 92368641532038) (lf 92368641532038)) (node (lf 35737416622121) (lf 882810539452432392) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564237461) (lf 76971183046668) (lf 14564237461) (lf 14564237461)) (lf 68727329366109)) (node (node (lf 1204243) (lf 136347495333912) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1044940128319766570) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 8707908119275567382548) (lf 7852630117) (lf 7852630117)) (lf 3326221)) (node (node (lf 85837127663781805736280076) (lf 7084369471799921393704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 972892981051457618) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429734148749317144620) (lf 134148203872304) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227973)) (node (node (lf 100617059360903) (lf 9150666020136072118318) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159877) (lf 891787497708060680) (lf 7047159877) (lf 7047159877)) (node (lf 139104933028083) (lf 1044942872669454404) (lf 139104933028083) (lf 139104933028083)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 136352529055788) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 8043645207327418089526) (lf 101716168335497) (lf 101716168335497)) (node (lf 13624713357) (lf 8707691939896383438856) (lf 13624713357) (lf 13624713357)) (lf 16577650871)) (node (node (lf 9887652990688889487364) (lf 7896071233846752313360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 63225878470707) (lf 860288693293219852) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973401625) (lf 8707754992490189996044) (lf 5973401625) (lf 5973401625)) (lf 1056879)) (node (node (lf 10182836929063844724740) (lf 783712100156801052) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136351858475176) (lf 972882535489667132) (lf 136351858475176) (lf 136351858475176)) (node (lf 15638257863) (lf 1044928579018031146) (lf 15638257863) (lf 15638257863)) (lf 3359007)) (node (node (lf 1319063) (lf 102258474123308) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 1099008064269221996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 7305793459875714990136) (lf 16040943791) (lf 16040943791)) (lf 3277139))) (node (node (node (lf 1155205) (lf 1134986279256260624) (lf 1155205) (lf 1155205)) (node (lf 128655344099466) (lf 9150666030031676768320) (lf 128655344099466) (lf 128655344099466)) (node (lf 130855776895174) (lf 891787498379329544) (lf 130855776895174) (lf 130855776895174)) (lf 141303956283625)) (node (node (lf 9731956875) (lf 9298275985030361579536) (lf 9731956875) (lf 9731956875)) (node (lf 64325524332597) (lf 1098955282677751820) (lf 64325524332597) (lf 64325524332597)) (node (lf 191323345494106) (lf 6936777493816350752788) (lf 191323345494106) (lf 191323345494106)) (lf 2023615)) (node (node (lf 31337759285257) (lf 1134992876326256668) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 909835989198389318) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136904835915945) (lf 1044928579018293290) (lf 136904835915945) (lf 136904835915945)) (lf 3359023)) (node (node (lf 10805813393) (lf 963875879145439276) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 6789068426640514777096) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 1098979471933440056) (lf 132507192107241) (lf 132507192107241)) (lf 3260771))) (node (node (node (lf 7305658333200028598407) (lf 783705503087034384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 9298276037806919712880) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 747674507178983436) (lf 14698602707) (lf 14698602707)) (lf 16980599027)) (node (node (lf 44533509398537) (lf 100059182366744) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 860290894061338662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 8560172037099036901396) (lf 1892581) (lf 1892581)) (lf 2105585)) (node (node (lf 12550643867) (lf 864783491727196200) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977645) (lf 111057050501194) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181262891) (lf 107757508788272) (lf 7181262891) (lf 7181262891)) (lf 3391803)) (node (node (lf 30239724216359) (lf 819750793317351470) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973270597) (lf 765686706665242632) (lf 5973270597) (lf 5973270597)) (node (lf 16443662515) (lf 1062952873400860732) (lf 16443662515) (lf 16443662515)) (lf 3277173))) (node (node (node (lf 2885787659) (lf 7895990169053459496976) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446959) (lf 105012487913480) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154915823764) (lf 8560090967907697573900) (lf 134154915823764) (lf 134154915823764)) (lf 114852675792889672658288700)) (node (node (lf 3422773267) (lf 1116992771199516696) (lf 3422773267) (lf 3422773267)) (node (lf 35737953542169) (lf 111063492804656) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443580645) (lf 801731996492890150) (lf 16443580645) (lf 16443580645)) (lf 3490065)) (node (node (lf 103914654638229) (lf 9298023796645367906344) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 1062964968028889170) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139104396091627) (lf 6936804531906789441586) (lf 139104396091627) (lf 139104396091627)) (lf 3375433)) (node (node (lf 1035927981128999046) (lf 1116992771199516724) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973352457) (lf 972852292208689160) (lf 5973352457) (lf 5973352457)) (node (lf 16980582645) (lf 8707908145663846449220) (lf 16980582645) (lf 16980582645)) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 1080969471201927232) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 9150449853951027707962) (lf 15637881001) (lf 15637881001)) (node (lf 13557596300) (lf 846751502105542664) (lf 13557596300) (lf 13557596300)) (lf 66528305946681)) (node (node (lf 86321394720907) (lf 9298023783451228373008) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213631667) (lf 909832137485139980) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885015) (lf 9003056020057410568204) (lf 16711885015) (lf 16711885015)) (lf 974959)) (node (node (lf 85771907383428) (lf 864776894657429532) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 909834883244310596) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781959) (lf 8707691958588081111082) (lf 16577781959) (lf 16577781959)) (lf 3162407)) (node (node (lf 1269903) (lf 136347495333932) (lf 1269903) (lf 1269903)) (node (lf 141300197728441) (lf 6272523563778688778248) (lf 141300197728441) (lf 141300197728441)) (node (lf 8855513644349823500462) (lf 8560172056890246201400) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 702640710196887568) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 8855401038958056620110) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071970524325265550) (lf 972852292208951304) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141303956185305)) (node (node (lf 11745222795) (lf 837755296490422296) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950966136882) (lf 81370236452884) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 778327) (lf 828743700665794580) (lf 778327) (lf 778327)) (lf 8658067569)) (node (node (lf 84626873552489231146975240) (lf 9150422815860589019164) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 972886377539240006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803241) (lf 97861903990832) (lf 136905372803241) (lf 136905372803241)) (lf 3162419)) (node (node (lf 1319057) (lf 981897974504865836) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 8707529810309797806088) (lf 1630279) (lf 1630279)) (node (lf 132507124990184) (lf 9003074058645175894072) (lf 132507124990184) (lf 132507124990184)) (lf 3178861))) (node (node (node (lf 2751602697) (lf 864770297587662864) (lf 2751602697) (lf 2751602697)) (node (lf 1071961176664260774) (lf 860264503768612872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 6789167508031340363788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739)) (node (node (lf 79724190736521) (lf 131948911886360) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1098983323579875366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 9002920916466635718676) (lf 1925351) (lf 1925351)) (lf 3195139)) (node (node (lf 1286173) (lf 1116985074618040360) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 115455096930384) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906726059) (lf 972886377069330480) (lf 15906726059) (lf 15906726059)) (lf 3375425)) (node (node (lf 88859811084653856798556166) (lf 7084369475098456277038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094343) (lf 7305676339897124077576) (lf 7047094343) (lf 7047094343)) (node (lf 16846315699) (lf 8707908141265799938108) (lf 16846315699) (lf 16846315699)) (lf 3375481))) (node (node (node (lf 5033517067) (lf 819734300642934800) (lf 5033517067) (lf 5033517067)) (node (lf 62125695672361) (lf 74773166784520) (lf 62125695672361) (lf 62125695672361)) (node (lf 103366625961301253300994070) (lf 8560117989505461846028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139105067180221)) (node (node (lf 12013707411) (lf 981890277923356696) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 118753631862832) (lf 66524279119897) (lf 66524279119897)) (node (lf 1941733) (lf 1044926379994775590) (lf 1941733) (lf 1941733)) (lf 3293461)) (node (node (lf 720662262378037388) (lf 8855419032465845207080) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 1044953873624399960) (lf 1564735) (lf 1564735)) (node (lf 16980517101) (lf 8707709977384637136946) (lf 16980517101) (lf 16980517101)) (lf 3244363)) (node (node (lf 26940786663433) (lf 1135009369000722484) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593296392) (lf 1098953083654111240) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 2023543) (lf 1044943972181082182) (lf 2023543) (lf 2023543)) (lf 79167790276624))))) (node (node (node (node (node (lf 90119) (lf 1080971122617221136) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 1117005965339246644) (lf 57728186064937) (lf 57728186064937)) (node (lf 12175328519691862294538) (lf 6936804508817045258248) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130791) (lf 1062977062656868432) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476787339) (lf 1116971880478572560) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446953) (lf 1098983321566609416) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441649815) (lf 846753701128798220) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609606975724)) (node (node (lf 14161240211) (lf 981897974504865816) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 882810542271004722) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047274567) (lf 8560172046994641551398) (lf 7047274567) (lf 7047274567)) (lf 3473689)) (node (node (lf 778273) (lf 837765192095219756) (lf 778273) (lf 778273)) (node (lf 1581247) (lf 1098997064119607384) (lf 1581247) (lf 1581247)) (node (lf 7584210991) (lf 7231970454783723536440) (lf 7584210991) (lf 7584210991)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 79167790186512) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8043708263219759530048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9002857859474782650376) (lf 1695823) (lf 1695823)) (lf 113643749955258445145505848)) (node (node (lf 702640716170477700) (lf 9298086833846011674640) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376620322962) (lf 972882532268441612) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825608357357961242) (lf 6789167512429386874900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105591)) (node (node (lf 12282159251) (lf 1134992876326191132) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 107758515617860) (lf 103916399648923) (lf 103916399648923)) (node (lf 8121098345) (lf 8707709972986590625834) (lf 8121098345) (lf 8121098345)) (lf 3457321)) (node (node (lf 855771900466610318) (lf 1116992771199516716) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1153027620231119008) (lf 7305541231908302716936) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722499121) (lf 891813887463702584) (lf 62129722499121) (lf 62129722499121)) (lf 3178845))) (node (node (node (lf 11208302727) (lf 756683905188560912) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 9298140911126400680014) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271052884099088) (lf 8707908112678497615880) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 9445854497302812360888)) (node (node (lf 1187857) (lf 92362466721816) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1062930883168428052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2097312) (lf 7305757411287486660628) (lf 2097312) (lf 2097312)) (lf 17249050873)) (node (node (lf 84628054252200188107194376) (lf 8043708243428550230044) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311931) (lf 1062958370959122502) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117024664621465768) (lf 101160438923312) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391797)) (node (node (lf 15369314437) (lf 1117010363385823276) (lf 15369314437) (lf 15369314437)) (node (lf 127007486173319) (lf 6936723444023752441864) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852679251) (lf 8707746011679214305340) (lf 7852679251) (lf 7852679251)) (lf 3375473))) (node (node (node (lf 79174032212100) (lf 1116971880478507024) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622125) (lf 860285394489851912) (lf 35737416622125) (lf 35737416622125)) (node (lf 14161584277) (lf 828739301008605196) (lf 14161584277) (lf 14161584277)) (lf 2072701)) (node (node (lf 87970662170764) (lf 100059182432280) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524279136309) (lf 105014769614890) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 8560262109091584475156) (lf 7315726437) (lf 7315726437)) (lf 3195149)) (node (node (lf 51131384569869) (lf 864783491727261736) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 129755190755408) (lf 68723570745373) (lf 68723570745373)) (node (lf 1941613) (lf 6174670896) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 127005338443943) (lf 8855301942174068244526) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352517) (lf 828737101985349640) (lf 5973352517) (lf 5973352517)) (node (lf 13724936103172250681444) (lf 8560181070686570725444) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 4496719916) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1117024657037197364) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 7969822176946659196936) (lf 13893197963) (lf 13893197963)) (node (lf 16577880247) (lf 9003074085033454960744) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 860280996711710732) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108003719927611542) (lf 8560172032700990390284) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1139548161054703804)) (node (node (lf 29138736029715) (lf 7084306414808068325404) (lf 29138736029715) (lf 29138736029715)) (node (lf 105565532897448) (lf 972882535221231672) (lf 105565532897448) (lf 105565532897448)) (node (lf 6912794663) (lf 1098969576328790054) (lf 6912794663) (lf 6912794663)) (lf 3440925)) (node (node (lf 778263) (lf 1116988373152940076) (lf 778263) (lf 778263)) (node (lf 1581121) (lf 1062977068226936936) (lf 1581121) (lf 1581121)) (node (lf 16175194319) (lf 8560136028093227171896) (lf 16175194319) (lf 16175194319)) (lf 3162451))) (node (node (node (lf 1122437) (lf 864770297587499024) (lf 1122437) (lf 1122437)) (node (lf 102266259726474) (lf 8855401031261475225664) (lf 102266259726474) (lf 102266259726474)) (node (lf 100949364644899552838074382) (lf 8560172030501967134728) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905775456473)) (node (node (lf 5301723147) (lf 9150566924451595370512) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299827) (lf 1062954524816015372) (lf 64325524299827) (lf 64325524299827)) (node (lf 137453651968154) (lf 1044916484390125588) (lf 137453651968154) (lf 137453651968154)) (lf 2056431)) (node (node (lf 14429905047) (lf 864776894657495068) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 1062957271447494724) (lf 102816351084699) (lf 102816351084699)) (node (lf 108807751488355205487820840) (lf 8707746001783609655338) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244331)) (node (node (lf 2214797329) (lf 1116994970222805036) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 9002641686692668473352) (lf 680003) (lf 680003)) (node (lf 111225898279995991998988336) (lf 972878680488017976) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 8855193839290336739344) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 9150566962934502342742) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470404365078690807826) (lf 666609716033650700) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 9445854496202495295672)) (node (node (lf 44531361882121) (lf 1116985074618007576) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 105014500917286) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 8560136008302017871892) (lf 942183) (lf 942183)) (lf 17249018097)) (node (node (lf 6107127827) (lf 92362466754600) (lf 6107127827) (lf 6107127827)) (node (lf 33539064438813) (lf 945866978798223434) (lf 33539064438813) (lf 33539064438813)) (node (lf 8255283307) (lf 103360267518000) (lf 8255283307) (lf 8255283307)) (lf 3424567)) (node (node (lf 15302197380) (lf 1117024657037197356) (lf 15302197380) (lf 15302197380)) (node (lf 1035945575395639430) (lf 8560036922513145774088) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577896691) (lf 972880879511273532) (lf 16577896691) (lf 16577896691)) (lf 3506545))) (node (node (node (lf 92368641532036) (lf 6862972500923845558288) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941189333009) (lf 882780300131205128) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443449493) (lf 1044912086343614476) (lf 16443449493) (lf 16443449493)) (lf 68727329366077)) (node (node (lf 1812111379) (lf 864791188308672536) (lf 1812111379) (lf 1812111379)) (node (lf 31339772715033) (lf 107764957872176) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 9003056024455457079316) (lf 7315693637) (lf 7315693637)) (lf 3375377)) (node (node (lf 86322065875085) (lf 7084387486198430908456) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472861) (lf 972892974609006674) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314407980) (lf 1044953867785797680) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260741)) (node (node (lf 819750800968704134) (lf 9298239972726016966702) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5973254153) (lf 909801896485978120) (lf 5973254153) (lf 5973254153)) (node (lf 16712114419) (lf 1062957271447371844) (lf 16712114419) (lf 16712114419)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 878307492130979886) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 8855301946572114755638) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906463885) (lf 9002839845076273135624) (lf 15906463885) (lf 15906463885)) (lf 2039929)) (node (node (lf 9887652997286160605194) (lf 8043645186436697161744) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 92487031301390908245950482) (lf 882810539720867852) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882073) (lf 76971988615180) (lf 66526426882073) (lf 66526426882073)) (lf 1056863)) (node (node (lf 10182836931262867980292) (lf 85765396987932) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261800) (lf 891820491177246788) (lf 136352328261800) (lf 136352328261800)) (node (lf 15638257831) (lf 7231952432688632627242) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 1319055) (lf 105557411659820) (lf 1319055) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 1099008059235991647) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911055) (lf 882806687403638840) (lf 16040911055) (lf 16040911055)) (lf 3293523))) (node (node (node (lf 1220741) (lf 6198808649475800924176) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422538) (lf 9298239982621621616704) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 113813011087502) (lf 7969885227341442498568) (lf 113813011087502) (lf 113813011087502)) (lf 141303956283577)) (node (node (lf 9731956871) (lf 85764859985944) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 860278798225293332) (lf 64325255864341) (lf 64325255864341)) (node (lf 191321265094684) (lf 8560090972305744085012) (lf 191321265094684) (lf 191321265094684)) (lf 1958079)) (node (node (lf 48929945329673) (lf 7084369465202851627036) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 108864469598278) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803301) (lf 1062942977796210730) (lf 136905372803301) (lf 136905372803301)) (lf 3178801)) (node (node (lf 12953329821) (lf 1080969471201902636) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 6936642379230459625480) (lf 1613893) (lf 1613893)) (node (lf 141303419347177) (lf 8560262128882793775160) (lf 141303419347177) (lf 141303419347177)) (lf 3342691))) (node (node (node (lf 1122313) (lf 79168327221264) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 107764958093380) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 747674509326467084) (lf 16309215443) (lf 16309215443)) (lf 16980599019)) (node (node (lf 82209907356971112272592904) (lf 105557411594264) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925158) (lf 882810541465698342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 8707745989688981749780) (lf 1925349) (lf 1925349)) (lf 17248952513)) (node (node (lf 12550627475) (lf 963862685005742120) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 1044946177043005514) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040960235) (lf 972885277557686320) (lf 16040960235) (lf 16040960235)) (lf 3440955)) (node (node (lf 56628003266567) (lf 864786790262145070) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047012421) (lf 6789167505832317108232) (lf 7047012421) (lf 7047012421)) (node (lf 16577880275) (lf 8560262131081817030716) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 5033271307) (lf 8855220860888101011472) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688721) (lf 74773166686216) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098997070428668052) (lf 7231952416195958210572) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 114852675792889672121417788)) (node (node (lf 5570453523) (lf 864793387331960856) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023605) (lf 12818448432) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638241477) (lf 846767993437683750) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 103914654638221) (lf 9150512894450206359592) (lf 103914654638221) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 1098993765584724050) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175177963) (lf 8560118010396182773810) (lf 16175177963) (lf 16175177963)) (lf 3424585)) (node (node (lf 1035927981531652230) (lf 1135007169977434164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047094281) (lf 74772965097480) (lf 7047094281) (lf 7047094281)) (node (lf 16712114405) (lf 9003056050843736145988) (lf 16712114405) (lf 16712114405)) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 1080971125838446656) (lf 872488965) (lf 872488965)) (node (lf 15637749897) (lf 9298023806540972556346) (lf 15637749897) (lf 15637749897)) (node (lf 129755929673868) (lf 7969840191345168711688) (lf 129755929673868) (lf 129755929673868)) (lf 66527500640313)) (node (node (lf 10537246859) (lf 7896134284241535614992) (lf 10537246859) (lf 10537246859)) (node (lf 102266796662930) (lf 909804096918732812) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711885015) (lf 9003074034455920082956) (lf 16711885015) (lf 16711885015)) (lf 974943)) (node (node (lf 1237015) (lf 927827290380140572) (lf 1237015) (lf 1237015)) (node (lf 67623924949019) (lf 107764957970500) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577781927) (lf 9002839863767970807850) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 1564827) (lf 138546787024940) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 630578717843881992) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1974385) (lf 8707746009480191049784) (lf 1974385) (lf 1974385)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 7084252365015470014480) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723179) (lf 9150548944137946316878) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965263) (lf 1044909887320621064) (lf 7583965263) (lf 7583965263)) (lf 141303956185273)) (node (node (lf 13892706443) (lf 864776894657298456) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136852) (lf 945837291984273428) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 778319) (lf 8560117993903508357140) (lf 778319) (lf 778319)) (lf 8658067521)) (node (node (lf 84628054144109948558278664) (lf 9297996768450533867548) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1548349) (lf 108858027245638) (lf 1548349) (lf 1548349)) (node (lf 1117024664621465828) (lf 1044932977064558640) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277107)) (node (node (lf 1581217) (lf 1080977167783411756) (lf 1581217) (lf 1581217)) (node (lf 5839118407) (lf 9002677715489687502856) (lf 5839118407) (lf 5839118407)) (node (lf 140753663541484) (lf 7305793462074738245692) (lf 140753663541484) (lf 140753663541484)) (lf 3195245))) (node (node (node (lf 2751668233) (lf 927820693310373904) (lf 2751668233) (lf 2751668233)) (node (lf 1071961176664260750) (lf 860268901815189512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352197) (lf 6936741460621285212172) (lf 14564352197) (lf 14564352197)) (lf 16846315707)) (node (node (lf 88520417976457) (lf 136347495268376) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 105014769352746) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 81370035126292) (lf 1990887) (lf 1990887)) (lf 3219847)) (node (node (lf 15944730714125) (lf 1134999473395957800) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 118753631862864) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 1044943972181000240) (lf 16040943787) (lf 16040943787)) (lf 3408193)) (node (node (lf 88859811120682653817520134) (lf 8855256906177794457646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436399625) (lf 765686708812726280) (lf 5436399625) (lf 5436399625)) (node (lf 16309182643) (lf 9003056046445689634876) (lf 16309182643) (lf 16309182643)) (lf 3408249))) (node (node (node (lf 9597722763) (lf 864770297587728400) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 1044940126038065160) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151126) (lf 8707691942095406694412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085)) (node (node (lf 14161191059) (lf 1080969471201902616) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 127556167467056) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547845) (lf 1098969576328527910) (lf 16443547845) (lf 16443547845)) (lf 3326229)) (node (node (lf 846764701413228684) (lf 9150666016837537234984) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 532543) (lf 1044953867785855064) (lf 532543) (lf 532543)) (node (lf 16980484325) (lf 9002857882564526833714) (lf 16980484325) (lf 16980484325)) (lf 3260747)) (node (node (lf 57727649128487) (lf 1080969471201902644) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 6789203534629336137736) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 8560262136579375169606) (lf 8121147479) (lf 8121147479)) (lf 79169333854224))))))
set_option maxRecDepth 524288 in
private def p23595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8e3fc86a28f6b1fec35147b38fea1a8a269c7b509a51c6e3d984d28e331edc26941918e32064238bc71b03211c5638b81908dc71c540c8400b8dc6002a36ec6dd00151b6e36d800a86430e04190432387020c8a253c4bb094d11fe25e847e88fb12f423e4481897a1202217c4bf085d10b625f842c88070eb42014407875a101a200c3ad0801114e1d784529dc70e2477143a7837e0e9a76bc3891dad395e1d48e569c8706e42624e39871a390a208c5031c7109761c6825c84c70e3413143b38766104216bc38b05ad0b6e1c582da85bb0e2c16e433d87120cf219bc389066d0cd61c4833488bb0ed422e43cf87620f3a16ac38b05a90b661c582d89c4f0e2471343d187620f421e6c3b107990f261d883c887970ec41e543a1870e0e821cfc387073d38a62c78e289ddf0ec47774f0189fa3a6a77fc5011d4d3ace0db8eb29cc70e2c7314efd81463ad2382c7e30e09019605c80649df7137c2fd47258fc61c923d0c7b10f411d3e3f1874e9df316442dd4ef7801a3ba277ac7710fad3bce0db83a49de31bf43eb4eef80a614841e84eed818202f400d4eeb84f609f444c4ee989aa0732773c4f30a891c4e3b487129dcb3b944238281109d3b9613f828b12b53b8e32d83369dc3145c2a24bb98b1a162c27147e18fc61f825d4cc23175605845dd4a1d943a2ea40b2816717312ea65dc816117513b7e28b8540943b2edc5d18163184124f650e8943127a0d0c4924a1d943a26e41a289ae86730e2419c47318eb61cc276ec04703e93b6e28f851b0d710a5e0e282969db309dc4f44a1d869e0d6c50e4ed78cb60ce276ac02d00d53b4e1d8851507991f1e28b81f08e6b16c43e3873484a702ac129433b87120cea708c3890cb60cea645c15502fd31c62b2808d0469319635d85e50ce909861c6826098bf0e1c0db839e98b714040e8423f847e316c62f823d1915316e708823918c908fe62d8c69047e31c2693c2431a4d3b46424884d04ea213a767c25d1bff16642ca84e28453070c03a82289be737fc6f983e51bc91cae120872a9bff0fc41ec8dfe874f1b641d34c67841e0b640fb49f593ea2f9c0678c6693eb034406a8ba091eb23d47678ed113e20c0c4fa4ed185d60bc45004ecf91ea23b447382ed11d13b3601b811c98b308240fe8c589d972f445fd81ff188d33e667c82031ab13b261c485d10baa0cf2763c0271d8b13bc1dc472b89de154c1d481c300ea009c114872b07711dc63d787709d7b140c75e4ec38a0217ea37ec7af0df93b0601a81c89d7f00d40e846ff8eb61bfa75ec03b0399199626e84df0cc938ae2908e2a9d7702ec21c43a3870e1b640df83a29d731b642634eb78db206fc1d242518b0e0e1413b80ab04a13ad605c80e69d670dbc758c6cd07493abe2c385690b5d3ab635f83949d5706ec1d24e7380ea39ca3dcc4ed0f713aa674a86c70d713a460de8e908c7f1b6475146318c6218fc35c473d80fa089a075c7eb0e790396075819701c93a9e01b81ce9d4b09c414388709d4706fc2644ea18176038a162c38305893a7e27c81cc9d3b0ec402680c507a13a6e01a81cc9d331fdc39a4e9783320694071470d8fe21c3274ac6570caa138a749c1bb1d2302e40744e8f870e1b4c18483a68d230e1c1d3465d818a1a4222dc65d08b612b2746c03301f6006a745c3890cc2162c35c4e898712198c35c4e87839e00ec01b847a9d0b06fc1d34e838bbe04241514183817206ec07041818302064c0c14e81856203c408b4e7f8b2216fa73ec1790239193e32d86b88c97193c353864a9cf7057408e4e798f361fdc3804e7787e2366273ac66d0ae139ce00f80cf0129397e2818e5e9ce3168c2b64e6f8cda17aa736c66f099539ae01780669cd3029c0b78173034d399e19581a69ccb1db43e0c7db0f81396e0bb80df014d1cae72d872a9cbf397c6cc4e638c2a04bc16c4e6189b20c941524e5f89f236bc72ec3e91b6d1de63bc8e5b8fd61daa72cc015001e019a72bc4f100520ee272ac615025e122a729c3af0b8e03cc22946fb8f8a1bea728c62b0c6a1ae2727c1230bfe39360a28e4b8c4e392638487b10fcd391e2c785be9c8b065c0ca82610d660b6a721c59104c139061c181210c020b1c313874b0fee1f7271fc659095915ce27c81ca80df020c053406d80de0034036456f8c5e18f435c44cb8ae6132c2b745c381f604722dec5bd0d52170a07dc0fb01f2069a71ec73d0fd61f4a348c59b0871097e1c6825e8d1f1a3c35286909c7313e42808df68f8f1fdc3e340058fd61de2001c00500060abc71c4e3b8fd61caa3dcc66f0ae11e56053801902391b8637087948dbf1b7c3dc4e398636172414c473f8dc21cfa71bc50303a138d63be87db0f2538ce3bc87eb0f791c7e3f6871e9c6313e428184fd1be9096e1c6825a8e3b1fac38e472f8fb61cba379c7cd0de504a6094812d003538be095812700350e961c383a49c5b02ac13980d89c57014c0fa4e29881610e2713c369036e0e921cbc37f072d389607e82a294330184031801a91eb23d450c82fd05ce23ba50cc8f514320b9448048f585ee0b8417a88f49a4f091c11d8d269c4716a42d38db89c4317541514e1f89d2186c2f34e1d87ae0fc41f68c369c370fcc6e24e1989be0a740fb4e178d561a940aa83389c2b012c02781a69c2709d414588789c230924122823f18b5) (q (ReplayFast.packedGroup 6 0x281c2058eba93b70674074496b8aca10e2476cf6513b6221c500893301b620643f18a0f0d9215f4346868f0d5e196c2dc89fb09ea0d1474a853300da25ac18b88ed00ba0bfc60349db9426221c4998f6514020d7c3f18a0f0daa131c0cb89db042e12cc5068e291e69276e06d8d4e8fc7111410bcf67042e06d43f18f6514023ca44b5899d04ce0a044ed8a0f017238e410880e88fc73d9c10b81b501b6206457b8d4d133a1f8c500835d0686284c4fd81550cb60ce47088eb1013a02847b48233017203a40d380450202006a758c1b519151f8e4ce80db1a9a3d9c10b81b51d623d8c1d28a13141e1a941a8856913f635ac0aa833b0aba028c3f18233016a039a10bcf6701b624cc7988f731d6228044ce835b04ce09e414089db12d6283c05c85910d9238e42e081e3042e3daa7b9cf7313393dde28081ca9eeb135c1194f739e6224cc7b380db1d6235341ad8a009e63284c7b380db1e62267475b8efd14021b541408a0e9ee313e475f4f6f805e3db627e81d09ed723d46c54f319266036c7b5835f1e613dae06d8d4c82db0e5c0b687110ec93d9e7b28a011ece221a7b4c4d71d7d3d9e4ce80db04fe35341ad893306ba1a545094f6581b63ada7b1c6d71d550c8e0a583229ec305440a9801a86470d4c1914f5f82420512758c1bb1d613d7634e84809eb7183435c4f598cbe0ce42ecc5d90d713d5e36b83a49eab00dc62d4f53806e07427a8c6a904c13d3e02480669e9719643464f4186be1afc1cb4f319d6e2802191c65306453c8e2ae82308b5f1b5c2e040db8b5e036c78ec6d51d5919de1cb867714171f143af47d18eb6129a35ec79d090116be06d81b9141e16bc35e888701463cc2207cebb01763a8420780fb14311af62d78445141d16be06d85af0d2b1b2c75645af81b606e45078a130b5e221c0518eb914023ad44ed827501b606e475a89db141e0cfc4ce87d10fe116be50785af050626722d7c695141e284c35e80db03720cfc4ce85691e4628041b98f1d071205543b087630f3a1f2c26384c30fe216bc354849113b61a742c28a07018a10ec0d3849b077a047c2408a0a9e47036c784c1b91d710296052811b02f9036e7a08f4901b516b612d82610b2a08d206dcf41110e1b2c06d85ad141e15f478445ad9e46036e06d8a0f1e8216b42be8f4a9e9b1c1437840db910e3d04365833f1e9a036c5004f4d9e823cde3658f369e971b2440c85bd0b7e14e43578bb90be21a1a7a4c6cb1df93d1e1ca8eaf02893c7e71782da9d8b02cc21640db92660a2c78f87650dea1d8438281ad1266359c260849111da016c06d80d902c63b127a2c3bf1e87180c09284809e833cf41bd4f3f815a10b41f285b09e7b1b6479b4f3b80220a8a79cc0b701d13cde0df84c69e6b11045034f33941e1fce36a8efc8e271c4c3f94f3181ce02ec21f8a069e5f06f4796c0bb01d13cae14d82d49e5309e44ce4f278a2e07ca781c123028916b62d686d51e053c262208f089e4b13f40e54f2180ba03622d6cf03141e25ac19f86cb0db2284c5008f21050e14ac2d687d18fa21d9c78e81b111d916b62d6856913393c8679281b9141e10fc2228f2081c706740714f259e061b64365837a89530534259865109513c8e22288869e43221c50380bb0146039a34ac1af11d916ce0ad8663095d16b62d986950b593c7e0d68f1d8d8a0e5a781cead1e053c6e37a87649e3302e412f4f17805e073a78ac57f1e2717e43434f1181723a12787c57f03953c3627a85449e171f2c2d84f099c8e281a783c0ad0b0a0efc2164f058ece1f42781c9331dfa221c036896b1e0623b402c8ec1173e024c4ce4f0384f6267277ec1bd098d3bae0178e9e9d9f1c343814ec5831a04fa757c7090ec90ff61df83fc9d5b06e42634ea58dee0362742c59104bd3a062cd825e8e531ca43e84e7581b21bdc2d84e73805e01aa737c0ab01b139a60db8690808b010c02281a68a8313cc2a04e5b83221ed237bc6f70fa10e9e1c383a69c9f02b406c4e45805e0722720cc6f1ae2090468a4e2d8b220972633c1090bbe0a923fdc0331cd11fe663381f28fef0e3476747f5892e393a3f8c6bd1d5d1fbe1788e408fdb13b473747eb89da39d23f1c1b71df91f6e13c8eea84a70e1412947d585123a921bfc37f1d591f361d48ec48e7b155439e47b1848239ca3d7c1991c891e9636a8e848ed300ac72d445180523a021ccc37f0731089e0e1822688130eb42044405836638b2163c383058d077e0e081de83b707040ed41dd838207720f0c1c103c10a661d68404838b071414c439586fe0e521c9c37f07250ee61d483b8875f0ebc228444d875e1132227c3af089d12a625d84a8885712fc21547178ed21c5a3b3c7690ecd1ca63b487288def1da437b41918f620642388c7b10e211e263d887888eb71ec43d246f58f621bd2384c7b10e11002e3ad800a8ddb1d6c37647438eb61d0a375c7af0dd51e5e3d787968f971f343e547878f9a1e1a393c7cd0e4d1d263f187488f3b1f8c3ce47778fc61dda3e2c7f10fdd1d563f887548e8f1fc43a347338fe21cca3d9c7f70f651b8e3fb86e28f371fdc3cd47838fee1e0a3a9c7f70ea51d2e3fb874a8f6f1f143ea47ad8f8a1eb23d5c7db0f551df63ed877c8e771f6c39d46e98fb61ba23c5c7ed0f151ce63f687388e371fac38d46db8fd61b6a3c7c7eb0f1d) (ReplayFast.packedGroup 6 0x33c57b4fad905a0bb44174f9b8d6e1aac2e081a508762aac54d8a9d15263c4e21485a911453bc61c5838d15bb148402981f695b7137400a81f695b3120c56ac049079d04261c4838b0212177c1534ad3946a0bc450b4ad187120e347cd4acf93720bac4d34acd87120e347914ab785da0bac546c1151de217a2530c17906e10c4635b86ab159a2adc7d68adb151a2b5456e8acf048a0c4456c85bb0b46266a188cacf159a2adc5468ad515ba0c4410e821f15a629841c38391026a23a2546cacd1f5a3ec454686b10d563c4c75f4a8d959e3eb456d8ab706221adc0d286ab03322a341238fb515a22b4c10d821d14c2038456c85bb019a168c4324fb5951a2b3c7d68adb06221adc355838d070e3ed40668a61043e2b642dd85a313fe09cc4ec4fb59f5a3ed45698acf15b60c4435b86ab07160e1c7db821f15b216ec2d189f313fe0bac4754fb79f5a3ed45698ab7034a066453080e1026a20aa7daca8d159e2b6c18886b7034a1aac0cc821b043a29840708ad90b7603342d188849f630e241c383729ce3139c7384ad187120e2c15482b715a12b761c4838b15b93eb655b838907163ec456a8fad15bb0ae41568ad195ba2b447d9c5d505413eb67d78a8d156e3ec456a81610332067c0bd83871f5a24ba7d8cfaf1f3f0e240cc819f070e3e7a7d6cfaf071206640cf8ad51f5a05ec4968343122d3ebe27e8ebe9f5b0e241a2835b13293e961a289fc959b3d541c583891e662b4401b86b10d560e341c381d109ae13f41188adb159a3e947d4c68706e53e962b38add0d620e243558ad50d120abc337831b13f93e8e10e85ba9f4301d404c4f9f82fa0dc27cec92f125a0d1c49a4f9b810608ba14ac2950e352b5e28a83ce86233e841c5838d070e3e6c7ca8ad11d7a2b5c7cf8fa107160e1c56e8311156e3ea40148fa313e2172414b874101d61bf43e981150bd20c0c7ce4fa39f2a0ac4568431195ba0e241c583871e6600dc7d28ad1039e0aac27c8ad31f460c427cfcf9f15ba13c47d64f9f9f420e2c1c683871f373e7c4f889651f3627527d6cebd15ad3e861c58387061e3e827d5c5c90bd13ea61c4838b01da03c414f8ad09f433e841c38ad31f4f3e9c17482ef11d13e9e46382eb12cd3e9656e838b070e00dc0e784f915b23e8c06d83110c362b4a7d1c6ab07161ad41c3830f0c8d3e861c583871f2a2b447cf8add05563e727cfcf9515a20e2c1c38eff156e0aa47cec30f15a53e6e1368ace9f3300bc7cbc501039d3e561c4838b05420a7c26c8011039d3e4e1c5838d008e07ba23fc49708fd3e461ac837e8ebb1d2c3ae4f8f8d9e14f42dd45d98bba17627c6c5f10bf237fa7c5c587088a09dc2d84f89837a3e1e36a84c88df3065c21c46638df204520adc15b0cc612b27c2c6d10c9102de05a80b700353e0e3688e429f031b2c2634f1b9e360e627bfc6d109893df63018125058d3dee0dd8f69861a3da27bcc2610b5a1aa47134f7386ce0d4c4d6447f824617fc23f4f6b9abe0f646ac4f698da61a42746c0831d193d9e17881210c020b1a7b2c12f091d3d8e2ff8622820f048409189a28207041c08181a69ebf14e42de4f5d83620d6435f82f507291e961c583070f4929261c48155034d25ae0aa833a914b2294220844514912296458843f11491c5602d8f5e8e1f08cc2c9896a8e17166c062843a82eb05d407d45498106151e2ae82328703151c26a854882d3115424540c982960e040d5870b02d2032406687150e0a04f2385c70f0e161c1437180cb02793d6627d85fa83bf00f40ef4e818b363a027a6c05b02893cd62b18234946704440d4816a9043051409fc7090ea1029609f8eb9014a28d214dc02d00cd066e09382d4814b066c189819b1e6a26e444d828302aa02944108901062e06bc222805b053627a40f18a330182019c5f84a338712069c12d822b1c5d066e44d8f3513720a0c0aa80a5071224040cd88f500b62f9c3f8c04500cd066e4dc82831042036c0d7844500b60a6c4f4819b146625ca14dc28301563a943f8419b82aa02941c481e311da08ac0cd81a705aa0a6c7764f359136111433389b906e60a0c6a6415182a204640be419b833602947174f3381fa0a7a798c12f09193ca6144828312b93c1e22e84789d9f1e0c3cd8f5d085907b613081e503da0c52758ceed04c13a06062826094670be402c8e4517cd283632e8c71103104fe09f8eb9128504fe09f8eb9113504fe5068eb9027e036a518c02d00ce28ae00b811c827f06ac26384c30d4a124424d89011462044402d8123088a04fc38087030f061c3474084b31466353c7838a2a9a9f102c6a74e8199be05ac2318149029a12b451947859d9e05a235ec6bd0f09353e35286a9095e067421c4a13860e1a44507c6a70d522672506ceb91469281e0a38f4d01ad280601980a691db078c12e825b0d6623b24cec1e304c223b60d082da910f148402983ce90330314740440f8dda1dca06dc40f110e036c79947e387d6361a06dc0db1eca2804140899c881f036c7b28a0104fe267206dc0db1e3a23b206dca0f0fc6036c443421781463a8206dc217140e02ec47681b5098e1aa421d86ab01b620640518ea1030201242078ed4842f10fc10b49fb87123d62499c02d008a006a476c9331eca280447681bd098e1b2c509835f0daa283c35480db1a9e085c2598a0d087e))) (q (ReplayFast.packedGroup 6 0x29ce24083e50c4d23de1af835311ed19de35f86510ced29c62a8856d89de15b2536c6cf0c99193e364864e81c7064c0714a6b8da23bf2533c3190469010602081dc94cb190c2a24a6383ea2f4252fc75506411e5e3cb874094bb01dc04a429980ee154414c42298aa60904114471f859207d236ec71f0db91e663cc89d58dfe045239dc6151ec91c860ee828f0e761c823f5c24f15f51fa636187c7872a1f0e38c862282db06b40b647bf81ee173422947bb95a22b822b8c5530ae11d9e1a389968e331d9c3f446fb838a1d0c38c4079822e1bec3b783b8807f070403c803f00151bae2518452899f133c14b45b98052045a11bc6eb0f8615c2076c38907161b7c15084d901da3afc55940ed87120e2c14f82a109b213841c68019046e1714076852f0b72007c3dd87bf1d7e2a5c5478a93049e00a415b838b071a0e1c4ea8ab713ad1efe75f8a8a8f770e241c582a109b23e543dd8ebf152d1eee75f8a950436087452e83f1155516e62dc84f109da2a5c7d78b2c8b730e241c585b909de3ecc5598faf172915b61dc8e650ad91bae3b88e568dbf0e241c58fb28b730a44598452f87120e2c79945078c3617a2214c5530fd50c4600c82a6803f1f1c188852f0852141c5558f93003e29fa283c3111f2614bc21483111de2141c00f8fe48a0f10a452e86df0ace1f1c35b81a50d56066407085bb14ca168c5358ee8885314bc3e383111de21bac21480231f8d10a637586df0a0e1f1c0d2819901d210a457f45078dd61b7c2b387c706223bc435b81a50d5606643df8a710b721eec074850715e51efe37587be8a0f141c76847bf87ca0f7453a47bb834a066458f850301d22bdc2838e9a8dd73e4c18846df8a5e0c447c986df0dd61eec3df8023003e2a5a3dfca6d004e29723ddc3111f261f1c77886b70d56104c74b85c10f7629fc7f18a5c8f771f1c1888ef1003e2a82375caaf003e2a0a36fc7c706223bc436f841916ce2e3c1ee8b448dbf0c447c987c70dbe008c0148a8314be13f47db8a668dbf0c447c987c71de21b7a297c7c706223f74774852f0dd61efc3dd8b1716511eee1888f930f8e1adc0d286ab033210642dc8b6701d22e3c54185a901aa1eea3dfcaef08322c02375c7c706223bc43758f9315ce2bfa375c52f1dd23f7418881a503323e4c07485068dbf3f4459445078d6e1aac3e385670b760c447c984290b46141c3dd85530aa23f5c20a8b4b01aa29ca214c7c7165210a420a8b568a0f0c441078f930d6e1aac3e385670b7607e477884e70b461eec375856d0f7e1b7c58b8507166e035453846eb871a0e1c21ec26904fe279a214c6b706223bc40d283ff087a1aac3e385670b762d0453f8b630b4e10a406a88a28a5f3ba47ee87c706221adc0d286ab0332298c7c980e10b7614bc53f8aff171e2aac06687bb0b4e2d8a297c6b70d561f1c18885bb034a06647c980e10dd614bc2a98551150e2a6c56f8fbf15e92a6e2d18a6a950f2a3c7df8a9c94d70c447c987bb019a034453a47bb841e0e2c1c38899111a3f147e7888505c22c12375c3111de22d141f28a828a5f0c447c98a6b0a5e1eec3758a8715ca139c18885a30ada08f41238adb151d2a1e1888f931de229c45798fe1153603341238fc315c514be2738311041e3e4c0fc8ef1162e3f942838af30b46091c2b6450789ce141c1f28a65150e168c2974a6b8622083c7c981f91de21f0c3df86eb0dbe2c5c7f28a6b15ce139c2d1824715da141c543852e95db0c447788a7115c603347df809500ee2cd2543c3e507c22a1c2358a7894d71efc36f87c30dd61ef471d83111f263bc403a8241044e02545358ae795e62b961f28a6494d7139c1078f9303f20e2c1c385a304e6033450b8fc114d614bc17389fe94c73f747cd87c706223bc435b81a50d5606647c98acd15be03845708aed14c62b8c54780cd082610ec57385c11e262b927cdcfdd0f8e0c447788f931f362ca45a08a7f15fe2aac2098fb5047601d45b18b571f8610a42aa86e5000a0a627cdc3111f2606940cc80e10f8e3bc435b86ab1f36104c2e08fe51fc60f941fb8b369fcb29741f28a9a9f372c5c1884aa195262a8406a8f9a9fc7069435b843b14e2299453a8a730b52034421488a29da303547684ee99dd20c42768c38d070e08247684fdd86223e4c3e383111de23f747e34fe195b60c427efc2770516238a7eec7c706223bc41f883d916811f1e188838b071a084c3e34fdb87160e3446882eb13093f6631c853e9faf2b847df8b1a9f9f0e241c5888511220a4c4464b179de22c5c7c98fce9fa70bc418189a09dd30e2c1c681ef001a3ba2533cf9314d63f4c2808a6703a13f5618d89aa94cf3e4c5328adb14c606940cc838d070e00dc01a8a5f14ba03847e2823b14ce0aa442b898304e6265a7e9cf9314d61aac1c586b5070e191c47a4ee987160e3477481f095b70e241c5838d04622b6c1174fd1962e3f3e1f28a6c9f2708447c9479f929a09cc4aa47878f0e1e7a7e6c1231ec63e9e724814092cb3e9c4b24a87950e186c5354fcb8c36036a7e4c4e10bf5103e2078fa09f8f29fc1eb8a709f8b0e241c5838d05420a7c26f801703ed2cc61c4838b16623ecc5834fc380ea02527e0cef107160e34282850703ee011c5384fbf87120e347dec565011a08da7ddc7a10f693ee62a9871a9f6f083c7534fb5819a) (q (ReplayFast.packedGroup 6 0x37864a98a391bc2090c27c8ec1193537864a98a390d5e1aa434484f91ee6383c67682b9133613e468182871bc234440fe8e45188d378668184f90d523f341648d391fa236044d5831b1b0928e627c8ddc92a7140451c89531bc2149435986a90c8e168c1d08fff200b4014803d00705ee0bd4485500781b60c0c4755005946a27fc17e88fe9fff140c7ff5003946e28d42f289fe9fff09146c383e91b1537862808de09fef266c1ac89d09bfb09cc4c64de18b461aa41d089b70a4a1abc35986890c8e27444e78dd50b4635f64cd85e505ee364a51cc5011fee254c29286b30d52191c3578689074235f44a582811ff60d8c2938a3893d7275c1b189ea9afb149435986a90c8e0e8426d84d90d5e37846c8861b040e3ffc0e380db05560adc6be8cd101fa2b941518dfd0036056419d822b200228d413389eca0030a0413589e89fff25fc14089729fef254c29286b30d52140432386af0d120e847fb8dd51ff63ffc1ac852713a53ffe29389b89ffb095c2ce4ffb8a4e036a7fccfed13633fe41ac834113613fe64d5834d13753fde6f08d910c363fd64dc80db05ea237a7f9cfdd12b53fbe0c180b9132e03841af81b5122d3fb64cf8995068e0d4c4cb8ef3122d3f8e06688469fab0f5c6424d038d52257c4a7835906ca2554779890c92a7254c6818fd50a06086c7f682451fc53fb610d85030b5237547f1c3e907ee30627eac5a91fa93f5e02483cc9fab1abc35485030a02086c3448fe312963752681c9531faa16a435786a90a021a247f6824512b6340c4e881ff04120b247eb4fed9fde091c2818ec11c8a3fb27f7c5a912b608247608e4501ca2e8c06888649fab16a435786a90a021a247f7894b0d5e1aa4280868912b6340c0ff820905923f527f8c5c91a6f03c40e242c989b2135c3578fcd1a6e0cec164810505453fbe28183e91b8d3fb664183f117453fae1f88bac9297252c1b1835d06ce24c477989fe929728441b0835512963bcc51b4fe98b363d926eac6af0d5214043448dd49fcf19b44e84fe587e2320a7f1cdc707e230927e6c4d709aa3f327f0c97506ce243a7eec52712b93f5e3378e4517a53f567228bd09ee700dc0e44df187e232426f7c1b501c1343e0788b4099330a144db495392a63264687824519c137564e88d0313360d641b289b71c4e248a687cc991fba33842d189d10cde140c280821b1a1b37c41f88c429a0727444d68f73068e3bcc4db4ce18a06086c6f783f118813266281821b1b820fc460e49539d82254c670824504863262670cc87048e37524a9c9530d5e1aa467081ff1a1a340c2d185010d12343a670c95b0b4637542808e0b0392253c01b82b919c1254e26b84d512a63f3c7e6c25703e60054119495389ae135435786a91f9a34dc7eb89529f9b1c7c00681c89a6f1abc19b833904ae022c119495389ae1aa47e889531f9a360469b8257046136061d28ef31ee60a240dd883910b60d4c4344d379a6e168c4e889ad068e26da69bcd811a6e0c6c7ea89ac9f9b08247228c1c92a7256c4af89531f9a168c7798dd5068e2552687c9d10cde343a7eec6af0d523f5e28086889ee7248c7b989d09fab168c1438fd51b013f4626c84d505921c7c00b82a69f9f3f3c12282391a6d3f3e6ea823d1a453f36486895b12be254c2d183531ba93b960518ee51de625c4426828312a93b462228ed09f9712847bf4fc7892e3f320f6c0c103d9141e274850694eb124c53a4715835e1c52327c3890c9d3ede01383b89e8309047db4dfd825637f2763c1ad1e813ae61d48ec68e7b06ec75c41c383861cf27e2c4a11f053f060c9819d01cd3efe1bd815506793ee62818ebe9f6f01d42a982269e6318547984fb58a22144c35c42c58c020b127d9c4f904453e6e041807f04bd3e560dc84c29f2700c40334de580a20f2a61bcc3707d60f7c6f24c37986e0f4c6164f658a320f3279fc6b70d6604b42468f13809a069a6fec1e905b510be0598589085d37b679f8f131bfa0f946f64f139e7e3c4c61583dd185d3cfe7b28dfd1e7e37b27b2cf1318513cfe6fe83f71bc537b679f8dec9bfb0fac1f883d91bf93cfe1fb83df1bcd3c4e7898c3f07ae30d2789c3e907a630e2775c21f1dd53c2e2ec82a49de302ec0d34ee98362050276ec3b10a423a52411c1ad036606c44114ed58f561e4a768c585015a1d943b186f50f121f2c79f80d89d2f3ebc2de4e658b26138a5cac40b095f353c2638193032e12bc3578438971f02b4221858508592d9e041823496c71aa4357868696af1b1c3224b4b837a039a10bc1b5042d2d161078f249683172414b46eb81e61baa59bc5d50bf52cd67b18b318f361f7258fc21b00d52c5e15b8fca960b08447cc4a8b805e2a2a10ac2151db92c06041823295ff070c2738fb895ef0bd457ac14115e73abc1ca4429875210a47328ec68897157411a43c388960f0c36d4aed80923b52573c55d0b012b9607e82a495c7086c78b4adf8a022ade01781d095670c143fa4aaf89ae08d2555c55109461002214c241085127564ea87728ff300543fc4aa1811a15941d940b1802a029a057c0af01621b6a505ca0b0ce52a762808ebe953708d400781d0952b0c941b84a9385ba0c4a547c3991e161d8a545c04700d52a1e07e8ecc950713f47a94a7f80920f2a53ac5ff02461b0c18183990ec21c143ce87e1028a) (ReplayFast.packedGroup 6 0x8447ff81e3188e274c06682fd104d380e70182ab056e36147128cec9c07036c46982f11325376e38f8fef05ee376a0e1cdb90d661aa43238e0f1ff61a440db8795014e01bc67680851a720adc01483b91c06215c3b582771c76070a7fdcddf0e3e3fbc2cd82f7136621742218e069e5b36e40e48037005e33b462382b7040a253a705c6af0d52327e2f28f1513a10b2627c82c90436311c64f8e3099c3135c3598ce0993f0fac7034c0385420a8c1b48ea0814b300c06d859b01491c7e42b828b132d0b2627c85011c1e13547b981c91d8233b4006802f1936311c0668ff705910cee26a86af1f9a1c7c19e42c9908e215c0fe82b11a221c7c6c2420789f2140428181fb0d521acc19d82c90c8e273c1039009136e401c6cf83e91c15081e28084f90d661aa432389cf040e00bc4cd8c9f1e5a3fe61d389b69e5b219417b8c7f01a2382a64fc99b0d5e1aa479689b705ee2ef46de420790ca13e428086b30d52191c4e7820712b6071c7fd8ff90c36327a7fdc99b10ca1aa479689b705ee36cc06a8c149e5b266c348817711ba1e547968922840f081c1048c149fef06f404dc09b034203826f4c0bb0b39298e1f283f11bd10b2619d82c914c5338605c8fd101d22d9c192819515250b2626a85010592086c625cf2f09ae1354748859c94c7298c4e784d50a020b2410d899b0a02140c35786a9074a2ef62f2868713a10b264cd8f7312b607240ff8209001a00bc6258bd105922ef2531c4d519c226dc186830912b607240ff8209001a00bc5314ce18a062194142895b0436338406a83e918610cee27c85010d521acc2d4833b0c8e3fdc8048ffb0a4e26e446f82f51b6540260dd86909fef0e9c7fb50039b3e0fc460a4fff90ce036c60188df03c6269c1728ff9982a033463f4ff78a0213e435986a90c8e16a47058fef93723f7614588669e5b0bf40888cc09c1736cc30d8e0a9807219c4d7c277131d02961c7833f10ce237c4d389c1014a048425f836f06d6249460189ae93a7260c13b8856814b02944e94ecb9d263cb42ce479582f21e52750c019014d37e67e880b901c20c4c0ca81b5152a0b726edc6af0d52265c4dc85e50d0e376a524c37306f602740bb8a491c5e0c4a66bcbbd07e2335a6efcddf04ee09d442e4ddf93120a2c42a433b83f60cec2d48ce09bb726ec4f5c28b10d10cee27c850109aa3dcc76081c9001a00bc19d839b1bb607cc4a989ea9bb7363c26a850109f23dcc76081c9001a00bc19d81831fba0a242948866993f327c0668c4a9b1f140427c8d7d8d521acc6814c03822203224f5c4d709aa16744a682771d42211a4a9c2091d950e966fc83f118950cee68983a504ea0a1c4a680b906750e964aa89970412312c5de8ecb05930ac438f8c0283f7254c0fd82c913d6091435483a10d5e1acc28084f90d12191c6ef8d8f074a401c80149eb92a607ec16489ea9aef078c16d49eb8d520e8435786b30a0213e4344864713d626dc4e889cf1aee0e443378dba9aef14046be49eb8a021aa427c83a109b61abc4f58fef1bb626ec1c882750516267c7fc8dbb132221a41ab82b9055e249c65f8d7712d603f412b822b14323eca7f7c6a90a021acc27c864713d60e843378dbb072226e47f6c99705fa235a164c50105913f8e14488388137135c26a86b701c6038477880b90b39025e30086268003026c00080969fc301247694eab84fe09ec4b84ddb92be252c1438eab1375344e689885d050e211a689c28905162552164c6af0d521a2428184f90592086c68982451b8a308c6eac3eb1ba50e9612283a49a271abc35486890592086c6898dd51bb619bc75b899f137609d414583571ffe21a449380b91dcb06d405180e09bb713e42d38e089b03266c2f289ce9a2713e46ef86a90d6627ac4e8899b0bca273c681c4a10c8927ae27c83a4867706f407042c989f20b2412382451d823222164c4f905920cec4f58d03050e3fda4f5cddf074a27443368dda874b169c6e942c989f21aa41d281bb13d6340c6c082c9039200bc51c866f1296274251ccd1303fa31224f5c4f91bbe13e42818dc50d520e940dd89eb1a4a3f3468281c91d8200bc6448c2303fa3f8a4f5cf73199e395c3b986ed00520724760802f1912308c0668fc29297257c1448868867713e44db89bb0b4e374c3378e0883f7254c51c850106761aa41d086af0d12136c35b84f91c1e36e415a839103f6265c4a58a03048608e4141826b06a20d9c64d8d3910fe27ac4fc892f0106095c0da825902aa3ecc0d38339020228620fdcdb907221aa41d086af0d123fb41218239193634e47e68d1103f63b947f04fed9b720e4435986a90c8e26e44aa8de1860a235a19dc95314720cec6f04fd18172096a19dc6af0d521a2427c81c71c1e0cec12182391296326c69c828105063f441d28ef3037601ba7e8cfd1140622741b080a312893f461b38363125e028c43f433b89f2086c62381c7041e136435b86af0d5237547f68ff91fa209d41458fff067609647f7899f10d20d5c15c82af124e33b46c28155036a389416581a69fdf0d641af88571fde028c48b433b8676067412d4fff93060d644c84fed8d520e9477981bb1fda01bc64d80cd10d220e41b288569fdb065c0c98d110d5e1aa412d8d390676093c7f68987069a26427e8c9bb132e0ae415785e519da36144dc830b1c49)))) (q (q (ReplayFast.packedGroup 6 0x266c26b84d50736047c4e7810f0436071c1838ecb1336219407788dd10ca016c5f1410f8a0213e44cd839b023e273c4ad81c91d8200bc04d8865021e016446e411f89f2140426c830d06123dcc0e48ec1001a0044017809b1809034e057820709f2140435786a90d6626dc4cd80d30c8e273c17b8c9f1b75034e05781fb040e13e428085031b1e0c5c107821b038e23744e782df136e1c844cd886501a60354087ce0b1891034e4328273131a166c19f86c303620e543b286f50ec21f844cd80d301df03bc64e80cd189103be35786a91779034e43289bf015a266c0478e0b0f2a035c0ee8628815f02bc1d380af0386169c10384f90a02034c07788d31b620bdc46b40ef8b4e03bc17e8db081df1acc35486470b4e376c6d840d389f2140435986a90c8e169c46f86b30d52191c06d89b905ea36c2057c1c3040e07ec08f80af0676086c1cd80cb89ae135476540af8676086c27c80af0b4e30fa057c2df07360cec1868307014a169405788d3104e235413b860111a2166c46c80cb11a61abc35480d30bca3c5447040d387de1042065c5010d5e1aa431387e70f122e3c06585e50d0e2382065c3d9082102be16f839b06760c3418380a5038e07e42d285a709f2140426c84e5019602bc06984991c09034e19f80ef0fce1f743ef87090e961d1c08782bf0bca04cc06981a910720dbc43441338922050409181210263126c4d1410f8262044408780cd10b220e414682c4821f043464e8a490bca0ac415082c506d626a2057c4f90a0213643ca8c03026602bc15d8499021d0aee26b8b010b4a13e4280849101de1f9c3ee87090e960aec13b885902421fbc1628141049e0ac469d42bb80b62152057c4f9026614042818583049a166c0ee80af021d04ce06981330352216465b8839051b0a4c1b4885a83bb04dc1f78cd4821f383467382b11b0502be1c785a50b4e124407787e70e121e2402d87ff0ffa2164146885f02421fbc39b8141007a1c74010810f03ba02bc287842c81df1244313860100b62162065c5a50b06203c40688571326274c06580d30b3626640778291892218fa077c4bf024218041c186270fde1f9c3ee87090f1206443a587b302822e3c07782c50a9e172c287831f0df5047e0fd81c3040e0cec10d85a709f230fc08f81fb0a02081c19d821b1a12039208fc1fb0a02070c103833b041e086c4a5861719c21694281840f0c2e0b7c19f86b3062634c414581b1072a1d8438287491b0a37e415d829105ba047c0978141092e21826fcc10d08f536161ca87610fc20a2c24886270bfe35f624d88609a63016c42e4ce18d661c7c4cb827519c2260a4a5c33b09f21404698894a99c333846fc4d31843614047fb8d098d5e1aa40518c758d0e0dea628c3bf0901252e35486b31a063fba207c8d70516209a19dc4f90a0213647b981c91d820034008802f081e0cec1cd8c51013631d46248bbb0bca0ac44a58c0106d60a9263acec1039200bc04d840f002213e428084d918ea209c26c850109f23b040e48011005e103c63a809b00be211a63ac289019a327452485e5054a0dac4af4c51881e13641cd809b18860c24602c2a3180a300462482b11775310e7948866980b136426a81f505462924066884703fa28e465182b11a01292664e8c51056231d219dc1c9005e00440068ec10d66344c18780e3013606540da837106760b747308fd10a5b14b413a8287129914b64aa82711311103e4a7828704e20a244cb89830306215a103c1c303f60cfc2d18207081e237428185010b4613e435986a90c8e273c4cd8d850a5a3fe435485a31b0a1abc35986c303620e543b087490fc22ef46d08c17057a084414882d707da269430086228a5b015c7d981d30b4623747fc86af0d521b0c0d883950ec21d243a787e11ece26945de82bf057a04dc1488f631cc62712207c4f90a021acc3548647139e0b26296895a840f070c2d185010a0607ec35786a91336081c0fc820f0436071c207839b061a0c1c4e78a49018e026c1648c9f18660fa462142c98b46266c35786a9193e168c26b83f1059129262d1899b0a021abc354886514922f8c60280d1193e2eba602c5a30d5e1aa45de8c4297c7269446e899b09b2382c3ca8c03177e3014088829312460da44d64a498b46219402d88dc881f070c2d188dd0386168c0fd850109f2081c10d89b71afa071c107840f0e43039426d84d709aa1abc3548ce10b3a02ec3438a48881f0b7c19f85a30a06140427c899b040e086c6be89cf0d8606c41ca87650f121bd435786a90b062194139898d0b3626fc02d840f177a02b45d78c33004e0344538842a881f21944c6859b137e02b42808503011e382c06b83e918650b266848509007a1c84126824f160234c2103c5a31336140428186af0d523dcc4ad81c91d8207fc104800d0022007401782c9040e273c46e8c9f09ca2ebc5e98c33177e3f3408883b9081e2f8a103c309040e26da164c4d909aa07d41518bb117a60ac45e24207850a3fdc43241c389f214040fd86a90d66081c16486471b72070c4e7899b1b0b0bf446e41c389f20b246dc85010d661aa43238e0f09b63cb40e381c32012376c15582b71b0a33b407e80b71cfa04740da80e69bb7036c4cb830311a5070e27284f91c62140470786b30d52191c79681c71b7213640e18c9b1bb61a440ca8e0305b6) (q (ReplayFast.packedGroup 6 0x34ae69a83f11a5537f609782dc9bf315ec04d4b8f904e09bc46848219042244250dc98104f622ca436c26b050621aa425c3090c8d2086491827b10811a66621827d171d19ce33986990c4520764bf827b1161206e42588368dbb2104134892a8d7b1aa4359830d0c8d10ae135828310f10f06135828310d90e0e3f3809681eb064c2564091812223fa06bc6bd0859024613f883080f70c0c1758a1a8083226405684bf035e207440d8a1710420e0c09087150e021c1c3a587830dc61bcc162842b085a03d403d80d70782010404886dc9beb048c6c78e79028937ce18f8dde9be306f45f14d8f8932048c6c74de982420b126edc6af0d520cfc34548219132285c47f805b02423d9c0d788209b1f0efc6c2c5ff09011e160d4878502811dd66f9877499ab149c24c8cd498eb0c7c6ef8865131b37f44db452d98ea1bec29689b704da26326c1c3611281026e27e809a9a77235c468827511b934c6698826b0502238a698c8ff04ce2392579c60105e2189a0a1c1b102220d5c5798142820b04140d34d0981763422689ce490289342604080851de2121c21b4ced828a3924311482189322082673c13f1ecd338609782da99af38ec7a04c9587b2325266ac6c10fdd32de5d68df11935292664d8a491921327e4d9828b10bd28164428441140932766238df507b23802020c50f00813266222843f10bd32066cb8c0d07b2368a63fc1ad06be0dfa63ac6fb0a5a256a62ec3bf0a4e380209ec111027906163218380828f126c7214143828e06140a14a4987ae325241bc83712d1276666b8cec9327126c31f484b933609ec4424837929e0a0c425482d905a09f47f1482d906e0a0c486428d8eba0a344ad886504de2632407c3a51a26256c64c88648fe33bbc74e825a840f0f34060825a8197203c0298fe88137032c1d3809a83f70fa463b40af905a0a0c5de409b9492026c05781fb1326081c0de84d709aa3ad44ec42078a020844017831f01a61adc10387f09897312c390900718b9312e1408283185a222c173887e9327026c4c981fa985b0a04141889a932730b44c9415782ae2862616c0df17c71aa42634a499c8a026e06580af03f6292404d487d93da09a4458482d97c621f441582e7105921f617882fd10f92f8e44780db05ca20ca04dc3a701352e3e428828312fd1fe61828830813730b427c8fb309ae135435b86a90d6614043238c4b013606540da837118ea2e3c5f183250ff208ca63ac1e304ae23d45f14c4b863e078c12b8c4b0e422f8c62e827f05c2223262eca3505ce285a5f1cbe318fe08ec68e4c4b8d5e1aa41408283111621fc44d82e7188a179478a889c988b32041238dbc985b3fdc1d24c0593de091c601cba118fa0fc463b4be3848e08f462e4a4981960e9c524483b907620a4088886a977b2ef406d89f305e223aa5decbbd05fa0b9c4794bbd94360b944854a49819602bc76084f914910c7e18f8281050609ac4384b8f971e300c19d4b8f850209ac5de4a498d661aa428086470a063ecc26b8b8f17c6078c580833b1492300e601826705ee27b2601c8ff05fa28d25f1c6b30d52191c26b88f517c62c045244be38d661aa432388f504ae29225c7c28104d62e3c47a81e3177b400447182fd13ad2e3e7118db30b4636c2524c9ef047a346c5eb83f11a2d27be8018db88197252c06549d99bd2039a4e9c1b11e8d26a64f78269116505c60408170933322c413f8a349327396401581711cb21adc01587690fe12536466897f092e25e23aec75d050609ac13e8848874b0e943ed8281050621324a5c21b1c891bee37d828104d609f44b046fb8df625c41338962901f014c0f9480d8c02392c38a41338d8606c409947ff83621ff61ca87190c4d1ece13f844114511e562f28f628f1333c41238c52840f06e410340cb9e7a032a3bacc451c3a30b2069c19d01a6096a3aec75d109e099443b475d84d209ec4b14749906209a44724737910a09a44ec448780a2121c1e742bb879e37b2065c0cb03f602bc62584f90a060e9418f820f057637b2390c9ff087b09fc44242bb8a02135435786a9057606e463a433b93fe099c4ec431f887a2264133887685770aec18f833a8df709e413289e6874b3aac3ed884e8677166c35b83d11d3a005419d40cb83f602bc37d820f05be1cdc3a4839b060e032c135828309f21404281872110f220a4435886d0d82149c24c83a502421804313887b0fba0dac3a5886f05260b12390c4d50a0613e42cd863f1bda0c7c1e443a58ad217941d287208577166c15d431f8b361adc2438f65002a030418f47498e6e02bc141828109f2140462586af0d5221fc44d85270e421a1c44e473783f602bc37d826b05060a0427c85010a0613541868c4b0d661aa432288710b36127c1e48dec8df709f41358283050207240068ec109f2140c26a86fb0736026c424859b079a37b2390c5690bca383a37dcec11fee21322e5c6bb0bca188a2d2c6bb0c02048472d40b1801a02c22a7c2f512a9104617e894e82e305c4053428d851a09c4144885486df00cc3ca433b80a20c7e2d68e6704b50aee7b283c9002a030479f85ad0656096a146c84704ee2532103cb6306f507761df83fd0902070e3cd877482673d9c3ae8394823f0bb446a410f84ea263a077c1bd0991034e195808b0b5902be0fd8207015e034c1d3850109f2) (ReplayFast.packedGroup 6 0x1d843f0857d1cfa16f42f184990a4a1892389c09700823cdc18f809b04d2099c4028a068dc71b8c43c827f13d11b8e13482671135122608881a90d7617943cf418b8882062a22bc6510966053438942bd8e8a0af2052c19505b1010604b85910dc6010405288ff04fe37c441840a580821b8c2c8859b012e026c1408283120220bc7008f4911f610fc2938e03120615a470340418f4a3d243d280a50dc616442cc859b012e026c359899908ae37fc390804104fe06c436188a31f1a04b46ed88ab072a363c3d087648083164404b84990d66203c04d84571bfe1c843ed85990b3609342c18a2911321ecc02d8c9f008228bc0f1812f09120b741e6829d002a03042d647a59be2026c2c880a50dc616642cd80970d66266422b8dff0f4a09fc0d888a3116638343b0879d1b1e04b445547a58d66025c2c886e3014a266404d84571bfe1c842cc859b145222640968c9f145d1c8617e8720814b02947a4809705060a0437185910b32166c04d86b3185a115c44986c11bfe1e9409684990a4e0e0c44a47a585fa21fa052c6a91dfa029404d85911c06025c14182810dc616642cd86a9185a224c44e8569028e380444a83c918b902963548efd01361644701809705060a0437186b3185a203c22b889d107e1b046ff856906ce20fc0d4889d10fe0dec17e81110bca36447e38313014a22520c5c05b0126062a371c1bf17c51a6601a806e847f349c11f467384ae1eba23ec09b03a1115e22b881f04fe201a22bc28105062012217c83704fa206a0a4c82d1041050e34c881c81af286c13e828310a5025e06b80970292035c04b8629052214f435486b30286025c2c6858b0136200422b414989423e2204bcdf1012d050e2f78d02812f204c06b8097051a2194148898c81af025c354814311be035c77e885481af204c46e858f11b2026c4048bb90b1a025c35485830d6604b446d84931dfa23440598827171e11043d280d711a9050e04b86a90286052477e8e308293025c4c78813139e163c4e0809b102a2ee42c686af0d660e9c09689c70ce60efc24a812305be06a40a487010282044406d4149816612fc1c287830f361b8c217847d029205341ff8449139919ce78e89248287050c3548eac82873cf469a86a91dfa388c04b880b012e026c354867310221b0c63284c10922126c57a81430246016c43048119022281e74e8bb88ce7025c04d8a071cce319424c81a91f221d7c3e287610fc217941af86bb0ce618942b385250b79399e35d81a90b1a163c3598811132e2ee408885e51f8e04b44da4e239026025c354898d1dfa2192539c1230bfe12640d886c306be0dfc4e987610f3a1f84539480b9cce20e2400c58d0b16025c04d8801177209cc4054c659c46260a503ca0710d11c4e0b5871318c91e7e09086010f3d246e01780e483e707cc48b8345132907ce1ab8341123504ae16c82d7025607ca755c15904653a762f88e7d8d5e1aa473240b7834203a2016c0a301ca039c7e0815102fa00b405b4e798342039a3e1c3031eba17943e1485590aa209a718ce311371399e48e8273122903261a580c89ccb15f43434b8f971e2312409cdf11025392629386269c07155c2c04e018a2214fa6f9c275122932664cb82751305217e18390089027025c2cf8f3d1be5177e2cb8e64812f37c42c88097013618a446e859110ca204c6ff859b137e166435486b30bbe273c25085ef10be3e1432289c50616149409189a50c06110402d849503b9177e2c888650b3626fc4098dff0bbe32644e28c9f892e06bc7004c998b361664359812d893604b242fc6b31ccd1cee491835f13a1177e16f83031ff1122609785df0e75025e3548efd012e128431482910b2a166404d86a90d6612242f78f85043a19123eec36512390a460df8f68812f37c404b41079c923ba204bc097081e025c0838fee812f0a4404b41078932025e04b840f012e3fbc3608527013616642ca84890b36327c2c8853f0c521acc69a83830fba041c43047dd893602941898db687071f746c74107851606bc70140a5893639e204bc5910b363264314858314260e9c0df8eb705be029429386c1012e236441388d5015a035c4c988da812f0e9c16f863f0936041c42f886110b2363c5988096820f041c02d81af028a1fd4384838313452bd60d88af49cf3078c0978e550bbf177c16e4e67893a04b2009c01303a1398617a80da95eb04441ab8af49cb7078c18582228913200414584579022138a096c4570916122409683cc87630ed41d88488959f3f4c56749cd89622732509c3071426078c3d74e4b801a07423eec5ff0f361f7431342c98a4e0b22314c09b0395189631486930c49200640084e29887310c4e74e3190ce09cc4c74e2384e6215a092c0870465035e09280d69c3b19440a686750e2605aa707c12313a538361ae830306fd37e63f087c50ce7179433940d7877e180c06b4da39b62368c1eb8d969a6b3fb418182f711a5026e6fc8d350135382e2fc8b629c0b20a4133882e9c0726d4700c05b1be9281e4c8827313752156468827311ad1e7e7d386228f0b0c94118418b8f3e0d84088818b031a1e123cfc1af0126044450342798af616f2132c79f1c02215413c826510e1215642e826d10a938063cf88471092099c426479f8f3e09ec142826f13111e7e3cf827f04d2258269ac4f90b79))) (q (q (ReplayFast.packedGroup 6 0xfac1fa8b331c6311b45c345cd8b9a0a5a711c6cd074134b601d8e369a530e2c30586b8901b12644064ab3835e01645594af38b223172246c49915e5014e029848c8df31be42614bdb8a6e14c427146118daa163c2638197087514866948d2d07ca2f6a246c52107991166308848c876b0ed422c8eec9c270cb479a4e0d89ba135c2a24e0787aa2fb2306c25d04be03040fa45db802a02f40fa8e388baf176c2eb86b8891f183435c85db091d38162c886d70b8237d41d34dfb9da6145438980531c7137d610e85729be3145c0fa45cf8ba2173c35c4deb8cb60cf26f4c285036611047904ddb8d9e39fa587cb0f034d3756279853e8def181c30284e2880b111436284050dee3e2a0c6c399031a1d843828d749b870ef42404da38366368a221c1b3015a1b142c284431ce936c62ff84970c4d368e78d80d89b2f0a2c46c4d938b1e364636a85c09b0b048c24b8d849af71b4c8044d75835e3d326afc6c70d0d34ae34e85b096af17b45ab49638c121232472c8e517ea35bc1f88d5684ef09dc4b1884f04e625c2472c8e507f20fb45f5455b8ab60eca401c3c91006258628e86b8909b3ed429f484984363af241bc8371b5909de13b828b04ea212213bc96104ee2132502c88704c2166c401404780363bb4023826091032814222843f1101236e36088da8e3f1c7c4cd48b1916209fc4e74d27937230b451a4d238bfe124c628443d887a27fc141887e887b0a0421e4d1389be1c4a4cac4d509ba160242bc85713360a244a7404d879e013421c4767936226543b3899e80d301240344d038ab21602670c6af0d4a16ea649c6af0d4a16fa632c5330a723a5262ec53d0d9e17024bac5150a8525be2888fd8921f243c4ba835312dd0c866d183211b3a0f4c6d44af58abe2bd241ec1af107916261788de88a37162476243c38c2a33821d5c3ab0785032e28d80ca93b716d44ed406b809201aa620cdd707d2370a61fc0491ec91676288859c987b0f4c1f48dca986f05141c9ceaf07252f8e25a8bdf8f561db25d3c4fd03992e3e28d81f08b5716ac46c4af58a363ff2569c51109f2150a567c955118a0c0c4ae45ab9e0a16aa53acd491a860fc45f34a7380be051252fcba707ae2eaa50dc1b114e928462e385ea927324e46aa8a1117d524e649c8a1107a62fb249cc93917e128461ef83eb1aa5281e6ae8d5707b22fd24f6c9ed07ea0f9c5f549ed97e20fbc6aa493f927e35924edc51109e6150a4ccc999139b2fc46b483f11aa926664cc83e907ee2faa4cccbf907d6356205bc0b7070a03a47788712931f263c5fc8bed07ae2faa4c7cf6b07ca0fc46a9498d9b2e30341f88db0917722ec5ed8be107d22f7a45dcd2b07ee22ea4b3c967184630641f48c1c92cf259c1fb83f11b81259e6ea8dc4927f2fd41f58d5692730f646ad48fb9a8635141ec8be691cb2fe41f78d5891a323944688d5907a6357a472cd551ab60f5c6b448e3959e235a08fcacf023e237a190cda307d20f746ca410586420c0c08248db8a4e16c246cc6c5073123461ee83e91aa523061ec8c9291770fac69648ab9a422f641f58d228b571b142d54137826e32e2451cee31d563b5a253c651029a12cc253432192720bac46042c589f62cda0c4c2c503120c82312c5e51eba1c6431245cb8e32172a447c4990e29222663d80cd181921e644e836510fd21d624d84c08f4b048c6898f628e9b125c3d240c9822204841788293029603246f4869b14be1d32439c5e30d1521c61a5834d1289115e1b2845690d7179435d81b305ee3e4438c8f62907b06c40d4883e906f305c1ec8da0905b20b441b889b05fa20ba41bc2f505ee20ca416c0db10fe0c0c41548218056019a40fc81f1f5a0c0c178888a903f226c41982eb111d207640e835906be20f240ec84506ae22223d1c5b50f45205e40b881d146a09cc4f6481d9c263b6240bc8171161206e40d8fdf105e09d4414481b91fe20c413988e4902f384c44d4159832a0b6a082c8bf05da22ea080c1010209055e0ac8156902b1abc354868c81cf06f405d80e690271b0c1ca4811902216a42d18c40902330fc2d38c468ffb1b0c3fe480b91e60bb447f407b80f62b4a3ffc6c30ffd202622c848a900f30dc61e8deb07b237ea402c0190549200e28c83c880ab005400681e91c5e0152400c2ad1af51f6e6c98cb9056235d23d9c8e9117e0d9448147af86820d5c1ac893e816f065405b47a582462bd23d1c4f31c011e7e508835f12611d1619e83748e4317547614717810201fc0d34713809a0f322c6c55f0465116e04581a683ef392c0fb43858326276a020c09b0082072a031c2fd12cd0106020809b03a23afc03180e48317065473c40b3860629ca020c0410166025c79e812d9c0a09a413f88e2816701040c58f3d012e026c18f86e30b1e1634389838504d2099c449880501662ee478e883f0352224c25f86a90d6604b426388950326363c091845b0f461c5c0a688968e27025c18f86e301361c4c401887110f62ee40d88e0d0ec21e7418f858f10e61634359812d1b1e21d2389c097063e16342c786e301361aa4359827f035e278c40b8bb9025a13044f289d70922016c17e8df48317010404b8f37063e1b8c389872104fe275c2c789e30d520bf478e8929098212440c547218e26025c0208f370dc60c7c438830303621b0c4358355072a) (ReplayFast.packedGroup 6 0x124424d869f0976061c34b84bd14a228b452787910c421f1a219c6eb0daa1b4420584330e311e4625d84bd067e0d7c1a389491c2e288a38cc4bd0976136426f8909097a12ec5268a4f0a7e12642938b7e88671bac00e85d30d4e0eea205c01d0ba61bac35486a5081610d421984388dd7130424d84c109223cf477e801d0bc61a7c25d8187031e1a5c25e8b95115228b448484a100b6293c1818cec8c4312ec25e8a2d06062422258c3eb07be2c62200c4b108022caa2b5c3990e321882258c3e90dd50f162cb83c5087512be00e84ff09ea00e601c8b2507e62caa01cc3e907ce2dfa00ec039098200e400e84af042f1a9c10b8168895f00e425f84bd095e130426186d5037a28f4222889e895f2e5400e445d88ba2c941e98b3c88bb0f6c1f38b1888b3116459283eb14f511661fa83e714dd10ce0ce84330961100e178880c8777122c10bc195098501c636584c0803b00e400e84bf097612f410b84c109861aa436886d5032a06f4038853f0a2a116473a4071807201c45bf840307ea0f6c1dd8a811e9e2d0a201c03900e22dfc1f38b2a842f00e40cb84c28073128424d8217007212bc01c85b31e7a126c24880710d3e12fc0c384bd147e2884512890506061ff4201834700b629047a4889e807312fc25e87910816126c01c84a1147d00e6038803917121e4420584bd093612fc79e8a25092215ac5b9890508be0c0c59583eb080500e625f84bd09361e4420580710fa6117451f8f3d144a124400e80390d3e061c3d48a41120a0c0c20187fd07d619bc59384131715117625e84bf14d6241444f844500b6117451e47d38f22102c24d8071003a00e425084bd097e3cf451284910d3e061c51f87a9120a290418186710ff91ea67c086cb0cb20664732884c8f23126c10b456b80e200e456580fb17221b8420984170ede2cac556855589e23eda272c0bb087511765c48a7d0a7a01b210bc071097612f479e8a2d042e29343f988a9121211742508a4e88bb1244181805b0805085e25e84bb1e7a28b425f8a3b092201c434f818708ba293c222890911520c0c7a487fd0806294402b835f042e252222ec4bb097a29ac22288a8889b380429f85150875100e34f8187031e1a5c726440187d62a02038cd2d00e100c60188f4e80e3100c200803900e20fa42d084e914ae2c9c565866d1646139458e83f708ba29ba201c401007201c41f483dd16322cfc565844c88030fcc2008aa916f600e403883e9164a1684274866d09ca10545a94401807201c42d084bf16f612d43d4878b0806111a038c07108020fa4597440180e200e42008555082e0fa41ee83f7163229bc01580490ad62c8c2418ad914fe146421c80bb00cd15ae1fb8a6f07ba15ac58c477d806a029a2aac071083a0fa401c807108022a641ee8b190aaa1bae1fb8a6e8aab2c9c52b84bb08ba2c8c07d87930f5612dc0b18a8315711176024848315b229fc26f840b0866117408180111511100603883f30801100e0688afc88030fa45924071807212ec1f984010832104c0388aa916f62d4c034877f0dc21eb425b80fb02c62dbc2338ac280e300e425d846d08be01c43c980fb154a2dc45a78abf00d2058c3bf87ad096d01c625f84bb097a1df42aa8a9f080601f40388a910a8e112c32e85b3093628ea2aac7ab0efa12ec0348b551c622aea200c3f3007212ec5c1840115622e2c236845f158e2dd40b18e7901f510061f98b83007210043bf86e101f6117c5ba4401971610545ac83f3170600e425f84bb080213441ee83f7168e2a14236845f00922b1c5ba86eb0f1e1f4c28387171621102636884c080fb12fc25d807d0aaa102238bc02f163d15ae02485c701f61e3c3e9802f15062ae42838b1f1619141e15b8506803b140c00e44e58aa21dec719856a80d71dec03584b4889b117c59c401d803a00e2034c4bf097601a207dc4bb097a171c226401d89b6139426a84bb097a13e43c883eb07d20f9c1e98a8114b62dfc5a18fd7090e012456a848316e6171c22686e10ede2bb405d83b91cae00740138ac5155a1c5c07d4aed80ce00741dc479189f22cac1ee83f7163229bc0248e6b09f22cac1ee8b1907ee29bc1f98b2509aa2b542418b230b8e12fc0638af10b522bb43c8878b088d2bb625d84bd08992b2e25d84bd0b8e12d476a844c896b12ec25a4ab5810a006a38bc71701be2082544c1bd00cd12d633684b481f7006c06f80fa8f1b01fc04284388ef712fc25d8551080101a603b8402807300e459983eb07d20f4c5448b931692012410f8e72807300e4565806915120fd45c384bb0ef6117c5c68ab480d300e4565878d156a01a45c3877b95da2e5c25f84bb082a117c5ad8b770aa2100471a844e80d31e3455a8039159600c45768b97097e12ec1f983db17262d24581841516b61544200877b0f16111c063821f00d11e3601c8acb1c6e1e347254b8d971a2ddc73ec163089e39e676a84b69c9700e45658aed172e12fc7254e3789761eb45c68e3182c612da227c4bb097a03cc2274aed897e12ec20c8ab508262e345ad816300ee12dc201806b800a1e9a01ccaed166600e47188b9308da2e1c71b83db151201ac5a44e3195da2ccc1f98e309ceb10ec51d4e678daa1302035c21f00d5392e5818e4b088d2c0e2d38b029c9703445814aed9c6e2a241f483d317262d2410f8aec9c6f)) (q (ReplayFast.packedGroup 6 0xd9450f44778c12185418a445193e623cc17a8a16844f093c113440784363e621d7c4dd07650eae1228e6c86fb03440b08000863b098471c831b8136380a043c55d010d0a660d0826084db1f5414c826f04da226214cc877050a279a043c44b0462021c130429381720982147c55d16cd0946368849f01dd09062be86c91df1076604b85ba83af075c423805f104d075e02e805b1189071630a8dfc83471b2c262414f8e5a1ce4147414b8a6e1bda084c4df09b214fa07bc1e304c103b62ff84931c91038639a825080ef093c7a0400b9f3a1ebc438893a8007000c69680e0800701dc1db800316121b7c08484768007000c5c0800b011e01dc7cf8b15159a2bac18d80771582002c04783890332067c58a817b052501de0018a831701002e0018b811f5e2a9a001c00b00062a745c2400b954e009c0058aeb00062e14277807702ba03b458a81611eaa2b02076c241003e0e241c383750cce15c457d87bd049e335a03bc241003e3e843728e3b0fd63d02005c38d07123ef45688567076e108a001c4ef07520e241c5838d00062bac7de8b510aa22b4455380271d7201dc3b587730ede001437f87b7080e0a64213800b158203b415882b916122c5415084e10f0903b63c78551003e070452c837d007e2c240848b6d0b8e03cc1d78a11094a0eac38d85e9022a17fc6c2866b0a163eea01fc0eb03821724078871b0db607645a0400b803e070452c837d006e14bc58485c90e36143c284850d0a162cec5be8fe114f200f400580f7029e00fc2f485eb0d7619a433687d10f6900fe27c81a3034a06640cf82ab039e08745874003807e000c0eb8b6c807f154c2778a59003e0df456080ed1d7200fc3298b0881db2b042a984ef076e296400f837d01da2c2472b803f856203c42e48029075207043b587730ede03ac38d86ff007e1edc5a081c50a16114408a85e90bd6052c18e81a90b49000e0848b090b92154c27783a9003e07041c4838709162a9c7b88b7d0a122bfc269876b0e7e0ee40018a611629122e2148b7883af194c58485c9089203dc24581d71d723afc55341d78aa613bc1d4801f03821dac71d871b1d7e2a9c03a8f4103ae009c36d46538aa613bc1db83a9003e0704297810901da2b045b6802700ea3ae407985c70ed61b6c71d871b03ae3d02245c1a30d6a122c26a865309f22df2329c3f114f20f5c56a8b3a8c431b5477c45f7825e185473182dd03c60c5a2f7c5c701e62a322e6c1bd010a3aec35486b70b2e342407745ab80f6242a2d0c6c10ec21d8c3f087cb1a56189a0b6c6bf029a12cc0b6456b8dae0e822adc0531e61152e4ca8540869b252c76080e483130d340c444e78c16193225ec529041512c607b85cc895f14f42de445d9b8a37041ee8dbe88b314d429d84e2875b10742ad8424823f047c47143118c160b62083c6c30246041c6d842a7977216ea14ac4a10c950a4e15681611259075601281610131038622e8b2d15de0384123823d0f762a5a070c45d0d6e1aac07085bf0525038657780e116163f6c0ea429395de038458581d5071609d44d282eb11b9075600f838907160e341c38989134211641618231045e2c1c270831081c337d41498aef01c209d41c4838d095e08c4270838b045e00641538b0708ba2cb45688a97048e31c458d83ad0a96007c0e086b70d562ca42dd85091ce2139c4d289ad052a1ef2070c29315de117459684af15a22a5c123801f034a06641c5838d070e26840ea89550962168c6ef8b2904420382258c38715de117459684af15a22a5c123801f05260e2c4d081d512aa1adc3558fa3136d0a4e1c68aef08ba2cb42578ad1152e091c1c58985071208c4270822f00320a9c5838293130d12be22e8b2d15de2b8422c823d095e2c4c1c5838d130a0e244c384b1160e0a4e149898289631ac41c486ab070e1b7c7d444af871a0e244c3838713121ac4355833f068e0c6c4c88b070dbe1a2222ecaef07120e341c3845d159a2b8422c82391312261c1a08982823b0064007811c88bb2c4c1c48199033e0e1c54183711f5e05f222cc01f049e2b82200c6cf0b7d047e1c7811e86ff18e478642bd8d7e0bdc1bf87611bf21d7a0c4c2e70526194c2f2818905790f1636b85ba83131d2c3a9818884330654348418f8bee17bc2714187871a166435c40399772170200ecf3d0072124410c801d0bc61a7c25f8187031e1a5c25e849b08d6128451f8a25120a0c0c6768057096210041ddc515079100e600e8039078a130c0c9846507750f1625f8219097618fc513801d0bc61a6c0c3869709863e5426081bd120e251c36886d50d9622845228a43148e0a2c181835f07320f1450543bb895a1a9426043b180562ad201cc21908b200e47f0845c85db2f7c25b42198432353c37542198dd61a9c00e84bb0e32185c1d882df0daa1b64257862107760bb401c8459078608641c044af89361882205c1bb073d0ec638c86eb0d4212ec0c384bd0daa1b641d88a2d149a0f1429385ab0502270a1ddc49b08ca0eea1d8c49b07610f1600e85e30d3e061c34b85a10b4e15aa1d8c6eb0d4e0ec420586a9095e1be4261840d032e0f1427147198dd61c6425d84bd0da2293a38cc6eb09761b4436a8a53093611144578433837a130a176c43306060bb4478443391fa0bc450a440b8dd61b2c368801d0866178c2ea840b0db2) (ReplayFast.packedGroup 6 0x2b8611e8d2495b33cec0e84ad19a4a08f46ee4a898122129441682fd15112b1e612823d17b12b16690823d1b8d2b0e6128247174529ee53d8ed695772aec6434ac198ae03545cd465384fe194a2abc5990aad2afe5ec823b17452af65228f8e957703440668c1c95732a0c0c0417b833a065c541817a956b13f45734ab389aa07d2329c2831b062a22323c6530c8d2ac65128580955b114404882810506222c172887e81232ab4140809082732edc09c8c1e955b20bc14188fe955304d46654137980e04dc6c64aa7903e0c0c178826913b90b4e0e9801f0bb20b4c34d84e293d30bf417a89e88d131b1c3444a2d81363afa408c5bd102201ec60a496f80a637b2329c35d0ca5013e041804f1401191e41f83671139155e35986a9013601042ab8e030a1a191a3fdc6af12de1a2a027c0830ff605cc0278a2c954b04cc4464aa39b960fc460d4a9f9faa320a512c6f714492a6633f85ce94f70b3453d4a978b9e138a51ac3f11b8d27ee2da89fa93d327a41358a3494db29b432584fb0ded27ee29984f30b6e27ec2714a9181fa006a547cc9913352a3633e8fb4951309fc14189fe950b14cc0bb480b874e23d22d5c261008620820cdc19b11e901ee03d880b0b552a063c882db0a2614fa53ec21f1d7929de2d38a2094c3063c53b440184661004706458d8b162982200c5470466163426e84010a8529ee2ec82a28ac315841d947eb87121fac35c43fb892a24820e1c3bf1e8a070c1fd4a7991a230fc4cc47af816e24e219bcfbf066d1af6186853d0f5e1af4303860502ee3e3a269c32518cd116e1588d0e859f0e1c16882cf08b6134a425c60b109504f60d682f5027917ce1c386eb1a5217642f9402d836a00b253bc6f70c91170e0b785c294df01441e645078b920b0c6878e3d0a0d29862bb85be94b713ec5284a2b801a28aa52cc0590001295e0518c7494a7145c2a14a4d8ee22932528c55d0d0a1602527c5eb09a21ee2526c4eb00520ee24eace570052275247bc4d703a122f60d88a4c8c4b0bf4312434791ee22f41a388be82ef15dc2bd84e280df05dc03745ef856e04d42f746098c121922526c12315ed22a60a688a8948f125c707456589e61602028c0511e25023604685650465030e061801a829f08ec0a78f40948b1acc354864682d3126c262819502d1290e0d7805b1d4a236a4b0c6351ca2173c2f9c56309c5146628c89608b970bdc2e58f908027004c2f9450d80261432372c0130dc929060098eb08297004c0a54459802611620c7c013031d0ec600983b0854f004c1534039802600e2023c013008d28fe0098f60947b004c63246f780261bda51dc0131e3d28ce0098bda82af004c0ab4055802601522efc0130bbd00b6009802c945b004c7464a27802637fa499c01312651fde00987f6944b004c7544a2380263a5250cc0131c5d04a6009812890fb004c50c401b8026006a271c01309c510ae215887c944319b42654a15836230da256c4ad075928460cf86b891c706cc47147cb85161f2a328c35f0ca11ade1c786b682db0d7c0b640ed8d8203b2221c28b0885282e0568de892df13d44b7474d8d861d3244fc6d1113d143e24e850e8df31b4c37c49f38b2203da4f3c1b31b2d270e3028b569313020c709401d803a2af24c3c01d15f1261600e8b209307007453b496d803a2d924a4c01d16c1251e00e8ae8921700745514909803a2da2483c01d1699241600e8b5c91fb00745b548f3803a2d7a478c0131dd903261a580c890e312cc70e4383892a0e0a082c38f02091d36181874c8fff0c0c3ff448985ce12223e1c6bf0f850d061a08870911f0bc4447413385d604ca3f8c8190fe1238e139839891631b2c7a548a9896628ca450cdeb06e11f2e0d986c50f95227e25084c08cb3196434546518966194210cc2d705aa1a9c10c4475894211d243bc1b902f920361df8ece90130c3403644838906221a403cdb1166236123fec6b30d5219123ecc6070a451f5640387d90faa0f9c1ea8c348fd7004c32f866117b51f663ea8c2907b630aa3eac3e307ea0fbc6f147d386a6280a13bcc871ba2058c664426d84da09da2d2c6c5151d14be29785a48fa31f4460c83e51b891f461ec83d718451f2e7688d968f6b30243da8c0a8f8f36546ce83e518111ef660583d718251eee1ec83f11b511ed61e98c0c8f5f1b3c29e86468bd30aac2f447a987e234ca3c8c60b05b51e3e360852708051e1616f83a68ec70be418280da8e8702e407b4675877e146a328c6510d7e19d22f4c4f10b9212c43a187d90bd11d4e30582d68e7f192c06d46db82aa0cd235bc6db0d6d1ce635686a50c911c661b487188e6b06dc7b4472d8d8214a455944db832e3a12009c4db00251c6670b8ef28df30c241d046eb8612182c16c81951d1d1b9626a84df0a620a9a0d1c49b03451b7e7158e80850b247414288388db70d7c00546b780161ebc7d246b58b7e170428a8ee68d63147430a8ad48d4306f47bf469f85ea0b944b6469b8aae156435c46978a5a203c02082928a5f14bc1448287105d050e0a18c428ca70d6c42245f39bfe138c2ae825e8b4b169446645ed89ae3f22269ce13073a1ae2228c45109a60bac17289fe8b4b20c414288fe8a5f2094465828b1199143e30488088a1b17b42f984e28a17065c12f44d391d60b8447f44a59a4e22c46168fdc8917))))) (q (q (q (ReplayFast.packedGroup 6 0x71c78c825f017a1df40f2caad1809071e02085950a1a29120bac06506f601bc0ed820f04ba01042cc85950a1a2d8a048c5010bda2a6a037c06f01220e9a081c0af180902460378065061a010410781ed073a252c696838d1d0201940208261017a384c2d5406f9a5a076c03281c700de0db463880911d7e108a048c06506da31c426b8b67084501be0e3806f006e00d40328373065621da037c06f00ca0dcc196832b064a107c13f81c703b6074404d8a41002e02447358fb28123074404d82610342290400b84d51d02024421e8d2d044a019419f82df1296040c18984a50bee0b7435d85e507a217f424c86230fbe1d1c15f810d021611240ba82470f5105d62f286bb0c461f0c3f387df0f421ccc23f824b0ad228ba081c1d101360e3409d8f8280df01941b9832b083e071c0ed820f03c6079412a8aad00de00dc01a887680df08ac0328325087a34b41c681d1003614040ba806f0c823112037c06502ea01bc0818478838f076c032837106f60c94116832d0c9e00bc0e3825704460a64189840b1abd0a6672d850b00820a6416e42578c9e071c0328371065a08b41bd838d03ce095c32386cb152d193e0328371065a0744280864780ca0dec0ed86cb0d0d190620082b11af2091c639441f9e9202e4320802f0422107c0e8464181720194772837a880331341238cc084ff100413f8281116518de107830d00820972316cc770476345a309cd1b047631f22abcc4d0476329a0edcf6f1a5a076c40c855712de088a2abc1db09fa083c12e87f70082380c25089c283b713f469680651ede2a0c55a8a510c26155c11181e703b611e2309c065156a1a0c27e81d1001e384c0068d2d1ede0e341078e810b5737b42a3c5190799143e7a48ab48a17184c30784e28a0b063c3fe440b8d8e18b40c3850c880322741418a36847f18b431b86b8847312940488c4b093208e411f8cd51ece048444c87510e1235d218ec08704b909162ae84e2847f222c1418a168473019419f827f05022a920edc38d0d0615e42bf85d709c505ee33e86830d7104ee31986410d71019609d817b00ca076c27c8e9f1d36003c200823e83b704ec722806502f604ec75e81db0a160c7458084d71d35019609d85730276102c032823902f60912205c13b151608e40bd813b048b3af4760831c847304ec205823900cb00bc0e6809b1482098400b80648473102c740824502f604ec75e82390f523a6c26a809b0e26098220fc09b04c1102e09d8a8b03b705ec09d8ebd1d8208e20bdcf25027705ec09d81db083d0e7e13589d6847309141218cb683b705ec09d8d2d09fa0744007802f0a8e22ac09d817b09fa07440078547005e34b411c8243173a31841f58c6282f704ec696817b03b6298c1cf84f91dd6084c0e88ac31d02003476983d9157d0e7e0bd813b1a5a076c531840b005e08440e88e8109aa3f5c55f83d7153e091c6ee431d946a2b0a0edc4fd03a2003c2828213073e141427e81d1001a084c7408ed303b62ba4017817b027634b4072831d1545141627e81d1005e102e0bd83919a5a259a0edc4fd03a200bc0bd8d2d043a259a0bdc13b1a5a091412181db192205ec27c8eeb042607445d68e81001a3b4c64a417b8486091409d81db193605ec696839104463a0401781d109aa3f5c52443918276076c12282431a5a32441088fea83b713f40e8800f03b6084c1c8839f9c5a38e42ae844b033a27ea1c8c1db09fa074400682131d023b4c0bd8ae9005e090c09d8d2d01ca24ac18ec24d04c20c7435486af008216642ca850d0d1509360d08a811559076e0bd82430276076c27e81d1005e088c6968c030ad6078c57988f483b705ec27e81d1005e090c09d8d2d0aae076c1268ab90ca6300c1c8883f06c221fa126c4fd123607420edce23073d05ee1218245027634b410e821b196e34b409d8243043a083c10d80e5071a13f454181d1001a004420585911c5a38e4043819d032e05ec7ab850f0c8e09fc1c685911c72067428781971eae3a0412681f915e637b456085c1079a1a9426f850506723d6415182c103b61ecc391805b0ee22ebc5d28e571731143e3648a7b0c9d102e27e81d1001a086c107821d1a5a102c7408f651bd9102e107826104ba065c7c08ab482773afc26b813b160213e47d78d2d0a1e2b442058ac48a1f08e41228d391a5e102e1f48fce82773afc04d813b0a1e3afc69684f912ce3afc7d78f5f048a3afc04d813b0816143e10885aa881704ec75f809b1f3600d4053840b18be13e47d78d2d1f66078c55689ee88173afc04d84f909aa3ebc696820f04363a0413087130f5104ee75f809b09f234b4149821112ce00d475f809b1f360a4c0f2801b041e078c10882451d7e026c20580b91f3613e47d780351a5a1ea450281290a1e23d44088d9f07d636ca09cc13902762aa255fcdcd048e3212531cdc7048e320a455cabf14c622ac1f5823b190d2a8e6038d8707b23622495cba118ee0f6463c47e39b161f8c60341a583320694074441f9a5a08fc046841e84cf099c49541fb83f631ea531cc8304763482285cac7158a142c1f88ae088bb117461e8dd307ae37223d4cc9d14c630c41eb8c3a8a43148455187a917b92a8e1eb83d917c12a7e54f8c88946b142c1238fe51911142e51a8ddc873f0e7c55a850a8fa31f445518dbe95d30e7c1d081971ea1) (q (ReplayFast.packedGroup 6 0xda411e822b045e099c2f282fd031208e410a872104310906037822d045607dc12043d18072087401c83cd84260c7a081c5cf0205091e78e80391bea0e9c01c853d048d0f1629c85330d5a28f40f28376876b13cc2a58edf0d061a5c1c383b50a950f06279823a876b2a342a0439f89f23a6a1b6c6c10c4d0cee27a867b10990cb627c8f52863f3ecc75f42e7928624bc173893685b315745738a510dee1a0c32442d189e637544ca86830cfa2132037c29900de039215fc65f0cc2116214ccf7100710a5601c826b8a763afa0f2c3890d723a2c0f242478082019413585be83f7197c19e40d79b3236bc1f58c0e812324ac1238d9f182a0f646d5406f9dd600e601c8e45052a00e4037821b005e316c55e825680df0244037829918ea3da40ca8039101208b40fd82111cd61e4406b821505ca08aa14cc0910d421284048423b8d3616020fdc09100720b4406f8fca812301bc048842b045a00e415f82d91cd607ec06bc039009201bc69680d7053107ee17e822a81230afc14a8041007201bc16c83a71a6202444f48ab71a5a135418f803900de07ec190823b048e3f5c68e808d1d750c7e63e82471b7107d62b181f4857f0b447a482be85b3252c01c42d1807200ac037806518ea05c472c8821070e1da402242bf8072086c1d380390436037406f802b00de01946988ab71f6202441bd83731a5a13544f4809d06422b540ab8129034d0a66316861307ae31e411d8d18852b3dbc01c428380c21c5a140c6c90b7509fe0968aa70dc5032e27d85ed0b0102de2bf85790a15026e2e78f58807302dc01c827f0d9e1b942dd809b0b1e34b475f81d1001a0f34065427f816e00e412bc0410daa16ea01cc03904ae02da13ec11108ad09ee7318886807302dc037803904f507d61968230807315ec36b80390b82137c020830d0d7a07d42ea86ea84f702dc2be806506f63c7405b426b8d920dea133c267112209a44f04267850609ac437424185fa1002117c22f0462003c47b42158782085211ec9a9050609ac43d422d8e920a0c1358828845721b439b40b79e7a02da0fbc1f70e6e1d2408886dc842b223413489de83ef0a0c135883a83eb088c27e81f683df1b4c42541ed8f1a0f320e3c051079d06d670a81ee81af003400a8f7503a102de05b806f01ca0c7a065c7a9048e08aa05bcfb900de0c7c1c281c7071600d4065806f063e01946f6809103a23ebc26a84d7016e2c040da88bb06e234c411e8deb150e035c4ec41c79f72019403786fb063e032c01a81c704463ebc0e884d7160208b426a81a5016e06d41b883130cb61b1c78a41c780de2b746f640cb80de032c03240d78222035c133894081af0a0413589288197295c1bd409186760a041cf406f80de024406580d71e2201b206bc06f0196024414c806d1e323f440dd81ed0082166474782148197024403780cb048218a412e40cb80de024406581c703ea035a0e3c27b01960244037880f1e323f440e38b450481032e065827b81222064716805300de090475e8f010a4208ec11540cb812201bc065827b0482097412d8041032e3a3c06b4241812220640378053048109ee0378f2481970244037880f1e323f4418d80cb04833af411641f58d9a02441c680650cfa1a14425804104ba097c35c819705a21a420dbc50b0d71034e356832905b1012e03280d30d9a19f41c6825d04be012c12040d78396072426a809b001a07d412e40d3932a0c6c306409180de39141da829500ca024406b8041078a01941da809101ae0afc0c1829500de034c0a140d78da61bac4258e8f07a20c940db867b06f1034e211841f01ae052413f827b04fa034c418427f8292035c13f80d39ee610bc0e585e5022214043c44091876a0afc0c1829500de0e3403280911d7a0db4715840b1d02034c0db81cb09aa29ba1b6c36d045708ac52f83f11181102e21186d3071a38ac7408379065a07240068546812301041e281431d7a0c54602847d0122102a23ec27b04fa1fe221ec05b109d107e1b4841e88470dac20fc1c90396003c55740919d660242205c27f062a052421780af0392044401b84008123035c0a1806506d210bc05783150122179462243d18da63a3c18486731a510b3e1cd82ce876b0a6414a862086db091c75e87a8853301bc4078f4905310cae0e481cb001a2aca15fc06f1d81071e2cc81c6853301bc40780b90532028c7228dee85330dec032413383a604ca14ac29500de3c3a14acab50b22364213fc8250506233212bc57b0395092e2c8838d0d9e1bdc35c42419db607d2115cc8d191e0f945d241e58cbe138a0edc0171cd505d6270823480df01bc702806f048205d20cec32d06e505d6037806502173c741bd41038bae11e2037c06503b601bc11581751a5a095c0f28a130c6e1cd41b4822303ce040c020825f034206746968065006a3afc0bc88f109b20a8408583b50fe208b211ccd1f047a36f20f2c06f045605d412b81db049623b411181d31a5a079411c8a9d0529095e11580b91e3228b46f7424b9a5a01bc115881903b6083c12e825b01823d94116c521047a1ea2115c02f042211f412e417580de076c0328175142618dc11181e704563da40c9819704be026c5228a27038e3b241bc422b83da34b4020825f017a1df408141ed9e321aa480441759a5a01bc0ed806506f605d4476822303ce) (ReplayFast.packedGroup 6 0x18e1d3806284ff17c42fc84e284d70b8c170404d809a0eea0e1c3470386240c1a288f8848309fc12084e704d60e9c36885730a950906120826b087201c42b2427f84d60e0475e82f884d7090413f859504fe1fcc36a82410ae613cc29889db074e3dfc0eb8197033215a412f826517ce09ac23e812a84ff0e9c26487f30ae609fc0eb8be7012e3642264c6d50fe609042b984f31dc20e9c264827f03ae065c2a08be684833af42d5824105f30e9c2b982f90da2139c2a5c26b01de156a17cc3a70ae609fc17c8573074e09fc2a545ad8a56273a2d5cebd0b55090636a85bf0ae61fcc0eb83a7012e09045f345ab8b560e041d386a1101e0f122d5c6d50b7e025c1e242e185c225922cccf9506f51476029851c8ae715cc01c8ebd11c916562bb8a6c8b030fe4614457b9d120de22b4c55d0d9e14dc298814b12c219222adc1d7101e2f9a2abc9f51112351a2a7cfb509c514761e183c91bca147416d42638b36098a17ccc0f1cee36da131c0c504c50bbe28582d685d306c446c42e185f20b82171c2e305de23a417488e685df0bfc17789f088d311a472a454b8a960fe41f78ebd1b39152e6098ebd07da3022208c4110ec6237c17d88d28a0f13dc4ba42f382020a92120c50705e60902270cccf07ba331a215c4e1085512f662083e71c350db625e85290e4e1f941b6432785960c9c0d341b78cfe19e40db454789aa3bea2a0c80f1c720992273c6d109cd0b8646482e111950be617c869e8a4300e442b451f89f61a6c33c85808a0f265c46982ff129d122e6578d73056234fa179c2f905e6235a23fc83d08fd0b8e17c82f305c623ba208c95d08222312120c54f118907de53f8ad50b2e3aea031c24103ee018c048c3031cc1018e031897280970244245804b1aa9122e1f383ed1ad10d9e1b3835b140502460488d6488ff0444438447d8716182c34d44598d8e1a2a0dbc38b036d115e6e88c9702c2337a188c6df0e1509ae188826a8873137426b854286230c444d082ef11ad10be35686a50c8910ae26c85808847177c21d441f84d2138a169c6c305a5102e2858a3a809f2b6c02744018d9e1faa1ecc2b70a0d0b4e1818a46849700e472041f3849607ca096c12d05a5092e1aa824a83b300e40ec41078606041a1e8c1271e550f3619284d909ae201411a426983a609a21bec51f0d71090e121837c820f125c08343c593da24fa04bc039012d0b9617289b484ff09fc567427d835209f21dac7bf0f2e12c20cec6cf0b6a06721d2c50b05b50e266cd8da707b23042127cd4907d2350a0a7c24f029d0d7e3e989f886830d0424543598d6e243a1a7cd351fe90cf67698fe11e710c7e7b7822286371b3c3724301933e0c044cb42d385a61f744dd42bd86b20af2050c38b0b6e15dc0bb850b0bb20b7204ec09d0142006a16cc2d911ad0c4617f82e911a90c061af891685cb24841af89c885b323841af88b685a70d641ab89268533307c6eb83f71b9d0a56450837a84ff09fc4dc82ff11bd09fe1808de084d7255446282eb12a109a600f8eda84cf04b4497835d126909361a7892e84970d0c1ad892c84831d8c12082f305f62402120c24101b5091e1f38e5c84830c1418088e8847b1bdc3f54239931a08b611683f707d63672116cc0907d2304a115c0210bdd086624e83c882570e2c271850b0bb204aa10ac55b038907de46388cb05ee233a0facd5117d20fc46a541e59aa22fa41018cf683870d1c461412d86aa0d841b18944812335bc1f48d5680df350c6a383d31a890196016837a80970fcc6ac403980ca00e40378091025a07943ae83a5076a070c0fa830913b6012a0fac1c303ca01bc0968065007202441da83a50eba1b4c348819713b6097a0f2c1c30122019401c82131bea04b40f2838d04ba0b4435986a906361a14250864883cb070c0488065150600e41098df5025a13cc037822d18ea0e1c1688f690e6a06545408215053207dc11582e50aad070e0328091007213cc0968ae70d062b3433e8fb51bea375425082d8833b1764519412d807237d41d3812d012200e42da85b709e601940e1819d1d0a38b40d080c10a2e3b846f882d31bea0c420cec55d03ca19f40ce41e5871a16dc279824b1f6a3b9a0e1c039025a02442db82131c7205f60cb84c6825b0244541829901220194096819f03320e240be81e4825b04b40378265007202442da85b700ca070c2ec8f1d098e0f140c9833d03cb15f41bb41c380de0864132412d80de099401c812d0a7a1b8c24c8533012216d42db84f30a4a019419f8acd0aba3c8c09281f5011a138c0f284390b9e175c7ad85fd0c1e1ffc13f8479076e15f411c826900b627744f181c313c908e644a8893113a1aec1c1421981222a1401c4091807202442b940af80b62142048c039043a0e9c11c82190072084c7408065015e14ec775824700de0744696800d001e3b4c0488aad049a23b43a983250b5908e601c826b015f00e410e80410432091c03780391dd6084c1308e81018208e4509831f1a5a02bc7698090847300e477582190082084c13080c11d02091c03782391da62a246968090847300e477583cc843300e47758239048e01bc63a8219045a3da40ca80390a760c3439a82131ea61e4410a822b03ee0b942004239852a086601c821d048e01bc11683d1085631d401c806509f2084c7a982411d66))) (q (ReplayFast.packedGroup 6 0xc0c2d2420d87fa025c0ee89250b06236c3e487e10a4e1b0445b848d12321c94354805f90be243402f830504190ff635483fd123e163c49184451dfa20e20eec1dd07fa247c2c78923088a29ac41c43fd888210fc2ee41dd8a0a101477581dd1e5e247a0eec405116e110c24f892109221414292842d1246025c2c181dd00be24347bd891d036217bc2d241dd82460ff40ee87770d261f242d84405916e110c24f89210246124404b883900b606bc202891f015b02b4727880d0ddd101645b883900b6110c28286430a4a10b4491859b122a10141d3891c8887141429288b7085a248c350883900b6110c2cd8915080a152a221c8391246247c221854b8c7e2472282c42d12461aa435985050b26247c250854a8a0b12842828597123e10b449186a90d66152e32682df01de18fc2a5450589421412216c0970b061fcc2c785911072247c48a80ad116e016c0d78e4f0dde1e0c33a842d12420ef424f8963032a3dfa129c253122917be17a89168bd324542cd891e8bbb248c3f9883885433914072429f9c8a03a20bac29f054200640ba44518fe6114222ac09715610ff624a83fc82d313cc5128dd481eb11540b484c50d5a03d212ac213043e018a027c255009d16661588ff083f707ec6aa4589812e29e22a5c91d0f9620e209fc88f027e16221eac3ef07a90a1601c828487ab0f5461c4285850a2432133c95304cd0e162a5820903fe2f1a1a5ca1b12f100b610e802c825f020c387408b838a04bc04581a686931abc4c48f18849b26444dd827513a1019639d89b6805b019475b806501ca083c6968999006a074426b8d2d070a1fcc04b82931602259c0168039151e04b40f98e1106960d5c4d541f38072166448e418383e6060c1a4824c80cb3d2479e80648baf0ce4356842f1525170e01c87f31a7516fe01c8a8e8b5b14641e745ab858617a21bbccaf06ee2eca2d0c3cb1dee0f222cccdf3124511663cc8e5285f31a1c17c868e865f18e41c042f394461162045c08b065e05d4179451f988e07fc5e842679ae2311c0fe8d10846f13b411b412d825a099a1d8c2e715ae23921d7c3b103ed0c061d783c884cf099c18042c99fe60b242d6434993560d2c48e41b58d5a1a9428f418386920932071c38701c6060c0da44b982c612e22cac2031ae515de04f85388ae701c431f859881ef025c07b8c7486cf078c740426786ce099a2b6c039135e273a083c69b020d15a62bc827e8acb2e7c1018c548abf208c45f41878a1a1bdc0c3454b984607f4682437d83e22e3c332837c88bb117406d4401880222b211ec5370479067e0cf854a8ab71b2c345436386c626c2092c55f024906960d287ae807f0ac401f45578da617ca10cc515043108f6367823c86771a0419d45538d521fea2a5c1930b8515062228a428a7b125c3d24361937627ac4e8417f947e05fa1a4c36103e60d2449d415382a605fa1b1c35506920d8c50f45398236046400d445789fa2b620b3c16708ad14ce04b831d18e913a604b825d18e909360f989f9049a265a264c6cb0cb1096601c871e824b0964092448f83c60f0a082c1050fb511ce40b82fd10351176497830311710e261c482988803211444e88350e9a22d21c4c3f307ea308a1bbc20319410dd606d8527126109de24b85ff02462cd4240416782ce09da110c2211c890d7e1ba800b08b902fe05f843a868318040908cec85bb190c16e4333840e2b72173ca0705ce0fbc70342e797d60f8c6a941ed99ce223a061c1ed01860fa41f58c48840f20641034265940a030406283ca840f099402984d5040d0b9624d8f0685c305cc17042dd843a0e02050c0b10141059e0b28167189d0b6633c867f1099096e478825a859b07fc1048bd284d711ec23980ff1d99099640c80530fee344c12d41fb87e22fc20bbc2cb059a05dc50881a6818730cc1fb8df68017030c00586b70681030e35b835f001502fe05f80c283db343470441c39e6638942ee896a82ef069c19982f28297286416e41278b420ba208fc18119162b92083c51909c5041608282b7055632d2082ccd3055235fa06bc02900462eda058cabb01a203545d140a198d235340678be880df00447504063913e01bc11180628127186c274822a80c7018c037823881031f1c3dd87bc80df01bc20081270a6614f41d38081012600e41a740939e3a13cc2da87f3078a24e424380a1023e207c0828093173e31ac1f58c6c81033c7427985b50daa1fcc05884c7032a028408f8039127101be093853d08020e9c3f98f1d0afa01bc2ab82e710ce21744138869107212640598d7d01ad01be0938533080205dc2be8f1d0a7a0e9c2da85250daa1fcc3be80b10d320204263806f032a066401c848f0b9e17642eb81fb08f20ddc08687e3071220dc16c82e5127a19c408389ba824f10040e181ed074e16d42bb814b024d07b603181c3880207b41d384f30b6a1b543f98f1d0afa15dc11e831d06ee09940e141ed88021b542da86b50fe623ec01c81d70f69049e29e826b07161d4c3c8812703d911f604b85be8803100429c8ebf084910061cf842486b322dc175891883db1b3c2008f0a838735045f3835900be070a058c77d016207b221cc81d10f220fa173c0391a862f9c1f58d46820b04141734347804e15b21a2c5530ad90be632d837085c70abc15c8cb285c304640b780510035) (q (ReplayFast.packedGroup 6 0x2e604185bc813f105404f40839962020c0fc8019177e07f41048205194a33bc661851701c6399a041c08318a6106404fccd900de338a041c019177e020c027c04f19dd020e3f981d91962338c01c80d1108d01be1f583e9177e3bac67740558ade18c4120401999623bac6778e4504360844661805519b601247358ce30b520fcc00c8ce9024e0f3a02aceeb19de0f74671405184223912027c3f719c5007e0e9801f0cfa040c20f40339e4e018a00dcf55033200cc760832d1ea6135c037869901062c040b78173009e085410d809f017223c400d8f7900a2128402a40b980de046434c409f82e605e40b78b6701060664019809f01fa03e438c85d6813f23c400d8a411ef201443fe805480df01bc0bc8eb71eaa3ebc03781790d1e0cb47608d2d013e0854107819b01fa1b6c0f981f5012e097405c419b833600cc10a8ec1041e027c7aa8faf00de05e4347817302de3d4c26a832d1a5a066412d8229034e094c63a81f503e61b6c16581c284a71a3c670896b090e07cc3e842299ea60cb413c8199042a00cc037807f05c23b04107825b013e0cb46968c75131d08567a9806f013e3b047d9819902de05cc70a8576813f01bc04f819900de05bc0b980450a71066e037817302f205bc10a8f53065a3b047aa8199006608a410d8211008a317c3258e5f013e24cc548819a845301bc04f8215065a34b40cc803305c21dd210ac21500df01bc766421589223e52106c6d51c85082e0848ec283331aac0cc84c680f300a403c40ab89f602ac16c41dd89e626540ee853e83e70d8c0f98a03133e0d0c4fe41f38cce1d9c1a8835d13f1070e0aa81c3066907b6132870a824b10d4092843683bb18f431783c083b334b406241c587be2fd20cfc3db07ea2fb20c6c21314a5062e28a817789ea3f620a4c3811dc2018a065c4fb1a06380c11f80ca828b1ac416b40e38c863b9a04cc21d1d3d01d627c821d0a2a2992021ca2b008600340cf81730089018603a872f0dd21f04114809906a615c200cc5250446018401784d509ba051407183c308160e94285801903160ebc04b8522828b137426a8223005e3dec52287d908a21e44205851d0f1a062a09fc21b0059049e1e1849d01c71fcc5de40d9859a28e2069c2e31002330a062c21d04a903063f98ee100da018a02ac31300aa0c5a05ccf1d18e902ae36484f50cf215d42da8a990a9d02a67408dfa8117074c7404003800622da02fc0d306f1015e194837880073cf402b89150006248409181dd123a017c41c85ef011602a46ba87010e0a1e6c3b0848118a2238c1de891f0d7e10ec49381971f0102a600183fa811717bc02b89150006248402f88390d26238c3b08705010f048c24a8d7480bf015c48a80031242048c0ee87f31246017c4868a6b124a149c3608087123e13941de880706060bc448e89190db2217a043cd23087e1e1c33a405f80be29ac492405f8fe6248c29580031242077418286c10706201c48f83bd09c9015e02f891d0bde000c4908495010e015c41c805f123a048c0ee8d750e021c143cd876113ce248c1328c5d0e1624946c7891e810f015c41c805f123a06c400189210246243414282ff092a35d438087070e0a1e6c379876114160e6448f86931b861c2a02bc05f123a06c400189210fe6248c02b890d05fe0a1c17487610e0a048c24a8a7280af017c48e81b10006248409181dd0526078c0e9891906b212543018f7d0ea21e843848c51028a247c02b8f2e80bf07740df86d91c0a248c02f8925010e20e405c8eb704c2097c34881d3059e335448c40879c0a248c02f892500062484396890d14261e3c48c405f9c0a06fc0ee8f6900be243441c80590292000c49084a100da12545fa405f8db20e340778d7b02763dec0de8d7b01723adc18482611c8a0d2407140038006249424f84088007077424c805f0936000c04587f30daa20e44c9891d050a09cc48a80a90182031405589190c2a085479881e30d723b4c1038331010e0762055c3030d861fcc41c81af00b612640908601027e274c67682af122d02a63f9883903ba27cc130891903a607b2045c05f0932248c29380a9037e1b64348873d011502a649186c103ba24740f9828b050e20e4486829303a6078c3f789188117248c41c81490f1e0c1c48c405f80be126c0458e671245022e22284331071017e02f80a91072063448e81bf01b20e1c41c805b0d3a12643c785870b0a246448a891f14260314486830506da074c0458262815312643f989230a4e161c48a80a9123a3a4c7758d6881530c0c093405f815220e43f9892311b6149c3e487250fc210143f989230d82149c24689190db2017a054c05b035e063448e80a912321e3c44789230e0e38143798e6f122902a60c6891d0db206fc0ee838b0156074c1e181c50bb205dc054854101b3248c24d8f868157063448e805b0c2e036405589151c0a284c491890d0592236c1828729041503660c6891d035e016c2a080d912461bbc7028e9904a506360d7805b09321b0c181818d1b45077604b81dd124a0ff410689230fe6163c2c88839123e245445b805b035e393c37886ef0e0a1e743c1888f1b1e146c48c8921077a126c798420d916e083441c83fd012e0774492858311b61f3c37a805b035e150472780ab0bd108360ee89250a4e0ff404b8583116e0834202c91d0362) (ReplayFast.packedGroup 6 0x49a01ec02503f200f47bb80d8807b009410481fd006e00d4066818d194600e40fc803d070a01747928d1080bb0ae4337816e807b009c7928d111d721dac3b980eb0dda3f0c52e8cf31a1631c418c83250b32340201bc02503f200dc10481fd1d7a341a01bc02503f200dc0ff8ebd179100de0fc8ebd185d00d601a81f9006e3b045d54037806a00940fc81ff1d822e6a01ac02503f23b0462c402583f2066c0128ec118dd00960cd81f9004a3c946b8402580ba079401a819b19fa00f40fc8ebd19f2008c27782491d721dac3b9876f0eda1c7437f86ed0f6e1f04030802506ee00dc7538eff09b2049433781870f72132c15784cd09a2153469f85e71c4a03f436082c103c2035406780e081ab1bb473d8000804b00940b08a5880bb023c0cd803503f23af467c8f251ae23ae43b580eb01aa3454125805c81ab07e40e4800f0396135c7b983771eee066c1e6823501aa05a424583191a6d017675c87730dda008c02e8fc2835719bc3dc84cb09a214a42f3419b806a07e475e83f119f100d60fc80351eee2ff201ac1f917f23af45f5819b002200d42b281b717f63ae40d5876d09a217142e485c70f822f945f982a506321cac5ea84d303ca09243dc41b783f23c920d5cbf9031a0ddc0cd80350aca07e45e18ebd17d613ac1d4850903823ae43b5876f0eda03ac57f871b0f6e1f045ea855117de31c40e583190b322f941e681e50572061a0cdc1f9039106360fc8f72824b2ff42ca8cfe81ab33d45f282031a7d02360cc84f30c6a18ac29a869b0a1a08ea037c70b011a0492026c18d198a066c6678a7d176e32ac66480d5009a33442d3803b013232e4102806f199a06ac23583f5199506ae00c868f0cda22cc42984af0ad620b20cdccc903360634662806f07ba00c4663419b87ee2eda0c6c19b176e063466783d7198e00bc024806f00cd06360c6819b87d633220c8c2131dbd01be6648cab00de1fcc0268cd10072169c0c88ccf07e6332c2358019009a3344666868f1fcd064604b8eeb03222edc20a83df1d76331c0de833c83233bac072404d832210646648413009a10cc072849b1dd607dc270404d832233240268bb71f2601246638a7d07ba333a026c191082633241fb83f507be333c6658cc7113e126c3d1804c83233324037ccc507d601bc0c6ceeb176d057e17e8794829f35a46a38d6d162e32b2062c213073d007e00f883d0abd02d605a807990fa3912039c0730a7614d417940738d1e15f410d868f0d8e1a2c32d830b061a03141078d2d0a6607d201fc7f3119900a601483a90b9203c40a78eb913aa01e433586690ed61dbc0d4815f01d61edc22d85991f56048419186010eae1d643aa874f03221a8c16380730a9a00fa0c3c24902e505e6079845882e719bc2768a4e82df053c268823682d335cc2e48d3e829f13b42f58ef51d7104f605d81bd053d049e5dd8c010b323122021c199008503d624d80f482270d9423f404d8a2a0132081c49b0865038e0ec85c08153338436486870be20a9a00ac015093603e200ac57f01c602a451385f10029038e07c80e30a92023400a846b0839038e00a826501c61b2c2bf80f90aba296c33c8187036e3adc47a831308d6020200fc1a9035606b441740158d9603e407180151f02065c34a850f02061acc00f808d0225007e345857f1a5a3d4c00f847882271a64089401f8aba117c231801f04c1040e79e86cb01f2038c00a868b0d2a126c1b881030151044e696841c82071a2c1928acd0d7215fc513859b0bc2200c22f8dec802b15fc2ae86ad0d5e196c511823118e2112c32e800f002a126c1e5852303ce2e9a071c0f9159a038c25082d081c73e040cb86cb0afe2b342ae855302d2137c28a85171f6a108c32d831d01c503e60388ab481c72b342ae8f230b3a196c7da816881a32bd411140c5805a0c3a05cce1909c607ac15140a98aba08cc0078f6c813f3bac025408383620d5c1c9813c80df33141f48cce804b00940ea81610012044a00cc01919c5013e27c818c803300640378cd8803300647758bbf19c6034467180191dd62efc27b8083159202a4661809f009e02e466d85150432150c06284150862104c629856f19e2033c10982bf194a32c474085a71f7a038a062c0c50032020c27b8ce3013e18f431780b919b61454564842119621a6c22a40c599c6027c66e80c5194a006427b80b919b6086432e84270a2a10646788ceb08be12742a88ce5009a128c55585df0b261e043bf85c50e621b842298009160232c46548039044d031600c84f70172336c04185150426150a05cc0191dd60f7c5df404f80323bac5df84f7010607e4100804e813f338c00c8eeb177e13dc041809e815300647758bbf09ee020c321809f8a7e14541ef8cda809f294c6524019809e00645df4083810616f46588039013e314c00c8bbf019a02a43f980c5108e02a406284f9196200645df8cd903fa08146528cc307de3b843218ce88153338c05c8019177e027c629808319e2108407c87b119523af40468213015103e605c8ce3013e00645df8cb118a603342cf86e70f16111c21383f50776126c67440e3829e32a205cc019177e336c1ef8ce2813f00645df80b919c6027c22f80d187ea33a204fc083192633ac6588019177e338c06a809f19ba00e43f98ce50956128c43140b9817213e401a80c50399)))) (q (q (ReplayFast.packedGroup 6 0x1afc52a4093995a351c6b48bf11ada024c6b140cf82e619fc0678068828315140ec853e80f7207c222807a825700e45f340eb8e3a03ac26781de81d3075c5f440c38072215203cc3310469017e65e805f1a5a32ea02fc05f07d62ed2030c51500ad017e1f48eeb197d015e0bb81d906fd009601c809700c2015c3698025118a017c0df83a71d6e3a3c16f833f12a2253c09080791c4e0dac001895f035204440a087030e1a22a44ac8e890c66131203cc0571f8a01e4030405f80c2015c24886d31d45015e030873d0186015c02f828900c2167c01c81431e6e21a42f2852081873ddc02b859f0702391475e80c280bf018439e8039118a017c4af805712ba1b0403083a705be1b642cf8847035e04ac00180e9129d04ae4628847035e25740a382c903ae1fd44ab40e98bca04447e3899312ad017e79b806080af01841d38057062a0184250863e80b3389c00140578072015c4ad80591e3a000a02cc03900ae018402c8f3712bd016601c8057129e199c0ae80610072015c4ad86d7012e016474786f91a520c240ca805e80b300e402b806112b62314088866702ba1fcc42381af0dae025c4ae84110d76179413e8fc712b2255c75b86150af5015e01c8061012e009402c8057139e03a41b583691336274400182fb0bca1aec095839d11ba09f408881a913963f1c7448477138903a675b806080b3015c030803901d2000c34a8025139e274435d812b05be058c432817111ba01640d7853d138a1b640a341718d2a00e44e880251b01058e05182a082570e9c03040e980c2057403cceb71e6e0de2030c0611c8a1fcc748852c80c3203c02bcf250daa11f2012c1f9004a00041958097004a1b4c30581ef06121bac37c8d2900f239a402b4025804a07e472286d301d2058c3488197030a018429b85311c8e15f42c68e29025608f40bd817080c307e4030828d030b058c074802503f23a0428b88190da60e8418886eb079a155a0b1c1f90c76190c27c8e8681d300942c781f915a5018601281f91c8a02ec0dd80e8804b06dc36981f902c60c6c01280010b763be40f8858b031e07ba012c16303f239140308025006505c60fc803d9d7a018a012c6d300c21a440cb83a102c614dc0db831b03f2391401285911d0a176c01e40618c8607e475e8099001a3b4c0fc806082c707e40b180011c8a014c75e84a1034d058e1d381f90da6061475b839b098900f6709803c815b048c0d7805b015902a60ec857d0502382c05440ad888202b20a5c03914ed03462cd8207187e034207fc1b30fd103ee0ec839e81c71b540d140c18daa038a03ec21f00f901160158e5902e21da4022407d88d6088427a8639018100a63428d2d153a1092002c005005101e6340867b01290116022882080d707a40a5401d84f60cca002c01d153a0012034c4fb0cfe15e407084e28047085c07a401d804600747aa8004804701ac4b6800500d22414011807d08c223ca035c023121612ec275894902c60bb47db40699216113c3c987ab097638c44a44023921600144c28471003a001425d8465129239f4482400591fa01a448484ed01f6242c4a4806b130a2b2c25a89050f4e1eb4002876f0ef60ee472b8907004600740428983003603fc03c406b81f6242c4a48069121223f420a806b120d03ee47e80691212252433681c31a5a261203ec3ef1dd6260a034c069036a01f447e890b120e261427881c080d306d403e88fd1216241c4a484bb00d21dfc37087ad01f638c400e40fb88ce03ec48241b580fa23f448581b5082626120dac949097615543b787ad096e058c0da41c389762f8c2aa41c180d21de47db41ab893e1b44304407d91fa06ac20b8419128e241c4c2807d000a1dac72b81b5950600720d5c9870072152425f84bb082e19744de85b3051d069e3ba81a707da0f520d3c1a707c60f8461741a78b02379a0d1c04101c5067604b825f18e905f60be842283371a541b8419983320772055c1990155032e0cc80ca831b06642d6418783320c9a083c199020d05ee0cc837c820306640804173833206d20b7c199033905a60cc817a82c3066419d413b8332071a04dc1990135049e0cc82d0824b066411f4117833204ea070c1990a3103660cc869a81ab06642b740cf8332173a066c1991f6901160cc8044812b066435c40778332069a019ce9f1d7a003401940619c8a1f5202acf7d0ea21e843848f4307ca3c0a01ec19900a900de1818812806b014c0278dec804b1644747855709b500260de81a2800f06647da8269044500060fc8e4503f2009401c8037006a009c01e800103fe001c79282670b463ae4538876b068a2f2c0758bc11ee63ddc0e58c71176203641e683190b322f12003c025000207fc01b84eb007a00d401c81f9070a06dc1338eb90ee61dbc3b686ed0f6e1f040d580d91dfe2ec41218bcc800300f401a8037004a07e403080011e4a147a000c385179e009c047803903f23ae43b587730e3a1bfc376807701b23bfc7cb8bbb175200440ea8001000e00241378289022e0d1c15684cd180207841608e2080ef3ae43b687c10ede1edc3b986ed0ed61c74013803903f205cc02e83ab0f720abc5dd828904e213346008ea7012a13640038e2505820782030c025007a2f3c01a803703f23c941338eb90ed638ec075807717c23dcc7bb81cb0392135c1e6800f14ce) (q (ReplayFast.packedGroup 6 0x3dc2fa807280eb004c75b831300a9004e0458695000601544d28025002626dc148836b11ba273c4cd89ad019201d4432401381161a541c783710cb6022c1c780550626025c3658095024a045c30386051abe3dfc07784fd032e004c63a408b93a2266c02c88dc80ab237408289a5074e26dc175800300aa271424d80310932273c0d585f5133602c44e84055874e26dc17581ad092a00c425089cf016627447a489b70d861254175886518ea100c64f8055011626fa082c8dd0d2a274402c899a81fb000c34a89d080330064082403f8fe600fc1a58970814718ec105401b8146006a07dc0fb1d2d03de1ab83550005027e075809e81a70d9445440c381d6030a056c4950159006600c80d281eb1b140a140f383720542078c4f9032100de0d8803681d702742e140238936008a071c2e508f5031e0ae8112817b054c08e408385ea020a057cf3d004a0084057897f088a10fc428813d12ed02be0578f1d122502be4ae897306b61fcc73384910936233c036802512f6048c3f980af10a202b450a897705be18444438d2d00c5023e2598677095205b42b383ff011e1082054c43d1199026e0cd8372813306cc0d788fe812709ec3a940878072093202cc0bd004a00e40718093010e0e9c16f830700ea016405489a710ce048438a856d0e021d2c3cd80990936271a04cc60318a23df404589c080b3021c1d38075004a0c1c16f86d90126038c01c86bb0bca01640d7805b0a7a0d040984059807221640c4848900b2216a043c09301c602f401c80c70152021c24d8098810f031c2f286bb007202f41a780e3012e057c2ff82770fce1f0c1de83bf0e1226cc04384e510b902664e289b50a4e1892049c0e3017a009404b86670c7e031c2f2809901261b54106809b06f604b46ec40998c7e031c2f286bb017a038c01c834f00620c4c3338f9500060dec09681a9022237647e3804d08d20262063c0bd0152031a071c0bd09221264054863f018f00e44e784a51372027408740bd8da23ab4058c039000604441b280250cce0a44368837b009a02c477e811106ca217417a8c7f0d7e1d9438888a910c603d44308495117902c608e8a2b0cce0dec0638a01053602c2054c0e3004901e604e8025012e0c4c07b81e30bee185405e825d012a158c03c409f8072103c46e409d812e0a4c0288e9080ef055c09480768133009404b8039136a27141ab82750516262c4308743052604cc4d1409383b2095a03ec03906c101d609f834c80af0a0c722404b8302059c00180390041010e06d88eb13fe0b4c504402980fa0cba010c07500522fc40498d6900420fe46b240298096015c6b680931ad213fc0218cad15c600a40b140938096024c53e8bf08127015c6b6804b09fe00846b283e31ab614540b840759d7a012a02bc5e300423594025803b00ea2fc4049809900ad024e0108d65008632b46a3861d056e227c06d40758086008477588490c96053a025c021013e012a021c0430a063d4a021c04b004235947758d6902ee11c44a58d471dd635a46b68075055634f4696804280eb00846b28eeb1ad235b430c82df0e7d015e1fc8d6880970f14010c093004232b403a805703f635a40ec8213043a33ec6a3804b01d50086231802080eb008422f802100ae07ec6b4893909f2120c03a806312e9024e22f802180ae00846b6846b0a0207ec6b486390126052402b80211ada11bc65680931a8e11ac0fd8d690426076402580f0812700840d18d6c8043178c02b802103f635a40b2832d195900866b185c700ae2fc4236803b195a359c01080f3012602646a382b7026a05e408a84a30dfa35843eb84130fda35aa049c05708da178c0498fb90369015e4a58d4700ae32b47758d69013a34f40548d6d07b2014467d40a99a8e015c656809d0a0200bc0e78b05036d027602b80a91959015e7758d6908de35b4231846d1ac635544a58d470c36014467d85ab008634f2025c4f91dd624e402584f90a2a015c74181651ea632b2025c3c512722a0428a8486808735540548cad01fa00bc6a38ecd0096118c6b18d670b8e051c70f87d70ee21554636801b00860272025c525009502a60548e44836f03ac67d41b59a5a1094792821b043a27320d1c46b1bea101c4cc41659aaa358c7758bf11ada13c40b2818f9272061627c817b8a2a05020b2c6170c8608ac6a340f181d633ec10989991ad22fc416f810d07ca356c1fc8d6508d6120c04940eb9a7a0aa407881f9058605945f88021026a03ac3314165843e0b7c0e9822302c7086c6a3821f1ad2084467d8d3d02c614046b38165113e33ec6a38d3d058603c415480db0bda17ec30f82ef0b8a174c6b289f7052e358c2358741076a355437e84b30b71059667d8d471a7a0b0c15485f501b6187c6b2846b1aaa11846b184b1149a1d020b1c3d91ad902a610d81631a8d00a66b38d470a02227c59b8695015200a46a682b302ca0dd20bbc3ed1aa9058e10f821b1ace227c086814f0e421a540148e231a9a0acc0b2845c828f19b47b68d6a820313cc0a040dd90fa03740804019856a0acc00c4031828e00c46cc41479b5e058c1234031886636bc0b18db7028e303c1ee80311b49058e0a38c0f1cbe087c78b4147828e36dc0b18da50a2a397c0b8c89f0281058e1ef8dae828f0fdc6d740d589ba135c0a040cd81aa03340a041438d86) (ReplayFast.packedGroup 6 0x16fa06ac02f044501ae017822c805700ac03540cd8056220203cc02b00f101f6015807c80f700ac03d40cb805613a2064c02b0339007e015801e818f00ac20040c3805611ca060c02b087102fe01580c6817b00ac3be40bb80561a6205ac02b18e902ce015882c816300ac41040af8056205a050c02b11490276015887e812700ac441408f805620aa046c02b114d022e015888480ef00ac4194075805620fa036c02b1085019e01588b280af00ac41740538056226a028c02b1139013601588ae809300ac44b403b825a023c346402b9a5a00ac072808d005601240c7803a809302340de803b00560e7c29a81a4807702340158998805f00ac0178067009201b410f80a48007000c196800300a2259a001c391000600ec00b8c07009a309c15b8be9011a022c01e82588077000c01e8017005200fc03a8be9073e0a8431f852e8007309460e8053183200ec5f480390b4e015c1cf81d90005015e27c8a1d03020394050884103b2073a029cc25183a30841db80d70f9a1db43e0842517d2052c54e8c268057252c535808d004234b4775802b00ae040c53f402b817606f46968eeb00ae014c0738e45005617341d380dd00ee04bc00e814511e901de05d8a0d00ee0992029cd2d1dd60234127405188da00b2019c0511dd6014c6fa81d90065014e77584f903b200f46ed8df51d7a0522028c5bd007b00f405281d91c8a3af40ec8025127200f679281d9007a005c029831e807b00f4028803d1c8a0764053403d9a5a00f400b80930ad607642be89671e3a04b2049c03d03b2163c2be85af021500f62c78d931cce005c27985b7019a01942ac816f012638ac01e408d813a0232052cd2d0089023639e80c3011a01647a480a4815b14541dd849d0281008e2d180228157144c2888169132902a60468258814f005c18f400585620012052c7f3013a021a051c4c109861a9c0524083910e020a046c7f3013a16fa045cdf5074501ce59b85ed00e5022626084c30d4e0562005c5fb0016174419c407385de23d2014c029007e076423584250836021431c80d501120ecc03981611161022601481d90c7204240c584f502fa1b2c10540738c7200a40ec820a80d709b40104029805218e427a846b1bea0522030c061181a11ac01883db181610240464061981a30241f383d300620184605402d8712022a00bcd2d1e4a005c0ec8d930b12030200dca5b0e89005e792821b002e00b47924017803634b400b81731e4a00fc2f880690089006e06580179a5a3cf444f8073132a006c00b836f0ae60c4c1b9837b083a126c231815503723ab408c811b02b604ec35286a9017e12b45508089030e0cda00dc89f00e610ac00b801b1e7a2654080812d1462259a00dc89f1e7a3c940dc8ead0236006c0bf80bd06261a9c08f806a802f227c0398995020210ac23d849b002e2e541e48044802f11ec24d80e3002e076c15d40739e4a01cc10d801480e701cc33e8f370d960c4c05b857f0d2a0dc469681271f02064c14a829d020e0112039c4c90ab61954696857f150601cc0e8409780920632047c1830cb604b2046c4f702f5022e60e8dd307f20a6201fc1d90116082c31a85350c56036431c803f09ea2982045c1d9011a02aa01fc1d90c7602ac051402380461b2c01f887512f100fe01f8023015201b4466869512223cdc24a808b015e12840128bf4811725c404582d2804700fc42789811e7a227c4b880af004625e44a68096804726040478023093625f47ca84b31221025e4358968811f009401f8e4501522fda01fc03f0e7a25c201fc025007d022e1ab8968807f00fc53580ae807f0e3c081803e8107023c1088dec808f011c02b8c7511a101160228ded1ede1092023c0830f0a0c82022c0fb00ae37b472c802b014e2344041809703b601140238c5f18e9015e4688ded1c8a1fcc02b80df013a022c7b480eb0b7e01647a480868117234401c808306420e9c1a740579bda015c535808a811f39146f6408b9bda01440458f491bda2d2c1d380b501e60f441af408b90160c82041c94b1bd901e60128e4501d100262d18039001101d609c813680e7004407140658a2a040202ac5130201004e1b388f48007004c4e288dd02460024032800300aa3d2479b8865136e016c041899a80cb237400989c500123f144e78a1b1e1226da02ac9d111ba004c4e2800900063cf44db80651436273c03989cb172a29ac02a40738d7e002446e81a9072e1d7c3e287650eb61c440a684b30ca2129c0b585e30892043423a405590ca02b44df401391ba004c24d8f948027000c0d4801313a2264c4db806500aa002476387650eb6023a02ac0231395004e24d807080130094009805500e60c1c03a89c501161b2c03c800918e901d6012801300e60c1c4db88dd0362266c02a89cf0bfe125c0594073933601544e783a7136e01cc63a80eb036201d405889c50bfe02ce3a685cb01f902c64cd8055139e0e9c4db82f700ea126c0184075874e01cc63a80eb00aa273c24b8103138901ce02a89cf0026009424789c50926009400981e3012e09840d082d5074e26dc04e88650366267435685fd11da283c4cd8055139e0bdc2e589d10d2a03dc54a887301fd0156012801311ba0c2c3058291012e267463a8251138a12544db899b05ea12840184013804a0154045869500263adc4db80751336))) (q (q (ReplayFast.packedGroup 5 0x2f9a011c0630003304c5f380010446008a00fcc09003e00d660b802b802a304c1f48c0c803f2e845eb8c090852304200ec5a317cd006e2508070801712842fa800b0d121ce46fa842e803300f409340159bea0182002c4ed0009004e124805c801f259c235868e801b0374007800b007a005c00684fb005211ac24d8013156a0072009c08300e5003600a800f001a001c01e80190042004c0614019801e003401e80171b6a006401085bf010e17940574019800e00640054015800e002c00a80199d021c2c24d8886802b00f4015800d802e0e9c005803d001a3f140cc803d002234b400b806a8023401422280b2801b002c250800d001600f400890050936265469680170202011456a82388023001c222801100a601d40288b950d82179402480bf00ad004622280c1000e002c248803d0ace03d400f80b309360e540638765057a2e54388806d009a034c03b400d8016128401e80110016126c0064011813a11144ff400d8022003406084450f3d00464758445011d003606d803701221d843f0800d0116016c021400d888a03b404940079e7a004401e801b001e028406680071a5a002c2488017002a02cc00c85e5001a019a00ccda107a60fac1f48dad182e3f846dd4015807a159c22284410132292c15e8a288023003c0038d2d0016005c01482c50a8e037424d801907920c82007c4a100150036222843f0119001e7c08195032615fc00386cb1e7a1a54696803d1f5e3c947b68ab7001a003c0088015075a132471f8371052a3a0c05b80b8800f19e427d86cb002e3c9455b80070ad100b62ea867900d1006e5418faf0096008406e84fd156e34b400d803d01360c9401a80ca803b00bc00b808114ea081c00e401b8016006c6968017074e00bc27e84a1015a0064640401b9a5a00bc005803d002e126c01a80450446168200cc01711ea1474022810100aa145c16b400b802e0e9c0058017005a006c01e804f003213cc7c281ab0c0a181c12287f70b7e34b400d8eeb1eda00341d8402d803600f408080ab1d6e03e400d803d01e2006477584f3021201943fb85bf1a5a0b9a00cc01b0016035c00b832d0ae6006200ec03d0169006e0178d2d002e090406b803d01aa03e400e81a68017037400586850d2a035c01e80171a5a2b7c7bb803f0af2006c0c188a3034e0344067401b80163ddc01f8adf0d0a00b2005c03d113e13ec2fd81090ba2028c06b80171f2a130c47a81930036002c6c58d2d0979028e06b80170145035e06f80d7002e139c03882c51f2a34b413540b9802e03646bb80b905b5037e038803d0856115a06ec017074d035e44f8101002e145c04440c38186) (ReplayFast.packedGroup 4 0x34b436584a109360064022867d012e0022002cf81032e064c0388d2d1e6e1b2c34a800b0936003c0038005001a196c7088ed70d1600b4037400d800e060c006807903da029c443801c801f01c47c081971a5a1b2c20d842511621a3440a868f010a158421d8657005209fc1e380b1001e1b2c34a8f37007500162798004801b00e4000c02f0001002600080a509fa005c006801b0d96009411188871dba121402080948003000469689988003000400f8001078a0084004821d002500260cf81c51ab900060008009004218fc2048089030a00540cf8030800300841d3802309420f7c008800080470e9c01084a1030a00446a2401f80660b72008c033002100760198046802b00cc03d40138066141a004c033009d0016019844c800700cc03e809f00b202a2000c0011a5a3022000c0030002003460a40038056305c6088001182a199c0018ba10aaa1dbc3d684b91506017a001c001182a1a5401e80bb017a3cf403f80c917cd000601a812b00062e840138c110f9a1db43e0800114420cb400e8c1280030edc0008be7004a084c11c4003876e0022000c0630006305c00a80008007017c6048a690026000c0048ba1003e08940028bff064a05d411783cd0396284c04d401380be30240098ba1001300247b880228013031407d8c130012)) (q (ReplayFast.packedGroup 1 0x1b2c34a8f37000e0be4038849b1a5a001c212841b010a00147c081930d96118433d8e3f00120384180840d04fd0026696807100520112003c00500e2) (ReplayFast.packedGroup 0 0x79e80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23595 : (runProg 6 (evenMask 217) (s23595,get4 s23595 0) p23595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u102 Z2385 102) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3988 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R Z5540 u90 90),Z978,Z978⟩,⟨(R Z1892 u38 38),Z6815,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3025 63),Z7794,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4818 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1197,Z6019,Z1197,Z1197⟩,⟨Z2214,Z6981,Z2214,Z2214⟩,Z3216⟩,⟨⟨(R u65 Z446 65),(R Z5010 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z6394 u88 88),Z1412,Z1412⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7329,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3432⟩,⟨⟨(R Z722 u110 110),Z5311,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6682,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2801 u86 86),(R Z7616 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4548,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,Z5681,Z1016,Z1016⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6835 u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,Z3093⟩,⟨⟨Z284,Z4878,Z284,Z284⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6074 u104 104),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z7054 u88 88),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z518 15),(R Z5082 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,(R Z6543 u104 104),Z1470,Z1470⟩,⟨(R u113 Z2636 113),Z7434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3501⟩,⟨⟨(R u79 Z751 79),(R Z5341 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),Z6719,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2871,Z7651,Z2871,Z2871⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,Z5827,Z1086,Z1086⟩,⟨(R u36 Z2037 36),(R Z6867 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3116⟩,⟨⟨(R u79 Z343 79),(R Z4919 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z6150,Z1341,Z1341⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z7116,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,(R u63 Z3269 63)⟩,⟨⟨Z588,Z5145,Z588,Z588⟩,⟨Z1501,Z6590,Z1501,Z1501⟩,⟨Z2695,(R Z7501 u88 88),Z2695,Z2695⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5395 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1772 36),Z6764,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7690 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3813⟩⟩,⟨⟨⟨Z173,(R Z4793 u86 86),Z173,Z173⟩,⟨(R Z1180 u88 88),Z5966,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2165 106),Z6936,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z4951 u76 76) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1395,Z6310,Z1395,Z1395⟩,⟨(R u113 Z2534 113),(R Z7156 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨Z688,Z5211,Z688,Z688⟩,⟨Z1517,(R (R Z6639 u104 104) u110 110),Z1517,Z1517⟩,⟨(R u113 Z2743 113),(R (R Z7539 u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩,⟨⟨Z943,Z5451,Z943,Z943⟩,⟨(R u36 Z1826 36),Z6790,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2961,Z7732,Z2961,Z2961⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4060 u76 76) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R Z5574 u90 90),Z989,Z989⟩,⟨Z1897,Z6819,Z1897,Z1897⟩,⟨(R u127 Z3050 127),(R Z7831 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4825 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z6027,Z1201,Z1201⟩,⟨(R Z2236 u111 111),Z6989,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3225⟩,⟨⟨(R u65 Z452 65),(R Z5042 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,Z6430,Z1427,Z1427⟩,⟨(R u49 Z2598 49),Z7361,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3437⟩,⟨⟨(R u15 Z731 15),(R Z5316 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6691 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2826 63),Z7634,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1048,Z5729,Z1048,Z1048⟩,⟨Z1978,Z6839,Z1978,Z1978⟩,Z3097⟩,⟨⟨Z300,Z4889,Z300,Z300⟩,⟨Z1291,Z6083,Z1291,Z1291⟩,⟨Z2319,Z7081,Z2319,Z2319⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z551 79),Z5091,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,Z6558,Z1480,Z1480⟩,⟨Z2665,Z7444,Z2665,Z2665⟩,Z3515⟩,⟨⟨(R u15 Z759 15),(R Z5351 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6727 u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2878,Z7657,Z2878,Z2878⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,Z5835,Z1096,Z1096⟩,⟨Z2083,Z6882,Z2083,Z2083⟩,Z3120⟩,⟨⟨Z356,(R Z4924 u76 76),Z356,Z356⟩,⟨Z1369,Z6166,Z1369,Z1369⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z7121 u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,(R u127 Z3292 127)⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨Z1505,Z6599,Z1505,Z1505⟩,⟨(R Z2699 u100 100),(R Z7509 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3566⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5407 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1812 u100 100),Z6769,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2921 49),(R Z7698 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3828⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4798 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1185,Z5981,Z1185,Z1185⟩,⟨(R u106 Z2172 106),(R Z6948 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3182⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4968 u76 76) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1399,(R Z6323 u104 104),Z1399,Z1399⟩,⟨(R u49 Z2543 49),Z7166,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3375⟩,⟨⟨Z692,(R Z5232 u90 90),Z692,Z692⟩,⟨Z1529,(R Z6647 u104 104),Z1529,Z1529⟩,⟨Z2768,(R (R Z7549 u88 88) u104 104),Z2768,Z2768⟩,Z3620⟩,⟨⟨Z951,Z5462,Z951,Z951⟩,⟨(R u36 Z1830 36),(R Z6795 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2989 u42 42),Z7739,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4272 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z999 82),(R Z5585 u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1923,(R Z6825 u110 110),Z1923,Z1923⟩,(R u127 Z3061 127)⟩,⟨⟨Z259,Z4846,Z259,Z259⟩,⟨Z1235,Z6043,Z1235,Z1235⟩,⟨Z2242,Z6999,Z2242,Z2242⟩,(R Z3229 u110 110)⟩,⟨⟨Z471,Z5070,Z471,Z471⟩,⟨(R Z1442 u90 90),Z6487,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2621 113),Z7395,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩,⟨⟨(R u15 Z741 15),(R Z5326 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1617,Z6703,Z1617,Z1617⟩,⟨(R u127 Z2841 127),Z7641,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4748 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5741,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2015,Z6846,Z2015,Z2015⟩,Z3106⟩,⟨⟨(R u15 Z318 15),Z4901,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,Z6095,Z1298,Z1298⟩,⟨(R Z2347 u111 111),(R Z7094 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3256 127)⟩,⟨⟨Z567,(R Z5112 u90 90),Z567,Z567⟩,⟨Z1491,Z6566,Z1491,Z1491⟩,⟨Z2678,Z7452,Z2678,Z2678⟩,Z3525⟩,⟨⟨(R u15 Z764 15),(R Z5362 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6732,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2884,(R Z7670 u104 104),Z2884,Z2884⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4782,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1153,Z5856,Z1153,Z1153⟩,⟨(R Z2107 u42 42),Z6898,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3127 63)⟩,⟨⟨Z369,(R (R Z4937 u76 76) u86 86),Z369,Z369⟩,⟨Z1376,Z6242,Z1376,Z1376⟩,⟨(R u49 Z2518 49),Z7126,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u79 Z645 79),(R Z5195 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,Z6610,Z1509,Z1509⟩,⟨(R u49 Z2706 49),(R Z7519 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3578⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5416 u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z1817,Z6777,Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R (R Z7714 u104 104) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩⟩,⟨⟨⟨Z194,Z4802,Z194,Z194⟩,⟨Z1189,Z5994,Z1189,Z1189⟩,⟨(R u106 Z2182 106),(R Z6957 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3196⟩,⟨⟨(R u1 Z414 1),(R Z4986 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z6363 u88 88),Z1404,Z1404⟩,⟨(R u49 Z2549 49),Z7172,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3394⟩,⟨⟨Z705,Z5265,Z705,Z705⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6659 u110 110),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2778 u38 38),(R Z7564 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3639⟩,⟨⟨(R Z965 u81 81),(R Z5510 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u36 Z1834 36),(R (R Z6799 u88 88) u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u106 Z2997 106),(R Z7753 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4416 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,Z5606,Z1006,Z1006⟩,⟨(R u102 Z1969 102),Z6829,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3085⟩,⟨⟨(R Z272 u38 38),Z4856,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1260,Z6063,Z1260,Z1260⟩,⟨(R u36 Z2262 36),(R Z7020 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u106 Z492 106),(R Z5075 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1447,Z6535,Z1447,Z1447⟩,⟨(R u113 Z2632 113),Z7425,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3465⟩,⟨⟨(R u79 Z745 79),(R (R Z5332 u86 86) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1631,Z6713,Z1631,Z1631⟩,⟨(R u127 Z2850 127),Z7647,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4752 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1078,Z5752,Z1078,Z1078⟩,⟨(R (R Z2027 u104 104) u111 111),Z6853,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3111⟩,⟨⟨(R u79 Z334 79),(R (R Z4907 u76 76) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1307,Z6131,Z1307,Z1307⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z7107,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z581,Z5125,Z581,Z581⟩,⟨Z1496,Z6579,Z1496,Z1496⟩,⟨Z2686,Z7486,Z2686,Z2686⟩,Z3546⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5371 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6744 u110 110),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2906 u104 104),Z7685,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3794⟩⟩,⟨⟨⟨Z158,(R Z4786 u86 86),Z158,Z158⟩,⟨Z1171,Z5935,Z1171,Z1171⟩,⟨(R u106 Z2113 106),Z6929,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3153 127)⟩,⟨⟨Z378,(R (R Z4944 u76 76) u86 86),Z378,Z378⟩,⟨Z1390,Z6282,Z1390,Z1390⟩,⟨(R u113 Z2527 113),Z7136,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u79 Z658 79),(R Z5203 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,Z6623,Z1513,Z1513⟩,⟨(R u113 Z2731 113),(R Z7528 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3595⟩,⟨⟨Z937,(R Z5428 u90 90),Z937,Z937⟩,⟨(R u36 Z1822 36),Z6782,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2953 113),Z7726,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1193,Z6010,Z1193,Z1193⟩,⟨(R (R u106 Z2187 106) u110 110),Z6973,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3208⟩,⟨⟨(R u65 Z434 65),(R Z5001 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R (R Z6375 u88 88) u104 104),Z1408,Z1408⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7310 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3412⟩,⟨⟨Z714,Z5300,Z714,Z714⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6674 u110 110),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u102 Z2787 102),Z7576,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3661⟩,⟨⟨Z970,(R Z5521 u90 90),Z970,Z970⟩,⟨(R u36 Z1838 36),(R Z6803 u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u106 Z3008 106),Z7768,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z5541 u90 90),Z980,Z980⟩,⟨(R Z1893 u38 38),Z6816,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3037 63),Z7815,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4820 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1198,Z6022,Z1198,Z1198⟩,⟨Z2217,Z6982,Z2217,Z2217⟩,Z3218⟩,⟨⟨(R u65 Z447 65),(R Z5011 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z6399 u88 88),Z1413,Z1413⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7346 u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3433⟩,⟨⟨(R Z723 u110 110),(R (R Z5313 u86 86) u90 90),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6683,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,Z7624,Z2806,Z2806⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4733 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),Z5693,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6836,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3094⟩,⟨⟨(R u102 Z288 102),Z4880,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6075 u104 104),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2300,Z7065,Z2300,Z2300⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z519 15),(R Z5085 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z6547,Z1471,Z1471⟩,⟨Z2645,(R Z7437 u104 104),Z2645,Z2645⟩,Z3505⟩,⟨⟨(R u79 Z752 79),(R Z5346 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1655,Z6720,Z1655,Z1655⟩,⟨Z2872,(R Z7653 u104 104),Z2872,Z2872⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4766,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1090,Z5829,Z1090,Z1090⟩,⟨Z2040,(R Z6868 u104 104),Z2040,Z2040⟩,Z3117⟩,⟨⟨(R u79 Z344 79),(R Z4920 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,Z6151,Z1343,Z1343⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z7117,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,(R u63 Z3271 63)⟩,⟨⟨Z589,Z5146,Z589,Z589⟩,⟨Z1502,Z6591,Z1502,Z1502⟩,⟨(R Z2696 u100 100),(R Z7502 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5403 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,(R Z6765 u88 88),Z1783,Z1783⟩,⟨(R (R Z2911 u88 88) u104 104),Z7692,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3816⟩⟩,⟨⟨⟨Z179,(R Z4794 u86 86),Z179,Z179⟩,⟨Z1181,Z5970,Z1181,Z1181⟩,⟨(R u106 Z2166 106),(R Z6939 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z401 u104 104),(R Z4955 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1396,Z6314,Z1396,Z1396⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7157 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3327⟩,⟨⟨Z689,Z5219,Z689,Z689⟩,⟨Z1518,(R Z6642 u104 104),Z1518,Z1518⟩,⟨(R u113 Z2744 113),(R (R Z7546 u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3617⟩,⟨⟨Z948,Z5456,Z948,Z948⟩,⟨(R u36 Z1827 36),Z6792,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2965,(R Z7734 u104 104),Z2965,Z2965⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4256 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R Z5575 u90 90),Z995,Z995⟩,⟨(R u102 Z1899 102),Z6820,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z3051 127),(R Z7832 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1202,Z6030,Z1202,Z1202⟩,⟨(R Z2238 u111 111),Z6990,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3226 u110 110)⟩,⟨⟨Z455,(R Z5054 u76 76),Z455,Z455⟩,⟨Z1429,Z6454,Z1429,Z1429⟩,⟨(R u49 Z2607 49),Z7374,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3451⟩,⟨⟨(R u15 Z732 15),(R Z5321 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6695 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2834 127),(R Z7636 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4737 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,Z5730,Z1063,Z1063⟩,⟨Z2001,(R Z6841 u104 104),Z2001,Z2001⟩,Z3099⟩,⟨⟨(R u15 Z308 15),Z4891,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,Z6090,Z1292,Z1292⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7084 u88 88),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z555 79),Z5099,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,Z6559,Z1481,Z1481⟩,⟨(R u36 Z2666 36),(R Z7446 u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3517⟩,⟨⟨(R u15 Z760 15),(R Z5352 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6728,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2881,Z7658,Z2881,Z2881⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4770 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1101 u18 18),Z5836,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2096,Z6883,Z2096,Z2096⟩,Z3121⟩,⟨⟨Z359,(R Z4926 u76 76),Z359,Z359⟩,⟨Z1370,Z6167,Z1370,Z1370⟩,⟨(R u49 Z2510 49),Z7123,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u15 Z621 15),Z5191,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,(R Z6602 u104 104),Z1506,Z1506⟩,⟨Z2700,(R Z7512 u88 88),Z2700,Z2700⟩,Z3572⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5409 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1813 u100 100),Z6771,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2930 49),Z7702,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4799 u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1186,Z5982,Z1186,Z1186⟩,⟨(R u106 Z2176 106),(R Z6949 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3188⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4976 u76 76) u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,Z6330,Z1400,Z1400⟩,⟨(R u49 Z2544 49),(R Z7169 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3378⟩,⟨⟨Z694,(R Z5233 u90 90),Z694,Z694⟩,⟨Z1530,(R Z6651 u104 104),Z1530,Z1530⟩,⟨(R Z2774 u38 38),(R (R Z7550 u88 88) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3632⟩,⟨⟨Z952,Z5463,Z952,Z952⟩,⟨(R u36 Z1831 36),(R Z6796 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2990 u42 42),(R Z7749 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4304 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1000 82),(R Z5586 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1956 102),Z6826,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3062 127)⟩,⟨⟨Z261,Z4851,Z261,Z261⟩,⟨Z1236,(R Z6046 u88 88),Z1236,Z1236⟩,⟨(R u36 Z2250 36),Z7006,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z481 u42 42),Z5071,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6494,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2622 113),Z7396,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩,⟨⟨(R u79 Z742 79),(R (R Z5327 u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1627,Z6707,Z1627,Z1627⟩,⟨(R u127 Z2846 127),Z7642,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5745,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2016,Z6847,Z2016,Z2016⟩,Z3107⟩,⟨⟨(R u15 Z320 15),Z4902,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1300,Z6098,Z1300,Z1300⟩,⟨Z2358,Z7095,Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨Z576,(R Z5113 u90 90),Z576,Z576⟩,⟨Z1492,Z6567,Z1492,Z1492⟩,⟨Z2680,Z7458,Z2680,Z2680⟩,Z3528⟩,⟨⟨(R u15 Z766 15),(R Z5365 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6734 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2885,(R Z7671 u104 104),Z2885,Z2885⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4783,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z5866,Z1154,Z1154⟩,⟨(R Z2108 u42 42),Z6900,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3128 63)⟩,⟨⟨Z370,(R (R (R Z4938 u76 76) u86 86) u90 90),Z370,Z370⟩,⟨Z1382,Z6246,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z7127,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z646 79),(R Z5196 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z6611,Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R Z7522 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3589⟩,⟨⟨Z917,(R Z5417 u86 86),Z917,Z917⟩,⟨(R u36 Z1819 36),Z6778,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2946 113),(R Z7715 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4805,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,Z5998,Z1190,Z1190⟩,⟨(R (R u106 Z2183 106) u110 110),Z6959,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3199⟩,⟨⟨(R u1 Z415 1),(R Z4988 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1405,(R Z6366 u88 88),Z1405,Z1405⟩,⟨(R u113 Z2568 113),Z7304,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3395⟩,⟨⟨Z708,Z5266,Z708,Z708⟩,⟨(R (R Z1548 u86 86) u90 90),Z6663,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2779 u38 38),(R Z7565 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3641⟩,⟨⟨(R Z966 u81 81),(R Z5518 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u36 Z1835 36),(R Z6800 u88 88),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z3002,Z7760,Z3002,Z3002⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4541,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1010 82),Z5650,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6830,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,Z3086⟩,⟨⟨(R Z273 u38 38),Z4857,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1273,Z6066,Z1273,Z1273⟩,⟨(R u112 (R u106 Z2269 106) 112),Z7034,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u106 Z503 106),(R Z5076 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1452,Z6538,Z1452,Z1452⟩,⟨(R u113 Z2633 113),Z7431,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3467⟩,⟨⟨(R u79 Z747 79),(R (R Z5337 u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1644,Z6715,Z1644,Z1644⟩,⟨(R u127 Z2852 127),(R Z7648 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4753,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1079,Z5823,Z1079,Z1079⟩,⟨(R (R Z2028 u104 104) u111 111),Z6854,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3112⟩,⟨⟨(R u79 Z335 79),(R Z4908 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1309 u18 18),Z6139,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7108,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z585,Z5127,Z585,Z585⟩,⟨Z1497,Z6582,Z1497,Z1497⟩,⟨Z2688,Z7487,Z2688,Z2688⟩,Z3547⟩,⟨⟨(R u79 Z792 79),(R Z5372 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6745,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2907 u88 88),Z7686,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3799⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4787 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1176 u88 88),Z5943,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2115 106),(R Z6932 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3154 127)⟩,⟨⟨Z379,(R (R Z4946 u76 76) u86 86),Z379,Z379⟩,⟨Z1392,Z6286,Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z7144,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3317⟩,⟨⟨(R u79 Z660 79),(R Z5205 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,Z6627,Z1514,Z1514⟩,⟨(R u113 Z2732 113),(R (R Z7532 u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3613⟩,⟨⟨Z939,(R Z5429 u90 90),Z939,Z939⟩,⟨(R u36 Z1823 36),Z6783,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2955 113),(R Z7727 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4812,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1194,Z6011,Z1194,Z1194⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6975 u104 104),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3210⟩,⟨⟨(R u65 Z437 65),(R Z5004 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R Z6382 u88 88),Z1409,Z1409⟩,⟨(R u113 Z2572 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3417⟩,⟨⟨Z718,Z5301,Z718,Z718⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6675 u110 110),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u102 Z2791 102),Z7577,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3663⟩,⟨⟨Z975,(R Z5530 u90 90),Z975,Z975⟩,⟨(R u36 Z1842 36),(R Z6804 u88 88),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z3013 u90 90),(R Z7777 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4008,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z987,(R Z5563 u90 90),Z987,Z987⟩,⟨(R Z1894 u38 38),Z6817,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3045 127),(R Z7824 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4823 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1199,Z6023,Z1199,Z1199⟩,⟨Z2223,Z6983,Z2223,Z2223⟩,Z3221⟩,⟨⟨(R u65 Z449 65),(R Z5030 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,Z6402,Z1414,Z1414⟩,⟨Z2594,Z7350,Z2594,Z2594⟩,Z3434⟩,⟨⟨(R u15 Z727 15),(R Z5314 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6686,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),Z7630,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4734 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5726,Z1023,Z1023⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6837,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,Z3095⟩,⟨⟨(R u102 Z291 102),Z4881,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6079,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2312,Z7067,Z2312,Z2312⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z531 15),(R Z5086 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z6551,Z1478,Z1478⟩,⟨Z2647,Z7441,Z2647,Z2647⟩,Z3510⟩,⟨⟨(R u79 Z754 79),(R Z5349 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),Z6721,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2874,Z7655,Z2874,Z2874⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,Z5830,Z1091,Z1091⟩,⟨(R u36 Z2049 36),Z6875,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3118⟩,⟨⟨(R u79 Z346 79),(R (R Z4921 u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,Z6159,Z1364,Z1364⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z7118,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,(R u63 Z3273 63)⟩,⟨⟨Z590,Z5147,Z590,Z590⟩,⟨Z1503,Z6594,Z1503,Z1503⟩,⟨(R Z2697 u100 100),(R Z7503 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5405 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z6766,Z1808,Z1808⟩,⟨Z2912,Z7694,Z2912,Z2912⟩,Z3823⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4796 u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1183,(R Z5974 u88 88),Z1183,Z1183⟩,⟨(R u106 Z2170 106),Z6944,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3175⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4963 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1397,Z6318,Z1397,Z1397⟩,⟨Z2541,Z7162,Z2541,Z2541⟩,Z3372⟩,⟨⟨Z690,(R Z5222 u90 90),Z690,Z690⟩,⟨Z1519,(R Z6643 u104 104),Z1519,Z1519⟩,⟨(R u113 Z2745 113),(R (R Z7547 u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3618⟩,⟨⟨Z949,Z5458,Z949,Z949⟩,⟨(R u36 Z1828 36),(R Z6793 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2978,Z7736,Z2978,Z2978⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4257 u86 86) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z996 u18 18),(R Z5579 u90 90),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u102 Z1900 102),(R Z6822 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3056 127),Z7847,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4835,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1203,Z6038,Z1203,Z1203⟩,⟨(R Z2240 u111 111),Z6992,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3227 u110 110)⟩,⟨⟨Z459,(R Z5057 u86 86),Z459,Z459⟩,⟨Z1438,Z6455,Z1438,Z1438⟩,⟨(R u49 Z2609 49),(R Z7381 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3452⟩,⟨⟨(R u15 Z735 15),(R Z5324 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6699 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2837 127),Z7638,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4738 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,Z5738,Z1064,Z1064⟩,⟨Z2002,Z6843,Z2002,Z2002⟩,Z3101⟩,⟨⟨(R u15 Z309 15),Z4893,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,Z6091,Z1294,Z1294⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7088 u88 88) u104 104),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z556 79),(R Z5103 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,Z6562,Z1482,Z1482⟩,⟨(R u36 Z2667 36),Z7450,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3519⟩,⟨⟨(R u15 Z761 15),(R Z5360 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6729,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2882,Z7659,Z2882,Z2882⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z5854,Z1129,Z1129⟩,⟨(R Z2104 u42 42),Z6889,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3122⟩,⟨⟨Z365,(R Z4934 u76 76),Z365,Z365⟩,⟨Z1371,Z6234,Z1371,Z1371⟩,⟨(R u49 Z2514 49),(R Z7124 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z622 15),(R Z5193 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,(R Z6603 u104 104),Z1507,Z1507⟩,⟨(R u49 Z2701 49),(R (R Z7515 u88 88) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3574⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5410 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R Z1814 u100 100),(R Z6772 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2932 49),Z7703,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4800,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1187,Z5990,Z1187,Z1187⟩,⟨(R u106 Z2177 106),(R (R Z6952 u88 88) u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3194⟩,⟨⟨Z406,(R (R Z4977 u76 76) u90 90),Z406,Z406⟩,⟨Z1401,Z6338,Z1401,Z1401⟩,⟨(R u49 Z2546 49),Z7170,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3380⟩,⟨⟨Z695,Z5236,Z695,Z695⟩,⟨Z1536,Z6654,Z1536,Z1536⟩,⟨(R Z2776 u38 38),(R (R Z7551 u88 88) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3635⟩,⟨⟨Z960,Z5506,Z960,Z960⟩,⟨(R u36 Z1832 36),(R Z6797 u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2992,(R Z7751 u104 104),Z2992,Z2992⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4308 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,Z5603,Z1004,Z1004⟩,⟨(R u102 Z1957 102),Z6827,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z270 u38 38),Z4853,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1248,Z6054,Z1248,Z1248⟩,⟨(R u36 Z2251 36),Z7007,(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z483 u42 42),(R Z5073 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6514,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2623 113),(R Z7408 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩,⟨⟨(R u79 Z743 79),(R (R Z5328 u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,Z6710,Z1629,Z1629⟩,⟨(R u127 Z2847 127),Z7643,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4750 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5750,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6849 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3108⟩,⟨⟨(R u79 Z328 79),Z4903,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1301,Z6099,Z1301,Z1301⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z7096,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨Z579,(R Z5114 u90 90),Z579,Z579⟩,⟨Z1494,Z6570,Z1494,Z1494⟩,⟨Z2682,(R Z7471 u104 104),Z2682,Z2682⟩,Z3536⟩,⟨⟨(R u79 Z786 79),(R Z5367 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2886,(R Z7672 u104 104),Z2886,Z2886⟩,Z3771⟩⟩,⟨⟨⟨Z139,(R Z4784 u86 86),Z139,Z139⟩,⟨Z1167,Z5872,Z1167,Z1167⟩,⟨(R u106 Z2110 106),(R Z6918 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3151 127)⟩,⟨⟨Z372,(R (R Z4939 u76 76) u86 86),Z372,Z372⟩,⟨Z1388,Z6250,Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z7134,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u79 Z647 79),(R Z5197 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1511,(R Z6615 u110 110),Z1511,Z1511⟩,⟨(R u49 Z2719 49),(R (R Z7524 u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3591⟩,⟨⟨Z922,(R Z5418 u90 90),Z922,Z922⟩,⟨(R u36 Z1820 36),(R Z6779 u88 88),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2947 113),(R Z7716 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4807,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,(R Z6002 u104 104),Z1191,Z1191⟩,⟨(R (R u106 Z2185 106) u110 110),Z6968,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,Z3200⟩,⟨⟨(R u1 Z423 1),(R Z4989 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1406,(R Z6370 u88 88),Z1406,Z1406⟩,⟨(R u113 Z2569 113),(R Z7307 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3397⟩,⟨⟨Z709,Z5267,Z709,Z709⟩,⟨(R Z1549 u90 90),Z6667,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2781,Z7567,Z2781,Z2781⟩,Z3652⟩,⟨⟨(R Z967 u81 81),(R Z5519 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u36 Z1836 36),(R Z6801 u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u106 Z3003 106),Z7766,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z4543,Z35,Z35⟩,⟨(R u82 Z1011 82),Z5661,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6832 u104 104),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,Z3087⟩,⟨⟨Z275,Z4858,Z275,Z275⟩,⟨Z1274,Z6070,Z1274,Z1274⟩,⟨(R u106 Z2271 106),Z7035,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5077 u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1465,Z6539,Z1465,Z1465⟩,⟨(R u113 Z2634 113),Z7432,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩,⟨⟨(R u79 Z748 79),(R (R Z5338 u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1645,Z6716,Z1645,Z1645⟩,⟨Z2855,Z7649,Z2855,Z2855⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4754 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1080,Z5825,Z1080,Z1080⟩,⟨(R Z2029 u111 111),(R Z6864 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3114⟩,⟨⟨(R u79 Z340 79),(R Z4909 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1310 u18 18),(R Z6143 u104 104),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7111 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z586,Z5136,Z586,Z586⟩,⟨Z1499,Z6583,Z1499,Z1499⟩,⟨Z2691,(R (R Z7494 u88 88) u104 104),Z2691,Z2691⟩,Z3553⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5392 u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,⟨(R (R Z2908 u88 88) u104 104),Z7687,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3810⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4788 u86 86),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1177 u88 88),Z5954,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z6934,Z2135,Z2135⟩,(R u127 Z3162 127)⟩,⟨⟨Z380,(R (R Z4949 u76 76) u86 86),Z380,Z380⟩,⟨Z1393,Z6290,Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z7151,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3319⟩,⟨⟨Z671,(R Z5206 u86 86),Z671,Z671⟩,⟨Z1515,(R Z6631 u104 104),Z1515,Z1515⟩,⟨(R u113 Z2733 113),(R Z7534 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3614⟩,⟨⟨Z940,Z5432,Z940,Z940⟩,⟨(R u36 Z1824 36),Z6784,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2956 113),Z7730,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4813 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1195,(R Z6015 u110 110),Z1195,Z1195⟩,⟨Z2211,Z6979,Z2211,Z2211⟩,Z3212⟩,⟨⟨(R u65 Z440 65),(R Z5007 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z6383 u88 88),Z1410,Z1410⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7317 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3418⟩,⟨⟨(R Z719 u110 110),Z5304,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1553,Z6678,Z1553,Z1553⟩,⟨(R u102 Z2793 102),Z7586,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3665⟩,⟨⟨Z976,(R Z5531 u90 90),Z976,Z976⟩,⟨(R u36 Z1843 36),(R Z6805 u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z3018,(R Z7779 u104 104),Z3018,Z3018⟩,(R Z3985 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4040,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,(R Z5564 u90 90),Z988,Z988⟩,⟨(R Z1896 u38 38),Z6818,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3049 127),(R Z7830 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4824 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,Z6026,Z1200,Z1200⟩,⟨Z2224,(R Z6985 u104 104),Z2224,Z2224⟩,(R Z3224 u110 110)⟩,⟨⟨(R u65 Z450 65),(R Z5031 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,Z6410,Z1425,Z1425⟩,⟨(R u49 Z2597 49),Z7359,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3436⟩,⟨⟨(R u15 Z730 15),(R Z5315 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6687,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2815 63),Z7633,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4735 u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5727,Z1046,Z1046⟩,⟨Z1977,Z6838,Z1977,Z1977⟩,Z3096⟩,⟨⟨(R Z294 u86 86),Z4882,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1287 u81 81),Z6082,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2318,Z7070,Z2318,Z2318⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z550 79),(R Z5087 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,(R Z6555 u110 110),Z1479,Z1479⟩,⟨(R u36 Z2664 36),Z7442,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3512⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5350 u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1657 u88 88),Z6722,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2875,(R Z7656 u110 110),Z2875,Z2875⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4768 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1092,Z5831,Z1092,Z1092⟩,⟨(R (R Z2054 u38 38) u48 48),Z6881,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3119⟩,⟨⟨Z353,(R (R Z4923 u76 76) u90 90),Z353,Z353⟩,⟨Z1366,Z6163,Z1366,Z1366⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z7119,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,(R u127 Z3291 127)⟩,⟨⟨Z591,Z5167,Z591,Z591⟩,⟨Z1504,Z6595,Z1504,Z1504⟩,⟨(R Z2698 u100 100),(R (R Z7505 u88 88) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3564⟩,⟨⟨(R u82 Z906 82),(R Z5406 u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1810,Z6768,Z1810,Z1810⟩,⟨(R u49 Z2920 49),Z7695,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4797 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1184,Z5978,Z1184,Z1184⟩,⟨(R u106 Z2171 106),(R Z6947 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3177⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4966 u76 76) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1398,(R Z6322 u104 104),Z1398,Z1398⟩,⟨(R u49 Z2542 49),Z7164,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3373⟩,⟨⟨Z691,(R Z5224 u90 90),Z691,Z691⟩,⟨Z1520,(R Z6646 u104 104),Z1520,Z1520⟩,⟨Z2753,(R (R (R Z7548 u88 88) u104 104) u110 110),Z2753,Z2753⟩,Z3619⟩,⟨⟨Z950,Z5461,Z950,Z950⟩,⟨(R u36 Z1829 36),(R Z6794 u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2986 u42 42),Z7738,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4259 u86 86) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z998 82),(R Z5584 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1901 102),Z6824,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3057 127),Z7852,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,Z4836,Z247,Z247⟩,⟨Z1205,Z6042,Z1205,Z1205⟩,⟨(R Z2241 u111 111),Z6998,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3228 u110 110)⟩,⟨⟨Z462,Z5062,Z462,Z462⟩,⟨(R (R Z1441 u76 76) u90 90),Z6474,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2610 49),(R Z7382 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3454⟩,⟨⟨(R u15 Z737 15),(R Z5325 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1606,Z6702,Z1606,Z1606⟩,⟨(R u127 Z2840 127),Z7640,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4740 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5740,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2003,Z6845,Z2003,Z2003⟩,Z3105⟩,⟨⟨(R u15 Z315 15),Z4896,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1295,Z6094,Z1295,Z1295⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7092 u88 88),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z557 79),(R Z5104 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,Z6563,Z1490,Z1490⟩,⟨Z2669,Z7451,Z2669,Z2669⟩,Z3521⟩,⟨⟨(R u15 Z763 15),(R Z5361 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6730,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2883,(R Z7668 u104 104),Z2883,Z2883⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4781,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,Z5855,Z1130,Z1130⟩,⟨(R Z2105 u42 42),(R Z6894 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3123⟩,⟨⟨Z366,(R Z4935 u76 76),Z366,Z366⟩,⟨Z1375,(R Z6238 u88 88),Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z7125,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z631 15),(R (R Z5194 u86 86) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1508,Z6607,Z1508,Z1508⟩,⟨(R u49 Z2705 49),(R (R Z7518 u88 88) u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3575⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5415 u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z1815 u100 100),Z6776,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2940 113),(R Z7713 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4801,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1188,Z5991,Z1188,Z1188⟩,⟨(R u106 Z2178 106),(R Z6956 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3195⟩,⟨⟨(R u1 Z411 1),(R Z4980 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1402,(R Z6362 u88 88),Z1402,Z1402⟩,⟨(R u49 Z2547 49),Z7171,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3392⟩,⟨⟨Z702,Z5247,Z702,Z702⟩,⟨Z1542,Z6655,Z1542,Z1542⟩,⟨(R Z2777 u38 38),(R Z7558 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3637⟩,⟨⟨(R Z964 u81 81),Z5507,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z1833 36),(R Z6798 u88 88),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u106 Z2994 106),(R Z7752 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z5605,Z1005,Z1005⟩,⟨(R u102 Z1960 102),Z6828,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3071⟩,⟨⟨(R Z271 u38 38),Z4854,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1259,Z6062,Z1259,Z1259⟩,⟨Z2252,(R (R Z7018 u104 104) u110 110),Z2252,Z2252⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z484 u42 42),(R (R Z5074 u86 86) u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6534,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2624 113),Z7424,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩,⟨⟨(R u79 Z744 79),(R (R Z5329 u86 86) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1630,Z6711,Z1630,Z1630⟩,⟨(R u127 Z2849 127),(R Z7645 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4751,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1075 u81 81),Z5751,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6851,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3110⟩,⟨⟨(R u79 Z331 79),(R (R Z4905 u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1304,Z6106,Z1304,Z1304⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z7104,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,(R u127 Z3261 127)⟩,⟨⟨Z580,Z5116,Z580,Z580⟩,⟨Z1495,(R Z6574 u104 104),Z1495,Z1495⟩,⟨Z2684,(R Z7472 u104 104),Z2684,Z2684⟩,Z3545⟩,⟨⟨(R u79 Z787 79),(R Z5370 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1712,Z6737,Z1712,Z1712⟩,⟨Z2896,Z7679,Z2896,Z2896⟩,Z3774⟩⟩,⟨⟨⟨Z141,(R (R Z4785 u86 86) u90 90),Z141,Z141⟩,⟨Z1168,Z5915,Z1168,Z1168⟩,⟨(R u106 Z2112 106),(R Z6925 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3152 127)⟩,⟨⟨Z375,(R (R Z4941 u76 76) u86 86),Z375,Z375⟩,⟨Z1389,Z6254,Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z7135,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z656 79),(R Z5202 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,Z6618,Z1512,Z1512⟩,⟨(R u113 Z2727 113),(R Z7526 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3593⟩,⟨⟨Z936,(R Z5420 u90 90),Z936,Z936⟩,⟨(R u36 Z1821 36),Z6781,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2952 113),Z7724,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4810,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1192,(R Z6003 u104 104),Z1192,Z1192⟩,⟨(R u106 Z2186 106),Z6972,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3201⟩,⟨⟨(R u1 Z426 1),(R Z4991 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1407,(R (R Z6374 u88 88) u104 104),Z1407,Z1407⟩,⟨(R u113 Z2570 113),(R Z7309 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3399⟩,⟨⟨Z711,Z5290,Z711,Z711⟩,⟨(R Z1550 u86 86),Z6671,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u102 Z2782 102),Z7575,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3654⟩,⟨⟨(R Z969 u81 81),(R Z5520 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z1837 36),(R (R Z6802 u88 88) u110 110),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u106 Z3005 106),Z7767,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4544,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1012 82),Z5662,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6834,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z3091⟩,⟨⟨(R u102 Z282 102),Z4877,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6071,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u112 Z2274 112),Z7036,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u63 Z3242 63)⟩,⟨⟨Z512,(R Z5080 u86 86),Z512,Z512⟩,⟨Z1466,(R Z6542 u104 104),Z1466,Z1466⟩,⟨(R u113 Z2635 113),Z7433,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩,⟨⟨(R u79 Z749 79),(R (R Z5339 u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),(R Z6717 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2859,Z7650,Z2859,Z2859⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4757,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1085,Z5826,Z1085,Z1085⟩,⟨(R u36 Z2036 36),(R Z6866 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3115⟩,⟨⟨(R u79 Z341 79),(R Z4910 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1314 u18 18),Z6147,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7115,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3268 63)⟩,⟨⟨Z587,Z5137,Z587,Z587⟩,⟨Z1500,(R Z6587 u110 110),Z1500,Z1500⟩,⟨(R Z2694 u100 100),(R Z7498 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3559⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5394 u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1770 36),Z6747,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7688,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3811⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4791 u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1179 u88 88),Z5958,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2164 106),Z6935,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u127 Z3163 127)⟩,⟨⟨Z390,(R (R Z4950 u76 76) u86 86),Z390,Z390⟩,⟨Z1394,(R Z6294 u88 88),Z1394,Z1394⟩,⟨(R u113 Z2531 113),(R (R Z7154 u104 104) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3320⟩,⟨⟨Z676,(R Z5207 u86 86),Z676,Z676⟩,⟨Z1516,(R Z6635 u104 104),Z1516,Z1516⟩,⟨(R u113 Z2739 113),(R Z7536 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3615⟩,⟨⟨Z941,Z5440,Z941,Z941⟩,⟨(R u36 Z1825 36),(R Z6786 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2958 113),Z7731,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4815 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z6018,Z1196,Z1196⟩,⟨Z2212,Z6980,Z2212,Z2212⟩,Z3214⟩,⟨⟨(R u65 Z441 65),(R Z5009 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R Z6390 u88 88),Z1411,Z1411⟩,⟨(R u113 Z2575 113),(R Z7319 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3420⟩,⟨⟨(R Z721 u110 110),Z5310,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6679,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2796 102),Z7587,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3666⟩,⟨⟨Z977,(R Z5539 u90 90),Z977,Z977⟩,⟨Z1871,Z6806,Z1871,Z1871⟩,⟨(R u63 Z3024 63),Z7788,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3987 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23595 ok23595)
