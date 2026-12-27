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
private def s30225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 1098979471933538360) (lf 57349)) (node (lf 88859811120685952419553314) (lf 864791188308672536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436383241) (lf 891817740988891178) (lf 5436383241) (lf 5436383241)) (node (lf 132507124990184) (lf 8560036929110215540756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 92368641532036) (lf 3473789) (lf 8707836089169320017990) (lf 92368641532036)) (node (lf 26941189349415) (lf 1080956277062271016) (lf 26941189349415) (lf 26941189349415)) (node (lf 14564352149) (lf 1062960569982378058) (lf 14564352149) (lf 14564352149)) (node (lf 136905641238745) (lf 9003074038853966594068) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 720655664502898824) (lf 136352529055796) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 1080969471201902644) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 765686708812726280) (lf 1925349) (lf 1925349)) (node (lf 1153058960071049406) (lf 972870983906623530) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698373275) (lf 837748699420852240) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 882780300131205128) (lf 12953559227) (lf 12953559227)) (node (lf 7315742795) (lf 8707809033486695284744) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 1062968266563715120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873778601320824964) (lf 3490139) (lf 9002920938456868274236) (lf 873778601320824964)) (node (lf 1384489) (lf 1135039055815114776) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 12818546736) (lf 14698537163) (lf 14698537163)) (node (lf 9224480056519836713138) (lf 81370034864148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1206973497100812292) (lf 878297594512916496) (lf 1098997064119550032) (lf 1206973497100812292)) (node (lf 62125695688745) (lf 9150666016837537234984) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 118753631895640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 828753597075750950) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 1135024766928781398) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 9150666024534118629430) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564549) (lf 6789203534629336137736) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 1098976173398310960) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 9150422809263519252496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 860278797688422412) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408036) (lf 9002677717688710758412) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326257) (lf 9002857882564526833714) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1613957) (lf 3342697) (lf 1098981670956793916) (lf 1613957)) (node (lf 128104447402121) (lf 864776894657495068) (lf 128104447402121) (lf 128104447402121)) (node (lf 15839297676) (lf 105015977574460) (lf 15839297676) (lf 15839297676)) (node (lf 2023543) (lf 828743701471100948) (lf 2023543) (lf 2023543))) (node (node (lf 1155205) (lf 13086654488) (lf 1155205) (lf 1155205)) (node (lf 92487031301390908245950482) (lf 8043618181331607306286) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711885015) (lf 7305541231908302716936) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 1062940778772955174) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1677910035) (lf 1134986279256260624) (lf 1677910035) (lf 1677910035)) (node (lf 1116998273120780456) (lf 9298122889031309770816) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 945859281344233520) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 8855419019271705673744) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 1044912086343999500) (lf 581699) (lf 581699)) (node (lf 2072813) (lf 9002812825677532119052) (lf 2072813) (lf 2072813)) (node (lf 3473723) (lf 7305757431078695960632) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122313) (lf 3228021) (lf 8707809066472044118084) (lf 1122313)) (node (lf 12550758539) (lf 9298086840443081441308) (lf 12550758539) (lf 12550758539)) (node (lf 1513271052884099088) (lf 108864469598278) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528306077785) (lf 9002893894868871446548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 9150566940944269787182) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 666607517815701512) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 6789203553321033809962) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210772) (lf 7600815242275805528080) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 9150566962934502342742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8121032745) (lf 882780299929878536) (lf 8121032745) (lf 8121032745)) (node (lf 3375385) (lf 1062958370958917680) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 1080956277062172696) (lf 10805813393) (lf 10805813393)) (node (lf 963883583311200390) (lf 105014500917286) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 8560199054298754662412) (lf 1974385) (lf 1974385)) (node (lf 3342661) (lf 7969885253729721565240) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 7305793462074738245692) (lf 155659)) (node (lf 100617059377319) (lf 864793387331960856) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159889) (lf 1044940128319766570) (lf 7047159889) (lf 7047159889)) (node (lf 1990771) (lf 6789167512429386874900) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 3383707) (lf 8707908146763358076998) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 8855256902879259574312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449541) (lf 12818546768) (lf 16443449541) (lf 16443449541)) (node (lf 141303956185273) (lf 846767993437683750) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87970662170760) (lf 878307492936286266) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651826838) (lf 1117005965339246644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 828737101985349640) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 8560262121186212380714) (lf 8658067521) (lf 8658067521))) (node (node (lf 18143888187405) (lf 981863889644191760) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 74773166686216) (lf 16980091067) (lf 16980091067)) (node (lf 16846266603) (lf 8707836055084459556872) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 134148203970608) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 1044938474622943292) (lf 4630585349)) (node (lf 31338833174537) (lf 6862945485923151052828) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 129755190755376) (lf 15772246155) (lf 15772246155)) (node (lf 13724936103172250681396) (lf 6789203541226405904404) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 86321394720907) (lf 878304191582781456) (lf 1062977062656868432) (lf 86321394720907)) (node (lf 35737416572945) (lf 837765192095268910) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108004270019068102) (lf 127550328922204) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846315739) (lf 846767994779959334) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 702640708586242064) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 9298023806540972556346) (lf 66524279119913) (lf 66524279119913)) (node (lf 1908965) (lf 7969795155348894924808) (lf 1908965) (lf 1908965)) (node (lf 3195139) (lf 909828284765110320) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 8855301925681393827856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241712) (lf 846753702135431180) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639378441600868452) (lf 8707628891700623392780) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3375413) (lf 8707746006181656166450) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3260781) (lf 891820483728162884) (lf 4764803079)) (node (lf 128105521160329) (lf 1134992876326256668) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929432590) (lf 891820484734795844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 7231970434992514236436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 113262784528408) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 7600923345159537033262) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 630578720796672008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 9002983976757023670310) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838921751) (lf 6862891436130552741904) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 9298239982621621616704) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 7305757404690416893960) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 1062952873400696880) (lf 3375377) (lf 3375377))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 860278798225293332) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 828739303424589836) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 7969840217733447778360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 1044942872669552708) (lf 22541666230281)) (node (lf 1548459) (lf 9298275991627431346204) (lf 1548459) (lf 1548459)) (node (lf 12470512451469747699730) (lf 108858027245638) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66527500640313) (lf 9002920916466635718676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143082815497) (lf 927848737299611694) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299797) (lf 837769590141796404) (lf 64325524299797) (lf 64325524299797)) (node (lf 2097368) (lf 6272640657369000624136) (lf 2097368) (lf 2097368)) (node (lf 974943) (lf 7305739408983605051434) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 9150341744470226436112) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 127556167467103) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789388457) (lf 891787498379329544) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490073) (lf 1098989367538040880) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 819750793317302296) (lf 1319057) (lf 1319057)) (node (lf 5436399685) (lf 882810541465698342) (lf 5436399685) (lf 5436399685)) (node (lf 70926084186217) (lf 1062926485121794060) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424585) (lf 909828285167910968) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 8707746011679214305340) (lf 1138821)) (node (lf 127005875314855) (lf 1080969471201902616) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532535098593296392) (lf 107764957872176) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7718199347) (lf 828743699055116308) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 3506559) (lf 1098989367538090058) (lf 13624254603)) (node (lf 131403384971431) (lf 8855301938875533361192) (lf 131403384971431) (lf 131403384971431)) (node (lf 134154915823812) (lf 129755190755408) (lf 134154915823812) (lf 134154915823812)) (node (lf 9445854497302812229816) (lf 1044926379994775590) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5570207763) (lf 981891934036115520) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 1135026961187029044) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990851) (lf 909801896485978120) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 9003074050948594499626) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 7084369458605781860368) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 1044940126038065160) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943787) (lf 8707908112678497615880) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 6936804531906789441586) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 8707809062073997606972) (lf 9463472261)) (node (lf 57728186064937) (lf 6862972507520915324956) (lf 57728186064937) (lf 57728186064937)) (node (lf 13624713357) (lf 1098976173398417458) (lf 13624713357) (lf 13624713357)) (node (lf 139104933028083) (lf 9002812830075578630164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155211) (lf 981863889644052496) (lf 1044953867785830488) (lf 1155211)) (node (lf 11215908654132681310224) (lf 1116988373152989230) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108003719927611542) (lf 1062977062656868447) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846119099) (lf 882796791798988838) (lf 16846119099) (lf 16846119099))) (node (node (lf 83417800140907063963435012) (lf 819734300642705424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 7896134310629814681664) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547845) (lf 6936804508817045258248) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 101161244229680) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 8043708236831480463376) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 909832137485139980) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980484331) (lf 76971183046668) (lf 16980484331) (lf 16980484331)) (node (lf 3408183) (lf 972875381953134642) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9002902928456405270596) (lf 9597689991)) (node (lf 58827831894059) (lf 9297996768450533867548) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813011087502) (lf 945863680263340100) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130775) (lf 846758099980615700) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956875) (lf 136352529055768) (lf 9731956875) (lf 9731956875)) (node (lf 133053122240658) (lf 9150449847353957941294) (lf 133053122240658) (lf 133053122240658)) (node (lf 137453652033690) (lf 6124985639985762959368) (lf 137453652033690) (lf 137453652033690)) (node (lf 139104664527037) (lf 828755793683021866) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642887) (lf 8855139796094808195088) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 9150548944137946316878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266164902) (lf 7969840191345168711688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 972885277557686320) (lf 3490065) (lf 3490065))) (node (node (lf 1564815) (lf 85765396856856) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 945837291984273428) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 846753701128798220) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 9002857885863061717048) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 9003074065242245660740) (lf 79790579942186610048679940)) (node (lf 15906349227) (lf 7084333443002902364200) (lf 15906349227) (lf 15906349227)) (node (lf 14430134419) (lf 1062958370959122502) (lf 14430134419) (lf 14430134419)) (node (lf 113643491687329514818043960) (lf 1098959680724140052) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 44533509398537) (lf 1116988373153112110) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966136852) (lf 1135007169977434164) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 17181638816) (lf 7231871349203642138632) (lf 17181638816) (lf 17181638816)) (node (lf 2105583) (lf 8560118005998136262698) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 6862972500923845558288) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 747672311309844488) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063144) (lf 8707754990291166740488) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440925) (lf 127550328799280) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 963865983540641816) (lf 417827) (lf 417827)) (node (lf 5973352519) (lf 972882534013272102) (lf 5973352519) (lf 5973352519)) (node (lf 62129454063665) (lf 8707836057283482812428) (lf 62129454063665) (lf 62129454063665)) (node (lf 3244363) (lf 1044936275599687736) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 891816086486958140) (lf 1204359)) (node (lf 1035927981531660455) (lf 981897974504865816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175256455500754599946) (lf 5369225264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662515) (lf 909808493555744788) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 107212047581200) (lf 1098993765584617552) (lf 1155085)) (node (lf 1071961176664227982) (lf 8855401018067335692328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154513055892) (lf 115455097012306) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 9002812839971183280166) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1116999922857476160) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 7896071254737473241142) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 74772965097480) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 97861903990832) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280076) (lf 9150404794865009737744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 1062924286098661384) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613)) (node (lf 3178801) (lf 9002839868166017318962) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 8707836083671761879100) (lf 10000375941)) (node (lf 11342766217) (lf 8855220867485170778140) (lf 11342766217) (lf 11342766217)) (node (lf 13557596300) (lf 101161445752888) (lf 13557596300) (lf 13557596300)) (node (lf 16980582645) (lf 7453313349478921994260) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537279629) (lf 1116999919636250640) (lf 9003074076237361938520) (lf 10537279629)) (node (lf 1466419) (lf 9150404811357684154414) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 6124949611188743929864) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 945847186716491814) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 963849490866044944) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 9298086860234290741312) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986815079) (lf 828737103596027912) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 882808885621522480) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 8043744265628499492880) (lf 221199) (lf 221199)) (node (lf 9445602264933595545760) (lf 945832893937762316) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980517101) (lf 1044912086343614476) (lf 16980517101) (lf 16980517101)) (node (lf 3326265) (lf 8707908135768241799218) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 107758314192964) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 9150449837458353291292) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965263) (lf 1044942872669577284) (lf 7583965263) (lf 7583965263)) (node (lf 16577781975) (lf 7305793440084505690132) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 8855401021365870575662) (lf 31339638579221) (lf 31339638579221)) (node (lf 191323345494106) (lf 7231790284410349322248) (lf 191323345494106) (lf 191323345494106)) (node (lf 1153060609606910140) (lf 93464662769706) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 48932092846101) (lf 756683905725431824) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 9298140911126400680014) (lf 102816351084699) (lf 102816351084699)) (node (lf 8121032805) (lf 9002857859474782650376) (lf 8121032805) (lf 8121032805)) (node (lf 3227925) (lf 1098986069003108400) (lf 3227925) (lf 3227925))) (node (node (lf 4362346525) (lf 783718697226534936) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1062930883168428052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 882782498147827724) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 8560172056890246201400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 1062958370958999622) (lf 79174032212100)) (node (lf 1941645) (lf 9297942731852075089960) (lf 1941645) (lf 1941645)) (node (lf 133605361344659) (lf 945866978798223434) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775456473) (lf 1062930883168403476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907429036952849072136) (lf 107215269134388) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424767508519) (lf 1135009369000722484) (lf 65424767508519) (lf 65424767508519)) (node (lf 942183) (lf 9002758780282980319240) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 8707709972986590625834) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 8855220860888101011472) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 860285394489851912) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117024664621449384) (lf 74772965359624) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440927) (lf 1044950569250865200) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 100059182432280) (lf 1368103) (lf 1368103)) (node (lf 5973270537) (lf 1062954526560845862) (lf 5973270537) (lf 5973270537)) (node (lf 132507192107241) (lf 9003056020057410568204) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359055) (lf 8707809059874974351416) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 8707908139066776682552) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1080963973643681816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159877) (lf 909832139498405930) (lf 7047159877) (lf 7047159877)) (node (lf 140753663541484) (lf 8707610881700160389140) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1006739467) (lf 3506557) (lf 9002983994349209714758) (lf 1006739467)) (node (lf 26941189316623) (lf 1116985074618105896) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443400389) (lf 1098989367538212938) (lf 16443400389) (lf 16443400389)) (node (lf 136905641238713) (lf 765703201487142950) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 720655664502898824) (lf 138551552344116) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010591510958326464662) (lf 1116998268757737524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 8560054936911655288840) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 1044928579018293290) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 864770297587728400) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 891817738707189768) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 9002956938666584981512) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 1098997064119550000) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3178845) (lf 945859281344397372) (lf 1089541)) (node (lf 31339370061863) (lf 1135043453861691416) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772278987) (lf 127550328660016) (lf 15772278987) (lf 15772278987)) (node (lf 2007157) (lf 1044916484390125588) (lf 2007157) (lf 2007157))) (node (node (lf 1206980094371930122) (lf 79168327147536) (lf 127550328897616) (lf 1206980094371930122)) (node (lf 35737416622097) (lf 9298239969427482083368) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215052822) (lf 1044953867785855064) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 8560118003799113007142) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 1135026965952036954) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 9298276005921082507318) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906709733) (lf 6936777487219280986120) (lf 15906709733) (lf 15906709733)) (node (lf 2105537) (lf 846777889042399280) (lf 2105537) (lf 2105537))) (node (node (lf 103914654638229) (lf 7600923328666862616592) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 860280996711710732) (lf 1581121) (lf 1581121)) (node (lf 1639371844329750628) (lf 747674507178983436) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162419) (lf 7305793456577180106802) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3178861) (lf 8707908141265799938108) (lf 1105927)) (node (lf 12416524425) (lf 981870486713958428) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 103360469008444) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 8560117993903508357140) (lf 8121147507) (lf 8121147507))) (node (node (lf 1286285) (lf 107214597963800) (lf 1286285) (lf 1286285)) (node (lf 92487031319405306755432466) (lf 8855274920576303972398) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2040025) (lf 630578719991365640) (lf 2040025) (lf 2040025)) (node (lf 114852675792889672658419772) (lf 1098969576328790054) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910023) (lf 6198808649475800924176) (lf 1677910023) (lf 1677910023)) (node (lf 136352328261814) (lf 8855419045659984740416) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577798375) (lf 8707691939896383438856) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 972880879511109680) (lf 3260685) (lf 3260685))) (node (node (lf 1319063) (lf 9150566924451595370512) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 1062954524816015372) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 7453331383668640809016) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541129293831) (lf 3277173) (lf 8560262135479863541828) (lf 22541129293831)) (node (lf 15772115115) (lf 8043744272225569259548) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 108858027147334) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 891794095449096212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1187857) (lf 1135014319756378152) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 9150666020136072118318) (lf 33538930286613) (lf 33538930286613)) (node (lf 778327) (lf 8559955857719852957704) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 9002812842170206535722) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252196339615170568) (lf 7895963147455695224848) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 9298140915524447191126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487820840) (lf 8560172030501967134728) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408153) (lf 111056043720752) (lf 3408153) (lf 3408153))) (node (node (lf 12953329821) (lf 1116985074618007576) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177349128326) (lf 860285396503117862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946281) (lf 972854491232206860) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 8560181064089500958776) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3227987) (lf 882808886426894396) (lf 286739)) (node (lf 96218610196615) (lf 927847081589604376) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973352457) (lf 105015306240048) (lf 5973352457) (lf 5973352457)) (node (lf 7852679251) (lf 8707628896098669903892) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 3408255) (lf 9003056051943247773766) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 8855274917277769089064) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564237461) (lf 6376095824) (lf 14564237461) (lf 14564237461)) (node (lf 136904835801273) (lf 882796790993518630) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87970662154376) (lf 1135014320964337722) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653868811560468630) (lf 1080981565829988404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 846751500763267080) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 8707836073776157229098) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537319477261) (lf 1080943082922737680) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953559197) (lf 972882532000006152) (lf 12953559197) (lf 12953559197)) (node (lf 15906726091) (lf 9002983960264349253640) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 1062977062656868400) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3293533) (lf 1062952873400860732) (lf 1409392645)) (node (lf 57728185999399) (lf 8855193845887406506012) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 134148203995184) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724918087124272316468) (lf 6936777493816350752788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731940491) (lf 878307490117713936) (lf 1099005860212703312) (lf 9731940491)) (node (lf 62126769446953) (lf 864786790262145070) (lf 62126769446953) (lf 62126769446953)) (node (lf 972895731106496662) (lf 129749620613212) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16846315707) (lf 8560136018197622521894) (lf 16846315707) (lf 16846315707))) (node (node (lf 29139004465171) (lf 756683904919994384) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119897) (lf 7896134307331279798330) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443613413) (lf 8560090965708674318344) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 101160438923312) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 9150449830861283524624) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788228421268288241696) (lf 882810539720867852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091627) (lf 828739301008605196) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391797) (lf 9002893911361545863218) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 7969885260326791331908) (lf 2617368583)) (node (lf 1044936279962468488) (lf 9297978754052024352796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 909834889686761540) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 7305757411287486660628) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 117660831105048) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 7896071250339426730030) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 8559919828922833928200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 8707908129171172032550) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159251) (lf 7084252365015470014480) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9298276011418640646208) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 7453331357280361742344) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 1098981670956531760) (lf 3408145) (lf 3408145))) (node (node (lf 1269903) (lf 9298275985030361579536) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 882786897200971796) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 8560117989505461846028) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 846777891189915704) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 1062957271447470148) (lf 1677860873)) (node (lf 1400973) (lf 783718697629237288) (lf 1400973) (lf 1400973)) (node (lf 12470512453668770955282) (lf 1044943978019749958) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943320) (lf 81370035126292) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 26939175837705) (lf 963877534318641198) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363464596172608782356) (lf 864791188308672564) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1769632) (lf 747672308155727880) (lf 1769632) (lf 1769632)) (node (lf 115457138689183988937637950) (lf 828755795293700138) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 9297915697060171284496) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 860264503768612872) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835899561) (lf 7969885227341442498568) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522841) (lf 115454224498736) (lf 3522841) (lf 3522841))) (node (node (lf 1581217) (lf 837765192095219736) (lf 1581217) (lf 1581217)) (node (lf 5973270597) (lf 882796792805621798) (lf 5973270597) (lf 5973270597)) (node (lf 62129722695761) (lf 1098955282677628940) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457353) (lf 945857082321141816) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 9002893916859104002108) (lf 1204357)) (node (lf 100617059360903) (lf 1116998268757737496) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 107758515421232) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 846758097833033748) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 3539327) (lf 8707908148962381332554) (lf 11476885643)) (node (lf 855780147877691534) (lf 9150449844055423057960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118761350267028) (lf 129749620613200) (lf 118761350267028) (lf 118761350267028)) (node (lf 9187586568371679461560) (lf 1062940778772693030) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570453523) (lf 1080971125838446656) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 1117024657037197364) (lf 31339772813337) (lf 31339772813337)) (node (lf 1089999768121016514) (lf 74772159791112) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050865) (lf 828760191729549360) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 7896026197850478526480) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 1044909887320743944) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 9003056017858387312648) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 7231952437086679138354) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 9002956967253887303740) (lf 10000343173)) (node (lf 57727649128457) (lf 7084333436405832597532) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906463885) (lf 1098976173398679602) (lf 15906463885) (lf 15906463885)) (node (lf 16712114419) (lf 6936804515414115024916) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321394720901) (lf 981863889644314640) (lf 1062968266563747928) (lf 86321394720901)) (node (lf 11216124835161333678120) (lf 1135002771930906670) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1777753) (lf 1099005860212703327) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 8560172046994641551398) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 837748699420622864) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 8043708263219759530048) (lf 66524279021593) (lf 66524279021593)) (node (lf 2007269) (lf 7231952413996934955016) (lf 2007269) (lf 2007269)) (node (lf 3318163) (lf 1044936275599491120) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 8855364976076177129488) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 909804096918732812) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941739) (lf 945832893065068556) (lf 1941739) (lf 1941739)) (node (lf 3424567) (lf 1098976173398556722) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 909834882237677636) (lf 10134560903)) (node (lf 10994520702000933650442) (lf 7600923335263932383260) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130855776895118) (lf 972885278027612228) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130743) (lf 8560136008302017871892) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956871) (lf 138551552344088) (lf 9731956871) (lf 9731956871)) (node (lf 133053390676114) (lf 9298023799943902789678) (lf 133053390676114) (lf 133053390676114)) (node (lf 137453651968154) (lf 666607514862911496) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153060609606975724) (lf 846770192460939306) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14429905047) (lf 9150287701274697891856) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 9298122896727891165262) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 846751502910849032) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 107758314094640) (lf 3522833) (lf 3522833))) (node (node (lf 855771900466610318) (lf 864776894657298456) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613957) (lf 972858889748545556) (lf 1613957) (lf 1613957)) (node (lf 16175194287) (lf 8560136003903971360780) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 7305793459875714990136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92918464454791) (lf 3473785) (lf 972886377069412422) (lf 92918464454791)) (node (lf 15906201741) (lf 7895990182247599030312) (lf 15906201741) (lf 15906201741)) (node (lf 16309248211) (lf 1098987168514957382) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445145505848) (lf 9002956945263654748180) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907356971112272592904) (lf 1116999921649516590) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 864793387331960884) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 747672310303211528) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 8707691958588081111082) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 7084333429808762830864) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 860280996443275272) (lf 35738221977629) (lf 35738221977629)) (node (lf 1080992019110461608) (lf 9002902895471056437256) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490077) (lf 129749620490288) (lf 3490077) (lf 3490077))) (node (node (lf 1384581) (lf 1080959575597105176) (lf 1384581) (lf 1384581)) (node (lf 7047094343) (lf 972868785353195558) (lf 7047094343) (lf 7047094343)) (node (lf 111225898279995991999184976) (lf 1044912086343974924) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3260747) (lf 1062950674377605176) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 8560181066288524214332) (lf 1597575)) (node (lf 1035923583082487942) (lf 1135020364117164056) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12175328513094792527882) (lf 12818448432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 81369229557780) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 878287698908119056) (lf 118753430536272) (lf 15944059559941)) (node (lf 8781505959233624260750) (lf 9150548923247225389096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154915709076) (lf 1044950569250971730) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389615707) (lf 6936804525309719674918) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 8855301946572114755638) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 1044909887320358920) (lf 7047258181) (lf 7047258181)) (node (lf 2105593) (lf 97862709297200) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736230924) (lf 7084387473004291375120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 1098983321566609416) (lf 1581247) (lf 1581247)) (node (lf 68727060930667) (lf 666609716033650700) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211569) (lf 7231970451485188653106) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155205) (lf 3211625) (lf 9002983988851651575868) (lf 1155205)) (node (lf 15637749927) (lf 9150368772665060474908) (lf 15637749927) (lf 15637749927)) (node (lf 129755929673868) (lf 101161445851192) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712114405) (lf 828743700665794580) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187981) (lf 1134986279256612880) (lf 1062977062656868444) (lf 1187981)) (node (lf 32439284441139) (lf 9297978763947629002798) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901657) (lf 630578717843881992) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 972868784883367974) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 981863889643962384) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297257) (lf 8043744292016778559552) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274567) (lf 7748461248061741924360) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 891816085010481200) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 8855401004873196158992) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 972854491702034444) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1974509) (lf 1062926485121531916) (lf 1974509) (lf 1974509)) (node (lf 3359035) (lf 9003056040948131495986) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 1044942872669454404) (lf 13355901063)) (node (lf 12550791339) (lf 9298023790048298139676) (lf 12550791339) (lf 12550791339)) (node (lf 5436465169) (lf 1062957271447494724) (lf 5436465169) (lf 5436465169)) (node (lf 16577781943) (lf 882786896194338836) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 9150548926545760272430) (lf 64325255864371) (lf 64325255864371)) (node (lf 191321265094684) (lf 7453151213295266594824) (lf 191321265094684) (lf 191321265094684)) (node (lf 1139548161054703804) (lf 1044928579018031146) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 48932092846089) (lf 6715371526736136437776) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 9150666037728258162766) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8121098345) (lf 7305793433487435923464) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 108857020432432) (lf 3277077) (lf 3277077))) (node (node (lf 2214797329) (lf 92362466721816) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 1098983322371915796) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 8707745985290935238668) (lf 16040911023) (lf 16040911023)) (node (lf 3227973) (lf 8707746009480191049784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 1098987168514834502) (lf 756683911430455428)) (node (lf 15906349197) (lf 819747494782468136) (lf 15906349197) (lf 15906349197)) (node (lf 8929206034056095482002) (lf 972888576562495562) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 1098959680724238356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849055752) (lf 113262784528436) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855638) (lf 927847081589604404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 765686706665242632) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 9002857878166480322602) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 9150368766067990708240) (lf 14698111123) (lf 14698111123)) (node (lf 11658630518499585720348) (lf 860288693024784392) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925227) (lf 1044909887320621064) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 1062964968028782640) (lf 3490079) (lf 3490079))) (node (node (lf 56628003282983) (lf 105557411659800) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047012361) (lf 1098983323579875366) (lf 7047012361) (lf 7047012361)) (node (lf 141303419347177) (lf 9003074034455920082956) (lf 141303419347177) (lf 141303419347177)) (node (lf 3440975) (lf 8560262128882793775160) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 9003056044246666379320) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1116992771199516696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973254153) (lf 105014769614890) (lf 5973254153) (lf 5973254153)) (node (lf 140753663541480) (lf 9002758786880050085908) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885787659) (lf 3539325) (lf 1044943972181180486) (lf 2885787659)) (node (lf 61026184060967) (lf 1134999473396023336) (lf 61026184060967) (lf 61026184060967)) (node (lf 14161584277) (lf 115455096930384) (lf 14161584277) (lf 14161584277)) (node (lf 136905641107641) (lf 8560054953404329705510) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 79724123619464) (lf 878307492667850806) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 1135012667535654964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 8707628889501600137224) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 1062942977796210730) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 927820693310439440) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 909832137216704520) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 972852292477452296) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 127550328897584) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3195229) (lf 972880879511273532) (lf 872488965)) (node (lf 26940786663433) (lf 6420223628153316507676) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197963) (lf 127556167467056) (lf 13893197963) (lf 13893197963)) (node (lf 68727597867061) (lf 1062930883168043028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1206980094170578948) (lf 107212047810576) (lf 129749620588624) (lf 1206980094170578948)) (node (lf 62126769446959) (lf 9298275998224501112872) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 1062968266563772504) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 8707691956389057855526) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 1135039060579942512) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 8855301948771138011194) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443580645) (lf 7231925392399170682888) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 882806686598234160) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 7896071233846752313360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222010417) (lf 765688908842614796) (lf 35738222010417) (lf 35738222010417)) (node (lf 1639378441600868458) (lf 8560036924712169029644) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309875) (lf 882803388868755506) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1543577607) (lf 3195245) (lf 9003056046445689634876) (lf 1543577607)) (node (lf 15637881001) (lf 1080949679992504348) (lf 15637881001) (lf 15637881001)) (node (lf 44535523139655) (lf 1044938474622804028) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147495) (lf 8707691946493453205524) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 107214866432024) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9150422825756193669166) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 7748263089678137262088) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8560262118987189125158) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 6420169578360718196752) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 9150566950839874437184) (lf 136351858475176) (lf 136351858475176)) (node (lf 15638257863) (lf 9002839845076273135624) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 103360267518000) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 9298140877041540218896) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 1062926485121916940) (lf 680003) (lf 680003)) (node (lf 7584211047) (lf 828739302619283468) (lf 7584211047) (lf 7584211047)) (node (lf 3178813) (lf 846777890384609336) (lf 3178813) (lf 3178813)))) (node (node (node (lf 22541666164743) (lf 3309941) (lf 8707836088069808390212) (lf 22541666164743)) (node (lf 102816082649227) (lf 8855419025868775440412) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668972421186) (lf 945864779774967878) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528305946681) (lf 8560181044298291658772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 26939175854093) (lf 107214061076526) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325524332597) (lf 9298239972726016966702) (lf 64325524332597) (lf 64325524332597)) (node (lf 778319) (lf 8707529810309797806088) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 6936804527508742930474) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210760) (lf 8043537100045640073232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9298276037806919712880) (lf 1548349) (lf 1548349)) (node (lf 132506789404841) (lf 8707745983091911983112) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424537) (lf 111056849027120) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 1134999473395925016) (lf 1319069) (lf 1319069)) (node (lf 1035945575395639430) (lf 860288695038050342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946225) (lf 76971988615180) (lf 62129856946225) (lf 62129856946225)) (node (lf 3211591) (lf 8707755016679445807160) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 7969876248729490063420) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 963875879145439256) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094281) (lf 101161445556272) (lf 7047094281) (lf 7047094281)) (node (lf 7852679219) (lf 9002776801278559600660) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 3441023) (lf 9003074066341757288518) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 9150422822457658785832) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443449493) (lf 127556167467088) (lf 16443449493) (lf 16443449493)) (node (lf 9445854497302812360920) (lf 91264834207782) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 927848738507571264) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1080983764853276724) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 882780298319101960) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 9002983978956046925866) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 1116971880478572560) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 972852292678778888) (lf 16980123837) (lf 16980123837)) (node (lf 15906726059) (lf 1044909887320719368) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 1099005860212703280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 1098981670956695612) (lf 4630618117)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 860288695843356722) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936101522781798452) (lf 7231925398996240449556) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940491) (lf 927848735286345744) (lf 1099008059235991632) (lf 9731940491)) (node (lf 62125695639569) (lf 963865983540690990) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108004270019068054) (lf 134148203995228) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16846250203) (lf 8707709970787567370278) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 783705503086870544) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 8043744288718243676218) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906676933) (lf 8707664918298619166728) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 945857082320945200) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 9298023783451228373008) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96718788228421268288176160) (lf 882782499154460684) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175177963) (lf 846753699786522636) (lf 16175177963) (lf 16175177963)) (node (lf 3424565) (lf 7969885250431186681906) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3342701) (lf 8560181070686570725444) (lf 2617434119)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 909834883244310596) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 846758099175309332) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 119859854393368) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 8043645202929371578414) (lf 102266796662930) (lf 102266796662930)) (node (lf 137453652033738) (lf 8707493781512778776584) (lf 137453652033738) (lf 137453652033738)) (node (lf 141304224719085) (lf 9003056034351061729318) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 7895909104260166680592) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 8043744299713359953998) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781959) (lf 846751502105542664) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 891820483057057840) (lf 3440913) (lf 3440913))) (node (node (lf 1564827) (lf 756690501989793816) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 909808494965243924) (lf 1728707) (lf 1728707)) (node (lf 16175194347) (lf 8707691942095406694412) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 8560136028093227171896) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2751602697) (lf 3408249) (lf 8707908145663846449220) (lf 2751602697)) (node (lf 1941675) (lf 6715398561528040243240) (lf 1941675) (lf 1941675)) (node (lf 14698602707) (lf 1044943972181205062) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 1044916484390387732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 44531361882121) (lf 1080971124630487086) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950966136882) (lf 1080963973643681844) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 17181638816) (lf 6789149491433807593480) (lf 17181638816) (lf 17181638816)) (node (lf 2105595) (lf 7748461266753439596586) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 783705503489703952) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 666607518017028104) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803241) (lf 891787499184635912) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375389) (lf 118753162035248) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 864786790262095896) (lf 319523) (lf 319523)) (node (lf 7047012421) (lf 105014501179430) (lf 7047012421) (lf 7047012421)) (node (lf 62129722695729) (lf 8560235083095773691916) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162443) (lf 972878680488017976) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 891816085681651772) (lf 1597573)) (node (lf 127005875364007) (lf 1135012667535654936) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 108864469516336) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 882786895388868628) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 79167186206736) (lf 972892974139195472) (lf 13624500363)) (node (lf 1071961176664260774) (lf 9298023796645367906344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134154915823764) (lf 134148203995216) (lf 134154915823764) (lf 134154915823764)) (node (lf 9445854497302006923448) (lf 1098969576328527910) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10134659219) (lf 1116998268757737507) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 1135039055815114804) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 945830694041813000) (lf 1876069) (lf 1876069)) (node (lf 2105597) (lf 846774590507466800) (lf 2105597) (lf 2105597))) (node (node (lf 85835946946058649289785356) (lf 8043600150440423374864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 1062924286098399240) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 9003074032256896827400) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 828760193340211250) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122437) (lf 3228003) (lf 972880879779774524) (lf 1122437)) (node (lf 57728185999369) (lf 7600842270470639566876) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906414733) (lf 846777891391242296) (lf 15906414733) (lf 15906414733)) (node (lf 16980549875) (lf 7231952420594004721684) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731940485) (lf 981891930814890000) (lf 8707908156658962727000) (lf 9731940485)) (node (lf 11216124826914795094032) (lf 7084369475098456277038) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8120901719) (lf 1099008059235991647) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084845) (lf 8707745999584586399782) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836929063844724740) (lf 864770297587499024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94300641436780481642561560) (lf 8855365002464456196160) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1876165) (lf 7305739390291907379208) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 1062950674377408560) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 9150512881256066826256) (lf 778273) (lf 778273)) (node (lf 869299194305118368) (lf 105012756348940) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175177957) (lf 972854491231944716) (lf 16175177957) (lf 16175177957)) (node (lf 3506487) (lf 9002983983354093436978) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 945863679390908484) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 7896071240443822080028) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130855776862350) (lf 107758515617860) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880279) (lf 8707709960891962720276) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 783712100156727324) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322962) (lf 9150512897748741242926) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1126020317460381850) (lf 6789068426640514777096) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345131196) (lf 882798990016774186) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31337759285257) (lf 9297861653864642740240) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 8855419053356566134862) (lf 103916399648923) (lf 103916399648923)) (node (lf 8121032807) (lf 8560136001704948105224) (lf 8121032807) (lf 8121032807)) (node (lf 3178773) (lf 1044942872669356080) (lf 3178773) (lf 3178773))) (node (node (lf 2214830105) (lf 1116978477548142616) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 81370236551188) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 8707709956493916209164) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 882806687403638840) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 108857825820742) (lf 92918464454789)) (node (lf 1548429) (lf 8855220874082240544808) (lf 1548429) (lf 1548429)) (node (lf 14698569875) (lf 111063492853834) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955257345633878072) (lf 8560262109091584475156) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907429028706310520840) (lf 1135014320159031342) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772796967) (lf 1080966172666970164) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 7231970447087142141994) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 7895990169053459496976) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 105012487651336) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117020816129425576) (lf 945830694042075144) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522845) (lf 134148203872304) (lf 3522845) (lf 3522845))) (node (node (lf 1876137) (lf 1116988373152940056) (lf 1876137) (lf 1876137)) (node (lf 5436399625) (lf 105014501277734) (lf 5436399625) (lf 5436399625)) (node (lf 111225898279995991998988336) (lf 1062926485121892364) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293515) (lf 1098979471933440056) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 909830484191166524) (lf 1204363)) (node (lf 1035927981128999046) (lf 981902372551442456) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12175328519691862294538) (lf 6375997488) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 945837291111579668) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 878294295977984016) (lf 1044953867785797712) (lf 9887580933094851559428)) (node (lf 35737416622121) (lf 8855419032465845207080) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 1062964968028889170) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7305739406784581795878) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 1135020368882270286) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 9150449851752004452406) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852630117) (lf 1062924286098276360) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 1044932977064558640) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 8043618164838932889616) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 1098953083654496264) (lf 1564859) (lf 1564859)) (node (lf 68727060930661) (lf 8559955859918876213260) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244337) (lf 846774591849726002) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1220741) (lf 3228009) (lf 1044938474623041596) (lf 1220741)) (node (lf 101716168335497) (lf 9297942725255005323292) (lf 101716168335497) (lf 101716168335497)) (node (lf 15839346828) (lf 1062950674377728056) (lf 15839346828) (lf 15839346828)) (node (lf 16980549861) (lf 7748461254658811691028) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537246853) (lf 1135014318145765392) (lf 9003074085033454960744) (lf 10537246853)) (node (lf 32439150206995) (lf 7084387489496965791790) (lf 32439150206995) (lf 32439150206995)) (node (lf 1777879) (lf 6789032397843495747592) (lf 1777879) (lf 1777879)) (node (lf 68727329366077) (lf 91265639776294) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771907383428) (lf 1080943082922508304) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184553) (lf 8855401031261475225664) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047274535) (lf 7969822176946659196936) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 909830483788398640) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 9150548910053085855760) (lf 778263) (lf 778263)) (node (lf 1153027620231119008) (lf 76972190040076) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980484325) (lf 1098955282677366796) (lf 16980484325) (lf 16980484325)) (node (lf 3391803) (lf 9003074055346641010738) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 1062957271447371844) (lf 13356032135)) (node (lf 11745452171) (lf 8043708243428550230044) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 1098986069003329604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 8560172037099036901396) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 9298122879135705120814) (lf 33538661834773) (lf 33538661834773)) (node (lf 1567320846287716380) (lf 666607517010395144) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609204256956) (lf 1062942977795948586) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 84626873552489231146975240) (lf 6862945479326081286160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029098) (lf 9298239990318203011150) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642281) (lf 882780299124572168) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 972886377069330480) (lf 3293461) (lf 3293461))) (node (node (lf 4362346521) (lf 819747494782369816) (lf 4362346521) (lf 4362346521)) (node (lf 127008023044231) (lf 1098959680724262932) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040714415) (lf 7969885229540465754124) (lf 16040714415) (lf 16040714415)) (node (lf 3260741) (lf 9002893914660080746552) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92368171745412) (lf 3391869) (lf 972886377337913414) (lf 92368171745412)) (node (lf 129754989936780) (lf 837761893560385576) (lf 129754989936780) (lf 129754989936780)) (node (lf 14564352197) (lf 111057050501194) (lf 14564352197) (lf 14564352197)) (node (lf 141303956283625) (lf 8707908119275567382548) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 79724190736521) (lf 117660831105076) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 963875879145439284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 6789167505832317108232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 882798990822244394) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 9297942718657935556624) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227950108) (lf 860290892048072712) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7449976939) (lf 1062924286098538504) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 1098993765584617520) (lf 3522847) (lf 3522847))) (node (node (lf 56628540137479) (lf 131948911951896) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973352517) (lf 105014769352746) (lf 5973352517) (lf 5973352517)) (node (lf 1153054011731837160) (lf 747678905225494548) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3457359) (lf 1044936275599786040) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3162451) (lf 9003074058645175894072) (lf 90119)) (node (lf 88859811120685952352403462) (lf 1135007169977434136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7046995977) (lf 93464864358442) (lf 7046995977) (lf 7046995977)) (node (lf 140753663525096) (lf 765693303735009300) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5033271307) (lf 3359103) (lf 1062958370959097926) (lf 5033271307)) (node (lf 61026049810471) (lf 7084369471799921393704) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400341) (lf 118753631862864) (lf 16443400341) (lf 16443400341)) (node (lf 141303956185305) (lf 828753594659766310) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 87970662170764) (lf 1135014320695902262) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 1080977167783411764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 801715503818473480) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 1098971775352045610) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537051025421) (lf 963849490866274320) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107357) (lf 105012487913480) (lf 12685107357) (lf 12685107357)) (node (lf 16040960235) (lf 8560262102494514708488) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 129749620588592) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3244381) (lf 103360267681852) (lf 1409359877)) (node (lf 57727649128487) (lf 756690502795198492) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698504331) (lf 127550328922160) (lf 14698504331) (lf 14698504331)) (node (lf 13724936103172250681444) (lf 1098959680723877908) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206980094371930116) (lf 878301992559493136) (lf 134148203970640) (lf 1206980094371930116)) (node (lf 62125695688721) (lf 819750793317351470) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 1098997064119607384) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 7231970444888118886438) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 1135043458626453624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 9150449853951027707962) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638241477) (lf 7305712368694143107080) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 891813885987192880) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 8043645186436697161744) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96716463925156082222497824) (lf 105012756086796) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1639378441399517284) (lf 8560054939110678544396) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326259) (lf 7969876243231931924530) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 9003074060844199149628) (lf 2617319431)) (node (lf 15637749897) (lf 1116978477548339228) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929465358) (lf 891820491177246788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 9002839851673342902292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 107215269134360) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 9297996778346138517550) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 7969624018563054534664) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 8707836071577133973542) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 702640710196887568) (lf 5838675991) (lf 5838675991)) (node (lf 136352328261800) (lf 9150666030031676768320) (lf 136352328261800) (lf 136352328261800)) (node (lf 15638257831) (lf 7231970428395444469768) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 1044938474622779440) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 9150666003643397701648) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 1098955282677751820) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 7969822179145682452492) (lf 7584211023) (lf 7584211023)) (node (lf 3326269) (lf 7748479288848530505784) (lf 3326269) (lf 3326269)))) (node (node (node (lf 22541666164741) (lf 3342709) (lf 9002983993249698086980) (lf 22541666164741)) (node (lf 1053944579064422538) (lf 9298239962830412316700) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12470404365078690807826) (lf 972886377539240006) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621024313) (lf 9002902902068126203924) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 26939175854089) (lf 878307492130979886) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864341) (lf 9298276001523035996206) (lf 64325255864341) (lf 64325255864341)) (node (lf 17248755873) (lf 9002677715489687502856) (lf 17248755873) (lf 17248755873)) (node (lf 974959) (lf 7231952432688632627242) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107194376) (lf 8855193839290336739344) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738222026805) (lf 107764958093380) (lf 35738222026805) (lf 35738222026805)) (node (lf 136904835915945) (lf 9002893888271801679880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473689) (lf 1062960569982206000) (lf 3473689) (lf 3473689))) (node (node (lf 12953329809) (lf 95661001654296) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 860290894061338662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856716849) (lf 1044912086343876620) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375433) (lf 9002902921859335503928) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 8560172059089269456956) (lf 1106053)) (node (lf 100616656707719) (lf 981890277923356696) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159817) (lf 105015977410608) (lf 7047159817) (lf 7047159817)) (node (lf 7986896947) (lf 801722100888240148) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 3473791) (lf 972888576092667978) (lf 11476770955)) (node (lf 96218744414351) (lf 7896071247040891846696) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443285653) (lf 127550328922192) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302812360888) (lf 91265639514150) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422724115) (lf 963877535526600768) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 1117012562409111604) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925315) (lf 891787497708060680) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 8707908131370195288106) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 1134986279256490000) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 74773166784520) (lf 16980091037) (lf 16980091037)) (node (lf 16040943819) (lf 1062924286098636808) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 1099008059235991600) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8560235109484052758588) (lf 4630683653)) (node (lf 31339370061833) (lf 783712100559470620) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906463941) (lf 105015306485810) (lf 15906463941) (lf 15906463941)) (node (lf 13724936103172250566708) (lf 8560090972305744085012) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537246859) (lf 963877532305375248) (lf 8707908153360427843666) (lf 10537246859)) (node (lf 62126769446929) (lf 1080959575597154350) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108004270018969750) (lf 1062977068226936936) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16846250171) (lf 9002857875967457067046) (lf 16846250171) (lf 16846250171))) (node (node (lf 29138736029701) (lf 79168327057424) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524816023593) (lf 9298239979323086733370) (lf 66524816023593) (lf 66524816023593)) (node (lf 1941733) (lf 9002812823478508863496) (lf 1941733) (lf 1941733)) (node (lf 3285391) (lf 972878680487821360) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413179532) (lf 7896134284241535614992) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96718788228421268019740704) (lf 891817738975625228) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175177963) (lf 882782497342357516) (lf 16175177963) (lf 16175177963)) (node (lf 3359031) (lf 9002902918560800620594) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 8707755023276515573828) (lf 4765048839)) (node (lf 32438747488267) (lf 8855274910680699322396) (lf 32438747488267) (lf 32438747488267)) (node (lf 130855776895174) (lf 107758515519556) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130791) (lf 7969840197942238478356) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301985295) (lf 131954482479128) (lf 5301985295) (lf 5301985295)) (node (lf 133053390700723) (lf 8855301942174068244526) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410617757850) (lf 9002641686692668473352) (lf 120410617757850) (lf 120410617757850)) (node (lf 141304224719037) (lf 9003074048749571244070) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 8043483056850111528976) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 8855401038958056620110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 7748479262460251439112) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 107757508788272) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 783712100156669976) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 81370236452884) (lf 1613893) (lf 1613893)) (node (lf 16175194343) (lf 9002839847275296391180) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 8707709980683172020280) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2751668233) (lf 3424633) (lf 9003056050843736145988) (lf 2751668233)) (node (lf 12684976269) (lf 6862972514117985091624) (lf 12684976269) (lf 12684976269)) (node (lf 16309215443) (lf 1062958376529264710) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950812216) (lf 1062930883168305172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44533509398541) (lf 1116988373152940067) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025198314593337364) (lf 1116992771199516724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2097312) (lf 6936723444023752441864) (lf 2097312) (lf 2097312)) (node (lf 2105591) (lf 828755796099006506) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 6715398548333900709904) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 860278797419986952) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117024664621465828) (lf 8560181037701221892104) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391773) (lf 6174670896) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 927837185984806936) (lf 352291) (lf 352291)) (node (lf 4765294601) (lf 91265841102886) (lf 4765294601) (lf 4765294601)) (node (lf 62129722499121) (lf 8560262104693537964044) (lf 62129722499121) (lf 62129722499121)) (node (lf 3195211) (lf 101161244426296) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 7969885255928744820796) (lf 1138823)) (node (lf 819750800968704134) (lf 963883575726948376) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12175328519692063694914) (lf 111063492804656) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662547) (lf 891794094777827348) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 79169333690384) (lf 115454895603792) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 9150512894450206359592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 972892974609006674) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9445854496202495295672) (lf 8560090982201348735014) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10403094675) (lf 1116998268757762112) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 1135043453861691444) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 972852292208689160) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 882803388063301680) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280084) (lf 8855256889685120040976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1062954524547579912) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 666609713886167052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 8560118010396182773810) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 8560262131081817030716) (lf 13221568645)) (node (lf 12416524455) (lf 7895990175650529263644) (lf 12416524455) (lf 12416524455)) (node (lf 15839346884) (lf 882806688410271800) (lf 15839346884) (lf 15839346884)) (node (lf 139104933028069) (lf 7305739396888977145876) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537279629) (lf 1080971122617221136) (lf 9003056061838852423768) (lf 10537279629)) (node (lf 11216124835161333628944) (lf 8855256906177794457646) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 5973401625) (lf 5460866824533992112136) (lf 5973401625) (lf 5973401625)) (node (lf 68727732019293) (lf 7969885243834116915238) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182836931262867980292) (lf 927820693310210064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719529) (lf 9150512907644345892928) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892455) (lf 7453313342881852227592) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1098979471933243440) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 9298086833846011674640) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 76972189941772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980517101) (lf 76971988353036) (lf 16980517101) (lf 16980517101)) (node (lf 3522871) (lf 1098976173398655026) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 972885277557784644) (lf 13355786375)) (node (lf 10994736874783047434250) (lf 8855301932278463594524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071970524325265550) (lf 1044942878508122180) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880247) (lf 9002857866071852417044) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 783712101566103580) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286643) (lf 9298086850338686091310) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 6936642379230459625480) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975676) (lf 93463857463338) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 48929945329673) (lf 6420223621556246741008) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 9150566958536455831630) (lf 138001394393267) (lf 138001394393267)) (node (lf 7584161893) (lf 8707709954294892953608) (lf 7584161893) (lf 7584161893)) (node (lf 3195157) (lf 1062957271447273520) (lf 3195157) (lf 3195157))) (node (node (lf 2214830097) (lf 1134992876326060056) (lf 2214830097) (lf 2214830097)) (node (lf 5839118407) (lf 1044916484390510612) (lf 5839118407) (lf 5839118407)) (node (lf 16040943791) (lf 9002857861673805905932) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 7969876246530466807864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 3539321) (lf 1044943972181082182) (lf 756683911430455428)) (node (lf 1941693) (lf 9150368779262130241576) (lf 1941693) (lf 1941693)) (node (lf 16309182611) (lf 111057050402890) (lf 16309182611) (lf 16309182611)) (node (lf 136905775554793) (lf 9002983966861419020308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849072140) (lf 102259078152244) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 1116994970222805044) (lf 31339772698647) (lf 31339772698647)) (node (lf 876647) (lf 8707610875103090622472) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 8560136020396645777450) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 8043564121643404345360) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 74773166424072) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117024664621465768) (lf 972852292208951304) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359007) (lf 115454895603760) (lf 3359007) (lf 3359007))) (node (node (lf 15302197380) (lf 1135002771930857496) (lf 15302197380) (lf 15302197380)) (node (lf 7047159879) (lf 1044940128051331110) (lf 7047159879) (lf 7047159879)) (node (lf 111225898279995991730552880) (lf 8707908114877520871436) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342667) (lf 8560235107285029503032) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 8707773033276978577468) (lf 1597587)) (node (lf 1035927981531652230) (lf 1117024657037197336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 118753631862832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 972858889278455828) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 783705504496336912) (lf 1062968266563715152) (lf 9887580933094851559428)) (node (lf 26941189333009) (lf 9150566937645734903848) (lf 26941189333009) (lf 26941189333009)) (node (lf 48934106587207) (lf 1098993765584724050) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 7748461264554416341030) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 1117010368419266646) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 9298023804341949300790) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 1098953083654111240) (lf 7315693637) (lf 7315693637)) (node (lf 2105585) (lf 1062947375842476080) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186389) (lf 8855274904083629555728) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 666609717040283660) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 8707529812508821061644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309873) (lf 8560136024794692288562) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 1062952873400959036) (lf 13221666949)) (node (lf 128105521160359) (lf 837755296490618908) (lf 128105521160359) (lf 128105521160359)) (node (lf 129755929673868) (lf 882808887433527356) (lf 129755929673868) (lf 129755929673868)) (node (lf 1135043461982863588) (lf 7969822183543728963604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246853) (lf 107214061027352) (lf 10537246853) (lf 10537246853)) (node (lf 63225878454323) (lf 7896044228741662457902) (lf 63225878454323) (lf 63225878454323)) (node (lf 16711885015) (lf 6936606350433440595976) (lf 16711885015) (lf 16711885015)) (node (lf 68727329235005) (lf 1044926379995037734) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 1116971880478343184) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 9150548936441364922432) (lf 105565532897448) (lf 105565532897448)) (node (lf 6912794663) (lf 828737104401334280) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 103359462211632) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 9298122862643030704144) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1044940126306500620) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 8560090967907697573900) (lf 1941733) (lf 1941733)) (node (lf 3440955) (lf 7231970454783723536440) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7305658333200028598407) (lf 3195253) (lf 1098986069003206724) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 8855364982673246896156) (lf 15772016811) (lf 15772016811)) (node (lf 7583965201) (lf 909835989198389318) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 8707745989688981749780) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 963877533110681628) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 8855419035764380090414) (lf 64325524299827) (lf 64325524299827)) (node (lf 191323345494044) (lf 7748299118475156291592) (lf 191323345494044) (lf 191323345494044)) (node (lf 1056887) (lf 1098971775351783466) (lf 1056887) (lf 1056887))) (node (node (lf 84628054144109948558278664) (lf 7084306408210998558736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029082) (lf 8855419057754612645974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7584161833) (lf 7969876220142187741192) (lf 7584161833) (lf 7584161833)) (node (lf 3326229) (lf 1044943972181000240) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 864783491727163416) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 860280998456541222) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 8560181039900245147660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293509) (lf 891813886658396216) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92368641532038) (lf 3416479) (lf 8560262136579375169606) (lf 92368641532038)) (node (lf 1433647) (lf 864783491727261736) (lf 1433647) (lf 1433647)) (node (lf 16443449555) (lf 1044946177043005514) (lf 16443449555) (lf 16443449555)) (node (lf 141303956283577) (lf 9003056024455457079316) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88520417976457) (lf 131954482479156) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 981890277923356724) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 6936741458422261956616) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 8707746001783609655338) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 819734300642934800) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696718364) (lf 882810539452432392) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8255283307) (lf 1098953083654373384) (lf 8255283307) (lf 8255283307)) (node (lf 3162407) (lf 1044953867785797680) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 136347495333912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094341) (lf 882810541734133802) (lf 7047094341) (lf 7047094341)) (node (lf 1153054011731837160) (lf 6789149498030877360148) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3490127) (lf 1062950674377703480) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p30225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138426444a189c61282251c4e309451126272844888330f0c20c441d8786107220bc3c3082d11ae1e2846aa37308e48dc43bd83d60ef28d8c39d236146162c29184a2c7187c8b1511b877e446a8f0c1e509d9452e1ca914a8cf30e8433c429587420a5214dc3a1053510b61e5842c860b0e7c1824309873e0c22185c39f06150d8e1ce836286bb0e741ae435b873a0d6a23dc3cd08f50f961e483e486070e7c1814307873e0c1a871c39d21c50f9e1e483e687c70f241f143df87920f7a1f0c3c907c10ede1cd83b687730e6c1dc43b587360ed2872c5d121c947261e491c8a3bf14cc8b35125873e44928eed115224a11c423782d2a3b72174315476590e21d928ecc5090c7d206e418881a8f6721c43d951d78ba617fa8eac25b06b5474e0ba81a4a3a3085c10c91cf801e13fc0fb51cd8fbe21928e5c75d10c9472602e854f07cd471e06e80d9004147167108f45031a36da864c17d21911dd63eb8774a387151c2ba51c18b9e1734289486f90e221ba8dfcd55199606346714ce1a37e33840c88193196d3386670818d199115c62a38570a37f335c65f818f1aa546f637786f50da505ce0b980af034946ee1e585950a250d7e1ce835ea37300d402a80768f1f1f243c751b7802a006c03b51b584b60d72160c1f1058146ce1538ad0a3631a9c1af473b905e1cea8d7c03300f946b61e4854507c521462a382188f2317dc428879086c30e741b051ab873a1a9c1b051a982ea06aa8d3c7050c4a1b128d2c1e1016e041a14cc3a10531468e1cd81e30769465e8cb919a84a707bc0428252a343255c4af82a512cd467e14a919d8bb6175c289519b83de021412c5199a332418c1fd904aa333101c1f7907e877b1c8c1de519790761cf28cad1951a1203b46d5519581de03c465e4aef9c2234240ab8f2e940b28148ca919715d60cc4577519786320c7c5815195940a27fc4fc831b13f5464e01e813ca3231bd43768694a31f08cc1128da4a31b33dc68e82271b21462e38386c49d173a2c1168f54a1f30f0c2c290f9230946260169180a30f0e7430a861906b946160f7808904b1460e30b8492a303147c1e847878a3e160c1df81ef010a00b412c878707a11f7e41787dea2ff14d402081f6a2fb14cc31f475d905e1d728bdc3330c551d7e3e4875ea2f3035c229517787361c8c0f583b8a2eb1c8c27751738e4607ac1dd51718b920e6415380cb051145be06a8106a2db1c5c1dd516b8e120eaa8b4c1e7077544ee042913a8f7314743dc44f18e4613c23d1c08904ad042e43c87a2820b042c0e28104a2cf00f40fb516585420aac4b944f183d613c2081c0d70205458e092847a85f70e5c17d5161805200946ec515f8792016407083e6a2bb008487582c9060d456e4448790a2b3071c0e881028edf21fc3b7515790a21fe28aac6a30d42144a8a9c58f0bbd45461cd83bca29f172415085f68dbb038436e514d8d5211cc268514b8d3e05bc1a7514983ee010401e849aa28f07ac1de41af8c3e049416841ad835a07040d7513989fa44e42d3473790f61cda8a2c5d30c051a5e35387008d271a5c3778692a2871c4c3695141830604f289fc81311121d8289ec6bb0b4d44ee01280ed0141448e29a9122a273210c43c8832a26f17b42d151358d7618b2899c5810b4544c62c185a2a25f1af42d2512d806a01e2895c3ed1fad44a62d391278fb6211e4348846a23f1af43164787a23e1e1a891d1231fad1cbe39788630c59449632e8153060d448e2948fed22430ffc7fd47ed8fda447e43c87d8a23b005c0088078a237148401783d0a233187435882d2a22f044409b51158cba054c2565113878a182c088846a8e9703e443e887f0e951d6e427875aa223063c053510f828e191c886c165221719cc884c769106221d2883c5d10c0544160e281c305321bec18446798ba60a62040c6a509a101fe040800f00fd16a633c86870e0116962d484f30b49181e881813c8c0318043788606a1ff056c332893e9b5f43fc6d75103822e04540e951018f4621e442e50ff84f23d5a36ec5dd08a50a5e1d082968db71b6c37686dca1e743cc3c350fd8dd617dc4438851911221423f1c8790fd91c9e39387e2907721e43c347b98d7a169a39ac7350f712036397880c8e571cac41d47e58e561f9287dc7f110d2202a87cc41b21ef1ccc3c650f58fda43ce43c8842a1e3169c2d187070bed1e0643d87808feb14a429a852f20d90a4e1d082928e671ccc3fa50ef8f0221ec3c4477f90f21dfa3c5c8690f151d3e42b874ea1db05340a88020a1d7053c0a5802087770e6c1dd50e982ee1342873c0cb054603e2872c42108a5438e1c181e307750eb61c983aca1c3046416850df80e601d40104a05940a437c19583151401437e5028b1d0626284a502c325061e0c8c50250dd8be217bc80150db8232436630c82d0a1af070c0e481aaa1ab146433186269f3b3e7486a8f9505be3fd286ac2e505ae3eca7cecf9d1f8a0b6c81650d3838a072c0d550d187da101c2018d6aa19f0bfc1a150cd8812403a865c509058e087a864c6f30dda09841b050c18de61bb40ba835e91db23b448988ab054e239a476d0c111da0a8c45b50c7854a0abc4b850c5a18a17bc2f58f46a18b3d242f890429f73431478f85f11f7143162f785eb1e39430e191832511a1430615282af114142fe15282af12f5) (ReplayFast.packedGroup 6 0x496692c81c502ea21e492c81a5023200f48e3527b8476477a93cc6550e0149de2e584468c37186c38052758e420eea939c5cb051149c62018f38a4df1bc414c525982ea4962936c7330ef549ae02b8078a4d31abc1b052678d4a1b62932c25b2462072c8d5526386ee1c241d65261818a45cc58182af0e1e075c06585c9246644141b483770b322bdc58b925f8d4e497638a86d8a4b7096c37686f106c2072c918525984b6495e91886f706c1495634e8350a49b1c7c27751e3848e489a062c0c523c6491e38f91d4a43f0eb4363920f90c61f32901c2090612073c33c516f902e128a062d1e303ca2c4c062916f131a02e490f51eda2f2035c08184252206437a8b7c0c508be2c4a062d1e3018a200638a91d4818b478c0f28b132406263405c91e922ea1bb4581916f15620a945898365018a483c40040c5a3c6079458991ed1202041492381071ede01cc06281cb01aa034406b8021034e2ac4584811b0b9213447b58447098e2c3a901cb1323c6480c157838b1605480e9039202a48707948ba520b80d603e2901cb1323c60d941c5838716062bdc8ff87d30f961d443dd89ff23c6079427786f1162e1a741b2806b083603e455891f9818a06e490151f3a4862ac205fc0bf0276069a8f1d1f9249247e44c6871523c6482c58985b723e5482e90591e3a3c62c4c8fc91ed0b6e4932929c7650e99478e4c691f90e2a0d9492991e31605494e8fc922f8e2a48ba928c2b9069d493e8b8915b0e91493638989010c02180c2b486f72382492e31a86d2a4931c548f4524780ea02d4082524381aa07cc9215245875647740b25243861a281410482930532097437d9241a1d60c2291fc0cf0891478e52382af24021f4c3a887cf0eca07645238f6f09d212cc4ff806b01f603e40c791e2a47b1ac426a5237816a02ac0105229848a1802913c5bb0c0147e658b8a47244e47e4589871f06ca16ec8838603228a2c242e18ab1019e48a4581870903b2488c4c682a324660eb404c9236a4531c7c91751f9962e489c5238365246a2c0c1c89239131a0abc90087d30ffe3dbc26b8b0f0d62060491484d31612104c2e391f8a477033422483fb0bed48e638381e90176041c06280d501ae2ac458485c9054a48ac9008599246f1f4c3ff8447082610f291ac723245d48ce15180cb075a47f407b42cb8d5605e41658362a4571724152922aa463096c14b522ba402216c2fa5227a44e26349158b130e3e16ec8f9522f83d613ba916c45b161148ae913920aa45310840c084d2a44f4884912cb1324471c7c8f4522183d202ec90f48858d8e1dd63ba8884a43f041c06b8459161148760b7869f06a1486e1628302a4330a741548ab1131a03548d2521780aa086a90ac547043547ce22d91f2a427151422752118b321102907c7d523fe07744ff520d82da135c265c69b0995482e22f898ca413108436e520783b627fa902c1810d62134a901c351049a0a5a900c1d923ff1c3c1d651fd8ea21f4a8fdc03503ed47e60668446a3ef14942ba51f590aa17da8f9d107161147c606691ef8b8e0f5c224485b8faa216a8f6d17f04ea47ae13b8440a3d307a427751e7806a44f28f2c76f0ec5478e0dd815ea3bb1da43e951db87ae10428eac1e509dd1d4e3a980f8a36b1fe43a4519f8bba0a5a8c0c0f90ea617da8b5c03500f9459640391daa2bb1a6c2645147807a44f629481f6a26b014402981d2884f05dc8a6813b0272120416984d1099e1bd421390eb060d4446006877aa21f06fc41c510581ee17d43a9c75310b50ef61cd83bca1f3033407c50e78b764512449c1250c3e0b4a448c39f23b9223e1cf915c911b0e848cf48898972443a43fc02b222121f628e913490f7147489e4879873a4752438c08921f121a61d091b490af0ab48b24831872645aa417c3bf23011e8e2c287a29043071c88247d78e3e451a1d7c393075d0a261cc828884ab07bc12a425983de096212bc1ef04ad107e1e1841e8837077c87342fd872e0bf2102c1ed040908060f68200840707b410141ff83da07fa103c1ed040d0a2e1cc828a85870f0c20d428d87320a320f8c1f105850eae1c983aa87530e4c1d443a787260e9a1e8c3bf07a111a61e2846887b30f041ec4465878a1192233c3c508cd132e27084ca888f139422347798fae1de23eac7d70fa91ede3eb87b68ed71f5c3b547538fae1d4a0dfc831037d1dce41887728fff20c43ff47c9906220823a8c8310ea11da641887688f8f1f243e347a18f921e823a3c7c90e8d1e9e3e487a6801b20bc006482b905e20aa3a2c82f0e89203e417880e90ab215c42a47fd90ae1ff23f5c8570fd51e5642b87948f5b21c43d6481790e2205a3f4c8710fd1218e43f887c903f21fc40f47bd90fe1ef23d5c87f0f5520d644488348e63222439848139112204a3fcc8890ff11eee44487ba8f5f22243d7484f909e218a414c84f1051209e43488268fe321a43f8479d90d21e723a0c8690e81200e43d88028f3721ec3cd477d90f21df2392c8790e49201e43c88068dd7223c375488b91261baa443c88b0dd520e644886ea906f22343754835910e1baa27ec83709f920ce41a84fc8efb20cc27e477b907213f20dfc77b037d1de63be81be8eef1de40df47318eee06fa006c73100191cb6396800c8e531ca400647258e4a00321a7c395069d0d461ca83508993)) (q (ReplayFast.packedGroup 6 0x47f68fe83aea51b05ac34e834ea5171c542e083890db14a2632d830aa50f1c6c276528587160eea936c1e724a30cf49285261828e191c25052598ac22222928c71d22a122161b88884a3db0c7c0a2864905f930360a984b08247191c337411f8246047c0e94b77806e01f25adc1dd06ea1c2419183aa964f0e7c19b87d6962f05d41b04b099612116c22f8b5a9613271c22c89b4922f01ac944429b84120a6a48ac5dd01c211522bcc149162d15de2bb84ff0af11e4e0a4864b037e1ed417d477781ba084c14c40e788da12b2072c16b072a075c073819501ca03ac3b6c7770eca0572073c7710eda1d9439880e702b90a2e145817b05991d8e295863e8e9b011c10246418bba47b22abc06b02c90a2e0d7828b059d14e609681d5032d109e3b487b4817f1d8c8ba80bf168d0a2e30e84d084a300cc03c40bf817e05be0618387235102fe21389ab164e0314509816f068e0d0c186806b03b6117c34e83950e0e245448b8183018602fc56880cb054e172407c874d0e921d443d6915b10b245c42fb85f504a2093c2ab82431a322ddc65d86bb05e20bb409782bf0a72029205fc1db072a246410480bf02d2072c0bb829905262d1437885dd049a13842768b3706a212f406687c324c22cfa05fc39f017e471c0e9829304ba43aa0b7c42702de0a2a213c0c302e10a2e0628b27163a0aec50289ab08be0b347ca416f873e284c4d5806b03b6117c593869d0e0e2464062928d02de0c9c549842715a2032c2e480f90e921d448ad87bb10b20a2c2fb81f90aa6092c01a8079226a014c0b492510605109e061928682df26ac9468a1300d605bc03f8d0882e305c4945416fa51a030c0ed8b270d3a1c1c48c8c0d1e46496456880cb0b9205bc5a28177034e109c44892851e5d05be1ca816f0f260a2c0fc86410572452c3e187bd037e221c09f926c8c830c0c182813f0c82443a3c9c3950f2e1e4c3ca81bf0f7a1bac09f834f0c822c22946c0c312320ab41538a9315a24a1e1048a8304ba4a1c18483030df6195c14c82d303964a2e09c81a6a50f072405f90eaa50b12dc59f526d8c820c22930c147037d49661348a828f6f05243db525382320b32926c153095d1ede27183950c960aec17d87b7111548b606680cb15a9489668e83ef1ec148863fc8813250a112290cd1c7053147e61e683cb099d47c62e191f8a3db038414c4b178c960bea3b1c76322ea29623b1c76322ea26aa3b1cb1722ea1d8c06251e58b8e1d243a887f910b24a1a8dac033234b01e43b7c01902791d8e0eb84ef09d61bb425984bd14262cfc096806b028e117c0af87610ec61fe43b791a509ae2d1487291f1166d439621090e4a34b39ac0cb848102d205b42688b44a33f47940ca516fa2de1fea8b6c88f0a2543c68da80f8a1cb1bb437884d30396114a558c33722a21bbc3788ab0910b05ac34e888503312c5e8ba8b469627494c0794b0f84ba0a5a584c2b9060d2a0e104829505261bec5414b038892111c29d926d08392ac610482991507073c1844a4788da44524ffc54f00ba0f922e2c381252114e639e87450efa212c2e290f10a7220d24c6c0e1233d24063a387e081ef00343c640c5818a263407b92248cf310047df40f7818a263491080f6818b45b458980c501ee49340e2929516060aa41518a831562174c33c82970e3e18143018209047e09041398a0523290316062924713fd0316589916d018a2632081c0b9020503165238b0901ae27fc0f084ef0de2115437980c5120202e408181ad00ae47b48d74a4788b203da4ffca47252a2c0c4ff81e909de1c5458b83770e3e2c4c37880c51e8a03dc26b8b0f08b22c24210917895ef072c08449ffa52a43944c68b03148e0314480916d16261c4c2db86d90db61bdc35385fd15ee14941b491550aca01fc541834713fe01b41968d30a1cb2c5c4c68a47252a2c0c1bb916d16261c7c27781c5234a03dc26b8b0f21ca48b28d2c0c51e8945b622f80f781ee45b406280b721a646928b6c0f7017645b28f1c18106bd45b607b9259020a031490c916d1606291c2e091f316260aac8f18a832516090c7f9525981ee02ec94b5219a4322c5a91cc26125194866523929516060ddc07b80bb020a47cc91c8b12a3e716ec90391e70c01478e581890105560a948f98a82a20b0eb40cc84158ee61f4a07bd2951606263407b910501860abc58982a31562105458b921915060314480925915ee0dac6e880eb23c63532903c2470c0144160618b03100207940628f3f162e0dac8d48af681ef4a54581898d01ee0abc1518b131562439e38f90e6882b1c4c2dc914481ef291c94a8b03131a481c0628f3f06ee0da458b8af7252e02649308ab104b63b5c8d581cb030205f414b8b0f0b86174c2eb85dd162610b4584870f1ec6033420a918501ee441441d8751108621642d385170bed49864c68a47252a2c0c0628f3f06ee2c5c1b48af7252e0264353871524c22c4c2dc86d8a52f031479f8a471b62064c7b75295818a45ca949c529048a459a948d25b04b60eec0e081c524ad48c637b9230a51f07141dd528d858a0082945c2a5156203142cc85ed04fa096c121824715ee0da47e6525582d60dc492a5289828a0592943c44907ee17da8b6c1e722d94a1637384a2a303157c0369180a50705c409c81a8a5031bbc37a86d8a4ff169c93ec7471099) (ReplayFast.packedGroup 6 0xe7c1d08be98a9e017410f4be7894a2f9602b83e497c702242c2841c97c3021c0524bdf8fbe0f425e4c6610c551ed63da876902c12e8642385a696df2d1c18f8b1a947f45ec09a4341826a472c3154255873a0e7c1a0825517c228fc5ef8ba1004a00b40158b6f17d22f24121925317ca2f8c16d848f17f52f7e5f08a3f04aa000c1a0839d073e09e4135827517f22f7c5f3858325762f249298be305ae0d2c5f28259048a20ec5fb884325a528fe12a83410dfe074437981c7147e09141238be516de00a4012802717d22e845e4827909162fb4084860317f22fc42f780f102b624f251fc6ff0de60e845fb8bf5147e4ad45fc85ff0bda4b2295ac255068209e45d08277004a2f9c5b783a504862f9251fcbf5073a1bfc379839f07420e6c5558af313060a9c58085ff147e4ad49298be297eb2fdc1ce86ff0de60e7c1cd92cd24a62f8c5fa8af3256a2fe42ff85ed16014ad6136827725692fd61a081d1038e2fd413c810104ee090c5f383a517c92fd61cf839d259a494c5f18bf70dfe1bcc5fc85ff0bda2bd45fa92d504d609d495a4bf5873e2fd457652cd97ee09541a086ff0de60e7c1cd8bc9147e009c5fc85ff16de17b4576824316022fd696c8be484ab0e7437f86f3073609545e48a3f17f22fd45f392bb17c24b5c96e8bf70bfe4b342f68b0115ea02dc1b48a44a5bb2f8412a8bc917ea2f9c95d8341048a091c5f292dd16dd4b365f0825517922fd45f392bb147e2fe437f86f307420e6c5fb85ff25994b761cd83a5259f05544fd4bf584aa4b3c13a92d7071e2fd296bcba117c228fc5fc83410dfe1bcc1d0839b25ae03ac5b7824717ee17fc2f692db96020a8c55752d7947e4b545f28be117f20d0437f86f3073e0e6c96b824717ee17fc2f68aed16024b6618c89fca5af28fc96a8be5179207440e38b6f0202055449752d597422f845fc83410dfe074437981c7048609145b7810117ee17fc07585ed13152fd65d08be1147e2fe45e483410dfe074437981c717ea2f94121824516de04045fb85ff01d617b44a8812d12794b3e1ce839b072209d496752d38a2e44da5fac39d073e0b641738bf4a59f09540e381cd034d28fe13b8a3f04f22e845e4839d038e07341cd8be7034a063496292bb873a0e7c95d4a3f97920e741cf827717ce28fc95dc2e905ba2fd65fd8be30c320b3a51fc27917422f2413b8be7031a071c0e681a50736290413c8bc9038e07341d08be7147e069451785b917c20a945224a3f831a09e45d04255873a0e7c1d0839b24a62f8c12a8bfb17ea4b3c5fc92bb04ee2f7c5f38be105be0d2c5798aa9147e0ddc1528af90b722bd2967cbf504aa2fec1cf839d24a62f8c37c86f3073616649678be70daa0b7c35e8b0514924b461b48af8a59f09542cc8bf5073a1be4379839b0da60e425fac25517f60e7c1ce925317c60d040e881c707420e6c95d8bdf17ea2fe413b827917ce2f8416f834b15e62aa41d282a317ca2604121810097eb0e7c1ce925317c6095495d8bdf03062fec2c192cf04ea2e845fa808510f649f405252cf8b322fec37c839d0de62f9c36a82df0d7a0d2c57c52bb97f60d0437c86ff0de60e841cd826d04d22f845fc86d517ce0b7c35e8b0515660e941528be5162a09142ff4a4b810a029212ad2cf17f2292c2478be90a3e20bc3ec87db1076211c12a827504d22e845ef80850b064aea967c279174209b45ef808504ee2f9c52580a503262fd2525c39f073a494c5f181c7039a0e6c39e883b25a22f9c9678bf904da09e45ef8be117420d2c1298bf50356064c51f8a4d054a0dd42dd85c114cd09565f3839f073a494c5f1839b14962e841358be117be0d2c2c1825525a62fd43608b29054a1692969c5990df21bcc36c4a4b97ce0e7c1ce925317c62fd404c85990df20e7437981c7039a0e7c0c986c103561b645258a5105762922968c27717f24b3e3a387e1091e20bc5f452cd8bda2c04964caaf0546262a962ca41147e0dac52452c389ee158a960c31b15e54afe2a283e4a57b18440898468a5770e741cd85a7014a1acc0c1839086834b041cf83a107364aec1a052b597ce0d2c5ef4341a56a2f8c8bf8be9257e4b041cf839b17f60d045e492c9005e4b0c575860d05821e94085875d10ba04d4315833125794b0e95a82e117c50d065fd839d073e0e6c929803d258a2f8c0fb82db0a522f949618340a57f4afc5fd852125994afe960839f07420e6c95dd2bf15d629ec95d8aa6a59b45fc5f452c1873e0e6c19f92c0a597183431552c9873a0e7c086810f059a2f8a960d2c107362f94963d2c7062e0c744fd52c793b60c6453f52c597f60e7c1cd803d03ee14a45fb92c3018a0d043318be4a5871bcc1cf86fd07360cfc34752c1873e0e6c95a8be3257e2fec16d92bca57f4ad45f1839f0736477c5e482d9257b0cfc5f252bb853a2f8295cc035256f14cc0fb52b5873a0e7c16782cd0a06004c0fb52b3873e0e8402a8216a4c312e493052b186ea20c2957c3950d3a20d2956c7af0f95186e30e861a961f00848e38b0ea55718d431e919ca5530a5c14c825f041a144a953c6ef095d19ae32384b50cd54a960e28452a5471c94950c755026949de0679276a53f1bbc37d85fea53b02e40f081aaa537060435884d0a5331c4431c8690a52f1c6c34840d381a2034c01052958e364782948c71509dd))) (q (q (ReplayFast.packedGroup 6 0x1c3c1d44c25a3ea1f42610c2810405306e2979166982f04648c94c15879a458a608c52f23f5303e02b83e098171c548f04c098c8e051c3868331075e1f3c3b2881710de0594602c4a307f619ca601c6b103020d82600c7090d36487a5ffc5810b47147c2d146978e261a5a5fec71b23d12fee027820297eb1a2c2ba4bf189f611aa5f6c75b0e852f7e40787a497870ba40c69116977f4b0c2d04bb5810e0282161c2e905860634432875d222d2ec62c1919a975f0bfc10e4bab8a7a1d32394c7810e512e9e17f82d09747021c2c09110902320445cdc75f02692e5e32e8c0c972309840be835a948706441718a429717080c15a879d0f052e1e1d58b8596e619ba5c1c7310f952dfe0ec910496fb21bc3df4b7b822618442354b79801207c25bac5830b4d2dce3ea887696d7213c42447c583e2042c3e24b2f8e1a0eba4d9c1370eb61f741e8484597be219241fc4c708d513e627c82c08dff1c943aa46f9805e04da159c223056517f62fe884b0b4d168e1e891270b4517f63ef911a888b011c0aa80708587182c88f42b385020e94158425585020aca10fc6630c5508662c1887a842f021c263841c83a34bb412a821f042e07445df92e5004a2e420e8c25525ca087c10b825517da07440128bb483a3085c5b582c30b324bb437f81d10de6071c08085ff16ea17b45bd86f8842f087c976825517da211410b80290431085e42282c3042e4bb40e881c7021211146124217908a0b0c2cc92ed04aa2fb437f81d10de6071c4d98b830bfa085c084883f182926ce42289b2907f20fc59749b387f60fcc5c3421783a2071c0848c1b107e085c1358c04908b4b9412a42c3843e095497282c3108a26cc5b98029004a2eaa5b9cb7f005a2daa4d9c25525ca4bb45f686ff0de610bc8ac860513662e445bc8b6a93674bb412a8bed004a2df2422cbc3004a2e5a161d2ed04aa2fb41618435192232bc1f98c6e8587095497282c3005209e45cb42c384aa4b949768bed1089087e976825525de1be416189b316e6087c6238c56843f095497292ed0dfe074437981c7086a17f46488109195e2e5c2f880f1043d2dce6088435185126ce976825517da26cc9728ba7184926ce16186f925de09540e881c725ca042441f4845a5d2315a41fc6ff0de64bb42cc85ff04aa4b9422285ed107e087c2c18581189610c463a80f1170911169768c57088a10c463f483f84aa08dc97286ff0de64bb42cc85ff04422fb428b85ed043e168c422872b188e2e2c63080f11705111637f825517da074420984570de64bb42cc85ff18d62e4464685ef088a03c44d942c38df24bbc97682550dfe074437981c705864b9408085ff107e2e446128caf177e03ac10f85ef191920fe37f86f325da09542ff81d1038e4b940808b73107e160c2c08b9b17462ff49668c16974717b45bd4b9b97464b345d84b7b84aa4b9410f80eb01de2e1a10fc237073e0e6c4d48997043e4b9c4c5830f18592dce12a8bed18de0fec5cb483f84aa4b945b98b9b107e1d145d792d316f52ebe28b825525ca2fb45c18c1525e62ebc07592d718012e6e28b8255046e4b941108bed188e2e2c89b8c149717145c29d83fb16ea2e2c2f6856296e7095411b92e504422fb442588450e8a1cac6238bb516e62e9c28b85ed173614ec5c58562973709545f68b83180203ac96680a1010e317a5c5c3fb07ee2e6c2448b8a96e72114395884b0e8a210c41d825525ca2fb4042825701422dcc5d3cc1516f70fec5ba4b738a2e08dc9728221073e0e6c2f682a301d62c6c96a8b7b0ac60c5458042c3a5de0b0c976825517da1bfc0e886f3038e4b941368bfd02022ffc6048b7318022e8c075842f08aa30143028bf118050b0e97792ed04aa2fb49728ba718ae31ac5c88bbf085e2fec0428c8d18fe4b5c22285850e7a1f8c1614ba784aa4b940e881c702024bb45f686ff0de62e9c2178605176a2de41fd840d18c12ed65b583fb175d2e9e623825496fb2e9c5da80f117e92de60e886ff08aa2e0c5ba8b87170a17c4077844513652cbe07891a08df309541d0839f23a1085e12a821725664bb45f686ff0de602ec13c82750bfe1be45c18b7f16f22df4218834b170e2e1422288708df31be460591a101e230ba37cc6f9073a1bcc36c92f5181e03c46488c41191217b45974c0f8de61be436c839d183630a46078c210bd62cbe1a586c1165d4bd61ce91a1183630a460785eb25e946861d0839b0466468297ac34b133d4bbe12a92e525da09545f692ef04314bce12a8bed259a09b462f8c6f0b0244da978c2a7055e27b2977d2ed04aa2fb420383ef18d54bb612a839f074208ec42852eb8d0215ba625cbff259a312a973c39d073e262c4cf82bb132d311e5f68c4725ca4b9a974cc4725cf0fec5bf52e584724aca971c14702464b868848160a5bf213c31552c7a58e29ea5cdcb9b0cc62dea96ec66301894b66286863e97f31cf404e421997220fb45c14217873a0e7c1d08217043200645fc421f873a0e7c1d082cf059a142400c821ea5af021405052d597da0e7c1d085370a76087c02a8b82a59b0e741d092c98b2a025413352bb8b061df295ac585058545ee11b916697f703ac0768c1a97f3142416a4bc98a320b845e44bf792620c6c49a4bc98c1a2f225fac6ff0de618140e88455177e2ebc5d88ba717e311142f889b297db) (ReplayFast.packedGroup 6 0x14d429990708b6b15a42da53c9828e057a31ec63d25f14ee603593b88e5b1cb4052466fa5c219ba9e3c30d066e19bc32489308b6b16d430053c58c4a0bc29e1c15306154f060a380e4a33f05ac8cf536f932e267c0a2936e8dc71b0c371866e90e7156c439534f8be64d3c33a53bf80ae11429dec76910ea029a9dac16b27694eee0e084d0a2df45bc2244b2186620c6459053b9828e4ecc89fd13f02c94e260f49388a76712ec0a393b2a76f051417d53b5828a04b48cf53b387ae4ec632384a2a33f07548cf8160a33306ec22450d1a33243429d7c649063e19ca8e8c1dd025a0dcc8e88162a75b04840e953ab8d821af480053a98d6a20d21ecc53f07b142be08890aea2130594884866ea74f021427b8256a74b0a0476053a382a60c229d0c4c10d292c1e4c5845b160d42266c8906d07de422283cd0791af94e7e3129046a0f341741f7907897f714fc5fd539d9faa34e41f78fdea7370fe483b435582420d529ccc1d906ee20c240fc81f0f9942068408d891ae20fac6b25081a102413c1fc9064a1030fbc2029080a72f04b40ae53958d1615da9c9c4bb02cd06c625e91e082cf19d443a876902c7059c0d88162a72318940968e56a71f47248af8292a71b0f8c06e8292a67b4ddc02e933ca71705e486f53898de213ba9c3c70d24894e169c29387125e0c544985387863e0cac4bf538593320314189893ea7074e0c0628aed063e27f29c1d38306560c54501538396420c4c50f50dda1ba3fcc2f68ff0a7030ccc508537fa6fe35041138ceca6ff08cc1128ea2a48b0774922537d91260c2a9bdc9e1154212e454c537983020d8a9bbc05d0435442e324910b122d023e06c808ea55b1c340ee92aca6eb07749b9c3ab16e619ca868cd8721a2357a05fc0bf16c9129e02d84a707c90d561aa82d2a6e31d943d9886f05f60584170866ea6d717b482e4e6fa6d639ba9b7c2bb05f54db684e85ed213d4dae2f885ef1cf939be73785ed1cd94da638286250cdd4d9e3ff8874a6cb1cec3c65351a1de080a3f3c3d723b6128c40987e6a55b47b495683aa90e71c2c9a847eb8fd621ca9b1c4b309e1023e0478292a6c305849afc1b703291fd63fa8401215104060e78100a6bb0fec203904ea6b7079c8a8518d846646329acc20906114d5e3a08782814f192433940a3814e000c051535580ae46b29a9c40120513b3676682251b2520de41b8672a6a319242f98673269f21bc429534d81aa0a4a9a5c8550be54d1e9a3934b064a0c8c50f534b818a4d2619889fca68f2d1c580832b14214d165488aa1066227829a1c625064a3f4237fc6ff026d4d0602b83e2a67f183408781f0a67b177498a533b826e00240525339821e4bd296ac2ff25aa2eba99bd05f080e35fa99ad00b080e353291dc45f24754a1e2619286a5c712e497152a9a33a4aa23c9c4e30f25479622c91e4911f1444447421f8a32087a999c0852395468628e91a0888b08a42224c09896a3022161c51d0585245e0ed8916a4571c3c915523383be48ca34bc39d0d2d2f0e0158bc2a65700b41e851ef88b247ba987c24126554a360a7930e981b19746064bab845a2eaa945c3712519498e353928aa31307649315175877e46223ebc1e722e91e8e0f787a287370e6c3eb533189864a52997c1c10396041a996c0850b06095a926c65d24994cae292868123854ca62a085430e014a160f1928485f7192417d50e988da43a2993c1e509d54c9601b8078a6471bec37b862123814c8628585050add4c7e02d83e0a63b4c7420083f520954c766b583e91abd4c6e0e481c3034d4c5e2c7842ca62b15241f1531180b2074a987c20f061136d6987931101da03c46da5311998e03bc68b530f9eda35dc0758de2a61b4c54986931107f64c3a986d315261a35741f98d62a62b4c5498b5319848601fa98ad311262a4c3a98bd30d1ab54c56988840d20914c3e987905aa623100498853138a7a080a988c40707de41da987c40d07ea4132986d30d1af60fb46b4530d87fe0fa46b751e7848e479a985c61b05a54c2606b81d2a60f07740b04c0d981a054c23f84ae9197232c289530583b2077c0ee8928a607209c405523b8b8e03343e987d10ea21ffc42a923b01f14c062ea8512a5ff108497ed0e509de07040e284d30dee114a97dc0cd08ba171c22452f98de21bdc36952f783d2041a081c1e102054bd630682c0907f044441f52f3855a03e2977c68525db186431f52e98246204c4354bf1898e2fc410b52e7848601f2966c2e925994b7617392dca5cb08e495c52d580320b42966c1910d7e312a961c23722fd4aee0f782810f454ace17f82cea4e707bc28b92baa43f0c8c8fac16123a347741d551cb832602928d0c6bb0c4d449e1df8219224e46228cdc2811715458e110917ea2b3182c31551378b0644da88fc11902791dee59282a715791cce29e8047045a080a005c4c70786085c3f98733101a1dec005846aa223015c8d7510582320b4a657c24323f532465258901105d20de4378836991b1b042c1851f0b4d312e3058c4b222d32263138ba18b062e844304c7f8666222263ac581098e105a397c72f0fb92e6e5cd87e098df02542ca842c98d718641694c61909e189a62fd20f0d85315e18583429897472c3164c47819e49ca620c309059d30be3a08738984b30941d74c2d81421cb63a0872c9853)) (q (ReplayFast.packedGroup 6 0x2fdc198831f1321522e4d5893f06322662a44c2a715692c4e48b80cb08b62c4aa43d48706ea0ddc4a3548792aa0dcc4c753df8546077ca2089cf06ee27da8b7c919054623ca56dd22d15b60a8c8b7845b166d2b6e9168ab915aa4f7c56d40a78e1a51045b980a6a7ff22bc45688ab11724ffc44c5481838213ba1d8c8c7054622fa05fc3a3061a0d941c0838d076202fa970d2e129015216386870b1351520e1518ab6a8db0a944b753b5a8da25b205fd45f018a02fc1538a3b15724ed456252dba5b60abc1538aaaa80f0abc153870b14662b4ca038aaaa77b2d249de8b1aa9032544a2e89a8a8db262c1528982a88f51b4a40893d1272250449789330e16511aa40d44d0e16029c43a886b0ee61da4a40936112aa25344a4944789c6511a9b0c1d5025a4d82a40c97f130e263c4c0864909c64abaa34d469159d51fe4be82a5139151f61f79082a8f7231c8e084b528f32ac450649f18ba21bec45f91c1096a2ac44f8547389e2174437d9473096e51dc151891928ea2cfaa3bc5d10df623cc56d947595624702a39d475054651cc59b547595aa51ce035845b1aed51c625a946f956224e29dec9170e0a4ef2a36c9a128bd51ae8d984bb25e151a6157870b22162ad2a2ec1d928b9519e4b98979128a25b4387941d825a47d40db941ca5c30a94385894b13064b84339546592e625e44a2896d12ea1c3ca12519f8bf250824d0c999018a254c4d08145025a0db48cf5463967a5186a308974967b518c15382a31679518e56582af15b151864d282a51375516e50982a313e946cea2d91b3168e0a8c57151b3a17e46caa2dd45b138d517e50f89f5054e24fa978d45f25e224d4152892c932726a44c5940312a1029e33980a70c8e264aa2fca11127a0a8c4f9545d86e64dcaa2dd0bf1355516608d84909bbb37741fd8deea8af4544a2ac1c30611514e69e80f11fd95136a2689c6a8a30a044a2524b8dee1bc4925544f83ea4f9aa26c9511392265c3d4898aa897064c4aa54499fea38ec1748fc4a2573f848958ffaa75b013c5c5411d823a4eb2a23c6470c4a4abc435866aa88b098404b538b82fa4e2aa21c6f70de21b62083c1e901ae041a11ec307047a0c2a85dc5ef2175510638683aaa69f156c385934ea87f15241f3543ba05617b48145439a87217c42f68d7ca87335ec2f78d90a86f50eca0c9438a837035c2285375a8362c04592836d14ad4dce386937296df280c18d8a1096432c845b7536d8e1a4dd2785c471095935aea1b8f0b081a0fcc6b54f0b9b0e0fd483f4ec7a6da17c42f790b498af3b1c1408f0a847f08fc62b543da87a100c2078d46a87b403c2028d54a87729145808377162950e65a4837914ad4c7681b900d080e35422c8c59104cd41ce98e8d7720ae0fbc83954379aee42741fd9072a86b35dc82b8407213950ce29293e6a863149c9f3542f8a920f7a080c1c3020150b616e8f989f233f4471982e11f2150ae4fd89d306f2285283ed07d21620fec6c25429a51a223a8b6ca05284e4a348b64579904215e2a13d4272186031419888c0a84f23e448c832b118d29461b3837306ea294275bc53d1d6d50960a391f4a7f74fec1a1542395f648fc5554415817604120cdc373280610540cd54218a464f9aa0fcb1506ee29129a1c375268550760ec8373280610540ca541ba83629141b48af4a8370dcc1b38a4ea833505c1529418a2df2cfc59b916f163950661b983751479505e1b9837514cd50561b18390a0d3156c6c6908507de41a20e9c61922f90236046808b03a5504e02c83e2a333191c1eb9199094511e623c84d095ef070457b5411a4c2118c94d540f8926126c30b863ea81b0cac53f53f583864fd2602c33118094f1609693c4a8170eac3e7886f0b6e4fdc30086230976154c33847a9825a0754382862527f11dd634d84d702da1dd2176c7a905d950260e183068f6350243d84aa7863e2a9a337c4bb0cdd50263d582ea88e711cc94d52e183aa4b82a03c12d0c4a059a9b8c1450c924dc2a02c8a7063e2262258c6fb251a44940a993150c9612c2a01c1d906e60eaaa00c6f123a94ffe38686dea48b154c3004c05828e191c25d81dd0e1a0ddc41892450f9e205c4378c04a7fb070c27753fb846e0c2a3bac1970eea469a9fcc1450c9219ba10dc307060a053c10d53f78dee1bc49f652e1825a4b82069c0b9020a041c9978171034e00cc06953f5839e041a9f9c6f708da2e5c26685490842454a5c2c33116b618945c253f186da0392237c46f09594fbe0e083baa7db16dc3694427825a0aec0b0842705f54fae2ad8672a7d300e409e53e78a8215ba9f2c86f27c7156c33853018bb24c029f0c4b92773076c9dc4ab1897a2ac29efc45b22dd4f6e0a993db172d4f760f59250a5574aac97c46df8dbe4eca8fac1dd23e9052643781490c46048a9edc61f06154f6619180c4a3eb04b41b991f4956311bc0a8c4ad095205441f14821879a0f24254464b879a187c28944a1866e2ac410488208293192c0a486f70df6205c3d984a08dbf191c409886b0ce519d622d80cd22dd15e687684ae894312842bc846305721882338c6750dbe19c29ebd09d20ae0fb4839516f829245ba362c69b02da1b143ba8196a7ab051c92253d3882649da9e8c86f10c61b8e31286e2a2df0f5c325916ea79f0ddc9c353cd9fe23f7c1f68fd4a797) (ReplayFast.packedGroup 6 0x4b41bc877525c651842bc93f3134d15e62138379278e04b43ba82a527e625da213c5411295058691a857906ca4e248d992f11322109c96d866f071212ec0ed8145063e1d3ca49812d02c21d843d793b705761dea337c42725b64e2497891b3132215e41b284bb03b61cc43a7948e884f4e249788991236615e41b293b50cde0e2425d93c7028a0c7c3a7894b084e266a337c991290a4ed49af84bb0c920c7c5c287a9129515e62bc86f70de240022bcd38922e646cc9788991068615e496d866f122e12ec398c7050c920c7c5c287a9292519be0ed81450c920c7c8b986f70de20abc3859493025a1cc4a4786d70c4619ba398c31f09761ea22bcd38922e626440a291b3063e0e5c37b93b5290a4f1c2bc8993135225444bc87cf0f960dcc3d992ad186a4edc9b782830e620ae40b4835e8af34e248b991b313224ed425d9173278e0c7ca4286f70de24dc43e78579129604b43d493f926be188c36b474f8c920c7c9b98553028a0c7c9c392ad00c207e43a74991932251b2925c36d06de296a8b7c9f705462852606cafb27c22bf23a7c34304951b6625c92610246118c311932283370de43ba4195825a066a05fc63d24964702040c0bf0102489a05fc0c3246a1bc49c480bf01321bdc978874f032a4e2437880bf0e9e026437b8a3724c6170427486d925f212cc1b2862322dd1d3e9c492f10de202fc3a7809927fe117c33a92db122e189438294370656076c6069493025a1ea49718775277a264285ec5f10bde42f23b8c6250e0a077c19292b116e6048a3a7c0c30e9e48bc9c486f1017e1d3c04c86f725e24f940cad2630b821b641b284bb25b60cac0ed8c0d292604b43b8819516491dc696d812d03b60a9c55e819582d606543b8876523ab01ac0b14c0d86561c348ea45bd83b61bdc37886d90dae188c31a92e30b7a303459e53e5a7124bc437880bf0e9e026437b8a3724c6170436c92f906ca188c25d916fa5e24f1ca4293b528ce45bc4d4894b133604b40b5819527ca1dc29e7d48511da1bdc37886d90dae188c31a92e30b7a5184606c54918194f1e0ee81d512951d3e3a78b7d84ea45ca3b3c86b26d11d3e9c480bf16fa026497884bb25b60cac0ed874f0ece50dc48b87050c4a4754a49812d25c61dd49decb3d27e62d0a3b3d2db06561d9a48bd48f05462b923b3c06b0ab6501a3a7c991028a076c9de806b122e156c3b3874f01e6032c5678a39279e2b925bed389017e02649ff83bd22e60cdc1c084f10966507449e8929125e24c44a089330e16189415d928b16fa4f1aa0ed1730702170c8b98365077a0c34a26855b09e212f4a2353ffa71202fc04c92f1146e12ec9af93b50c4a4bc4a42946722de252c0ea812d06f21dd497189a728c212f452387a928d945be982916ea7fb3fc43308ff493433fb48508663213902fe8d9945f013226841de9173066e4d8c05f49a1877a45cc186833707024d8c4d053b9942a0cac582535fa8fe26b2970c36f164916f62c385bd0a25475615782a3283a28e24c8c991055e520a8b7c2a5132625443e9812d23ea0dcc3b9935ea003170436c4b4ba2de22e2589ca59054628ea447cae705462d2a040c6f1048a020413a83b68af3500c2a0c2a51289029e9da94630972191c0a392e128c90206a2786fb048a0204946856927121504053948b0af2509c4474ad786620a8c19289e68af32b5c58984bb0af20a8c4f84b138ba22c4c80088c7121e4ee448650018df6223a589c5d10df651a44474ad78df645bc44740a7848a1bec040928d0a82154c9c48ad70ad2522c51b85d10df6029c9ff888f911e470256dc6fb0de24ff4183488f816203044474ad7a71228dc2a0856f27125084a1991b3048a154c97884bb22462b5c25e8973073246cc97884bb290a4ed42e1946309c6191c97c8673135a21ac3128835200e1adc8004ad7a76a12f48d992f109765214a31864725f22e14a3f4abb9a8a0fbc7ee4a37946e2aec4d5832b12692aee1918325127d28de0628983066224ba4ccd05f20f60fbc6bf4991a9122c6a040c6f1010219d625984e88af3174437d8579097651ea2bcc4b30ba21beca2d9473096e447401893410af22cfa053c5d10df6029c25d889928e24702053c5d10df624fc45c84b723822ac44de4081a89e17442fc86f70de2029c27484ef0da607040588489086e4c5c23f8080814f513c2b48a05048a15042a98099014e264433a8247047609d413580c3133203c467e8d3119da0a04a1588e7162526667e28d3900d650aa33ac541048a2814a278569014e264412382750186514c38682a303be17442a985c3163e12f433a8abb01e222246988377146d26462e885c30df645bca3a8ada814f28149c486f11332029c4c88935135a260c3d491d51295029e9c48999048a154c13a80c3140a521c98280a7097a3f224ccca05135624fc06289991396051438491f50186254a55dc06b1a7119d655d8ad70cea2b72a49ca5729230a9c519548f96920a9c5695469854622fc47488eb06624f8258fc5410aa60a8c0ef89f1139e27a44fb83771633192418d93729627076c2e886fb00d62c4c3828889221651d458c4b1380d6076c58f8ad316262ce29dec4bb291e51a415393bca91f12ec15782a30e1a442c55b43d9809e0f62a46c03100f1522e2a085690b9a1744258546d932251b44cb4bf7a916)))) (q (q (q (ReplayFast.packedGroup 6 0x59c06684e50e0a0bbc2e186fb049a164492a80170f821eec3de93150f2a1f2c44386470c92111c4f68a0d14020a340fc93da888f2b5c9ef423f814e16ec3f3813f0292516c8b787050762029c2e881670b9e17342e185130c02154c22382c708920a8c4fd845b0c4a08fc50683d70e6219aa11fc6fb2916054c11f4449a2de173c4f689e713e22b5c9ef862516e619c2223d45b22de1c142e881670b9e170c37d8a05163e111c4fd845b0c4a51e41eb84b50e62048a223d16f0b9e27b44f389e913e24f7c3248b7326d10bbe4e982a3139d059e4f782a31415058e50482a313d5052609f80a70ba24e242e18929125a24fc4a08937073213940a48b2722e624bc49883810e9e24ca0a4d389027e250449a9305127e1c1444c80a70ba2173c2e686fb125e28dc95886250f9e21bc0fa851328e2048ca3741438976475209fc0a70b76029c09f8141a4520e6a09fc13f2712029c0a48b130ba2173c2e685c30df6050446e8a5314820cac9f08a550fce1db20a0c1db06620a8c3868a3d11aa235c51a8a2f019a18941ba8b5b097601ac22d87cf0fa61f345c293870eca21bc3a887ff10c6190c32281410286058c33880f3088e1b8c097855917450526378894b12a625544a38a37290e2d6c38687cf0f9a21bc43181490b3219d4371414996b61f3c437862509764914338413f814e16ec3f38449029204fc05385d10b9e17342e184970722059c1869427065628142898afb058e449422d8afd27660f5c40c87fd2845059e24b8365014e173c22487e7029204fc25d82ef0e0a17442e686fb244e154c2588625025a19c40b3887501d61dcc3b49360896323e43b68c0c892f4e2405385cf08921f9c0a4813f01020bbc2e885cd0df609f40f98497061a0cac502916d15f612c40358261223a2bf4a178af307ae0dc46a44497a44e47cc122919508e737140758d38889304fc1778149014e0a8c2da83310e0a301422484bb00d647048e888e488930cc42e885cf0df612ec03591d115622ab2177c0a7027e0524177891b0b9e17342e885b50a264ee459c86fb27c22ac45a042ef8ba2173c2e686fb06620a8c3868ab311ea1dec56e85b50ed9052609f81d5014e17442e785cd27121bec51b87a90e0a1f9c0a488ab1306144c312812d25c62ac44d241498e0a112451b82ef072205241e68015078e007c28888a5027a18fc3bd8497097a22ba0a4c1d510621f3c38285d10b9e173437d81490a2604b43bd8775156211cc4dc42ef85de005400f8511114a04f431f939085df1bec2e685cf0ba21c1444784e503aa20c43e587cf0f5a144c17793c50e0a17442e785c30df6260455892af0c8e261a177c5cf0b9a144c0ea88310f9e1eb438285d10dee1bec0a48625025a1dec177877515620ae48f189b88293173c2e6851310de205c2e886fb1562261c25c81490db20b1c4bf488f930a22b43bd8513156226ba3f3c5b5014d1ea69c48a37027e029c2e885cf0b9a1bec4d688bd131e1c343bd89bf03ea1db655885128893521c0b4c9ad06f2260a09fc0a727122d2c3d4888f027e0c340628a05025a0de40b483910b6a47041638ada82d30c3405393890ba21f9c22d85cf0b9a1bec0f981f522da00748c98e4c827f029c9c485d10fce223c22d922d09ca1ea45a581d501020314096837913260e442da91c102d21c2409f4169911e4e245a580a70ba21ea43f3845b018a04b41bc85b52382264c1c8922d09ca075404089b5027f2b444de82c700d604fc163839909ca1bdc2e186fb0eda05740b4876106c6456c3fc824d08920a341ea83d703f24f6c59f413f8df604fc183823f244d26f65688399018a04b40ea8343163a37140a280eb0eda05b42398b44936b223c9c480a70ba21ea43f3845b018a0de42da922d03aa170c15183ab0fa61ffc22485cf07ae51da4c9d3890ba21f9c22d80811ba23f1407582431a99223e9c48a3727121ea44d587090de2031444789bd11db12f4274488f828e19d48fa47e7936a2b541518b368f53223c4e5474f8d3a1c1432482bb110e1ef49454731a6ce48fa337c04f040916f61ba92e0814f50040534161934e0a944bb40a782c2029c072c3370779029e0538161271219bc96d92f11326524c09687a923660cac2de86e10e9e498c592873101ca051ca31474fa4c64dd22ded2db27124bc409691b3065623b42de87e706ca0e24a31874f1649264e3d4938925e246cc05381610cde4b6c195870d054628e4096877b167a1f9e9c492f123664b6c19588ed0b7a0e2439847a9a71246cc05381610cde0abc38582a729264b6c9c492f1025a46cc19588ed0b7a0d941c48731157a518c3a7c4e3278119be9c492f1014e076c8d9816125b60cac3a78917286e1c1431287a9292604b43ba92e3168619bc59e47a98e0a0cac0ed82a3147204b43bd8775167a19bc56f474fa5e246cc96d832b03b60abc38582a7291e524c3128379025a4b8c3ba8b3d0cde2b322bcc06b08be156c32381470fcd029e9c492f102c24f1c2bc80a712a24e248d992f1290a28dc9da89a90ef651843a787308ef712e4a12474f825a0e249e740a7a71205849788579146e498c8d987310ab6029a398c1530df612f488a889327f644922bcd38925e24f1c8d9948502c24d7c51b93b50c4a15e44a89437025a1dd497189c128c219be25e8a468af318949e39485084e) (ReplayFast.packedGroup 6 0x1f45ee923f100a4802656ccad193e49860c791ff248b4c0c26d520180fa2f748fe8cb509ca480291fc4e1105232b4916c18f09b547fe27084e30222119a8fec4e509c210d45e3842f195a320c0c7808709b610648fac7e3104501f68ff8c5d007e47d4659848b194e47f41f88b9d00fa31ca8fad1ff18ba10248fa522988aa2d32912c71f09d101f6123807ca40330ac9008460985717bc615520181de30aa8ffd1fd173a0ffc1f48cb318e6091c88851fd8802102c62e91f58916329a308c611058147ce38b83b6883b160420e51e3a3f613fc90b510b8976442a63fc1db00d231fa8eec4bb275d454e02e9152a3ab4a9427551d18de211528c0c71f0ba213bc0e28454a2df063c625516d92b201ac4ed51538a9e0f8a8a2c06f00da24ba841c659095d34a630d82ce9a4f0fac6874d259a52349c1f58d24a003174c743c7211cc716ec30146138c2a184c3804cdb8e32451261ac64f0c9a144a616c3af03761f3c3b285568beb171c22e85f49747077c5d14c0d86ca45ca604c647097219ca5ffc651097e1a325d1d1fd01f12d2e15784b0968b051c25c93b096831c749ad455783b6155a59fd1dd09612cf638886d296731b9c2fb4b278b4a49f40514a758ca212ba321c6431a2e3dfc2038f5094a7294c53a896705462a42321c643081e100c6864b1f8b1610b258ed3290add2c66121917e9627419ca3e8d8a95772aec7f34b079e6a1aec79b4a71a5b64ed2529ca53055e0a944ab4a5394e20a9c4af499d93fe0a642ee942e91f323e415788fe932b2a4c4b482af15412596583845f08b226121d6c1df075922ce0ef870f24760eb22acc70b0ab119d62e3870b0ab617dc4298859102e19d2458ca531cd91ede2ad8b188ceb1ffc8cc43a98a12504a1c7c3df00b30f9402c845280f7015c03d43518b821b6a022c6a5008a48bc4d342f18dee1bb42ff424f82a6493488a8a0926f9011635280451311058606181ac808b1a94127894f01861a941d18add13820584387804513860c94353899d06ce0ea43e787ad049e253c1c786db035a188c09482f0849f1a9402289c307462b744e081610e1e1a9c4ce86990dea0da4900816b0f961eec1a782b913120c9415d899512761dec4dc8153224a0c2c11b8346808b1a944bb8add13820e8c0b08b1d049e262438786a50d4e267445a8b130dda0d9c1d487cf0fa61f2c3b287730f760d4433a804486a31a94353899d06ce3c8c34186da849f2c74352897715ba27041d181610d4e267412786cb13120d9c033424f8d4a1bb437a868d0966262435285c90f6e1c3c353899d06ce0ea43e787d30f961d943b987bb008a019e8628f3e808b1a94353899d06ce259445888b30d320e3c4a7816b069e0d4415e824f127647448fa9361008a019c61647b78e1e1a94353899d0dda1a6437a86390d1e1a3419d8989132a1edc26089b8963b1a944c4832312752c4e2b5856722a92b7637b86ed0c052b6e2b2856922a92b5e2a28572959b42dc1fd908294ab063c0c98e1294a7396c1f68e62948f3f542018ff08b6b4f342da8fd907d23f8a222c02708890b0e01582c2947b076c9e3446f8caa11ba51ac31f276d28be29793ca941b19749d14a098a9e4dda4f8c45f230127be7998f2507da3c9a2a5c54b2679273e22486650cd23e3203ec05700f926f64de904907ee416a4dec40307d641da4dad03707fe40324d2c3eb08060ff483b43a787d20ffc80d416582ca47741d3499389b2209c3ed409f831e04dc004809e922f3424799822d1d0d2396a1e931c91b33ccc79284071a11235e0ee8c0891ab022495a48a5909e226e305862c8dc71b8c7a7889b1a191b8e371889b07d2343a371c6e31a25226e1fa84011e99223e7ae8f5107de345a42dc85b08160ff4686485b9a2610147a7476d8eda3db240ccf5d1a2e0fec7bf47e78fce344c7b884071e9d1f9e3f383ff081a34323f3cd1b08023d523e0cfd51a72101c7f847a99cba100467147958eea35546a383ff1a991dd63ba840d080e402a3bad353201d1db668b84011ea11d3e22591528e63160c042927f01411b8e1f78f5a8db33c9479383ef1a1119169128f568c87346c2028f54892f190c24b8f5507d23d7a321cf4f1eb60fb47b845b5a79a0ffc1f98fd28ab3156c2fb44b18e1e0eba24bc3f307fe3d32224cf2f1efe198c7c1444782ae38ca213c85b23fd0ec612d8175070e0d82177c69b02da135c264428d81764bda11fc11b0c4106de29f93ac82cf1aec9a54163937e0f5c4db41418a564bb209fc0a728320de4a4940bf85f606dc1a740a7922e0abca47409b884e2542040c0a7248e04fc917813f014e16e40a08081076202fa040c141027e029c2dc8081017e237415188d881030204053813f0b7205040f98163271204b42f080bf07960f1c00d801f00f204f40358cb719b6339466c809b17fd058e2dc80bf11ca0a8c47c4149854628ba0a0c13f014e16e49c48141113202fa0a0c141271204fc05385b9146e05240b18167113602fa0b3d3c70b72059c1b2823f115602fa11fc12d0dee1bc4a2087cf0f5a1b4c31182f082cf16e4a214163814e04fc2dc9389169602fa0a4d3c7018a251c4c0898306d21c34a054141a4c604fe05385bb027e0504053413f829204fc05385d10b9e1734040945b076208fc1c881f50a26058c2dd827c82c745bc0b1869d072a)) (q (ReplayFast.packedGroup 6 0x108625e842089a701ec31186e9036a1b842f585ef175910865dc86ef1042108437889af23aa13ac21181c5173e144a226c1e909d510865dc87150e3601ec22686230c32108439184b3097a1ba427081b50dc2138c5b18b3b16c220945d98b86889b2ee438f871b08421134269482589c2138c1b2837706d6298c8608b2c89a7138c27085030a12287427184e116be2d842b784bb0ab6328a226cbb900f6185c3778824884301ec30b8bb90de21bb4210844f089a114a215c6a90a2610ac2694bb989d212f427484b3246a47a403d86230dd213840da81bd0dc2138c97f89b916762874261806b16c20cc48844bb389c2138c59d8331143906561918194974b10041fa8c48882f2e9420b8c58975b0ebc5b9866c9753210c8984ba587fe2eca5cfc5d907b611524d7c07b0a621494046c08d18a6102462c408d87fe0ff4651407b80f613a403d808d135e2d3e37786ad01cd26be03d84e509c62e7c27484eb0e3e07a45a7845f135d2e7e97f808c96a705ec0104b4d969a314c1f48c66969b0fc41fe8c4889ab135462984011719135620583fd170111360e5844d09a92cae18f910a904b12b4356c1c309d5047e38a84e8811b01ec04684e509c2138c35684e909d61bc438d871f038607a408f856f0a8a420c914411f80f6047c651882508160fc41e98b9324d631b2412c07b023e328c1fe8c588d5b01ec0c0c1c509d5040e0c0923c80f7130c25e810300f64bf403d9205246a12f4259811f0dd213940da84e316a22cac5988a1706624dcc412836b00d62d4c92489ae8d531aa4356851280f713942718ba5084212f403d84c316a101ee08f807b19522e9421084e3097a139491a8b3109662e7c64d8a1708fa0cc462c8401104901ee27284e3097a2e94210811f175a2d345a89235166212cc046807b0dd206d45d48b53142e0cc4412937308021af462a842f19552d3627184e517fa285c4d7845f00d62d345a74bad974a108425e811f011a01ec26184e309ca48d459884b30dd206d45a88ba9142e2d4c19886bf26e52ea694887150d4a071c9f68b1c974b12f40814b9f823e01ec61585151962203421784330fba31645e08b8f8a424caa5a6cca9171e15b403f4103823e138427192351676040c5af9223137228745a684c316c12d36259833100d62092081c4e309c248d459d84e5169a12cc08f86e9036a2e7c5b0845f143a26e4198924926e620945b1806106ee040c5314b9f89c2138c5fe845f13712d9e9f3856f0a8a1152412c6e9036a06f4370910c882f10045c9411f904a047c20b85eb00f613945b3848b08fa2f5464c860b0a2a2024403880310ba118410f840d01c630ec98c8b8e96cf01ec20b85eb0d762e7441488490b49201601b926a823f2014412807b082e0ffc2f5851916ce315461586bb18a22f5c626840d023e2e02402c82500f6105c1ff83f3189231a46158804904b10244128bbb194201ec20b83ff18a617ac28c86bb17ae10c463d482580f6105c2f584e519422e744128803174a118220bc417173e0ffc62d4b9f882e01ec5cf8ba908660ffc1f9840d18922e040188057175a31442528be7181e152422980d700f12eb62068b8107e62f2c6244ba9882e10e41ff807b082e2e7c5d683f318922ea45d9c40d17012ea662a8b6709c2047c62885151016209c26d819304ee30fa08fc057094a2f9c60785090842113423d811f00262f1a5cfc41708122e7a5d2c0ef183d2e7e1ff8c52882f01ec2708409082e10d42178b9f1776328463d807d0fe6203441484db0a2a063c64b848517a52e7e03d84e1091611f45cf880b0a2a2ee464c8c7917a201f40c787f31052136a5cfc4e10fe2209c5e28bbd17662e7c26d841f03222e941388ba8978b209c3f884e100fa31f49168bcc882f102403d84e1194a105c5e28cab091611f45ec8c9d031e491428a44178812329403d84170fe6203428a847d1939105e655843119021024652807b09ca138420b84fb07e610346388b99091611f402b8bd9193a20fc403885d043e304c61e4c378e3613a2407c80f10c9107e27284e10112161420f4c13806a4b9a5e5c0570c161454403885d006a304c5e5821f25ce30da10fc2e7043d304e13b9111187e090c62a86bf21aa30da046c53501192f5e2c0841921ea167a5b4c41923ea2e72402c47d18c90236046807a80fb1394270807c8a2b1384271860b08c90236282851509fe13842718529182610041ff83fd07d22e4c5b48ca318da4d04253805717ca129464d860b08ca20343ee8c5d01ae0f4488d8023005a2f5c5e0808d1009317603c802307a1304e2948c5907e610346248b8100ae44b42948c5907e631242068b810812314c27f8be5094a314430584e501c6304c2f88c5d1012200c2304c5d89c2138c2324c2b89c2138c3058b9d260611925cec4e11739023604680ff29192f7641584d8978f07a403c4b9d8d761362402c02101fe440a045c08b0122114a20cc4e509c2160420b407d810e106203dc07b18ba10041ff83e9173a32cc6398057048e45aa03dc07d17ba01ec5ce840b194e1384615847d195a2f1a03dc07d17ba20145e3807b194e30ae8fe8cb509ca1384218847d1906327c2c084170fdf43ec8ff407b900a2f1c03e8bdd006e47f465a84e509c210241f88cb318e630ac2188c830b02105c3f7880308c2038c123807a900b) (ReplayFast.packedGroup 6 0x170e03788e707920f2c2e185cb089e243233ac147118d17ce03788e707920f2c06580cf1156506c48645d18306130c2e9445787920f2c2e8406f81aa01ba1c2d2850e3a0d1217dc1db00d24bca16ac6fb052909ee4668103118901be13d82d52002115c45688b70b8e139400d80150792116403788b926421c2c2ad84f1097a12cc457889900f20bec33a83d70dbe35bc250822f11390bee4538649072e156c385801b078e00541e483cb079a501444c807910e647740a2906910d61ebc41a82fb0d321adc15c84cd117a0e1445a869f115101be45b8457115a141428583c903d613c42609251115e46dc44c889d0ae60f5c037855f1add0b5613d924305a917762888505078e0f3431f849085ab0b5413d45d3803e0f1c00a83cd10b10b565be82d48927236c5cb88de85ab0b54282801503ed10fe37683ba85ab128422b83c70796124c2e2843f003e144416a85c1123a242c48384e512060aec470801f002a234c09e8145025a0c4c9f88e0e870b1c5c1c293ef2361124e1e386b30a22007c2828015079a4f7409e863f093109ee22b83c707960f34455890d04f61bdc2e989130ff21334488888311ba124c21f85990b82246c383869b09ae20842f986c6892709ec44188ab0ba6244c22b890d003e0f1c1e685dd27d2124a441c27b0ba6244c45586f108ae24342ee91e091030f241e686490c8e24145cb890e84f709ec42ac3c7079616ec21b427b84f622aa2f9c5c71156117400d83c7002a220c44087ff10aa4bec2f983ed07f601e46b04859827a124a2eec4b3098612f448c88c70af2243a13dc3c7079610dc2ee89130b32170448d870710b20264061827304f6237414b81cb038a47e4277891124b6135c442890890b30f1c1e5843890430de447c47f991561fe403588c68ff322ac4898457121a171c22e80cd0bba03e43a487510ff221648f78559121e246432884c1104117760ed88c688af177422b4c7992121a6c081891088af0f241e580e108ad31ce061843e9063091c8ef45d18ba2113a0bbc17723f11f562ad81dd066219c49a788770d821f54418442188420a5a638c377149929465268a5125a11fae2dd91d688231fac2084c6d870e474a634c3090a9a19745f24c6782fa51125bbc05716ed319602b916a98bf317c53f4a8786460c4c5434c5f95020a9453545878b0e16243804c5d94fe25641518a6a983f317460f4c4998920ab41558934983f2c0460f898a98bb31744c182ad14fd317615582af12b116fe2df85b30a25316e4e482a91691313662689e098ab140496c4c5392a20a8c51c4c5189d613a461dc1c50de20a5a501ca0318760c641898b00989b24f41548a10989324ac4ef82af13c118de3288f0a8c6318c431b8512987f0e2c8d14c3d987a17c49b54c3da0b617bc8364c3b93fa0c3c50843e788460f9a55cc3131571307e1548a80932b265460f82ad055626aa60fc9c705522d1a594c37916512fb6862943a963729dc153896894072bb4501832316352f9e2a6865107cd095e14085832626001c12b4bd9a5763bf25ebc28104ad2f5612192b8904b209497841f189f607c25e9c0ef031a028a5e8c281155d06d638c81b4979b00b407792d6977b14345de485790ae2f3414f829d13512f364bc82a9159d2f2e2e98080978f1bbc37d860496f30d2c5bc8258978b12e40a3913f16892f0632e93c2977b097c446431b8f121e6c15a4201844e17b429e851716fe0a043c487810e561e6c1008563063609525ddc27f26592ee628485030add2ece1408728975b191c25a93ea8f231e448b84ba58b4e43cc8c24b9f973e25ac1578a94973f0aac15689ac970f460c31f4b7f85024cb2526d2c514a2492c5264733810e472a392c2810e6507f608581ed0c1a043c3be872503fa4bd259cc5090a0615d223ac71f1cc5035605d80d525ed054e0a9865d224a0c2c10483468683182c088834082f705ec23a84ce83673b44789834b1e4503ee5908a1e81eb03d40d980fa8ce71c2c3e787d110de215459c867296c70e5c0a2877896c31c240b684d716fd2d7e06690f125f52d6639083b696af0e348f94b55a2a649325a9cd1f1f1a101c7ac40bf86de02fa34ac6530d2923ee06288fb276623f2308c1130c212d462b68600969b403c80583f320112cee2b3856b0a25240648080a296670cbc9c04b31943e0cb45a343a187421c7c2e98700965b194c1834a63a38217fa52fc4c30d251ca6394820294bb07b402381552545295607580a0943b00ac0c680a4942f0074008813c93731a048fb49b194aa365c0c88dac935f07bc0428724904b0c4c4c846e997da04d2372c709064a20c43e793d10f991b86305846a89ab4d4412b42ed89ee20ec12b40bf862a0aec34e862505da1ebc3dd80be884328240709152882f070c8a841bd8c7618cc28941b5a3821812046c45f14bd01ee91a808d0966108403d86230dd213940da81bd0dc2138c25e848909862d445988a17066244240308ba5082e134e2a283de811b01ec04684d309d6070424184d489a7139421084e109e22ccc03d86230dca06d437084eb264e13a40f48a1914ba1c6c38f871513622d5c5aa8b59055e0cc41bb83af09a6317a26ac4d10dda13a20bfc17f16a5023621084d5011a4d545a64421884243945dc41e783ce0ed2210cbb909c2138c38f842116be117c4dc80d70519))) (q (q (ReplayFast.packedGroup 6 0x141202dc05b2621037e06f8020903f05b48ae881f2731273e18d932c8ea717fc2acc6fb0de21a3a079c0cd028e01ac34f80f281cf12f427681c301cd06d60ed806b0ea6156200ac015036918c600a86308b7f00542df49b1802a4862493c0151779249600a8b3a837b00540de442b802a10aa354c0150d51248e00a8a6282ff00540bf4921802a2b6a48fc0151869247600a92409237005491c4919802a4e2a489c0152601244600a92aa81a70054069490f802a2c3a486c0152551242e00a919c9213005491b4907802a4702446c0151119241600a91549207005487548ff802a43b247ec01521bd008600a80208a270054289466b8ab619aa47dd32f012d23e635d85a48eb70b9c427875b147d23d643f86bb0e861d1c427884d0c5a23ce27d887a91d7182c474c21916d64682473c387027905960ee81648c0b1bdc30243cb855e0f2a459c2af11650eb638483ac8bef17242fb471787461c5a471c38924c923861bb8b6091431c2c5d6477b8e1a1dea32ac65511411d8638d87608c6f12fc31b48df8472478a03dc07b179d237603d8c1c91b701ec62748d380f62e22468c07b191d233e03d8c8a919b01ec5f748cb80f630e2464c07b180d231e03d8bb6918b01ec64948c380f631da460c07b190922fe03d8c94917b01ec63148b980f6321a45bc015238d027e015809e916b12d48cc46c589ae1b1236fc4b70dbd22be18689ce8ef70cc43bd419583ba0652456c33126d922ae192945c9153195ca1448a18a122ac244cc331270d1e4e1cb879291170d9c925487986324ab242bc98d271d215638a92668a73135c29c483580f6310a1dcc30506061bbc0e183b88fd70cf434c47a78de24a3a1e5c1df0e1e0f2a2bcc4bb0af11d8626184e8875b0dac1d646d596a22f2a35bc4d7032d105e18283030dde105a21fc35b038210fc1ae469f87ae4882252c4a513fd18ee37d86f10d19177632785508ba741cc2ee85d307fa0fac6b445dd8ba6356c1f88d5c8ba70fe42058405209117464d891c48b970dc458245119ba2409c0c78e4c8a1f215c529450b82aa056468b45058e1e3092249cc491899115e22b8d4707f6403a22bc3ef07da35521e6c0150c6618ec95443cba4762d2a1e4cfd31fb20fec69943c79a6a0fb46a043af87de101c7f143999a123ccc1fd8f2684f71c642b687ea82ef0b6c3d34103a1de461200ac01509861772037c6530611007e385855b1655006e5e585fe802b007c00d83c7002a0f24924885500f24c84986401f8ba61444282863f04f6249c35b81031206234c25e8921074601bc00f83c7002a0f3424c813d0716078c93a89250e1605dc491832b073221ac5d6439991ea24942e4870b09c20ebc1cc88350d3e05bc48543af87920f34323888a820709ec481892711a60cac2e885110a0a18fc2e9801f078e0f34081870d116a077447084990252487c983836506ce1d9448587cf02ea0ebc94e88bd055e0a8c154892511ea238c5e583b104b621e437a829505a2433c901427b89260e6436a85d30d6e1444282850f0a161d841e588d111521c149b4886b097a232c2718457106a4abc13d44578b92172c467845711910f2e28885050c7e007c1e38015079a22bc1e5924302050f2e36a87610a22141431f8b5b0f9e1d941e588ac8ec30c341de94268b870c341de427b8d3609ea249c6d50926430c03788bf065623ca249c6d50a22141431f849311a223cc45b806e89271b542e985110a0a18fc38287610926191c3b88b850b862262249c5d30d6e1444282850f0a160f2c25e88ca87970dd438285d3078e0f2c5c288b503ba124c372859918e51d8603788bf0c4a1c142e986b707920f2c25e88eb028e048c43a881b0ed24ecc2ab88e92836228236ac5110a0a18fc46086d50206007c1e38015079a490c45746d5818a0cc438285d30d6e1444282863f097a23f436a87610ed2204c43a88fb175a115c47f46d58ba60f1c1e686d5093212f409488ab11f922de5ad87cf0eca22b245ac01f078e00541e68183115f04f424c48ad8ba60f1c1e686d5093212f4094891f1157051c98348a98a221414287850b07920f34323864911962e5c46148a7864e0ccc06248a5855a27c2079c74901e5170e1e383cb0b852276198939884f70f2c1e6827a8ba30f241e68147028a1742445c6490ba1124e1e483cd0c8e192424945dd8d6e174e25985d30966222c60585dc911712cc94a48858e122e8a441c409209917de38782a50bed065e0ec816d032d1e9e290860d0c221e9c433862a9103194c18248738d26031242cc8a5109120860ba835a8d6f141400a81f710420f1c35b824720c60f1c1e4904b07e6415a410c6b7048e0f1c1e487f9a7ae0fa41ff907e8f5f1cf43f182168ef31c748b4471798e2294236ac3c7079a1242363d11909991ade1e383c920e51a6638e83b68ceb08ec10e466f8a7e19ba2f9c6f50da917464838b971241040e081891b078e0f2c2e084368207040c46e83c70796030c21c4103878e0f2c08181d71156170e05d84388207040c2e889190e0a1a642e1806f11ce0e644408675111605ac2f9467589c2139448892ff1219040e08181d5118d040e34c83cd07962424081891102da174448c8705110201bc47383990b86138444585f38be61de435b8675121d1ade1e483cd172e24140a288c68d330f2c1e6869d18f1) (ReplayFast.packedGroup 6 0xfb47df4a538e1a294a87bcf2d1b563ca479884fd1c2132462ed891c90af28242a78856980f3d0c7c182e91c3d2e6e3d190f717c50ce619c94569657145c603421f85ce087a52ec2e11735294e1988a52924f0b7c59540f388b603ca47dc0d111f519ae385866a8c6f14044934357805a3242132c61d06ad036606c82648297052c90d414d829a18da3eac4bb0fa9216e0138a5c8e5307b4394424f8cba093a3b6c85b0ed90cce19989aa982b300c60a4c258a1a30920cdc1d503352f7e90a800f22792dee5bd8bdf0c2117ee4818306873f17e42fd8547073d44362ed8308a2170fe47e951099fae34f41f78fe0a20709a4a0a4b4d969a3f3287dcfbf1f8a0fa47e04c77808e14f48cd4917a6fe245a594cf3307fe3c92445c281139d172e2e58af28e03222c594426791fe12b2049c09304cd06de14081b68cb3196438046e586ea1b921abc357059d02ce63b8512815302a40598020a1e70fcc6b94d519aa240dc2069024a097412c80bd0f308160fd480b504b9a9a40944dec3f92029269638486c3241e2d6a38cc1d31f3d025e0e480971205005638c8bc7002a14ac3474883881e343a3fcc9bd11061fe482583f320c5220e4d283f11105284e45390fb06420ca450950fba1f60312880c3fd224143ee199832f13f51fd63fa840d080e41723e0c7c121eb43d420684011fb143d669983ff1a810d060138340a1e735241f88d5082ff017c0bf504f87ea413a30dc4bf07bd0e7e1cf85130bb6186c10d50f19e7210146854b5596aa2f02876c9db13be0c944f149e5950a27941958aa4a1d7101c68e50e59e8e342c2038f38a1bf3d1c685822d1d11433e28c92cca187102c7a14f619ee60fd47b04f559e8e0fcc79d4f519efe0ffc7a840ff88123d5207ec0ff01f91ed60a287b523d92ae60e284ee954f01ac4b449e98bb60c2a365caa70d960cac55c46cb93d227d207ec0fd220623f2357c5250d962c72348c6fb0de21a42355c6ab0d5e2492860cbdf2579165e37a85969fb73f6c6a183ef1fc9247e48f868c93d30c544f445978b2e176a358c6b126f1304e0398c128bff1c4c2ff419b825a066a844d12513fd420e21284528ea71c643a946058dda1812309c61322f901de01a807680b7016c1f04ddd80d6259a6c4cd8920ca101c85a4dd7851e0c2a2c4c5890d56144a32cd2790cb2144a663c0192259195e6ee8cc68c7734e47f883fb1fbd176e32d86570a25175e2ed85d7037a18ea2c9c5930e012c3e3068b0e9983103c1fb8cc0824f049c45b4ca7994e375c6a483e91a8d375e1fa8401201132b61738dd6995732b40ad8caa9ac3358484190450cca40da841c6630cd240ea5a6c3ff1f7d0e9e5a683a720520fb480a491992320d82773cee71de20ffc7755073a1124d746b283ed1ae141a68348d5520e63532834d06920360fd48145069a0d241ce1f9840d1a9132a67e68d31081a3f1222bc45719524022834c3fb202940061da83b71e1707149374d619fa23f343308fc8996b15444824cb39ba203bc0758d4c99630b940624cad99ae05646a84cab82aa393a223cd31088e3f220d4c1cb038a06a2654d01b080e3522653d0151a9a0fbc8054ca58d9a184a532c4c714c9328608c8020993f1aec3608f4a993b01449df4c9ba74a3dca64cd19725ad325e48286d2954f031455389e6989f0ef450246a98d521332029c053189e01e264ac6ef0df6180a649c3491125323e0c886c11491322e015875d0e8a4cea5b7d1b3096a518a590c91d140903ee5908b6f01f5321e03783090a8615ba642c6c10d7e42b213dc98f04f62c12641c29f05522aaa621c4bd18853206123917e98fb122c23e8e3c98f723fc25546518bde23e20a8c65102a131e60de8c0a8b5b17342d64c77a29a10b2539c2a314e531ce96b89af0e7931c630d82d0974b160c5d24bb59fde3f143608ff290b33f146e28193149920ce28e86bb10b223e227ec111031e00ac5de8755026d107628e85810786131c305883309fa1fc4406841c8dd300ac3748bb482fb05f4631c1790041313e05d93f4989b336c8e14a55804a2952624cd5107de405a621c4eb09d2070c95349bd937a4f5a61cc14b024d09ee15482af150a2c5413d8c35979611d213dc2af05462c5413d8ab2984b46ec2c6843a84cb09940be9256983b148c56b435386a6224a452c02b031e445a2a5c2e1267110862a58421141116460ec8323272d0e0e06685c7114906960f1817507060692148c2910b21034e0f080d29817247c348419d833a181a603c5eb2261087e30682f52672440410f4bb382220f0c0f6808917652fc630592728b5b16b430143d795fa0f5c57d4bef848a45fa5e7c08503de011c07b8b7e8edf003c3b74bbd8fc6201c5f84bb78a5208ec8b34bad80d2028a5cdd11b0fb2042c087860d2672148488d8b610fba0c7c96f46758a8e19d25cbc5470ae52e263ef8b78883b107400486e0970b18b427d87b896fb1aec5334b798a362dae01783d096c3446c0178b9a96971a0c2bb4b3b8c42144a3d7c639237903ce0ed80f28e6716143d787329657183428e86bd0b0618b442e883b02162de21a0c2e702aa0d02587c2db22ca4af256dc5210d761cbc4174ab18e7a292a531c6510d2114e60b6853894a712e49ea481f89ae207a528cb7521ea2f8a51fc4b90c8e0cac9b446d58b761b5423a49f18b92)) (q (ReplayFast.packedGroup 6 0x8406d908282df494c88f81e302dd2f9e3458be680b74c2402d4d27a3b2172a4cecd251f4e0fbc7d6488f87522fa2070c41501c1207613683a88e03223c38084051a4d1dae4fe892f054e279a380cd0d07f23d32070c27701c1126e8908a7915460a9c4b54491a36629c431280a681c3038412287010aed0f2e1e5895488f7124424d847a81c30c348b980e10fce1e542e0813f266227e4259930d07aa46cc25e94630c8e1daa38bd1c70e2e0ffc2008d92814f029c9af476b94e246cc9789463028e128c40e88130ed621ac2ab88a126d227221d4c98d0751038698689f901ba13048b9852f051d03764ce80dd01c20f828fbc88d0596478a049c1e3012539b672d8e6d080e33724a4c36f06f233e44a443a98752454c27f938ca3eb054c1a147a785261e9c14a4be7848a15da4eccbe713b1017e86990d700bd471616391c4824f11dc0934b1d8322064c6cd46cd8d921b3458e449ba8b2126a8f6c18f0326394a23bc88d08ee478e45b829299f30ab48f14a89844e08cc67c4a6d94da2a226f2cf6f1bca03ac6bc51e394720a7c51542d589860b528d4c1e502dd2a1e24d8491123f046c8c9413f94e204fc0b442d58e36247a0d5c1e5012706ac8d48092851f09b416a41d183f20744147820b04ba2a1a05ec0bd0041476601c93e9223e045c1ad51d593fe44545f443a9931a454c44683a90525474e01e917b047d472e2038d12a38b2e444814fa38bb6296a557caaf1e7d30765d5802526ae292a52dcc172326045418549e998aa27a41a141278526072c0e7812685ab0d1c1a181f3046e0b2616a82c88baf175c14a423f852a223414986fb0dee22dc08c823e8593223414981cf059222da3b1d1870ec5293620283f91f4527e64fc91c5149a100c2078d5c949b471482d84051af528a625d84b512710f2e5338a5b0796298206fc37901bd1c5e6b3840d20dd1c063458c1d0ba5172e2e58a4d0e2e1c022e5c7170b96293206fc36f1451036e06d80dea38f4cdc85551c588160ff42048d62a383494c870861d8c3a2c5a481c903061546de0c68df2a36319cc18b519d86ba0d6c8cdc6ed290119663778658a29f15748a746598dea1bec32c5109880e42da37ec6f50df61bf432c4e8995562b4419589ec9c5729f4513836914fd36b60758f20997f3c8c69880eb1b8532ce65982e705b638aa659ce5705b23e82624c02f0052335a5f3ccb301de03c465f49d99b5a3cfc0768d0a878f3a24117822319dd02ce3b080b304960f1a317c6630a320d021e3c9d9078d0f261f08be727410f1e05987c0875f0f241d783c6816716ec059432d865a18ba490c92122850306624910881671c7c9128441086e12f4048919b0ad215940608603220e50bc059519b8a1611027dfcfbf1a62101c7e65199a756401c35f8ffea32f3d2c7a486bb1e893a2674482291a1546561f48d72a30733dc1408d048393365c0768e1a82ff0a044b64169a90e05a44a540b38c0616b498b80b30392072c0bf495f92be250c1bb896aa2af3c9468484011e553e4e1708f92a21700b42d1500d8b06168a714c5db28a9025e18283030bb6073c2c58096951f073c04b4a7385be0ba471449d9877a284a057c0bd015e2472199c9d912550cbe5398a8e865b0cbc1968332865f24d4197893e9893460c8858d3293bf312480649d993be0a8c4ec4aef95260a8c53b450b807644f2188c3110a15016602c84d28a170c3c96344b195de12c42854d5fa2a6357a6adc40f1ab5142e797850b1c3d418e2638b9a88e746542398f2a9b0f4ca42894d5f941a0f7c98f854d061127e6a1a89f91b0e0ffc6af49f9881a1004831462f925625a4198895e8c5349a428945f58bb60c12258c15b02b2334a10dc21b10a10c9e31784f50c510c762fa915725f50c5e0ee84b0861f0c9c187431186220c744fd831713f10c76196831d15d5460e20283eb1a6945c669f86bb1a8545ae2938ad6a2cb04841b0411d823a0b4a8aec913089d455672990cd87e6392a4dac9b507fa433265ad2f91969209e41388609403280479945938b2602ec03f513f8bd63e1a895c5eb1c49165e37d8596a1db13fc8ec4f55923a3d4637783b698bf384c7a582e11e292abe70d82e91ee92a1e08e8020940317ac79a46958e361a524eec79d05610c3e4ee830f13bd0aae1558c5e8dbf3d5489543598e161b7a193c327150d0d561aa82d306b209f2388ce111e6e0b8478946c5947a1b12188c32706420c4450042ab955e0aac1508aaa8d1f1c443474593a2fe3044220458f8b1e164a732c2e91f190b26164830a9933160c64c4c6d825a28820f0c1e118d9303e1f48e64955f2c0414e8aae97cb303c5f285d922f1284e50990ed1ea2446619893d89ea3503454940ff9ea2446407f8f4ea2330ff42018f709ea33d447b64fd39fa62a044ac82a714d53f4e7e9829f055a2aba7e9c98b054225b219cc71d0ca60ce2362c12d0d893d567aa8fd907d63f8a7aac3f708063f4a36bc7110dad30968138de5031a39aa599c5070a023092593c6c103262c9a598d34516662cc232dcf3307e63c9a1f3c65b0cba0f9c2ed4b1b9eaa3cfa346c6f50dda1a32457d1191635112645784491e66198479b4a6d854e29b2890d12105420ab44be512193920a7c5725119a2320a84156897aa2332b8c14f89c696372c6c550511792261152888cfc11f9a) (q (ReplayFast.packedGroup 6 0x8bc1d282b305623a6413f8bdf84762f7a617cc2f00e13ebe0d08d2f20ce3eec122917f1f560fbc2028faf12123ed2833c1a11a5e10347d94bf5848a44f2484c529048a15145fa45dd96f238c20d0c2430b2506763b78051001e06740d0913486e302143c58741108e2ec4052837116e9022e2a9824b00e600d427f85070116419c648910d003a24249fa408b8a0e13fc125803524da15642ee91db00de32446af808b27e9435e1218414a0df283425f9067a4464e0a766cecd1b26359c2018d8a9d9b3b3420291089d9b41bc207906695132a247664e8991262f02539ca73285a391a184d1fd1d120c9419189f4815f02bc86b8308a397194c05790d700dd17ce37785f28cdb1c3433651b1848a472a87cd2232386361e03f80b2994b292c93e8b748e431c848eb4c2d9a5a348c35e8d2e8d933d0c9388f468bf3140c27f92d48b571c4c29286c90b5617e46528d86851706bc94d828a97e30f145f84749855e117c3a441b58196172415381b497470cc48d8474983b601ac25d870d066230b45d1469f819a43e434f8748a57b164c08241098b260422932c593082917de2c18258884f0a9421385f6a3b7488c501404f8a7e013c4ee44ed896e476a26ac53f09a911b64128a7081cf11b407384ed0dea4eea8e5c23b048e02ca83fc2e1267d3ade8e58f4e8b7316e4070453b8a763adc83f508b880a0fac6b74d73a1160fdc2078d72a31b46349324db79b6e08cc1138cee951f2a3c2cb508ba1160fe46c946d78a5a1b5a875d0eb1ead165e2cb830aa5730d0c3778a5aa27f1afc85949dd98420a044ee8782a1e710d436d474f8be244fa2a4c5490e9d41ee83d840d21e541ee84583f51b253d7e6bf90ab07f641ea441cf5f07ee220a85dc5f121754ad62f68d8ca5631afc64f8f8ea55b3e1c35e8f88a55706346ed52a997563ad226ac281009e135229dc53b0a7e3b12953c3c10502013c3944a51898e2942952c0250056334a951c51d0a2e3e3265ac6d3237a32d2033cbed00cd4a6611b826b052505de17a8176929b388c4a68cd2a39f0f848e783dea52b1af4947c5830bf9444e2069004902320448895285804a01c293fc6810aed1b5e48286d6a4f30b8482252759b22089c67b523ba4763472937c9271a55499e6ca82e919c9495e92b8e5ea4cb3e2c6c882251d95495e17490708bfb14742fe52518c721b6a925c701257e190a878d0f11e851ebe3d79298a48b3ff4721818f1b95317628c8c5ca4832acc58a82a516093d7e68d83f91ebd3c6e35d87308ce7156c33948f58a3a23d278bc18f09bd317633086268bc7178c9d44a8b9eb23b5478b89271ead29be7a28f891f0e3c6c4938ed892bb2a2c53782a712b90a7662e829ca027404c7cd82e11c9148fe01d81f6a47b08b47c6523b99f6342c68f89271a0d3df63a2913a88e30074238826698e30824320439d873a31c27b4cf691f12131c7be419f833e04f291cccbb045a368a91bd30513a547e69008a70a2430a7c56850199afe37ac0758f749bcb16ec0704db79aaa08947554c6386b62e446314c83a06a40641fb903c98bb320c62e429d92b2260c14e896c9b3747e406249bfa24226fa664c0eb1b3531de6f28cc91b6d2c762dd808c858b0b1458e47f5951e01ba367c2250fe9073629486ce833b07340ce4257844e095a079c4b701e5078605b81e090b30e4442c41fd85c207f23fac5ed18ed186e2a2861a8d9f14bc3fa4015802a1802357c6cf0d5d06760e0819c979f00945e741b588be06d24d2c375134930ee547910c92170edc61d83b48bb7176c4855165a452064c0c88d9885374d640e7829a827704ec09c8020984b0b448b282ce8a23144461252299c663f2c0c78dc2999303c40778cc8a4431b2c9c1921f854e4e12485ca8f060d22de1048a0c852f22dc485829684271ddc10986fb1239486e153899aa3fb47f406246fd8dde1bf2901d0a705ca409a4d0c9a124064ff290cc13d003a17ea901c6650cd242aa8e2c58906c13e4690191c4996732cc7c8520f9e463cdc16f8f12a407480c71382e31e95480e17282e71c2548068d9832b25e147f6744833113cd47e6520833113a1471e9a48b00a38b3c8c79b82e91c2143268648d50a24325544d689410ef6272a228c44f08a2447e3788ab8a19310242058d549637187c0928b1aa1073b644388f64811b1d840464fa3855e52424a6c22d1bf90a3e2e59068811b0d1c13b828f068608dc0708fa3061a091421a85d102c21704217808d006e01e464e80571299023629685b30bb6170421a842f008209b4547830b011a3d1c1e5cf3f081a342a046c1690b9647141628b1b0796023462d4b1b81b6244c229428f84ee090c1474491818a156c522428f848a3e8c07081610b8214b4147813f092241146ac840d205925362e883cb1636316c621894d011b116c0464c5b9eea1afc7b7481f88c6207a58ed0c90041128e25c8647028e4ba42514511963a14425cfcb9f18b62a8a6dbcd1901da36da7d1d2931f452b365668d8a9f4716cc070852d2586122c9938fa305aa0d0a487c20b121d3eb68a986dd23a93c2e2748f0b09d50926124859281c303847d68592975f004c5d38509175d3eb612180e09f4f0e447d341a38346067c89a4fa78b960e9a607c3ff181d115606d8454929b25344a5892911ae254a1cec39d05993d3612e91e283c7) (ReplayFast.packedGroup 6 0x53c18141178486468a08ac4b3264d023e78a8f4b05b63c8a01cc3372346285c60b83371ea217ea001c27522e6037c001823703ea209413582790072045436f9299131a474c164888d052a023c06181cb21b618cc8a693170b2d045608a80df000609ac13c8275022e0d0c06192511a4d045e11b826b04f209d40618a5b2502349a08ac0df0006090c13a8d0b252609d47a3840d1e7d000e06f81f504f209d401c811502ea030c60b9193142e1dbc246848f00063c8c08b814d0d92479c9254117940a22a42fd92810c7d000e2478a1704ea09ac8ec8c1704f200e42e58639250217ec50281171da206cc7928f3110d2147c421884b10761f7c2fb800307a1045e08b8f1e82eb030c13a811502ea1ebc78a82751e96183479182db04f23d2428e826b1da6464c3b7811b1e820c3c2458f451e72327c5d08840861f3d2c79182db1e8619940628b0f0d26053424f92bf1e75087663188210edd05d63d7826b04ea05d441091d882eb09d413c86db17bd045e79a8edd05ae0d2c06292c115d1045641286df018609ac4c680df03ea09e413a80392326087408a811725021b6c31a848d091e2234238927b23920eba08bc21d022a037c0fa826b04ea00e408b8bb7047e12342478174822f349c654411581be464c08b811b022a1dbc50b826b131a09fc0fa8275007246e4123823f111a0a542468635229a11bc98b943f1a4e3f0c6418ee520c63f1a10ec0df04d62a0c412827904ea00e4502821d24a22a0c5018d2700cd08760fa8bb70ace08fc31b81bc82eb037c8c9811504d609d469381f50d1e2edc446829313661424237915e81bf477c412826b04f209d491f850308ae438406f81750db6087419f831102022e7c90781b315f108761c291a281bf48fc281845721c213fc8bf91470b26477c412826b04f209d48ec876f043a1b6c06f90e51b6e0c3c2f987a71fa6257442b82bb185a3e7c2038f9a90af29b44ad45f38b260cfc188868e861f164c24d87a7150a0c3c19f868e81bf1b6c8ec85931a4e1e9c06f849b0be5037e06f85f3a4762a2c2038c3081bf3f4c4a480de88af09d48b9917f228e477c135827904ea00e442b8457142617cc0618c17243117ce2c985f301861a3e6938fbe88af215c8a391df04ea194c3478457015e296a42bd1df04f209d41a388570db6115a42bc3470ca6030c52d4457a2fe451c2c9826b04ea030c8c98d27029a215c22b4c319e3a3e2c76d89271f192f7e06185ca9777483c59dc2d705ca0002412c0c30f5e09e48c9811b0e3e489423a8c9515ba18042d6848d0b9e14a459d46df8dbe1ebe08c80c323251b7e13c8275104a2eec3d786df23f22f7c08f8bf9977245f236fc7af177629c413c82750dbe48042478bdf8db6040405346df8f5e2eec06188250a1e29c48c99201150e331c24386df23aa092a3d7cbbb018620943d74b2d94ae3e8c4a547af84f209d497891930f5e04540a6813f165a518c23684b71f912eee0618825186e143c11b92b909d1165e8c98343022a165a4d9cfc91a620fe47e048258186285c245876f04f2143c53882750072008408a848d0db6029c09f8825048a239e1218794904b04044128b2d24011bce3128fd0838f1bcc0e384ee820346647e88fcb0d763f3a05ac903061602d408046cd805e26ca2d5c52b0b561b32434c27504d609e47918ed1191a3cd20bac17523820d6a0cfc117033d2106290862c8f3f4aac72f4739810a00ac087818d135e2fe2365c11911ce494a333c17d2355196644983048bbb45fc29491e7050512a69188868888b0fd468b44178cb212a217bc3f10816343a15bc23b172d0ace2a282858a4a4baa141c577238602ca120c2e716c108161208592831744941f241878ca61a3a000c00104ee09d41348fbd1b823c847718583030e34bc01280eb25ae1cf43a3883b109a2dfc99692d31d3209fc5ef8fba830f000413b8fbd04d23b8c2c182751b823c847d78f9923ce3eec10092d31d32210c46f883b177500067d08faf1f3200046e0803b04f209ac7de8f211dc60e940c38fbb23ce14a4285823b1d320a04102818b1f6e1b6c3608ad2840b1a6448584170d95062e6978faf1f323c841d2823f1c620b8c96741878002370479082791f7a17b42a986011f5e3e640008dc1030e3e8479083a504f23ef47db86db0d822d220c3cb59076a1a641db81c30dde0c1c9c1400180023c840778fb28003111469791e71f763ebc7cc800104623c82000c4451a5e479c7dd8fa11f5e3e646198c3100020adc11c82b31e423a643cc879f0f420e9429e877f0e8a21044268203040a2774141828505ee0be4771826d1f7a145c2f692d30146158c2bf818703150ade22285931a5d00062228d2f23ce3eec7d080070002010c050873f0e8e1e6c3f082b322fe3eac8d785dc8567479c7dd8faf1f3208e47908e99074a0acc15b8ee30bda09b47de418b8316199c88742ed874a08bc02382b3050227741768798888b36b41368fbd088a3eac2008fb2888b3c840758fa11f5e3e648bf90671f7608ec74c84450e721d0405181931f6d1116023822f01d6009422280711c62056c2458fb4a0cf03ac2f68b271f6d36b60128fa11dc636b496b873f0f36419c7d5917f04423ebc7cc8f21074a0acc15b8e9904763eec2f88fb2a0cf3b8c0128dad25ae1cfc3cd8fa11f5e3e642038fbb1e42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6942c9833f1aca0bcc17f899b1d69018e0e680630186376a031c8871dfe1084808830d072e1f0c4e281cd0f3e01947d488930d0a01a41a6907120c2182c72f8111030607bc836808500562f0c35a87550eb2010c3bf88070e8211a404e80e3019201dc6b2806301d227a43c98a7a80d329b483840658f3e07344438eff0f8610848088397069623dc53e80650e4209f405b898080cb108480888871dfe0d2c0e68183138a397c6d781311082359403480650e7104c60878daf010a00ac09887551076042c0f88258839b07343cf822c8e430a7c15482ad15522bcc3908af48f3f271472f87c30842404416e92571f521a1695b801318d508b64208d65039a108480887c3138a397c1cb906d045a06346d7823322e638aa116ca2704663d5a0e6c7c30b26271472f88870f861084808839720da35940e6879f0d0a27444e682dd24ae08b47d492b7230e209475a4685938a108480881cd0f3e28bc72f8d6502ae419434287b2839b35943e181cd247d28be21087c322e60d1a4f4c2f305fe4aa24e2c8871dfe1f0c2109011007a459c8ef8a2f13d2271460b8fa9069629b43b78c62938b27a43e19167145e477c4438eff084240444e28fa910420d2c536d01120d61b6c35f8af8938b1f0c4438421138927a63e19167145e221c210901105be3ea44e2c95d04f9266e0c18c1c92bb037c05b8c16910f09ac22048418b261f0e12183971aca41b4206905c8f7f02ec001442184d210840d08d6488430e5c3df8eb5046e018421090728f7f09d46ed83971eae41b4116853d008e3bfc0758281187a2e2a3d9d06b202241c436d92570dff1afc52446b5a0c20f1408886fe87c703bc6be439787c61ad41cb46b981d603c46f446b5848a24248bf91e720f2100482743e3872e479c4848d71048a45fc6b283e91af90e5e5fa800f048a45fc29491e721020e5c2a2881907c50e5e2b985770a8a1a2c84042fd872e192441b41bf805e0efc306810f108245d45b086cd0d721ad43ec87dd03aa0614085884f0a9641fc965814524aa19243df87c30f7a1ecc0df888705fa020c2be81fc92b7406407680f11b7925264a48191031a37d24a4cdd5031e40fa489c9130322063c6e94913a36e40f243bcc8b1095204608888108f8b2d8c43b93ae86f71f141bd48d59bb2063480548838d7a14745c24869908213ec2fe48578d1648923d4cd9f1caa022c73c86db035a1afca25444b9cda1ea4736840d0895210628e862d239a45d237bc0f1139104261a58ba481af035c0f481088b0b08a46fe400ba2fe12240458c811c46146423e8e1d0c1638841108239048637f4708853d0cc61bdc712842f086a38646cb800b0b0a09b470346f78a32182c8d0885f0e56386c2f5856288f31bdc23c9316904b004c5d341ffa1de07fa07ec1c701f906760e3819c88e3004c23841cd8a6a073240cc71f220d039e25e80e690074bb44f446c586f21b121e4d1ad07910d5609083548fef088467c47b5863e1ed202cc54500b11e3e31c8b3c8ecf0bc438986d30c6a248a36fc88310311b260ea81d703b224d2347d07b1ebd186e30d8fe307ea350230dc3f3081a34d22f9cf8507fe3d4a2ecd0cb0a26084416844aba2ca48a46e4818d1c8111be8f380fe88d712b4255854d07c5118621a80e08897338c1ff8cd887b73db47bf840d1a2d0bb672483ff1ca506062ec844f0a8a489c2ec84530302176422981c5089e0f6c8bc86dd246a130c1ea8a712402518c8d9864709664bc45a2929110261d9c0534133805628740c680090265022e0458e70856f14a415b408b811617cc730408b8116479c6738e710dbe39c404591e719ce149c2308bdb0d92391c347846f1006399c2a2861b0ae60bb4218844b085e36842d48e8101da08ec3558e051c4e19042f792c910490bb6235808b08c2149c73888031cce15142b986c91c8e479c67382ed087911ae738868f1cd22104702808b0a4e200c733861b0886151421a8e811cf611f425f85811ce601642638c7512261fdc3f986090f1e2034235800904d6389c5eb8e0c9083022c29388031cce11842a2823b0ae5200e04591e707ea339a237c08b23ce339c2938461044208a4237468f9ce2022c8f38ce70a4e118434746c98116479c673852708c21a2c347c56f0a8a0fd4733442ba29a10aa237cb971c09022e237808b19cd11be2378e7e88c316ec3008e7b1ce2022c6738e270d1e368407585bb1d0217845938e5708c244ec1348e0c88c31b24738868f0116339c7138da101d6178439f880308c2110c20584d3097a39da412c88b1c191b260458ce71cce0fd4738468f8116339c3648e710d1e11f436fc40b1ced1a3e2dd8add228639ec713808b19ce39c4078868f1cd23a049118e73099a131c4e286c104ea395a364c5bb1d021a3c7348e270116339c2f08e610a3e44cc13588431c1a20ec3f183ef11aa399c95d844322a63812347c4311cc217cc73845f784fe47522f9c40107fe339c8f38e7e8117389c8f38e7f0b26090c11c8e470be6399c02b912d1ce217c4204808b1cee41bc1f245f3a3ce39fc1f98e708b2f08842c9449f8472164a237c40d1ce10bb613c826d047609dc7138da11c1a381472b80eb010a0bb222bc4c114e9006e38f801a870b072c0e281a6861f37140c78e3a86072c944cd81b515790b2690a80b28367465c95892ac82eb) (ReplayFast.packedGroup 6 0xa5c0be8017251a083c648865322fa16c4940417d8232436c30c910523be00f4299817d0cce49a40e985d92396305a00ad1df007a14cc1b282d51faa09841d28619220a436c08c803920b2080c77e82971806121c82a82c523622f1c3008015120e1a5c3b142c5838e2b3c5a182811d62131c1808211041e414c28982c50b1d080e48d820f04050b56949848d17aa27e2130cfa506ca3f541d282d704c246c45ac86050c0209b41ae8efd06962bca130c03d160200e43f59382845b3d3c13691df06ca091c12192e5240e30f47ea8eb1074a08b47d282f505ae2bb41dc8b00845b4b948ef8243007a14cc30c91050406436a10dc9df04360fe41f58d46843740242028d488417082c72482611ca6320466b8e131c9a03c41168e550bde01045fa8e33045e086c72882d50912102c72742d581161b6c35d89c912d62d445ac8a3684c33934130820b1c92086c1f988051c9509862068cd684af20ec3bf82568417098466b820b1ca60fb4725803500ae086c03c420b841609862008e4c8437098410d42cb847615c2130c2611ca6098e8f3841484c302ec1308cd7045a395472685eb0aa6488c131823904864fd471981e7140631a48aa426384c2335c7268b7721990986030841484b3479c082422d843610d4726842f045a113408284bd23ce2f948aa422d843639341168cd7264a015c7258c8107e6394a116c21b085e3934206840b07ea394c7278e4b0ec212f48cf805884373934724840105da082e8f38cd68333096c8fb4197855e46220b6c4d70d3605b40ec87d30f9a1dcc3e48863032e066426584c9234e0444374420384c6098464841ff83b62cfc2ab417984b60d6c0e584a881b3096c06c836102f207cc01081f18416478a05ac77922d20d1437780b4811f2eec04741e19ee23cac7ba92dd1c35073668e8f8b1f1e3dec3178e2483570f0489c41a58d9228f491b419f83fe4cb20c4d2231b0d06162a3821a8257034404ec8fd0b2501368bf85b8809704ac31a8535195e10540958633013a0134244804b0a6a32bc1cb81850b960e446ab9043081e40e20c2c48f0a6a4b0c98d8802813b1224278404d84ea45cc244826b000609d40958617009645fc1108535195e4b0c1cb804d0186172c2188d571d5a410c8188e551df2027480f412b82560526244811e825714d43b0863e80ef36ec0768f7280d309a48b940658dfa099a025c04b04d245cc032804b04d201dc095806904b6098c1cb848b0c0209a429a848f030a0b540d5814903123e2c6dd8f491f1e06cc0c9866114d1062609f8a71014e4e7c8d94185a0723e0485c913f014d052681f813f1f0d04ae24786da80ef012c134925f00ed026e075809a80ef01940258269030a01a429a8caf072e01dc09586230906122494d8148830b252472a8d9f032639e20a4c1ad02920614075804c830b251c4aa894f0d3624a44d29173129505266fb840f1be104ae0a48949025505267128d9f01d61ea2095c1ad025637547a49043208e03ac4a38955081e189481c84c312a504ae0958dfb1f1e03ac8b9816882570ba407b89471f0e03ac6fa40f785d21bfa03bc065009609a40d680690a6a32bc6ab8ce51b1e338403b8d810906365493386fe80ef14d46578065199a00ac02582691aae0e5c6c8811100ee433c6ca40778a6a32bc68e804b04d2355c12d834922fe0e5c03b833d0cfe04fc319892280ef074c31f8d2d0c120b741bd8149128d01a686b917e809b01dc7c5404b8a6a32bc20a806504fa0e241c3838106ca4b0c020853523ee32bc186804b025201a468e9183199a0f8c026406980ca09f40258389070e0e041b292c3008214d48fb8397061a01a47c58dbb1dba3a4c01281ef010a03dc3c28bab05e6067c365834306c6122c247868c81ef12147bd83c525863a4c023800d021a464a034c06902563b2a034c12900d236a414086b9009901a609480eb009a0a04787848b081e315a026c94512e625b44be93990f9e1f4c3d6877305d60ae435886b712ed012e032827d070e4b0c020853523ee0d24657839700d2012c6728e0b1c4a380c6cf82810e4a43bc129404b80ca09f41c4838707024b0c020853523ee0d248bf8221195e0c3407b8b99172a341468e8cf72306333429e82530f121e04101804b009a0f8c4a2897312fa06240c28b83273103de07b840d1e0903de03292c3008214d48fb8349072e03dc6dd81a51ef6103c23e8f80834b4b0c74980470a7a0214013917f04420f140888729081a326a07bc0f70257103476040f785021c943c1878b04a618046f486b90be225e2034ce7d1b223e2c7658f0f1bee009c02380eb03da0a04042894512da227c129812b01ed019629a8caf258645fc020839704ea09ac8fb80c323b2019473e8d9120863e2c7658f0f004e011c0f680bb0862180484980690786022495d8337087e1e340d790af001901961cb92c30a6a32bc061826b04ea010405d917300c904c6010810382fa03a61658628813b009c023853d176501de68e840f1f0101968fb8349086218040328d1d1c4a3b747498f67004e07bc02383c3011246143c6800d081e04447c0847d1ef50196218834900ca01a6931813e80cb355c77c8ead203e040c3924063872e41b421090110f86221c4e281cd00c62c5c37681e100ca026401d8daf256e438c1789257183d01964108eff1bb6)) (q (ReplayFast.packedGroup 6 0x1ed40968b2c860314d4924871500f2201402a8c810b8232d217dd2f922fe0a540fa820d192d0bb6096820a838f071c2d541a3838e068a16ac1c7082d016e0e3805a823b071c08e42c9838e163a162c1c70d5d0a5e0e386128513071c6944287838e161a11ac1c70b5108b60e3930a8457071c3034227881e4e6a103c61b0c7507ee89e917f001e0b220c6c1db2415062e4fc8ad70ba505f60be858519a505f6117822319a1043616e82df0115032e09682bb021a28d2008c011019505e63dd91f082e70cc4a204133846e07d40f98198821b0aec1b687b081bf21ac2ad91dc817b07940b99283017a06b2065c01d1e9902de8a982b7261902d648789b0814326bc55840838f1e18e435286a108f500261108593010602dc05a802d0196002411380a104ee46342f6900d04d233a2050c0830012089c05b851b019602d41108db7014246348ba87e10fba1f6c3a3884f108e062c54491df19a22f4c67940a1810600241188917014202da004c0cb016a02dc0418cf50446245c06f800924ea02861e78de4801336dc67a802d013208848ba87d90fc21dfc3af874701422a248ef92b719c646fc0098a1d0146001c004829f055a04dc88582dd09ee34ac10382f321b102868ba87db108e1f7442787e10e8e1f643bf802d0442220c086912f0f720b7c67182ad054213dc69591670142140c00390e105e6081a06fc083019633d405a80b704ee46348ba87d910762dfc1348d02819702dc05a802d010608bc11980eb044a245c06f8233044a03ac0658e01079e36dc0c68de51d9624048ba410d85d21af443440df84ee3b2c8ba87e10e8e4b5c1348e84819700b41108c1b23be3b2c54491750fc21f6c3a3884725ae3a141348db7225e17bc75f40b5816a02de0418221016e08cc112917f1d6502de0418221016e089c8bf8cf0816f08848bf8d62816b020c11080cb026636dc08680b51996338c13c91df231a2a24135895d24de340a05ac083026636dc1108231044e245c65c8cd104f2037c4ae826b231a488c05580b7016a17b48ec93748267020c099822704ea32e2099c2751995043606580830442043466582790076463495b8a8904d61af49478d02821b032c041851b044e2de465c87db04f2211c135918d226e33a2065c0830442463c119822504f200ec13a8eab1d964adc1358a891d0a1af449385831d2e25742fe8e0081070884041917f1d1605f40658db904f209d4135803b1f16437c76d92b70b0605e461886bd12ba17f44a640cb82fa020c11080cb122e45fc0868de51f15043608690df010605f47488047044245fc74580290a3e45d43ec87e10fba1f6c3bf875f0e8e213c42383710266253401e916723be140c0bc86bd11061ee42d282df09ee13ec2be8f1d0c4e438408c870b05e6081c0fd80ed0f2107ee3a39141014504ce099818d175904360be8e91010608848bf8e8b04ee3e2c8ba87db108e1f843a387d91076147c02381ed1846309c01483bf04d23b6c89d87870b064cb48068b75135e0d2434e828703f61c1c08690fd0efa183c30482d31e39062e35e87b90b4a13ec2ae862682fb020c110917f080e3a2a065c23504523a42041cd1b044233ac115891722fe020c6f28d1c8107346c1108ceb02fa347c95b803b2472008c8ef894d22fe343428d91750fb21f843ed883b0e8e211c04190df04d233ec1ab8787201a4cb496b8b751656075c0c7869d2316032c3a54083844245fc68691750fc21d1c3af87d90efe1f6c95b80230026146c29e818d06e204cc50e80a303b6001c00480830d9a0b7468390d905e6081c0c5857d05121e5c3a883ff01f1062e88583ff249e0bea0bec2211a3645fc686862302fa25340c58013007648e414b8d1d22ea08b43ed84fb0c12183430588471a0e345416983490f0e33ec1a987b921bd0a5e68d822119d608ac48b8261a2fe3792116cd1b0c4605f44a6818b007648e41108ceb22fe34341df853d22ea1f643ee87db24e6213c423822c831708848bf8d0d03ee14bc68e818b197609ac13a8cfb252a437a0c5c22119d6346c0fb852f1a3a45fc68683bf0a7a45d43ec87dd0fb6213c423818b24e608b667d826921be08761748882831708840fb852f1a3a45fc68691750fb21f7442787db108e087468a84fb0c1a1ee468390df112609a41a4878719f505f61108d1b22fe34340bc8c1b1a3a05f491c91750fb21f743ed884f108e087468a84810315087668d851919d614f43058bf119f609a486f86bd0c4e15742d2418b844245fc321417d983609ac13a895d247505e668f923d1d29036606c8199041a162207ec2370bf207da00acf4f05aa477c01e8fd501fa09b413582691bb2402c00a83a5045a30f46ae810524f603ac75881791f4a0b5c17a8983007225fa0bcd1df007a14cc30c91050406436a07ecfd523be088477e80fd002a402c13a82771bb241740bc8d5d22c203ac44589cf1d6209fc5db905b07f6412402e854f17d2062c30c9105069232620bcc24725ca416c1008eb081fb3bf47ea91df044203f4805827504ee376482e8c3d24f6091c7588d5d008e0a040cf82f305ea436c7d240fd8bc23bf47ea91df007a0d941d2817d1f4a0d2c16b80fd043a242c0bc8af2843b08745798aa90fd6079c90f40fd807a00e45418af314e22e441ad932f01fa2bda0bed1df007a14cc30c90db0232) (ReplayFast.packedGroup 6 0x3c46644137891604dc244808a826f091c0b180cb091204dc2b2856908fa1aa41cc8f751ed2091479b815506fe116c50c43998b7604dc21e85650ad21aa407890992122131c1228ff5018609d4521902c826f10c44ad40cb848e122c244813701960e6c6694137848e15b461a8d1e819716ec2b68247019610c423e8137048a17841cc8d15073715b461a439991f2210c403860b106620fc1738d36826f30d468e40cb82c6091c2dd80cb1a3a0f8c66640cb8912058c24582470bc20e64065824508fa360c66f8d3b11f2063c17388768197122c09b8245019504de66980ef19b9032e065813707350b0e5de873d17c104de015818f0d76147416182e7194a34c41348cfc81970444015818f026e1d74432839b0d76032a1cdcd1f01de35fa1ccc48b196e333c122847d197a3314173883282c716ec2b682470732488c38f8819008a08547318d1d091212f468f942f0d76058c6874399873216ec24482450ada488c91a86d5146e2c1a1ccc5bb24461224490823b048a11f4245856d139622ec1dc898f07320e6c4d6439987460e641928fcf1d4a3fe4722826904ea011c08880271de631cc6e643b9a44616ec24489210ada272c122848b0daa488c2f085a51096263c3a28f9104ea0ee41958940877336ac43f8e1087330d940b0816886ff16ec40c437b9d4237247ff8eef11163cc21b8c03304a2068c09e436d848e122412485250d0243e21b1c52107a10d767d1854085532bbc154912086b7096c53843578da2011413a844086a727544e9832513a10c3e1878fee85fb063c70d4005800a0bf21a8c005106d0d3600287c4837f00140df434b800a178a19fc00521f90bae00292ae840b00143754151800a20e208dcca10bf501f66f385ed1bd101ee1408b9a800b01f400282050912236a002c07b000a22e204ec54502a2134a002c3cf013a001403e85250a8a1a042b791b11371027604e820505d6236a04ec09d02350cc612582f1a112223a08dc8d111a6046c24f88cc82370bc413c811a85e3046c46e826b1192231428d82570bda2ea2102c07b1171027620388d080f70cc446d807b0236233c27284350862081446288c30fde31d203dc07b05e2027446d4005800a22f2178c07b0806046c002807d09ca138446888bd0a4a151413a91e72526000c41a88d311ba232c0f38af7074a056c507842b1415001600288db05e20fbc46942f1800a236c1f6833e800b0014102c07d09062302002c20511720014175c48900f909ce11d91c2800b001446d420585d6202c3f888090fca001408d84e5040a10d446288cf086231d4461420584e62fac1fc83f71702081462c42eb800a01f48ff807b091e236a002c3eb000a1f64393880723fe0bc2002c4e109c60bac2338465000a13d41e842f187da0bc419fd1e711a10bc613983ef16e22db417883ed17250bc693d807c85d720243f2827307de0f3c03e83ed05d60bc45c98b710a4a1a042a391c3236215ba178c3ed10121f94139807d119a4c3c46842eb971a2fcc1028ca281cf2d3c073411b85e2231417582f1118a233c08d88c7005a13840c984db105a1d1c999826d11910bc608d83cf2421046e463807d11b6123c03d807d09c2120c467926111810276247807d917e01f4462851d05e2231c467833f11b630ac5ce88c1104620a43f187dd08320f4488d88c3005201ec04888d30006046c04e433f85e2231c467807d118a22fc2188b6911850bc645f807d118a0bc446088cf0d760cfc46d834b090a01ea1a5c6bb1e2e20a4424821911920d2c174826910690d2e35d8f1710522124415886511e621f2198c40311a210148f388d285e330ac467427389ca138c1ec407d80fa0bc413988bf118e230c46d8521066101f61788273117e231c46188cf09c201f43f9880d10520d2c916807a8697121428a88c085e309cc45f88c705e210bc46d42f1919e0bc419fc4e113262e3a198c07d0fda4caa180c3a506fd0bee260871b14c509ce45f827309c210cc46488c3119e107c3f9882909b20bc635f82eb84ee20d215cd0d10572100c84542b985720fe41fb8d628573356c82642159796398a108c625025a022a0f7c55b0b2e346a0d5c553001105266c792b51a3101160a48044829f2ae488b40cb8a3a226a022c5c12492032c1e991bd0e2a1b4c3538535192e48bc3b092f90d4607bc10881ab048a492497c87150a6a325c91783d30ec21b4c8de86a30d4e07bc1088551100a0f5417881ab061a088436d88010a6e0d9417981a50d66296c13a826905f6053c15c8893042a125453891b325e212f4a318bc5168a01ac40a8813008a1eac3de886b05d6452c450812d149d053e54792891782240c0a7842507c10856449821506624a8c5ba830110963dd468f8f7d1b790cc668e8f73081a3e2a180d2a316ea210c425877f0e8a0cc43a683011d190cc668d8bf11a290c063a6913b1b45085667d8edb081a3b5a0f7c34700fe284c0d585470a9e0854178850f073106ae6488305003a08b2065c76107a60c049178a05068614d492488010e2a1acc8bf85c124c60d4436992f9192e0d94134826508ea14dc17d83310aa615140d580cb14e106ae79b8f351da23c9c789851d0c1a07bc2c181aa819706944c892f12366192425d9373165a032c1814331940a0d0c12581f90a9e0e6453881a513224bc48d984bb10f2))) (q (q (ReplayFast.packedGroup 6 0x3d3a253c76d0dc6321c0cec545094d02a67a7841f1c36046479591930a8212047b58f6f0c16141c86a88650fbe2e3c6d88003033a02a22a0c55301fd107e20f85928a6f042c746404d8a2a3dd46d8802b02523dbc29b8aaf1e7e06b435f80f70db614bc0268caf048a3dc428c8c4b1ed611f43f345379ede3dd46d8802b23d645fc122850704d209dc7b88f730a2e329476b4515891212466f2844086833d3c7b591e71a263dd429083410dc611fe29483fb8a8a114a1a0c65f0d160d0479541f982163a3411d87e71ee2344c186812907f63d6c2078f6d09121294188410b9e320b64087822105ea07e4689802702aa042c95041f9848e0c340fc824b0583090c79582471ee208e47468f19092214cc7b7847f0ec23a347958f1905ea043c16c80c518aa18fc33485f50c12185c7b68af105823dac24487a516f63d3c3ae84d70df111fe7468f2b1e320bd416c8639018a19a47b684891e9e11fc7b5861117121e92248c21f1ee9107e12185151e550d5e7b78f2b0a661d849768801083e0d5c79f82e303221242201c4031e9d145612382431ede1d8409481e103a620041ab91f31e7e0b8c0c88d9a8a0f1afc35d8f3f04ee3dca16bc2d70a0e3f3416c87188a0f0b7417181d31f2d0b5e0be820b05ae074c71745018a46114a27cca47220210247ec422d8dde1bd437d8b17045913be17282e3011513960f386992002488223acc9d264906f623a81bd1fad11d67f684f9220106f62268fed09f23fec2728d3d07e620147f0418189de060423a85d5037a1a4227cc4e51a7a448c12391fa89df016423a44e589ca3fec2778fe10a8a448c27ac76108a513be1fa8fec89cb10347f644e3877a2dba17ec2fd1b611386283850108a504de09b899889b71c343848b6489b3287c03589c6899f45148b644cd899e466c26644cb8dda13ba264c74f1f090c4670d8f2b1ee2344c7ba862f1ed5061e5098187062112a6166861d05a111ee7358fef212e35e4851862f214d114e2ba80cb0add113e5fb845f01f5036e81586bb204d0166227845300b2053406d44758a4e50c4909856e82171dfc08584f90e9911a68608610883b32040d68601095610747f98ff1176a3cac2f6804514cd1076640860108d2122420e8fcd08123f22234c6db0202299c22c845f14c2041c4aa441d9902180420e8489008a11a486e80ef14ce25440f38a5706ea2912234cf3308123cba20ecdcd1b96370c6e48dab0bda1b0453384090db612246e342c382220b0a18dc53d03dd07b6015818f058505f671d84a91c6a05f46cc81ed086238e20f6c4a91c6a0c6c0f68c7d083a38fa0f6c4a91c6a07b404584891c7e0c6c20ec4a91c6a32042058cd483db390423184a91c6a0c6c293817d1b32188c3058495086a39142c0851d0d7607b420e85e10196167c2ba88490cbe318220ec4c30add07b618d817d1b3212a471a85370a8e10740f68dfe86373844254831b1c6905f62548e3502fa0c6c708417d82fa33542548c811c6905f62548e3502fa10bc23d8e431c2203b472285ef1c822c9c2348e110bde03b47208b271c66009428e86bb0e6209a470444699c66022c234840b1c7d05f604c8e39087a16ec708808714aa1cf43bf883b08f6390c03082b71bfe05f4023847504da3822254c4a908023352260c545050910762188e41083a38e2254c3ff23ce390a18dc4a919aa165c18d84a919aa390c71d83f3100a38da18dc4a919aa390c71d85f101c6164c2608e45085e09b471c8e09047237fc140831b0f45130671d80bb081238fc23e8e3d0912022c0718d990c160f1428b85f11c822c9c32886bb1c66210c424884f0c4e155413492731c1112a6721847b881a38ea23acc2105024e9a234c6810bba0a1406582c521d90a1614280cb137102e605c92bc82fb05f466a82251bfd062e294917f031504de09b84012329119e18681f304722c82232c5bb083110fe7c786631f1510ae57d832b166d108685286bd214d05d61078174880b051c0ed806b0809107e06585b70bfe18f43b344198196180220bc6ab2321101622d869e87db2c0444c89fc87d71d8458441ef8a3a158c41e884711f101b632f85e1044215dc156806d03dd0f8e2c98d1a87bb17c42f78df687b325444e489a9127a30144dd43c3a46a0d1a1dcc3ef1c2d0e8611b8a0887370e6c20284031b210e6e836840f1ac90e666608ddf07f2332a1bfc54d07ba11c4010437b8c6e3242065c0cb244908561ab92ec82c73494526899c8197032c8d84137a0be41441fa8d6681970dfc065848b048e15b409b848908fa058c61a8d1882c708ec12284310ada30d47108f651d1e3ddc7c48f3107860444173885b011209ac76c4137848e032c63b85bb087a2b7464a85690ada159411092230bc2091423e823b0082122409b837b0e3e48d427785ad1c522fda09bd1bb18de025431088a90515032e2b685bb0aca032c1bf81370e3e12f410a83df1ec104de09b86bb0b760e6c56e8c9501320e6431189210196058c2b6806b246a491c1d08a1513ae288c50d89f70e1a064422d9232873711f409b85bb02c6032c03b8399048e17841cd883305ce091423940778d7201da1cdc0cb02c615b438f82151b6603b47b5439988fa16ec09b848b0ada17841cc8431186a38747128e190d7614742c084c70b3e2f7442543998196058c24581c98392) (ReplayFast.packedGroup 6 0x2e691a816515422a4c05c82a514ee03544ca40b981ae02e402280fe81732a4c0b28aa1032e278c5529327096607fc05c896881af0594550845f08b225a406b8a9682cb05949238a2c82cb2a4c0ec8aa506ee05920ecca9324c62a341b481658746488c4b49225096612f44f1807f02ca439c15441659536051c9118aa7248e28b44b4840502ca2a5c18692ff23022a7c4ff81d9016601145524197832e278a0ecd1890fa61f241bb81d909ae300490688e10b32104c04c843c832f28b45498aa5032e25a45508363152e11641b680d514ed0db61bb922b054a16648c487d301761ffc9e9843c86c72a4c0cb80d712d1065e550837700d6117c0cb88b30fa62a5c3a887c925fe106c54f8a77241a104c36e41ff81c6265488c845f00d622140dd81fe86af37744f043418816346a19fc1df03b62842161c9d506462962160c1cf1bad01663488058842742ec26441ef8ca6247208bcf931fb9042e6e686bb1b9102b665480371699023687681768037032c00d40519826164a026c62527c500de58c9177190202343008117015a122419f8c81009a02b4245808d00a2107429a811723f6042c640803709864c9488e82130681042e2618a0480a302b4244848b022e0cfc640808d0c020134033843108fa127c135810b05260144992410b84161b6c0538a71020232cc173810b20823abc81990211df6131c1408ade809b122c0268f471e463d2c33183ea822f02ec08b833f015a11f404691e90dda4cbc2688c6f04f9045e046843c815b30dc08b80ad089a094208bc037011a3204056848f1ac2127c02b8485002e31ec2c9822103de01cc00c9193022e48948f086ef0de2119c4d882c083df40dc81c9035207614ec7a185ed03dd02b619f808d006e0b0c02b8d5f07c24d041bf8357015a079c502841c86af2014161434188ce4a7c8fc42c3893e320404680370c02019c91a844d188613a4785911d0dde247407d82c2867f0cfc2188037193a02ec03c433f806e023464085350c022c6424f833f091610f420e842508463244261923500ce03ea19fc44d09d613a440282f9838a4742046c5bb0a5a00dc0468761246a1134274859300a6201488e8cc70dde1bc425780b5195e119c161c1bd05832dbc791408d886a10bc245847d058212f491a84c3190216cc2968037011a038c13692bd11f62f941108caf093e32445028fcd1d363f047728f230be206da160c20b204e374480e8511204600ac161408d8916058423e8489190216cc2dd842f086a14b401b8761246a1334992808d00a601548868a051f9a3f2c7e384ab1f863c8c2f88a64850b1134992421f818a27f45808a53161505ee1b6927e82ef1494229410b82f61b1a054c21f0152344c1428f7102ee103c7b640a981fe042c7ba82851ee214c40548e1b195e0d5c160428581fe0a146408d12850b042c7ba80ff0a6205dc7b683f91eb6151427a421fa2fe03fa085c62302ee3db407f80410216344c1428bf5043d0a160bb8f6d0152386c795866505ce07863b080c4821702a40bb91e716321a4c0f040ff82ee11bc08540a9868214d48b38221073a0d8c74682851ee603fc7ba80a91a2605dc7b68c19090a3dac7b7860b0a0e468442e88610efe211c1fc8f5b081e3dc494985451e56114c43d85a509ee15ec2bf857d0e9a302c17c8703067d0e7607f8f7502ee3db433286611e564a4c7b84363868214d407f8f75050a3dcc0bb8f6d22f63cac3328bb70d26031417283631e7d0d0608580a982ee3db48f38f710806123c0d08f2b23ce3dc41428f7302ee3db47ba866106820b6c1728f191e7e02a41b1c2691dae12147b588eb1edd0d060bb8f6d23ce3dc47ba8661061a21ca142c28523ce09dc79f80ff1eea0a149498f2b05ca05dc912852f1eda344c3b683f9090a3d6c7b78c5b085e3dac2a28f63098e15bc36b86a916210a160bb8f6d01fe3dd47b8866104ee3cfc1428f2b06231a4c65842858a5e05dc7b68caf081e344a07fc285091e03fa142c48f02ee20c43b6421f881e3dc207fc17701fd042e0bb876c809b013423e810a82ef087c1a0810b9c360c440bb8eb71ee2032c11d82451d1a3cac142810a868312040264311809a11f402681771d6e3dc43718529094a242417ec0b315ad087e23e804c83f314cc91f404d82ee01347ba84890a663adc7b88681043e0a0c0bb804d1eea123470d821f1e56122475b8f710476032c14281f8843f05dc0268f7509123adc7b88245043d01367b5862302ee344c0268f4f1d6e00a47b883411c364a4c795860b0c461efc22082771e7e0b941b1404d9ed6182c0bb8d130916010470d8f6f004e04440268bf51e560b9c0aa8811026a131c3ae8f6310ca10bc43e8f72809b05dc689848b1c36009c7b786231ed63dc41888519009a4b3413a8f3e809b3dbc70d82fd00990d8e7ba8f4f0a42316c3978362843f14cc91f851482ef068479581771c36479c7b8839d1e32107c7ba821f093e3a3220fcf2b02ee386c1ce8533006a07dc9728536873b05dc20f8e1a82ef479c7b8848d1eea12042458f6b1e9e06847958663093e3a340bb80a91e310a16795852923ce1b8c25385291e9e15148f3828508a606bc6898f750cbe1a1c7b58341005214843058e1b007a046492990e1073a0d240cc850d0a92177c7b184430a8218ac17288711e7e09a476b4541908a)) (q (ReplayFast.packedGroup 6 0x10bc18791fb04d2106405481ad2892437452241ed8e86213c6408ff11fea05f429a80411b8a08647f9842f1fde3fa40f68feb08fa06f45e483f71f2a3f7c58d861f024a357c16842198e8e21343a1884f19023fc47fa85191fde1aec10c8eeb091a13ec31682692891123696980a8890313a427586ef281111be38882e705b6383a234c1b30ba229221a9ca05037908f61c8823c829727fc0a5417182e22af490d817116490aae34989a123650a76155922305390436809810d00020ba471642c39b360d4c19582c2829f4bb462a814e88c3102c1fc8fde88ab13a427584478dde5152216c63f0b9618541af44258cda2dcc59743d9834609145a5422b807a08aa0bdc1cb038a132c268414f8bea2812048c17b038e032c2448441086e024434084e1029e10b421282c510a90ace223845908b60f620a7c17b01961a045dc82b30a4a053c38a8bf8888f268c5648b35036a282a212c68102f6032c5fc441f8a1e02a20bdc17b0d021494244857703460a0a20ecd5d02aa396a1fec3fd1a7212240de83f11a6a30dc1cc43fd9a7234cc1fe83e9037a130469a41ed822207b2201ca0501810e3e2db87130c0617342e7838f0c6205da1c7c71327ee180a1a3c7050ac231fa185d05317b23ac2138d0c9068d03862dd80e084c309c4a0a423d8b9600da070c2610486105420180e1047a1224993428f8416374480e902709fa408a11ec40304c214ac0e3846101c2170491a842f091e120c2448c3709d613a497690ed068607040e181c50dde1bc41e98c39047a4454185838f041e00846338391051d100e91a8b1c87f7330c0c98d78874f0a9c05442ed86f20bb21ccc52707f50dc60f5915086af157c4f843479a9a40a42078d50850f2ee41ee915c838f032c2e08bf90cfa159c33b82870d02071c2928c78838f032c34181c707310ce60d78893141a30520cac08108a9020e0ca8715010623b454c4083a4ca06541ab89e1100228ac022922f093a0ce405c84c30b82020a19cca910672294a0cad26512ce2a8c91a8761152202e40ca8a9926f60d1a0cacaa3032a039c25e8a9d264e135c51543478ee22a020cad26512ce0d1c0ca80c31455065691a8a910ec202e4386926512ce0d1c04c89e1032a2a021a3c59318ed0ce61b98a8080fb50e4075807c8297052c11c930c806300c4232814a80ab0d1c596403182564c340188497263201540958a71261a44742da920108da194c01a849f123900c619c803106bb09b42204339829604ac9868cc703e244b202ac3390b8616d2018c12b261a447401883390b6a0d7424b859308ca01e402a82751eaa13921aed30d025600c403c8055198e100c1ae827504d609e41d3849723c618041b88a70880704ac001435d9162303c1ae4371a61a0b8c0d085b486bb22c472c83f31cb90d1e1ae8c5282e3431c56182a3133d04ae05d930d00a22ff4095414b8b264c32095d30d093e0d1c924930d25ee0ef4095817102963e9a1a3cc4f0b690ce60d0930c8347215c06583470a52032c59c89071d0d02ae663837080df0e74786401b8b26090c8f3849f00123e3c7678035003615640378b410fd630fc38e833900f2331c13a82690702464c14480571bf63c440458001211a0214015810f034501be00d85930486127c01a840303de01bc88e80ab27e9100e7c785930486479c00d8753200e100c501401b8b26090c8038f8f23ce0ef400d9347080742f4856437b950609741bd43e19956111a1eec5450a010ad62a1850082b30f8429a81591b9632bc66592c31b4a36e48bf8221091211f42458df91be637b46ce8027080637dc28e86bb259a374c1348da705022dd442687a11bce03c41ee82b488070f842458d9d1be612242128df887c314d40ac8dcb195e332c20e8dee82b3100c6f7841f1bf2123c6ce815908de0f8448981ad13a10f8623784031bde107c6fc848f1b3a05642418ded22fe0f8466582391b4a14d46dc82691b4e0a042408215018a36fc17a84b508d112062eb89e688df107c6fc848f1b3a100c1f08ccb0a6a0b8c16c80371b7e30dc10a441f880637bc1f08ccb061a188c33283110d2600dc062827704d20b9c6fb8da71b3a14742428df31bda1aec3058c888807122423e8df9091637b42018df31b3a107c212c2770b82374c48981ad01ed107e6dc8df710660f746f343e1883a37bc245848908fa36746fc8ded004e0554173860b02220f8220ec40b1bcd106e6388a04880b0c4c49e440385ce122c6ce43e188fa37cc6f6813510221d7426388651bc221f42178df6862312cc3118665062103f607e800f175d0f2625e932684a30944659439f865602e21cec58325a6095c42143998d062fe21b1c5bd06c5036e06d902c86ff11948bf436f85d2383a1b6c10d18bd0da61b48f9f05d200021b4c2dd24f10d8e580836b15e90d2e35d916e86070de429c42cb896e1012154c70b229d07c600781f084a313bc539422d8e1e136a0b8c1e502e107fe29482ca82e707740b940e7897a039a0ecc1830d89073e1cf8850807300f401c41a38a7e4a9a0cbc5e9069505d61cc865682cb35cc566411d8e360f22019c5bb0b2606848da880104a201540d191a3091a015c66380330916479c13691e3023a05d44108a5f140a27bc8888a7123664bc4053836f26860c0a08ec4a9045a4a3207fc2770769035e0e181cf0239) (q (ReplayFast.packedGroup 6 0x8a024c00d0152319404182331ab9008e05480a1187a4174011822120b601241d183bd046e3ac405280691df9029612a82570f3101be3f583b7076a111c9104049804602a40508c3d20ba416c0438a71014a402c13a82691bb23bf40378fd50092357407589a906464bc2037c243046e35740378eb0814b008c054808714e2416c050905d0a2e30f400a8fd5046e3ac4220826b1dfa095c2c1828110862b3c1ba85a08143008c82d8087015203847ea827720160284538801585ca0b8c82f80151cb5028613b80e11faa021c0548b5701fe1fac1db81c324421bbc183803903a6396c96e905e8047416c006808701523194504850f1aba3ac400483a30a7a020c61e804704f209b46ec8efd01d62772006c0a9001a008c05080a520b6489c61e8083046606ac46f8d5c814b02a4043800d0046029406885d301424e547ea804f1fa503460118592814b068c01185930166008c0069215001e008c89e40a18046003407080310a4602842d781cf031102860708023001a021c05483bd0a1d008e01882470045012605488df04ee091c13a82691d62417482d8dd904023bf2011c00d0062032c01182451faa174c027808701521dac024841c809f021c048905f05ce396c024c0030881008e01880cb2092357411080e11faa02a415b827904da09dc7588dd91dfa402c07583a5009d0036052800d048a00c2006c0d1014a0384054800d20b6489c050400da092012405283c1010e02a489e850b25260f6400780231bb2396c82f80eb0086256445182251d6203f433a8fa501a6043c3d2800d0e8a021477e826911aa028a021c3d920be4a4c72d850b1bb2038482e82e105d23e9480580fd04d2010c77e40a5810e02a47ea80a5021637640808d5d045e03ac0188fd5228e10744954101814a02a401a8195227a304408041959faa02a4111849f1d61042e7ea8087015209ac13a803b0006402c4858e5b074a0b8c53f8231227a416a080d227187a020a052cfd5122a09fc82480a9044207cc0fa80310476091c758801106f635740238bfb0f0a1e0c39d878b0f3a029413591e30526223414a830b039611e2052c087015237648b080eb014a01c2069c2f305fe152c7d240d18b263572052c2b106320c8c4bf4087810e1052050cc3d0466020a043c087244602a402885930472479c7ea8eb1187a028413582751dfa4d3480581e705020e9456740a1810e02a48f38c3d20b6164c11c8eb103ea01447ea905d1bb24fd41008efd166609a488681e723b5021e07180a901c209e413682771faa04149fa92bd1dfa402c0f3823904420e94758934d009e0a044f69049155631a41898ab480df03ac36740439d62160c042824d013202a495e80eb044a135414090490752255a00dc2e1037d002e00584c30035002e6409227093e14d417c8caf008248d4021806f010e002c13e842f0b6630ec502400b80de14d400d848b0086058401b9235093e08f402090f306be010c17c8037246a320400d848b02c208f487985cb069210c40378435010e13bc054800b036602840c88c8f087e29a2050c2132106116c4e440878a6a006c2458161006e320424f847d05f208f46578041010e10d421890f3020206542e58199014e3cd47988ed11e524a8c52840878a6a006c2458161006e127c23e82f9047a32bc020827d085e17041af8f9121ed01be00d848b0086058401b923505f202ec2c9827d0b82016e2e589190dda47a2021d2351902006c24f853509160be411e8caf008209dc13a84bd008a164c029804301a60a3499791e903d20344377805b08ce021c32d90dd00de3ff4922900316fa4012037c3f31d3a3f941ce8ee88087164c022827504ee48d417c9325100a331c02181f100de28dc9a3830908be0e9a037c01b093e14d4245847d05f208f46578c8102fa065404383c502220294015806f01423bc41f98ee880df05f4922818f00dd02966d58dcf0216029a037c06f1e61021e29a801b091632bc0be823d061e021c6e281ed005602920cace9f1fee3fe4776839d1e5901be7ff8ea1073a3bba00dc44d0082014c2c98465050a127c29a8caf043206f4640823d0d260be4402912d198e07c400d84f10b664434227401b998e164c24f82ab032a3e0c76490b700de006a155c003015609f20cac195216a3dfc73a8f091d8a17bc1738bd0832b198c96e8b09032a387a142cc81093e14d46578219037a08f434982f9134242747808ebb214202a41ce909f018a09dc172803684330a142c9848d246a0be411e8535195e32048968cc703e2086415580a88433164c17c8285198e14d46578c81225a07c4402848d246a08f43498c4316de112410c8b08850b164c0398284891b320491344699f1a0b9c71142f9990214d4657823d05f21a4c1348469089203147c8808f264e305a234c2f9264e010417c8469089a4692234c26904da08f436d8c810a6a32bc17c8693093e09ac0208601087a11a42ca80951922139450242f984d200dc136826b047a14d4657847d091610f40d686db05f2079c2e5929b020e31ba234c1010956437453342f98a6a32bc11e826d04d609a424581ad0db60be4020849f006e3204300923506bf172c0cc813e85f33e44234423d891248d461b84e909d64c9c08f86ed0382074c11e910306bd086627482f909d5021e6e28c810a6a021c0428fe91dd6) (ReplayFast.packedGroup 6 0x1fc2bb80d30012454c30d832d00da2cc2069c08308b2117c4b040b38a5a48d40498435085e114423a8761050e1b7413b80a584da1d842d980e1014a0bc42a78be913fe16fc16384bd1121029661d824b0012113c2878f2308e6257a050c019029a0f92049c435264e122c13b81ac80b7035405d81050016110405d8105257a0294028849f04b2002c09580930fae014c039826d00b617c42e080b301420346083811c8167096491180e31dce02b46e58ea31fb20a045e6873d0e7e20ec3cd825305620d9c1b5924080b709b405d93f5020a4af40528051093e0964005812b18d21f5c029932f2446280c05685c1253a016a055c00b0061029613b80bb0882002c08240a180a6116405d87d706120a94083842b1415027601e811a812708849324075a2fe02ca037c1f303ea08241bd4069a72a062a029c0bb020a014c005800c80a71f5c20a8bfd0b26127c121807500a602ec8f383cf01c600c46348a051b8a3fc4016851b07a21f843a392d706ba3baa02cc5090a8e3102027caab13da04b451940498a8a134c25f84528047456440786e0800f013c0068049091601bc0348023000e00fc005848500b2409481386bb205602841258c1a80b31214005806f00d2008c247803f00fa1afc217909b1fde35e4332920307f241d418880c500b20272037c069091e40b4853807d086a12146f5842f213242440058d7f004a1ccc0374069891e024c21a8485085e01a481690a71bd642648488193098e137441187e317c601be1368f0680d3024c2178485086a008c0349025037a426c6f19095211e0b940c984c709ba208c41587e310ca085c279889a80d3024c2178485086a008c247806f134201a41888fc51fde3fc47f58dc51fd214643058193098e189c41384dc80df024c01f842f090a10d40118c81014201bc69c8fef1fd637147f480250e6609b4775406f8cca01bc05440a1a44a10bc6a683f9015240540c0809d0731024e0118007091e024c01b8d4d1f8a4094816902b1d52011c0ad86650a3a1214811860b0c4e219439d87bf1ba227649424093891e024c85080a12156103c0058d7e8143123c04980231fea428436d8c811afe056c20a87bf20322502049c48f0db6008c04981bd05ca028464084150f7e36d44c740a1837a0b9424789a110e5024e24786db0046001c04989a10d2602e4005824a8127008c6408093186e031413187bf05ca11cc4e540938cbe19941cc84611a71008e003848f01c245fc242802317de01f40498ec31d763b0475f8eb90cc214743058c5d10be21843958847015217b45df4093891e0384003917f090a008c03e800b22fe123c20a8bef000e121401180e10db600fc29a837f000609f4054843d0b2a025403280931b6a3b1c4e440938db602a40498d7f1af635e46be94390cc20c6a049c0a9081e0fe48518de720ee064c07580dd12aa024c0534023806e353481282710152008c4de407d990a1082034c03704e1001e961848f00fa00fc005853500d207dc11d87bf000e35fc20790aa800f123c01f807d0a6a01a40fb823b0016001c851840f1af1001e247807d00d2002c24280070d7e1aec815842f1f5a412a003c0a9014235347e290231ba227640ad860b004a0294432873b0e8a01c40038a54814b31745db9028814302a40378dc51fd611cc0c9860b01461d0c4278c5d176e3fc2037c2e5074a0c9c43387350f8e0cd4180815b07f501a681290a1037a426c17286bf064e219c3e387bf1bc6064c18080a8809f0034027848f2586122c242807d00de428484a860b04ee09a4034407d8cbe01f2037c06f0cbe12cc961848f00fb02844d0406f80de4b0c24784b3176e1a4a037c00b25861214050848f04ee09a413a860100de02a4082840f09b201f485590ff1fe102862938272810f149c229404f80920034043848f009e002c13b826904ea121405480a1014a35ec0ac90a91e062dfc042878d0e8a2952052c0a9001602941ce840f1af902962078d0081433afc7618eb91d823a0c330860b11d23af2043c00d0092013c005827704d209d424580a9213a3aec84f8d771b6a1b3c7804069a142426c84f88e91e01013e8a3804f00d209d412c80ab04d209dc01f852704b202a4242848f047e01bc043815b1fe637147fa8fef1dd611cc28e80251e35021e06583bd25e101be69c8d7d1afe35e46ba8d010cca23aa034c0a904ea122c12c8de3015612142459095078a3aec01f8d7704ee09a4023909f1e020a045e7819f02260bcc3658fb0809f00fc5fa402399021054245803f0732027419e8641004501268b1800c802b00f4650400d801a005402488870751010e8b985ca804712cc065946b25e212dc33d868928c611c40d8813c802b008c00680a923ce357400a8fd5048a4a4c48483a10086396c82b8eb102ae08944ed4015801a008c8f38529061a005450482fc802b02a401191e71aba08bc024905d04763ac40238069009e005482b900b02b609d41348dd922c23bf40758b7f26ca01c2034c02304763ac406591e71aba021c0548a7100d209d41348dd91dfa03ac0bf4069861a01ba024c02323ce357404380a901c209e413b8fd51bb2402c8b980eb074a00544c14023a44e003405480230092207461e404980d21244011800d20b60ea402482691faa02a480583a5002a2c042508699270501a6135800d0752))))) (q (q (q (ReplayFast.packedGroup 6 0x11b2139c033137d098e019922084b300cc90040a78066029a12bc033093509560198a28827f00cc09f425380660cca0b4c03302d1076601981d8848300cc457423d806609ea119c033132908c60198492845f00cc60f42258066143a111c033132108660198a70842f00cc51b42158066518a109c03325e1080601991b283fb00cc9c241fb80662c220f6c033217d07a6019893c83cf00cc4b841d38066225a0e7c0331129071e0198980838b00cc4c741bf8066260a0dbc03312fd06c60198986835700cc49741a38066258a0d0c03312b1067e0198942832b00cc499418b806625da0c4c03312890616019896c830300cc4be417f806625ca0b0c033136d056e0198936829b00cc4a0412b806626ea08ec0331309046e019898a822700cc495410f806625d2085c0331259041e019897a820b00cc4a34101806624e207fc033126103f6019893e81df00cc4b540ed8066272a071c0331295036e019895081ab00cc49440d18066254a065c033139102ee0198978815700cc49a409f806626aa04dc0331359026601989c080ff00cc4c4407b806624ea03cc033138501d64d3803380661052039c81f0959015e38d8655250e071448683cd0ad62ffa01ac033006a01e402b807f048e02aa034d2f108da518c25b81bc80b728145b781bc80a701a46ab80e11a6216ec04c805b00e6014c6918d4d04f2026c048807b020a01b2034c599013201cc0298d231a9a01a469880750476032c67782f5013e45cc4408a02813f14a4270847f0bea329c80b8aed0912122c12840758a52027c03a8c95189a061204fc083056e0f1a034c245034601a204dc20b07c20b644fe40739a9a01cc04f405ba52634c4294803d00a6348c6a6826d04f2342c15b805b19fe276404b8cef00da0a0417a8ca7075225ba029cd4d00a6026c04fc0030be2342a04dc05300e7353468585ef1aae016c0368ca70ec20f72029c05300e602649498d310f5e032c08289d9131610144cb803913520c8c49e409980a602643ca407380a600f48bf913d0f29014e02987950136014c0018d4d00e6355c2f5820b22fe106423e84890db6354c0b08d4f1ab21aec4198c6d14cd026e029827080e7014c6a68d0b00b601b43ca40539a9a014c0398d0b00f6016c036407b81c234c41058d5905ce16ec685805b04da09e415b8cff13b2329c6778281075225b2039c0530b76038404881c707c2342c28592bd09e2124a029cd571a9a354c0298d470082342c03985ef1a9e026c2188d4b098e142c11d8cef04d601ec67f409b8a52026a039c0531a8e355c6a6820b1a1617bc039409b99c206b408289d912a2032c0fb407380822fd46988d531aae120c6ac86db0d760b9c8bf80cb1629014e6ab8d4d079e31242208d0b0bde40341358cfe80a30e3c91340379f163e3435d8f84806702ec029805b23ce01440058b2900a2002c8f38031093e164c03993f5077a31a40688a048037103c001d227006600dc001904504e2122401940038136082c00d8033006e355481480031ba603b4071806d20863f3417388f52079026e01980370133122c1384085985e44ea001c0e3205200cc03680371aaa006c7e68003041605547a3806701e224f2036c5bb00d900ce0429043006609e46e940338066026421c40339e8e40a4042904301c610cc6e9903d01de09b477b89b50f2a00c42c9803304720ea40d691ed28a23aaa042c79501aa1664033900f0a3e038c0428ef704fa44c4001884b04161f7c5b540859e8e489c2cc80670f2a08e40fa803500363f3481480e304d6374c21d8b3301fe03bc04a8c91080a265a00dc0e3010a374c001809b201e006c8228bd50f29026e0428dd301c240a4071803722fe4b0c1bf8d5504423d1c033826b1d5603c477b8281036e25e41d4901a810b40a404281a10f2a122c8644085810a41145ea8795205202148228bd51aaa03b410580e10132038c1bf8067122606b44a840858416038404c80e30c46036c00d902f201e00dc8bf837f1aaa3d1c07f8369112606bc0998337122606b404d401b841631141df802f0a42446c3ec8101013e3f340708243208603f46e9808500363e7c9138067014a00240414085995e13fc07090430486036c817883b010a2ec49968583069209fc44992171f3e07f475540ffa052038c07f8f4681fb03f48214101879e1e5204fc20b006e403c88d87db108e027c6e98279208640a481e86511e8d03fe5f680ef244e262a04fc2e71e8e40a4077911b0fc21d7c3a3809f207903f61358067201a3bda06dc0db1aaa03f40d08fcc81fb03f406d8d55006e403c88d87dd109e1f643bf802f006a044430580e305ce09043ad9159063e127c755866f24d6406a07ec0e30a42147480790430b7601b481440db8eea03f406d904281fb166431186db207a1aec7a380e320520dfc03386f681c7016c7a340db81b610d46e940db813200dc2dd9029020a01b206acc65006101f603e80da8127024c6b540d38a620852059d22723ce02cc0d180cb03f502ce8f38529019616ec66d81a322fe0a0a052c23701f9025e04b858d0be9024e1138d6907ee35ea036c5c107a6002c296842f086a024c91a876104da09dc03683a907ba0292036c0b3086a024c91a876107d601b4070896504ee310c06984730c3605a44df81c70de5034e4b2844f064a01bc159406d81c2) (ReplayFast.packedGroup 6 0x115c1ea8b5e829f04dc0598b01037e052c52081d70e0e0e0c53f845d019a110c00b814f097a42cc0a980c500ae27ec10c91e50319054e25d89fa829f04dc221801701662c040df83d7063a421c06e821882974cc44fd81370886005c0598b01037e03140f281b5003e15e45558aeb15fa054c32a80c323520d5488281a68283092445b41378ec22bec0598b01018a156c0df89fb036a007c0358aab15d631c4117857707c50466373850481ef130c08f40e39a3e0ba466940d98816089a068c3d907f9006600c81f080970384025406381c2018a05bc761046502b6070839681030204028409b86ee05b204bc55b06b101e60c880f680c301844ad40498e2e112c1748794803b0a7404b801301c2007429580910912050425e807904da012203cc14b029d007603c8097003a005c2dd809b0152106c0d1409b812e00742dd80e11fea026c054809f8432029c31282008137005c04d801280f3005c00980790137190448a84bd13fd01e62dd801d058d00ce173844a803b03841de8017003a4cc403c8277006501e62dd807500da03840cf4075a68e117c10b40338b76148c5b382870866434a00ec0130986007403685bb01c200cc03a9417268e01e41ee827721f501e60708277015901d601980170b762d1c52b8b490c4a1c1497f8b4303b22842019c01708be00cc04f80e301364bfc385862500ea0764055403388be05a400b8013096616ec2cc822d034a085c25e83ab04e61f4c37292ff0ee6034403c830301f9007600984c30b7600cc00984bd003900ce0df845f16010076019801d02d2117ca0f403393fa117c0d5401d818a05cc88c87cf10de007408d806b043d007622f88a10361005e91a801d0b76005c04b81fb0566170403680130966038405b821701b2189401980ca81b33f741f4840107fe3f9c6a29355200902de2dd859908be116c19f8b5d0dca2cd200ec017012e1704036801301c202440a090ed053a12f400e83df0b69025e26180128067117c22c8160802f038413b9177006a09e400985bb002e00cc8a980b7056e122c1038511035a130c16140338b8202a4070827722ee09e429780130b7610e424580410a2206b426182ab05863f1200bc0a901c209dc8bb803504da14bc01980130b7610bc05b8339012e014410c81f30342024406c8017235a4e7465382e5026d03662c580e1163e32441454097852a0a4c008817b262d023e66983b91c29012601a80e1075e23641d481f68067004c01980910b760adc04780e1077a00d429784c3009200749ce408f81c20ef405482790a5e004c2dd848b08fa010413b842f008a06b41558251051d00ce01a82790a5e004c07080330916122423e804104ee10bc02281ad0b6648d43b0847b04da176c502919d10b100ce01a80130b76038425e80b70062092c8e7401d81c228146af80310a020ad42a38304802700740708013252e193432785be802709dc8b9826d01b216ec0ff801323ce148c5dc83dd111a08641208700802703648f382790a46007400985bb01c2072c13b82b722e6094401e809700660f74201403381b2148c070801304f216ec15b801d04ee0944047803d012e09b411f917305f600ca06cc119003a038434985bb01b2031414e82190891036608c8013006a03640e5864303ef0384028826d049d072e00e801301c201b413b8f9c81b300d406c4119806a09b41d480d9857201b4049401d853a17042dd87610a5618fc5dc8615003a004c070932709d628140e08261085a3f1403689b4803b004c07084808027004c12980e10d2a047c0a0826d077a14bc27493270dde1bc48a48a870536095c1204013835e14bc13682770026142430c801d059a12a48e281c1039608ac24a401d835e046424a401384ee16ec13681af01c20ef429782d1059e3094009801d0dea07dc13380d9082e016c5028224853b03841de42578b76038410c82a504b206f2129c7610a0203842a38454849f0bc40d0424180da02a2112c0a900da038401a91568347096410c41a1806a092a0cfc03521e904ae01a87e681df39bc1708e22817317143d392b31215026625d81bc80a301448b980b304490146028809914d602e404c82a70166020a05cc09900a2068204cc0510ec202e41c5838d07020314077829f038a04140d58705114e075404c81b1051a4962077c05101721d840628381071a061455989e7068e026455640b9853a0146059805081330ef425e824f06890146028822507160e3412b80b90132062415080da81331d8412087050c4a0ca407782a103d2066c09681d501324b8c073812a81df042c3828625033604b40ea818b25c6039c08740b98ec20904156829f0fee27cc0cd834715be039c56c405180a202cc11280830716067a028c2a3077a1d8405c82f30546014407787050c4a060c2dd881904a60694509812d25c605f40d1803d123e285c3b788ff097a11aa151c761078503be54a8a79054603ba0d1c32f03450bce91a8224833f2894153819e85c344ac05442d982e2029c10c8201017e088a108c21300aa029c10c8211040101a61098055025a0862019c03300d1016e019805a80db00cc03642c78066107a159c03312c905c60198170856300cc27142ab80660d7a152c03328d50a3601984ce850b00cc227428380660d6a0d2c033034901560198054850300cc5cf427b8066)) (q (ReplayFast.packedGroup 6 0x260228436800309ac01d82750002002c05880c30012003405981f5015a006415585cb00420834081400d8012030c0058275016645cc09f400984ea0004004802f005201241238053001a0fbc80a876108fd012600181a104724cd2014c00b00120004135803b04ea2fd411b82430092014c0018029080e3bd41ce8ea6809302cc13a803b000207d400580c3046e015a017c0b30186002c004800103ea00ec13a8049046e00bc02bd1730555012601a80b3018602c40058009000207d4135803b04ea09e43df804922e60aac09f85cb041a0064098404980a619e43b080b30416014c0aa80f103fa085c0f48f5504764312017cbf511cd00a62038062801709e40258009000209ac13a87bf0016082c7698f390b0600bc2d1814f0366019c048824721e1002e06180b104f2012c004800103ea09ac01d82750f7e02a43b0940f009212640d98029001604940d78021041e0ce419b8056809302cc02580910be61b040148191191e299c16e82e314024bbc7dc400b809629bc09b8c8e801309ac13a82790012012c005848908fa030c21880a9036601248b98057816605a422f8b49282e2c52024ced31e7a3d2c7a08f450a3a2942005c275001209ac99380a922e6002c27484eb0dda07041b085cb2186014a004c009091209ac62880b304ea45cc3df8048801302cc13a87bf001245cc024c219014e084c17680c300a90026000826b001208ec14a911f0525002613a826b000202b44c681f5007609e43df8009024e08dc12880b3047a0acc03e400981660004135801904ea02b400581f5007602c406180210752048483482ab0b9608340744001a2fe00240fc82750002142c04187bf006a0122000c0b300ee09ac00481f904ea09e43df850b014a0004045810d06d20b74017904700ae3bea03bc00904ea02dc059917300ed02de05980a5a2e608ba041c0b300a209ac13a923f045e140c05c4077816e18941404009816607e409a81410f7e09e413a850b1f220294004808300ee02a20a0d17f03f2050413c804b04d61efc0a5808b0d7a00a670385831c2a053c014803519a5053e28f814e829709e413a826b03f204d40a0804b029613ec2c18ed51dbe3b640178ada82971efc24c81b30096052c7ac851f005e053e894882e8297012c28e85fd1ea606442d3884d0f8e324c1be414184ea05042858002828309d401a83ca826b07e413a87bf026a04de62f836d06de000209ac1f904ea09ac13c8035051a48ea084c0350ed903e62a28700815b1e9c11b890a80ef012c2f590c51cca03ba025c04b006a3472025c04b00e23d5c24580a31f0101c620080a8809701c402580ad1f15012e025803521d5012e038804b1f1e02b47c580351a3a38949618e93081e3e040238519004e11f47bd8f87078a04449668f4904ea09a46dd807718e63b7207bc40d015101c60388f81006a3474051c40b015101c60598e25006a347479a8155004e028c23e84891ef63e3c0e68f8702220b9c15b813510223a4c3ab84c7008e08a439b8f6700e210c403b40a38166389479a803521d63e2c0488f8f05ce19140ce8f571a3a055429482b716c2297464381111e3e06bc7bd409da0fa028c04e90848193032407c40f39d124452068c34306a50336016840f0379028e20783f71ad902766c683f9216100b601a802b9a7200ac13480cc805700b4699806d1a8633f429a802b02fa1efc65e917f1a1211cc11085ef1116273c21e8ced04fe2edc6a08b2b07e6212c69a874517d2017405183e70306285c04e402b9a7e00b469980f71a6e03444258745005610c465e402b831e00ac52540d1805a34cc0368d4301e635140688b2b1a8103de066802d1a6601b42098275087903ce0168d3300da350c69f86511a11033669f802d1a6601b46a180530d8203cc6a2851d01ee03340be8cfd03222dd4425882b09bd033607980f702fa09ac06640f3805a34cc03680f3087a04241358cfc821300b4699806d1a8634fc02980f31a6e03446a085170d8204245d28a511a420d2469d812518d503de0168d3300da03cc3df843c81e7014c0168d33086234fc65e8193005a34cc0368d430d82137c416874708e6028a066c0531a8a0ba40168d3300da350c69f8cbd08e623d2016c0cd005a00746a140cd81ee351469f802d1a861acc0668cbd171e1f7441484df032609dc02940cd805a09e46a1402d826e033465e802d1a7e20bc3ee8829079e03cc2cc917104d2014c0c984de819b1efc1e780cd01e605040a3c26900a503361e780cc828305f46998cbd22ea1f84684874717a634e2066c17d1a6603346a2911b0fba1f6c4278847043a09d402940f39a6603cc09bcd4501ef03446a083ff1a7103ce65e8cfd1a66449c69f40cd81a21f0202bc5ed2019005e09b8443002e02cc58081bf00ae2c144fd80f7018a15e400f81b515fa2bac55584bd0caa19745aa891111c611c41694057837e052c52081d701662c0409b80cd00ae135c57f80e715fa47bc3fd876513f601ac0a380f3096e063c0af4057837e02cc580813708ba03340a7805715fa47bc3fd87e913f601ac16585ed09d9015e09b80b3160206fc0a58a4103ae1c1c1c18a7f097a015c06289fb01662c042ad81bf00d612ec00f81b52162361457581411555015e0df814b1482075c0598b01026e1174221928700ae27ec0e1821900d6) (ReplayFast.packedGroup 6 0x3c8f086ed0762065405f803701fd003e0028045029a4cc407e8625016e1c1c00784bd070e04040ca866b0c8e21ac436886302c100160029235002d00160028015055e01cc05440158746001402280630ec20314041806b002a01f40988c05006202c200ac083097600140358015079202c2018c04500c60e8c8d48134802b020c1d18109008a018c1bb9399024a1f4c25e80e7028a1f2401880ad05de118c88a40058ec206ac00280c5011601140e28707002a004c2788017042e0e4c04b804b020a05a444e84d70f9e1f2c03f886f01ce06c425c86471812048c0cb90388097025c002801509e2005c0098045038a4784059836b0d82071c92d80db009502ce00a91e10dda025c2788217002e004c06281730f961eec05980db025e0ec412681c7243a037c03f90e9036102ce00a84f1042e031404580730165025e00a9327012d037e0b987cf10de22840454097818a001400a84f1002e0d940b987cf102e01140e281050722135c03f80e7024d005600280c5008a071404580152486041426b807f097a4bfc0d8811d0b86025a00ac0c50116156c022801d0966001403981c5002e2e8c06d801506ca0dac097825b038d00562ad8707115a05cc37387d102ce1f52002c08b000a053c070859300120a340a4400581e603a400a8723018a022c02281c50e0e45cc07281b701be06141b8830d0356490c1c08105038e1a740b5855b09764774002834d02f221aa06fc0c5002a03940db864922e6022c02281c50e0e17240d58381038e0bac06f414f877a0052093d411036103ce606801481d30054921810503aa06aa00ac015002e011408280c5011601cc0e281ab042e22740a783430166041406d80e9041201140e28017180a06c425e80f3249a049c1d4414f808a071425d8c05037a12f40d84015802e03140d58217029e03a406d84bb002a06dc0d581dd0116003c1b287b6802b06ac0458c710412047400a84bd012e06c20a7c2170356005c062808b00e602cc18b407584b604ba039c1e10cbe1c2c22f8045038a01cc0d88647029e156c25a92ff00fe1a6c91a81ab002e01d446b83930bce0d42039c45f008a071432f9235097a039c00b8217264e01fc27484eb020a1bbc0e1807282c31a7417585e50d85057e2c98020828f0914004412f800209f2022c5c1008a04ae0008440824302ec0378a04817b0e241c0809e816712ec339406d806a0082007c1e52506500405a800f007a02f201bc209002b00448f086ef0de21ddc14a8299058200540d4826f070900a6097872c804302a405987e700da012c09080371a36145c0008cbb091611f42448d190052334c9528d151a3e063c01092cd028d008e2448022806f02cc3f38121015201b42068489000700dc0014121815202cc017834107b502ce059815901661db4054812b048a0482095c2f7088a3d72059c0b3023e02a42788c3708aa11fc09582f7037902ce05483bd0166130c1fa8075005502ce1de80a9098611fc03a8f26813f02cc04f415981662f9a0aac0b305b1054e059821080eb02cc03a405b8166016a0a7c0b30565052e0598170828302cc158413f81660aaa09bc0b3054904d60598362826302cc10f412b81660a12093c0b30505049605983ec824302cc8b5411f81660ada02ac0b300a9046e059827a822302cc5dc410d8166098a084c0b3238d040e0598258814f02cc05340fb81662e5a07cc0b3058903de05980fa81e302cc11840e9816608ba071c0b30445036e0598218819702cc10a40c38166084a05dc0b3040102e605993e6816f02cc0f440b181662912056c0b315d902960598ace814702cc4f9408f81662b62045c0b30235021605980da810702cc4fe407d81662c2a03cc0b315c501de05980ca80e302cc05d406981662b0a031c0b3162901860598a3880af02cc55b404981662882023c0b315c900ee0598b64806302cc586402781662b7a012c7bf01c2123c2204021806a4a94011800301c214640258ca501ee33ea001c0010046038402592a31f1a36e468d80250042388c7c2818f194a3b6c13481ad0db601e400140218042122c7bf4023804e02a401a8023081a347a011c0350152009c011802f881a102468b4023806a02a4013806d00964a8c245847d081a00b46698d151a32198c173811122b2008c43284c70eba34444528431197500a668f86bb1a31009e79980290482012c95180351a363e34245847d1c4611a47c28f79004e0d2c966815904ea000a014c0351a36028c7bf4021806a00840518d1a80431024054401986ca002c7c882e90032388c01a80f701c50066122917f001b002c09591e70032003423740198256479c005800d1f22042400c808f05ce1b6200cc0b304d209d415b852908fe0ea40ce8c8704ca08d42a48277087500360598529048a2f9c07c85728017002c006803516a500368f38d1f001601c47ac400b8116002c6408d1f004e01048bf8bf5044208ec0008f911e6e3a546de826902aa011c76f80a900c20212005cf8d006a03dc68f4009816615da000c279000209d436d8009008a00d408f80910fcd002600082790012000413a827904d61b6c005803b0f7e10c400680350db64adc00c80b328860a54400844b22e601a200cc247012215142e9400d8db614cc482925c801700ec95b86350a6608ec00484310062153c289842322a5))) (q (q (ReplayFast.packedGroup 6 0xb9c07780f680831d84029804110020204049802b22263fd202ac05b003d010602a804100ad00ce002803500661f02007c13f04162764033800f025a021200fc075003d01ee13f807a80b709fc02d409784fe02f2049c27f013d024613f8152811f09fc0a5408b84fe0502044c27f026d021e8fa801e810704cc00f40118022007a02ac27f00a9020613f810280ff0ea400f407d84fe029a03cc1d1003d01c611f801e80df18dc00f406b81ba007a034c27f01c5018613f808080bf09fc065405784fe030a029c27f01750146446801e809f0a4c00f404d84be007a025c25d003d0126104801e808f0074321403f9ad603640498d6b07e210246b740038012000a01dc0450a621ab44014031a14210346c5402d87f23f8a014c8e51d9a1af4018402781f2023200fd235004e00a456584bd186e009c568817f13da007c052804515a61c1c00283090c4a01ac2ad93928053009c052817f003e27b425b80290ed221d43b08ad106122282014c1db00d64f2200fc02713da00a4568802d061a00ec186802702fe076c052804515a61c1c2ad84bb00d6007c22f8889156a2b2c926800507aa1044026403b804e05fc0ed80a5008a2b4c38384bd1596156c0358888805b009c0148ad102fe27b40ed80a5008a2b4c383802d097a2b2c2ad806b06122222016c02700522b444f68309013100a60139331009d009e3b080270e1e0e8c002803f00520abc0f68045013e029c01d8b5b0f961f34431802d00aa46a4024869d02c2469c36186e70bde1f52016c02907461d8401f8045014e001401381ed16b61f3c4378a3f013e0abc38781d9005900a63b0803f004e011c01481890e9228ea014c045007e1d84013804b00a223bc4788ae72352117c014804880a3012c01f8749004d012e0228761007e446401383170f9e21bc0028181020e12ec0264047800a0dcc3b0803f2232009c18b87d30ee60114023810715ce0c0c57092ff11662b52023c045007e001409687612232009c18b87cf0eca011c0a18180808f00fc002877b025a066c0168761007e4464013831700a21f3a01fc0050ec2009c1d1800f018627d402289f703be117c025402980d6060c01382af03be1a741b583ad0f9e1f4c3e587650ea21eec0c680f5019206e40dd80c7069e001419182bd00520572016c10f01ce062a013c027008a011a013c02700c2028c9988079000a2d6c3e7886f147e0f2404740278146009c02b831927321f3c3b2814500e200140358590804f028c038802700d60014191802c804f028c01f833b00f200140cd877b004e039c047404b8ab61894192804a80a31d940a14049809228c49218761158a01a44f581e70e922af2024c1e703ae1d845628045158e01a438589eb000a0cac096862503364b8c56080e7157d0106096832b002500fe028815e802706f400e817c801709fc96440098012002c8bf867d0cee18cc49282c90026000421e400b801205dc02290ec80130004004800b04d206b413686db00822fd40248c81023e149c0028f9122e604fc029820b07c2003c0758cad197d002e0048049190201045fa811f0a4e017c037800108ee004c0978005229200fc043854300f612c4005800f05ce0724669407b800a040c08683810cb100fe00284770ace01ec01f8881077a046a03dc1af0c961fd421481ee80270124009406f80120124640804117ea06f4015817d02ae003c000847280c706f4015817d02ae11cc007405f80121254024c1590122047c00485270986021c08884e1000a01240228059002e17d401f8269111a0ef40aa40598a86035c02c404980e60244031811f0082149c0cc815909860244004804900b70ef48d4815280933204010403f88de002a004c527001208ec07d4009a5260124293848b19021d8400480870222138405c8543007e43848828a5b070e02ba01fc48505aa17d401f84f1140a034479383f9005500fe01f804509e2016c05a819902720e442e58a05136501261cc8545014200fc998813c807706041ba817e806f017c3b7401d8f7e122c022801c802b001401a801506520c54195800f006e2794503804900de0a9c4fb4037800a2d5c0c380370205005600a8b570242061a00ac005007603b451182a706260054573806f1645007600e844080e7011400e401b8036014a031c3890db5012e08c8424806f0c345028209049500ce019871680630e6c6c4401784a2001200ac005114e0e7a007c761016e48d4055870f001e035400a807b01fa001410b94030136005a00ac015016e4bfc22c815a802b0014022814d006200540f587610e4603f41dd915107020cdc0ca80bf01fd005600780d5008a05341bc80b7002a042c2e484c5039e074c05581a50186462491584270fa61f2c2ce859b0ffe456c3dd92ff02b6033c6239277082602249028b03032a0afc9454031801e01140a680b7002a042c0898051006202ac0d2832106ad00c605b876101fa0aa42ae86250652214c43793630ce1005600a8017808a053200ac0b725fe056c2e380150e0e003c06a876101fa156c073810104aa191c00b81950b8a001445580aa802f191c1ca869d040a05443fe881b1169005605b84592412056a007d243008a053400280b701560dd4007933101fa085c3128c290f9e21bc08a93e2801f01140a6800501560dd406180f1008a0534002933101fa) (ReplayFast.packedGroup 5 0x17dc0268022801b239476682e509f2004a001c00b003a000c0068035023e00fa006c0030016007401e8761006a00140fa8269003201c4006801500120444270814708a603042a1802700362c4c04b82db220a058a013c76100f60b5200dc7610115005600c800d001600f40fa826900e200d4001801d0ec200540b2401980161d8401280270341003601a80030016007400680090e01003600580350006007436f4003801a000c005801d0ec200d4134847f00fe00641e78007001e48d4049400f801e102c2048d9280333b3400ac4f101250036005801d0ec2009401381a1090e17dc134807e8007002c00e876100e600d423f800d000600bc054400d808e002e0228015001a002401a80310002001400c802902ea002c04e8193035a1d8400d823705ae033427882c2803707d400a800d00da00d40008019005206b40f9801a8063011401a800100e6003400a806d003200a40d6812f0016120c0f981f50ec2315401184f1027d00a60048270804717dc4ff804b00c9006600a800d0032002401a803e803300543b0800b01a609a403684830012003401a807f066201842fb8045052e0ecc01d4015808a003400581f50ec22e1a006c00b091201cc095400b80e607cc0fa8001006a002c0068019002a091411b81ad0db6006c13840219b6a3b1c042837900ed006e8b9813e802f08dc0f981f501060044037806b1126019200ac019000a00340058001006a0054004806309de09c200ac0350ec2005423f80c109de086a00ac03500e61d840148ecd11ca005400b4019801a002c002803500323e4460382450035003600584f104d2002c036800d008a091401a803f00fe1d840498089001f00c485b400d80da09a400581f3006a1d840068009049600fc02e89ff22a6223c03f865d08e201840f1400d80da002c0068269006a1d8412582b91d9a27fc447807f012e2242005c00500e607cc0fa8001006a002c0ac82370042008c0d686db22e601cc0074023a46a00d400580210ec2008c13480350016056411b8001008a0084186876107220e140278053012601f402b868f0e0a0f5425184bd00bd008e0118082801701cc000800b0012110200bc2e902f900363b081f5000a0024006823b022209a402880170702008e1c483870121005e11d8761022207d4134805108a611fc0028009001a138401a80590bea0ef400480730ec2014c5028069011e05f47ed8abb017e0aec08b928f1dc1002e03987610066008c02086db00aa000403981f3087a01040978095002e00d4125800b0522012403c84e705110106019802309660ef413480350496001403987610082012403f82070d1e)) (q (ReplayFast.packedGroup 3 0x7401e8761000e123c012848718aa068401187f8800f000c0398001006a002c00e800d046e00540368029000e059401b80190022007c09d8042800f0034005801d0006001400a806d006a00a41e7801b0026001c007840b08120b7c69540138016007400b8003001600f43b080130111006e01a8001000a002c00e8015000601b40148073003a4c9c0104015801a00d4001800b003a1fe43218ecd002a1d8400c806b22e6021a00cc76122e6024a00ac0030016007401e8761002e024c009c03902dd0036001800500e604bc0fa80350016007409481a1001a1214014801502ca0b940158013019a00b200ac01d007a) (q (ReplayFast.packedGroup 1 0xd40028007001211fc0a3808d001a030459d821a801b1d840fa800708a6051c088800300e604bc005803d00b2080c8704007800601cc09781f50016) (ReplayFast.packedGroup 0 0x18073000245fc2204003808a002c00e87610006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30225 : (runProg 6 (evenMask 217) (s30225,get4 s30225 0) p30225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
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
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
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
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s30225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R Z7684 u110 110),(R u1 Z3 1)⟩,⟨Z939,(R Z4980 u76 76),Z939,Z939⟩,⟨(R u36 Z1831 36),Z6314,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7065,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3877,Z7789,(R (R Z193 u76 76) u100 100)⟩,⟨Z1130,(R Z5232 u90 90),Z1130,Z1130⟩,⟨(R u106 Z2166 106),Z6623,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3111,Z7172,Z3111,Z3111⟩⟩,⟨⟨(R Z400 u88 88),(R Z4416 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R Z5539 u90 90),Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R Z6786 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7469 u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4814 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),Z5991,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2706 49),Z6872,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R Z7559 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3739,Z7711,(R (R u65 Z34 65) u81 81)⟩,⟨Z970,(R Z5055 u76 76),Z970,Z970⟩,⟨(R u102 Z1899 102),(R (R Z6386 u88 88) u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2961,(R (R Z7091 u88 88) u110 110),Z2961,Z2961⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3992,(R Z7826 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1189,Z5310,Z1189,Z1189⟩,⟨Z2212,(R Z6675 u110 110),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z7339 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4692,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,Z5650,Z1405,Z1405⟩,⟨(R u49 Z2549 49),Z6806,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),(R Z7500 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,Z4847,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6038,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2775 u22 22),Z6900,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3551,Z7587,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3800,(R Z7729 u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1006,(R Z5104 u90 90),Z1006,Z1006⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6506 u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z3018,(R Z7114 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4068 u76 76) u90 90),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1259,Z5449,Z1259,Z1259⟩,⟨(R u112 Z2274 112),Z6722,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3197,(R Z7381 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z513 15),(R Z4750 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1442 u90 90),Z5742,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2621 113),Z6826,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R Z7516 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4895,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6091,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6970,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3594,Z7634,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z141,Z3845,Z7757,Z141⟩,⟨(R u86 Z1057 86),Z5171,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6574 u104 104),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3085,Z7136,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,Z5501,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6744 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7411,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z588,Z4776,Z588,Z588⟩,⟨Z1497,Z5855,Z1497,Z1497⟩,⟨(R u36 Z2667 36),(R Z6844 u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3432,(R Z7537 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),(R Z4934 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1813 u100 100),(R Z6238 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,Z7013,Z2859,Z2859⟩,⟨Z3641,Z7655,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,Z7688,(R u1 Z12 1)⟩,⟨Z948,(R Z4991 u76 76),Z948,Z948⟩,⟨(R u36 Z1835 36),Z6338,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2912,Z7070,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),Z3881,Z7794,(R u1 Z213 1)⟩,⟨Z1153,Z5244,Z1153,Z1153⟩,⟨(R u106 Z2176 106),(R (R Z6638 u104 104) u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3115,(R Z7309 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4472,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1392,(R Z5564 u90 90),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6794 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z7480,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z682,(R Z4821 u90 90),Z682,Z682⟩,⟨(R u86 Z1535 86),(R Z6003 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2731 113),Z6876,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3519,(R (R Z7563 u88 88) u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,(R Z7715 u104 104),(R u1 Z39 1)⟩,⟨Z978,Z5061,Z978,Z978⟩,⟨(R u102 Z1907 102),(R Z6394 u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2988 u42 42),Z7095,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z275,Z4004,(R Z7830 u104 104),Z275⟩,⟨Z1199,(R Z5419 u90 90),Z1199,Z1199⟩,⟨(R Z2236 u111 111),(R Z6691 u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3162 127),(R Z7346 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4733 u76 76),Z459,Z459⟩,⟨Z1409,Z5662,Z1409,Z1409⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6813,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3319,(R Z7504 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u110 110),Z4856,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1628,Z6059,Z1628,Z1628⟩,⟨(R (R Z2779 u22 22) u38 38),Z6944,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3563,Z7595,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R Z7734 u104 104),(R u1 Z92 1)⟩,⟨Z1016,(R Z5114 u90 90),Z1016,Z1016⟩,⟨Z2002,Z6535,Z2002,Z2002⟩,⟨(R u63 Z3025 63),Z7118,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4092 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1277,Z5456,Z1277,Z1277⟩,⟨Z2318,(R Z6727 u110 110),Z2318,Z2318⟩,⟨Z3208,Z7391,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z531 15),Z4756,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5751,Z1447,Z1447⟩,⟨(R u113 Z2632 113),Z6830,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,(R Z7520 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6106,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6978 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,Z7638,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3854,(R Z7763 u110 110),Z158⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5192,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z2107 u42 42),(R Z6587 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3091,Z7151,Z3091,Z3091⟩⟩,⟨⟨Z364,Z4340,Z364,Z364⟩,⟨Z1307,(R Z5509 u90 90),Z1307,Z1307⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z6764,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3242 63),Z7425,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,Z4782,Z618,Z618⟩,⟨Z1503,Z5943,Z1503,Z1503⟩,⟨Z2686,(R Z6849 u104 104),Z2686,Z2686⟩,⟨Z3437,(R Z7545 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4953 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1819 36),Z6254,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2870,(R Z7020 u104 104),Z2870,Z2870⟩,⟨Z3654,(R Z7660 u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7695,(R u65 Z20 65)⟩,⟨Z952,(R Z5009 u76 76),Z952,Z952⟩,⟨(R u36 Z1843 36),(R Z6362 u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2932 49),(R Z7083 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7802 u104 104),(R u65 Z227 65)⟩,⟨Z1168,Z5265,Z1168,Z1168⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6646 u104 104),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3120,(R Z7317 u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z415 1),Z4536,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,(R Z5580 u90 90),Z1396,Z1396⟩,⟨(R u113 Z2537 113),(R Z6798 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z7488,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,Z4827,Z690,Z690⟩,⟨(R Z1549 u90 90),Z6018,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2739 113),Z6881,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7567,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7721,(R u65 Z62 65)⟩,⟨Z988,Z5090,Z988,Z988⟩,⟨(R u102 Z1957 102),Z6445,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2992,Z7106,Z2992,Z2992⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4029,(R Z7843 u110 110),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1203 u22 22),(R Z5429 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2241 u111 111),Z6703,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3166 127),(R Z7355 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z480,(R Z4738 u76 76),Z480,Z480⟩,⟨Z1413,Z5726,Z1413,Z1413⟩,⟨(R u113 Z2575 113),Z6818,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R (R Z7508 u88 88) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),Z4878,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1644,Z6070,Z1644,Z1644⟩,⟨(R u86 Z2788 86),(R (R Z6952 u88 88) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3574,(R Z7613 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7740,(R u65 Z115 65)⟩,⟨Z1038,Z5137,Z1038,Z1038⟩,⟨(R (R Z2025 u104 104) u111 111),Z6547,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),(R Z7124 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4116 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5462,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6732,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3221,(R Z7399 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z556 79),Z4765,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,Z5826,Z1471,Z1471⟩,⟨Z2645,Z6834,Z2645,Z2645⟩,⟨Z3397,(R Z7526 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4907 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6147,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2840 127),(R Z6985 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,Z7642,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,Z3861,Z7768,Z162⟩,⟨(R u86 Z1111 86),Z5211,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2113 106),Z6595,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3095,(R Z7157 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z372,Z4363,Z372,Z372⟩,⟨(R Z1314 u18 18),(R Z5520 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6769,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3250 127),Z7431,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4801,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z5967,Z1510,Z1510⟩,⟨Z2695,Z6854,Z2695,Z2695⟩,⟨Z3454,(R (R Z7549 u88 88) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4960 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1823 36),Z6274,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2878,Z7029,Z2878,Z2878⟩,⟨Z3665,(R Z7670 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R Z7701 u110 110),(R u65 Z25 65)⟩,⟨(R Z965 u81 81),(R Z5031 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1893 u38 38),(R (R Z6373 u88 88) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2947 113),(R Z7087 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R Z3976 u76 76),(R Z7822 u104 104),Z247⟩,⟨(R Z1180 u88 88),Z5300,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6659 u110 110),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3124,Z7331,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4548,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5602,Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R (R Z6802 u88 88) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z695,Z4836,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6023,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,Z6889,Z2753,Z2753⟩,⟨Z3545,Z7577,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,Z7725,(R u65 Z66 65)⟩,⟨(R u82 Z999 82),Z5099,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6467 u104 104),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u106 Z3003 106),Z7110,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u102 Z288 102),Z4044,Z7848,(R u102 Z288 102)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨Z2252,Z6715,Z2252,Z2252⟩,⟨Z3188,(R Z7377 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z492 106),(R Z4745 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1427,Z5731,Z1427,Z1427⟩,⟨(R u49 Z2596 49),(R Z6822 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3353,(R Z7512 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),Z4889,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1655,Z6079,Z1655,Z1655⟩,⟨(R u86 Z2794 86),(R Z6956 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3587,Z7630,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R (R Z7750 u104 104) u110 110),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),Z5146,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2036 36),Z6559,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z3061 127),Z7128,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4132,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,Z5496,Z1291,Z1291⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6738,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R Z3227 u110 110),(R (R Z7407 u88 88) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z581,(R Z4770 u90 90),Z581,Z581⟩,⟨Z1490,Z5831,Z1490,Z1490⟩,⟨(R u36 Z2661 36),Z6838,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3415,(R Z7530 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z761 15),(R Z4922 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,Z6163,Z1791,Z1791⟩,⟨(R u127 Z2849 127),(R Z6994 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,Z7649,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3866,(R Z7780 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5221,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2128,Z6607,Z2128,Z2128⟩,⟨Z3105,(R Z7168 u110 110),Z3105,Z3105⟩⟩,⟨⟨Z378,(R Z4380 u90 90),Z378,Z378⟩,⟨Z1350,(R Z5531 u90 90),Z1350,Z1350⟩,⟨(R u49 Z2515 49),Z6778,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z7442,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4810,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,Z5978,Z1519,Z1519⟩,⟨(R Z2699 u100 100),(R (R Z6865 u104 104) u110 110),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3463,(R Z7554 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z917,(R (R Z4966 u76 76) u90 90),Z917,Z917⟩,⟨(R u36 Z1827 36),Z6286,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2886,Z7035,Z2886,Z2886⟩,⟨Z3680,Z7676,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z7685,(R u1 Z4 1)⟩,⟨Z940,(R Z4988 u76 76),Z940,Z940⟩,⟨(R u36 Z1832 36),Z6318,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7066,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,Z7790,(R u1 Z195 1)⟩,⟨Z1135,(R Z5233 u90 90),Z1135,Z1135⟩,⟨(R u106 Z2170 106),Z6627,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3112,(R Z7300 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z401 u104 104),(R Z4420 u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1388,(R Z5540 u90 90),Z1388,Z1388⟩,⟨(R u113 Z2527 113),Z6790,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z7471 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z671,(R Z4815 u90 90),Z671,Z671⟩,⟨Z1529,Z5994,Z1529,Z1529⟩,⟨(R u49 Z2707 49),Z6873,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,(R Z7560 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3742,(R Z7712 u104 104),Z35⟩,⟨Z975,(R Z5056 u76 76),Z975,Z975⟩,⟨(R u102 Z1900 102),(R Z6389 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2965,(R Z7092 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3993 u90 90),(R (R Z7827 u104 104) u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨Z1190,Z5311,Z1190,Z1190⟩,⟨Z2214,Z6679,Z2214,Z2214⟩,⟨(R u127 Z3152 127),Z7340,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4708,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,Z5652,Z1406,Z1406⟩,⟨(R u113 Z2568 113),Z6807,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7501 u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z709,Z4851,Z709,Z709⟩,⟨Z1606,Z6042,Z1606,Z1606⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6918 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3553,Z7588,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3810,Z7730,Z88⟩,⟨(R u82 Z1010 82),(R Z5110 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1977,(R Z6507 u104 104),Z1977,Z1977⟩,⟨(R u63 Z3019 63),Z7115,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4072 u76 76),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1260,Z5451,Z1260,Z1260⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6724 u104 104),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3199,(R Z7382 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z517 15),Z4751,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5744,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2622 113),Z6827,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,(R Z7517 u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z743 79),Z4896,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6094,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6971,Z2806,Z2806⟩,⟨Z3595,Z7635,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z147,Z3847,Z7760,Z147⟩,⟨(R u86 Z1058 86),Z5178,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,(R Z6575 u104 104),Z2083,Z2083⟩,⟨Z3086,(R Z7138 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z353,Z4252,Z353,Z353⟩,⟨Z1300,Z5506,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6745,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7422,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z589,Z4778,Z589,Z589⟩,⟨Z1499,Z5856,Z1499,Z1499⟩,⟨Z2669,Z6845,Z2669,Z2669⟩,⟨Z3433,(R (R Z7539 u88 88) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z787 79),(R Z4935 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1814 u100 100),Z6242,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2860,(R Z7017 u104 104),Z2860,Z2860⟩,⟨Z3642,Z7657,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R Z7690 u104 104),(R u1 Z15 1)⟩,⟨Z949,(R Z5004 u76 76),Z949,Z949⟩,⟨(R u36 Z1836 36),(R Z6350 u88 88),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2920 49),Z7080,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,Z7795,(R u65 Z221 65)⟩,⟨Z1154,Z5255,Z1154,Z1154⟩,⟨(R u106 Z2177 106),(R (R Z6639 u104 104) u110 110),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3117,(R Z7310 u88 88),Z3117,Z3117⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4512,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1393,(R Z5574 u90 90),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R Z6795 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7481,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z685,(R Z4823 u90 90),Z685,Z685⟩,⟨(R u86 Z1540 86),Z6010,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2732 113),Z6877,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,(R Z7564 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3747,(R Z7716 u104 104),(R u1 Z40 1)⟩,⟨Z979,Z5070,Z979,Z979⟩,⟨Z1911,(R Z6399 u88 88),Z1911,Z1911⟩,⟨(R Z2989 u42 42),Z7096,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z276 86),Z4008,(R Z7831 u104 104),(R u86 Z276 86)⟩,⟨Z1200,(R Z5420 u90 90),Z1200,Z1200⟩,⟨(R Z2237 u111 111),(R Z6695 u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3163 127),Z7350,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z465,(R Z4734 u76 76),Z465,Z465⟩,⟨Z1410,Z5681,Z1410,Z1410⟩,⟨(R u113 Z2572 113),Z6815,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,(R (R Z7505 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),Z4857,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1629,Z6062,Z1629,Z1629⟩,⟨Z2781,(R Z6947 u88 88),Z2781,Z2781⟩,⟨Z3564,Z7596,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,Z7736,(R u1 Z100 1)⟩,⟨(R Z1021 u88 88),Z5126,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,Z6538,Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z7119,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4100 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5458,Z1280,Z1280⟩,⟨Z2319,Z6728,Z2319,Z2319⟩,⟨Z3210,Z7395,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z550 79),Z4757,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5752,Z1452,Z1452⟩,⟨(R u113 Z2633 113),Z6831,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,(R Z7521 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z748 79),Z4903,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6131,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),Z6979,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,(R Z7639 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3858,(R Z7764 u110 110),(R u36 Z159 36)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5208 u90 90),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z2108 u42 42),Z6590,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3092,(R (R Z7154 u104 104) u110 110),Z3092,Z3092⟩⟩,⟨⟨Z365,Z4348,Z365,Z365⟩,⟨(R Z1309 u18 18),(R Z5510 u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z6765 u88 88),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u63 Z3247 63),(R Z7427 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4783,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5954,Z1504,Z1504⟩,⟨Z2688,Z6851,Z2688,Z2688⟩,⟨Z3439,(R (R Z7546 u88 88) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4954 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1820 36),Z6255,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2871,(R Z7021 u104 104),Z2871,Z2871⟩,⟨Z3656,(R Z7667 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7696,(R u65 Z21 65)⟩,⟨Z960,(R Z5010 u76 76),Z960,Z960⟩,⟨Z1871,(R Z6363 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2940 113),(R Z7084 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,Z7815,(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z5266,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6647 u104 104),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3121,(R Z7318 u88 88),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z426 1),Z4544,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z5584 u90 90),Z1397,Z1397⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6799 u88 88) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3292 127),(R Z7489 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,Z4832,Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6019,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),Z6882,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,Z7568,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7722,(R u65 Z63 65)⟩,⟨Z989,Z5091,Z989,Z989⟩,⟨(R u102 Z1960 102),Z6447,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u106 Z2994 106),Z7107,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z284,Z4031,(R Z7844 u110 110),Z284⟩,⟨(R Z1204 u22 22),(R Z5430 u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2242,Z6707,Z2242,Z2242⟩,⟨Z3177,Z7359,Z3177,Z3177⟩⟩,⟨⟨(R Z481 u42 42),(R Z4739 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1414,Z5727,Z1414,Z1414⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6819,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3326,(R Z7509 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),Z4880,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,Z6071,Z1645,Z1645⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6953 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3575,(R Z7617 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R Z7741 u104 104),(R u65 Z116 65)⟩,⟨(R Z1044 u22 22),Z5140,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6551,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),Z7125,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4120 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5463,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6734 u88 88),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3224 u110 110),(R Z7400 u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4766,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,Z5827,Z1478,Z1478⟩,⟨Z2647,(R Z6835 u110 110),Z2647,Z2647⟩,⟨Z3399,(R (R Z7527 u88 88) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4910 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6151,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u127 Z2841 127),Z6989,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,Z7643,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z173,Z3862,(R Z7777 u104 104),Z173⟩,⟨(R u86 Z1112 86),Z5216,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2115 106),Z6599,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3096,Z7162,Z3096,Z3096⟩⟩,⟨⟨Z375,Z4364,Z375,Z375⟩,⟨Z1341,(R Z5521 u90 90),Z1341,Z1341⟩,⟨(R u49 Z2510 49),(R Z6772 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),Z7432,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4802,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,Z5970,Z1512,Z1512⟩,⟨(R Z2696 u100 100),Z6855,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3456,(R (R Z7550 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z4963 u76 76),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u36 Z1824 36),Z6275,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2880,(R Z7031 u110 110),Z2880,Z2880⟩,⟨Z3666,(R Z7671 u104 104),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,Z7702,(R u65 Z27 65)⟩,⟨(R Z966 u81 81),(R Z5035 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1894 u38 38),(R (R Z6374 u88 88) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z3980,(R (R Z7823 u104 104) u110 110),Z258⟩,⟨Z1181,Z5301,Z1181,Z1181⟩,⟨(R (R u106 Z2188 106) u110 110),Z6663,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3127 63),Z7332,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4552,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z5605,Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z6803 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7497 u88 88) u110 110),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z697,Z4838,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6026,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2755,(R Z6894 u104 104),Z2755,Z2755⟩,⟨Z3546,Z7578,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3794,Z7726,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1000 82),Z5100,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6479 u110 110),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u106 Z3005 106),(R Z7111 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4047,(R Z7849 u110 110),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1236,Z5442,Z1236,Z1236⟩,⟨(R u36 Z2262 36),(R Z6717 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3194,(R Z7378 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z503 106),(R Z4746 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1429,Z5738,Z1429,Z1429⟩,⟨(R u49 Z2597 49),Z6823,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z7513 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),Z4891,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),Z6083,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6957 u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3589,Z7631,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R Z7751 u104 104),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),Z5147,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u36 Z2037 36),Z6563,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3062 127),(R Z7130 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4140,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,Z5497,Z1292,Z1292⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z6740,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R Z3228 u110 110),(R Z7408 u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z585,Z4771,Z585,Z585⟩,⟨Z1494,Z5835,Z1494,Z1494⟩,⟨(R u36 Z2664 36),Z6839,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3417,(R (R Z7532 u88 88) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4923 u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,Z6166,Z1808,Z1808⟩,⟨(R u127 Z2850 127),Z6999,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3635,Z7650,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3868,(R Z7781 u104 104),(R Z190 u100 100)⟩,⟨(R u86 Z1122 86),(R Z5222 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2135,Z6611,Z2135,Z2135⟩,⟨Z3106,(R Z7169 u110 110),Z3106,Z3106⟩⟩,⟨⟨Z379,(R Z4392 u90 90),Z379,Z379⟩,⟨Z1364,(R Z5534 u90 90),Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R Z6779 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),Z7443,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4811,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1521 u22 22),Z5982,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2700,(R Z6866 u104 104),Z2700,Z2700⟩,⟨Z3465,(R Z7555 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z924,(R (R Z4968 u76 76) u90 90),Z924,Z924⟩,⟨(R u36 Z1828 36),Z6290,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2896,Z7036,Z2896,Z2896⟩,⟨Z3683,Z7679,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,Z7686,(R u1 Z5 1)⟩,⟨Z941,(R Z4989 u76 76),Z941,Z941⟩,⟨(R u36 Z1833 36),(R Z6322 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7067,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3879,(R Z7791 u110 110),(R u1 Z200 1)⟩,⟨Z1136,(R Z5234 u90 90),Z1136,Z1136⟩,⟨(R u106 Z2171 106),(R Z6631 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3113,Z7304,Z3113,Z3113⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4428,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1389,(R Z5541 u90 90),Z1389,Z1389⟩,⟨(R u113 Z2528 113),Z6791,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z7472 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,(R Z4818 u90 90),Z676,Z676⟩,⟨Z1530,Z5998,Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R Z6874 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R (R Z7561 u88 88) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3743,(R Z7713 u104 104),(R u1 Z36 1)⟩,⟨Z976,Z5058,Z976,Z976⟩,⟨(R u102 Z1901 102),(R Z6390 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2978,(R Z7093 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3996 u90 90),(R (R Z7828 u104 104) u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1191,Z5312,Z1191,Z1191⟩,⟨Z2217,Z6683,Z2217,Z2217⟩,⟨(R u127 Z3153 127),Z7341,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4728,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5660,Z1407,Z1407⟩,⟨(R u113 Z2569 113),Z6808,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,(R Z7502 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z718,Z4853,Z718,Z718⟩,⟨Z1617,Z6043,Z1617,Z1617⟩,⟨(R (R Z2777 u22 22) u38 38),Z6929,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3560,(R Z7590 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,Z7731,(R u1 Z90 1)⟩,⟨(R u82 Z1011 82),(R Z5112 u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1978,Z6521,Z1978,Z1978⟩,⟨(R u63 Z3023 63),Z7116,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,(R Z4076 u76 76),Z300,Z300⟩,⟨Z1273,Z5452,Z1273,Z1273⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨Z3200,Z7389,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),Z4753,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5745,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2623 113),Z6828,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R (R Z7518 u88 88) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),Z4897,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6095,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2811 63),(R Z6975 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3598,(R Z7636 u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z149,Z3848,Z7761,Z149⟩,⟨Z1063,Z5184,Z1063,Z1063⟩,⟨(R Z2104 u42 42),Z6579,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3087,Z7142,Z3087,Z3087⟩⟩,⟨⟨Z356,(R Z4316 u90 90),Z356,Z356⟩,⟨Z1301,Z5507,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6746,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z7423,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z590,Z4779,Z590,Z590⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨Z2680,Z6846,Z2680,Z2680⟩,⟨Z3434,(R (R Z7542 u88 88) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4936 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1815 u100 100),Z6246,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2863,(R (R Z7018 u104 104) u110 110),Z2863,Z2863⟩,⟨Z3644,Z7658,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7692,(R u1 Z18 1)⟩,⟨Z950,(R Z5006 u76 76),Z950,Z950⟩,⟨(R u36 Z1837 36),(R Z6355 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2921 49),Z7081,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3883,Z7796,(R u65 Z225 65)⟩,⟨Z1155,Z5256,Z1155,Z1155⟩,⟨(R u106 Z2178 106),(R Z6642 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3118,(R (R Z7313 u88 88) u104 104),Z3118,Z3118⟩⟩,⟨⟨Z406,Z4524,Z406,Z406⟩,⟨Z1394,(R Z5578 u90 90),Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R Z6796 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z7482,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,(R Z4824 u90 90),Z688,Z688⟩,⟨(R u86 Z1541 86),Z6011,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2733 113),(R Z6878 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R Z7565 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R Z7717 u104 104),(R u1 Z42 1)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨Z1923,Z6402,Z1923,Z1923⟩,⟨(R Z2990 u42 42),Z7097,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u102 Z277 102),Z4020,(R Z7832 u104 104),(R u102 Z277 102)⟩,⟨Z1201,(R Z5425 u90 90),Z1201,Z1201⟩,⟨(R Z2238 u111 111),(R Z6699 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3164 127),Z7351,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,(R Z4736 u76 76),Z471,Z471⟩,⟨Z1411,Z5693,Z1411,Z1411⟩,⟨(R u113 Z2573 113),Z6816,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,(R Z7506 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z722 u110 110),Z4858,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1630,Z6063,Z1630,Z1630⟩,⟨(R u102 Z2782 102),(R Z6948 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3566,Z7600,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,Z7738,(R u1 Z102 1)⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,⟨Z2016,Z6539,Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R Z7121 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4104 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5459,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6729,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3214,Z7396,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),Z4762,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,Z5823,Z1455,Z1455⟩,⟨(R u113 Z2634 113),(R Z6832 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R Z7522 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z749 79),(R Z4904 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6139,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2834 127),Z6980,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,Z7640,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3859,Z7766,(R u36 Z160 36)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5209,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u106 Z2110 106),Z6591,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,(R Z7155 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z366,Z4360,Z366,Z366⟩,⟨(R Z1310 u18 18),(R Z5518 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z6767,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u127 Z3248 127),Z7428,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4799 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,Z5959,Z1506,Z1506⟩,⟨Z2691,(R Z6852 u110 110),Z2691,Z2691⟩,⟨Z3451,(R (R Z7547 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4955 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1821 36),(R Z6266 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2872,Z7024,Z2872,Z2872⟩,⟨Z3661,(R Z7668 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R Z7698 u104 104),(R u65 Z23 65)⟩,⟨Z961,(R Z5011 u76 76),Z961,Z961⟩,⟨Z1885,(R Z6366 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2943 113),(R Z7085 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3973 u76 76),(R Z7818 u104 104),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z5267,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6651 u104 104),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3122,(R Z7319 u88 88),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z434 65),Z4545,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R Z5585 u90 90),Z1398,Z1398⟩,⟨Z2541,(R Z6800 u88 88),Z2541,Z2541⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7490 u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z692,Z4833,Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6021,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),Z6883,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R Z7571 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3769,(R Z7723 u110 110),(R u82 (R u65 Z64 65) 82)⟩,⟨Z990,Z5094,Z990,Z990⟩,⟨(R u102 Z1969 102),Z6451,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u106 Z2997 106),Z7108,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u86 Z285 86),Z4032,Z7846,(R u86 Z285 86)⟩,⟨(R Z1205 u22 22),Z5432,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u36 Z2250 36),Z6711,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3182,Z7360,Z3182,Z3182⟩⟩,⟨⟨(R Z483 u42 42),(R Z4740 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1420,Z5729,Z1420,Z1420⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6820,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3328,(R Z7510 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4881,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),(R Z6074 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2791 102),(R Z6954 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3578,Z7626,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R Z7748 u104 104),(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),Z5142,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6555 u110 110),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),Z7126,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4129,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1287 u81 81),Z5486,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2347 u111 111),Z6736,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3225,(R Z7401 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z579,Z4767,Z579,Z579⟩,⟨Z1479,Z5829,Z1479,Z1479⟩,⟨(R u36 Z2655 36),Z6836,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3412,(R Z7528 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z759 15),(R Z4919 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z6155 u110 110),Z1765,Z1765⟩,⟨(R u127 Z2846 127),Z6990,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,(R Z7645 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z179,Z3863,(R (R Z7778 u104 104) u110 110),Z179⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5219,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u106 Z2116 106),(R Z6602 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3097,Z7164,Z3097,Z3097⟩⟩,⟨⟨Z376,Z4368,Z376,Z376⟩,⟨Z1343,(R Z5529 u90 90),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6776,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z7434,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4807,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,(R Z5974 u88 88),Z1513,Z1513⟩,⟨(R Z2697 u100 100),(R Z6863 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3458,(R (R Z7551 u88 88) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z4964 u76 76),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u36 Z1825 36),(R Z6278 u110 110),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2883,(R Z7032 u110 110),Z2883,Z2883⟩,⟨Z3668,(R Z7672 u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7705 u104 104),(R u65 Z28 65)⟩,⟨(R Z967 u81 81),(R Z5042 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1896 u38 38),(R (R Z6375 u88 88) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7089 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3984,(R Z7824 u104 104),(R Z268 u22 22)⟩,⟨Z1187,Z5304,Z1187,Z1187⟩,⟨Z2189,Z6667,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z7334,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5606,Z1402,Z1402⟩,⟨(R u49 Z2546 49),(R Z6804 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R Z7498 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z4844,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6027,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2764,Z6898,Z2764,Z2764⟩,⟨Z3547,(R Z7581 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3795,(R Z7727 u110 110),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1004,Z5101,Z1004,Z1004⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6487,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u106 Z3008 106),Z7112,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u86 Z290 86),Z4048,Z7852,(R u86 Z290 86)⟩,⟨Z1241,Z5443,Z1241,Z1241⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6719,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3195,(R (R Z7379 u104 104) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4748 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1438,Z5740,Z1438,Z1438⟩,⟨(R u49 Z2598 49),Z6824,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,(R Z7514 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),Z4892,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),(R Z6087 u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u86 Z2797 86),(R Z6958 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R Z7752 u104 104),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),Z5167,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2040,Z6567,Z2040,Z2040⟩,⟨(R u127 Z3063 127),Z7134,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4148,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,Z5498,Z1294,Z1294⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6741 u104 104),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3229 u110 110),(R Z7409 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z586,Z4772,Z586,Z586⟩,⟨Z1495,Z5836,Z1495,Z1495⟩,⟨Z2665,(R Z6841 u104 104),Z2665,Z2665⟩,⟨Z3418,(R Z7534 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z764 15),(R Z4924 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1811,Z6167,Z1811,Z1811⟩,⟨(R u127 Z2852 127),Z7004,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3637,Z7651,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3874,(R Z7787 u110 110),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5223 u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u106 Z2164 106),(R Z6615 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3108,Z7170,Z3108,Z3108⟩⟩,⟨⟨Z380,(R Z4400 u90 90),Z380,Z380⟩,⟨Z1366,(R Z5536 u90 90),Z1366,Z1366⟩,⟨(R u49 Z2524 49),Z6781,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R Z7446 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4812,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u22 22),Z5986,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2701 49),(R Z6867 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R Z7556 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z937,(R (R Z4976 u76 76) u90 90),Z937,Z937⟩,⟨(R u36 Z1829 36),(R Z6294 u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2906 u104 104),(R Z7054 u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3684,(R Z7682 u110 110),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3697,Z7687,(R u1 Z8 1)⟩,⟨Z943,(R Z4990 u76 76),Z943,Z943⟩,⟨(R u36 Z1834 36),(R Z6323 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7068 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3880,(R Z7792 u110 110),(R u1 Z201 1)⟩,⟨Z1142,Z5236,Z1142,Z1142⟩,⟨(R u106 Z2172 106),(R Z6635 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3114,(R Z7308 u88 88),Z3114,Z3114⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4468,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1390,(R Z5563 u90 90),Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R Z6793 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),(R Z7473 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z679,(R Z4820 u90 90),Z679,Z679⟩,⟨(R u86 Z1534 86),(R Z6002 u104 104),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2727 113),Z6875,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,(R (R Z7562 u88 88) u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3745,(R (R Z7714 u104 104) u110 110),(R u1 Z37 1)⟩,⟨Z977,(R Z5059 u90 90),Z977,Z977⟩,⟨(R u102 Z1906 102),(R Z6391 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2986 u42 42),(R Z7094 u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4000,(R (R Z7829 u104 104) u110 110),(R (R Z273 u22 22) u38 38)⟩,⟨Z1192,(R Z5418 u90 90),Z1192,Z1192⟩,⟨Z2224,Z6687,Z2224,Z2224⟩,⟨(R u127 Z3154 127),Z7343,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨Z1408,Z5661,Z1408,Z1408⟩,⟨(R u113 Z2570 113),Z6809,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z7503 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u110 110),Z4854,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1627,(R Z6046 u88 88),Z1627,Z1627⟩,⟨(R (R Z2778 u22 22) u38 38),Z6943,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3561,Z7592,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7732,(R u1 Z91 1)⟩,⟨(R u82 Z1012 82),(R Z5113 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2001,Z6534,Z2001,Z2001⟩,⟨(R u63 Z3024 63),Z7117,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4080 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,Z5453,Z1274,Z1274⟩,⟨Z2300,Z6726,Z2300,Z2300⟩,⟨Z3201,Z7390,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R Z4754 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5750,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2624 113),Z6829,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,(R Z7519 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),Z4901,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6099,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),Z6977,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3604,Z7637,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z155,Z3849,Z7762,Z155⟩,⟨(R Z1075 u81 81),Z5191,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2105 u42 42),Z6583,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3089,Z7144,Z3089,Z3089⟩⟩,⟨⟨Z359,Z4328,Z359,Z359⟩,⟨Z1304,Z5508,Z1304,Z1304⟩,⟨(R u112 Z2499 112),Z6747,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u63 Z3241 63),Z7424,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z591,Z4781,Z591,Z591⟩,⟨Z1501,Z5915,Z1501,Z1501⟩,⟨Z2682,Z6847,Z2682,Z2682⟩,⟨Z3436,(R Z7544 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4952 u76 76) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z6250,Z1817,Z1817⟩,⟨Z2869,(R Z7019 u104 104),Z2869,Z2869⟩,⟨Z3652,Z7659,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,Z7694,(R u65 Z19 65)⟩,⟨Z951,(R Z5007 u76 76),Z951,Z951⟩,⟨(R u36 Z1838 36),(R Z6358 u88 88),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2927 49),(R Z7082 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R Z7798 u104 104),(R u65 Z226 65)⟩,⟨Z1167,Z5262,Z1167,Z1167⟩,⟨(R u106 Z2182 106),(R Z6643 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3119,(R (R Z7316 u88 88) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z414 1),Z4532,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5579 u90 90),Z1395,Z1395⟩,⟨(R u113 Z2535 113),(R Z6797 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z7486,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4825 u90 90),Z689,Z689⟩,⟨(R u86 Z1546 86),(R Z6015 u110 110),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2738 113),(R Z6879 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,(R Z7566 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7720,(R u1 Z44 1)⟩,⟨Z987,(R Z5088 u90 90),Z987,Z987⟩,⟨(R u102 Z1956 102),(R Z6422 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2991 u42 42),Z7104,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u86 Z281 86),Z4028,Z7840,(R u86 Z281 86)⟩,⟨Z1202,(R Z5428 u90 90),Z1202,Z1202⟩,⟨(R Z2240 u111 111),Z6702,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3165 127),Z7352,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z473,(R (R Z4737 u76 76) u90 90),Z473,Z473⟩,⟨Z1412,Z5706,Z1412,Z1412⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6817,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3324,(R Z7507 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u110 110),Z4877,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1631,Z6066,Z1631,Z1631⟩,⟨(R u86 Z2783 86),(R Z6949 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3572,Z7604,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7739,(R u1 Z104 1)⟩,⟨Z1037,Z5135,Z1037,Z1037⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6543 u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3049 127),Z7123,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5461,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6730,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3216,Z7397,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),Z4763,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z5825,Z1470,Z1470⟩,⟨(R u113 Z2636 113),Z6833,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,(R (R Z7524 u88 88) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R Z4906 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,(R Z6143 u104 104),Z1712,Z1712⟩,⟨(R u127 Z2837 127),Z6981,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z7641,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3860,Z7767,(R u36 Z161 36)⟩,⟨(R u86 Z1110 86),Z5210,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2112 106),Z6594,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3094,(R Z7156 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z369,Z4361,Z369,Z369⟩,⟨Z1311,(R Z5519 u90 90),Z1311,Z1311⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z6768,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3249 127),(R Z7430 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4800,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1507,Z5966,Z1507,Z1507⟩,⟨(R Z2694 u100 100),Z6853,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3452,(R (R (R Z7548 u88 88) u104 104) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4958 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1822 36),(R Z6267 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2875,Z7028,Z2875,Z2875⟩,⟨Z3663,(R (R Z7669 u104 104) u110 110),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,Z7700,(R u65 Z24 65)⟩,⟨(R Z964 u81 81),(R Z5030 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1892 u38 38),(R Z6370 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2946 113),(R Z7086 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,(R Z3975 u76 76),(R (R Z7819 u104 104) u110 110),Z244⟩,⟨(R Z1179 u88 88),Z5290,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2186 106),Z6655,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3123,Z7329,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z437 65),Z4547,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z5586 u90 90),Z1399,Z1399⟩,⟨(R u49 Z2542 49),(R Z6801 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R Z7491 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z694,Z4835,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6022,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2750,(R Z6887 u88 88),Z2750,Z2750⟩,⟨Z3542,Z7575,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,Z7724,(R u65 Z65 65)⟩,⟨(R u82 Z998 82),Z5096,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6455,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z3002,Z7109,Z3002,Z3002⟩⟩,⟨⟨(R u86 Z287 86),Z4040,Z7847,(R u86 Z287 86)⟩,⟨(R Z1208 u22 22),Z5440,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u36 Z2251 36),Z6713,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3185,Z7365,Z3185,Z3185⟩⟩,⟨⟨(R Z484 u42 42),(R Z4743 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1425,Z5730,Z1425,Z1425⟩,⟨Z2594,Z6821,Z2594,Z2594⟩,⟨Z3352,(R Z7511 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4882,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),(R Z6075 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u102 Z2793 102),(R (R Z6955 u88 88) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3579,(R Z7629 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R Z7749 u104 104),(R u65 Z118 65)⟩,⟨(R Z1046 u22 22),Z5145,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2029 u111 111),Z6558,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3057 127),Z7127,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1289,Z5487,Z1289,Z1289⟩,⟨Z2358,Z6737,Z2358,Z2358⟩,⟨(R Z3226 u110 110),(R (R Z7404 u88 88) u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z580,Z4769,Z580,Z580⟩,⟨Z1480,Z5830,Z1480,Z1480⟩,⟨(R u36 Z2659 36),Z6837,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3413,(R Z7529 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z760 15),(R Z4920 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),Z6159,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2847 127),Z6991,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,Z7647,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3864,(R Z7779 u104 104),(R Z188 u76 76)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5220,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u106 Z2119 106),(R Z6603 u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3099,Z7166,Z3099,Z3099⟩⟩,⟨⟨Z377,(R Z4375 u90 90),Z377,Z377⟩,⟨Z1349,(R Z5530 u90 90),Z1349,Z1349⟩,⟨(R u49 Z2514 49),Z6777,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z7441,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4808,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5975 u88 88),Z1516,Z1516⟩,⟨(R Z2698 u100 100),(R Z6864 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3460,(R (R Z7553 u88 88) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4965 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1826 36),Z6282,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2884,Z7034,Z2884,Z2884⟩,⟨Z3670,Z7675,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,Z7710,(R u65 Z32 65)⟩,⟨(R Z969 u81 81),(R Z5054 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1897,(R Z6383 u88 88),Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z7090 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3991,(R Z7825 u104 104),(R Z269 u38 38)⟩,⟨Z1188,Z5305,Z1188,Z1188⟩,⟨Z2191,Z6671,Z2191,Z2191⟩,⟨(R u63 Z3140 63),Z7337,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,Z5607,Z1404,Z1404⟩,⟨(R u49 Z2547 49),(R Z6805 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7499 u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z703,Z4846,Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6031,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),Z6899,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3550,Z7585,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7728 u110 110),(R u65 Z70 65)⟩,⟨Z1005,(R Z5103 u90 90),Z1005,Z1005⟩,⟨(R (R u102 Z1975 102) u110 110),Z6495,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z3013 u90 90),Z7113,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4064 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1242,Z5448,Z1242,Z1242⟩,⟨(R u106 Z2271 106),Z6720,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3196,(R Z7380 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4749 u76 76),Z512,Z512⟩,⟨(R (R Z1441 u76 76) u90 90),Z5741,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2610 49),(R Z6825 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,(R (R Z7515 u88 88) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),Z4893,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6090,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6968,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3593,Z7633,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z139,Z3843,(R Z7753 u104 104),Z139⟩,⟨(R u86 Z1053 86),Z5169,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u36 Z2049 36),Z6570,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3071,Z7135,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4168,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,Z5500,Z1295,Z1295⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z6742,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3233 63),(R Z7410 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z587,Z4773,Z587,Z587⟩,⟨Z1496,Z5854,Z1496,Z1496⟩,⟨(R u36 Z2666 36),Z6843,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3420,(R Z7536 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),(R Z4926 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),Z6234,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,Z7006,Z2855,Z2855⟩,⟨Z3639,(R Z7653 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3875,Z7788,(R (R Z192 u76 76) u100 100)⟩,⟨Z1129,(R Z5224 u90 90),Z1129,Z1129⟩,⟨(R u106 Z2165 106),Z6618,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3110,Z7171,Z3110,Z3110⟩⟩,⟨⟨Z390,(R Z4412 u90 90),Z390,Z390⟩,⟨Z1369,(R Z5537 u90 90),Z1369,Z1369⟩,⟨(R u113 Z2525 113),Z6782,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z7451,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4813 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1526 u22 22),Z5990,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2705 49),(R Z6868 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3498,(R Z7558 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z938,(R (R Z4977 u76 76) u90 90),Z938,Z938⟩,⟨(R u36 Z1830 36),Z6310,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2907 u88 88),Z7056,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3686,(R Z7683 u110 110),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30225 ok30225)
